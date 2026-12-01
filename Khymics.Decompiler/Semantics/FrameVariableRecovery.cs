using System.Collections.Immutable;
using System.Text.Json;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record FrameVariableRecoveryResult(SemanticMethod Method, int Folded);

/// <summary>
/// 栈帧变量恢复：把方法帧上按片读写、按地址传递的那些槽收成有类型的 C# 局部。
///
/// clang 把值类型局部、sret 结果缓冲、byref 临时、async 状态机全放在帧上，机器码里只剩
/// <c>sp + 常量</c> 的读写和 <c>add x0, sp, #N</c> 的取址；同一根因被排成几十种语法形状，按形状
/// 逐个认永远认不完。这里反过来从**证据**定型，再统一改写：
/// <list type="bullet">
/// <item>sret：调用的 <see cref="SemanticExpression.Call.StructureReturn"/> 指向帧地址 → 那一段是被调返回类型的一颗值；</item>
/// <item>byref 实参：形参是 <see cref="TypeConstraint.ManagedByRef"/>（泛型形参按调用的类型实参代换）→ 那一段是 T；</item>
/// <item>值类型实例方法的 this：接收者是帧地址、方法声明类型是值类型 → 那一段是声明类型；</item>
/// <item>按值传大结构体：AAPCS64 把大于 16 字节的聚合放在调用方帧上再传地址 → 形参类型；</item>
    /// <item>整颗读写：往帧上写一颗有类型的值（含 <c>stp</c> 把整颗值和第一字段 / 零占位捆在一起）/ 从帧上读出一颗有类型的值 → 该类型；</item>
/// <item>整颗 memcpy：<c>memcpy(fp+D, fp+S, sizeof(T))</c> 是大于寄存器的值类型赋值
/// （<c>il2cpp_codegen_memcpy</c>，2020–6000 同一 helper）。体积对得上方法里唯一的 T
///（<c>List&lt;T&gt;.Add</c> / <c>out T</c> / 已定型局部）时，两端都是 T。</item>
/// </list>
/// 槽的体积来自 metadata 的类型大小（泛型实例按实参重算），偏移全部折算到入口 sp（AAPCS64 保证 16 字节对齐，
/// 所以 <c>orr x0, x21, #8</c> 这种"按对齐用或代替加"的地址也能算）。同一段上证据冲突就放弃，不猜。
/// 改写后 <c>load/store(sp+o)</c> 变成 <c>load/store(slot, o-start)</c>，交给后面的字段折叠按未装箱布局解；
/// 取址变成局部本身（byref / this / sret）或 <c>ptr.add(slot, r)</c>；清零整槽变成 <c>slot = default</c>；
/// sret 调用变成 <c>slot = f(...)</c>。这与 Unity / metadata 版本无关：它只依赖 AAPCS64 和 metadata 里的类型体积。
/// </summary>
public static partial class FrameVariableRecovery
{
    /// <summary>栈格恢复出的变量在证据上记的规则：这颗局部就是栈上那一格存储（地址交出去时交的是它自己），不是别处存储的读。</summary>
    internal const string FrameVariableRule = "frame.variable";

    /// <summary>
    /// 这颗局部是栈格恢复出的变量（<see cref="FrameVariableRule"/>）。按引用交出它，交的是这一格的地址：定义即使是某处存储的读
    /// （<c>t = Vector2.zero; F(ref t)</c>，值形参 delta 的那一格），那也只是往这一格里拷了一份，把定义代回按引用的位置就成了交出那处存储。
    /// </summary>
    internal static bool IsFrameVariable(SemanticExpression.Local local) =>
        local.Evidence.Items.Any(item => item.RuleId == FrameVariableRule);

    private static EvidenceSet FrameEvidence(EvidenceSet evidence) =>
        evidence.Items.Any(item => item.RuleId == FrameVariableRule)
            ? evidence
            : evidence.Add(new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, FrameVariableRule, "栈格变量"));

    private const string LiveInPrefix = "未绑定的 SSA live-in ";

    /// <summary>
    /// 证据强度：调用侧给的类型（sret / byref / 值类型 this / 按值实参）比"这一格上看到的值"强；
    /// 同一起点上<strong>写入</strong>比<strong>读取</strong>强一档 —— 写决定这一格是什么槽，
    /// 读只是"这一处按什么宽度/符号把它拿出来用"（`ldrsw` 的 8 字节读对 4 字节写就是这一形）。
    /// 相对次序除这一档外与以前完全一致（所以按 `>=` 比较的既有判据都不受影响）。
    /// </summary>
    /// <summary>
    /// 证据强度：调用侧给的类型（sret / byref / 值类型 this / 按值实参）比"这一格上看到的值"强；
    /// 同一起点上<strong>写入</strong>比<strong>读取</strong>强一档 —— 写决定这一格是什么槽，
    /// 读只是"这一处按什么宽度 / 符号把它拿出来用"（`ldrsw` 的 8 字节读对 4 字节写、
    /// 引用槽被按 8 字节整数读回来都是这一形）。除这一档外相对次序与以前完全一致
    /// （`StructureReturn`/`ByRefParameter` 6、`ValueThis` 5、`ByValueArgument` 4、
    /// `TypedStore` 3、`TypedLoad` 2），所以按 `>=` 比较的既有判据都不受影响。
    /// </summary>
    private enum EvidenceKind
    {
        StructureReturn = 12,
        ByRefParameter = 12,
        ValueThis = 10,
        ByValueArgument = 8,
        TypedStore = 6,

        /// <summary>
        /// 基元的实例方法以这一格为 this（<c>int.ToString()</c>）：比一次读的寄存器类（<c>ldr s0, [sp, #76]; scvtf s0, s0</c>
        /// 把 int 直接读进 s 寄存器再转换，那次读按目的寄存器定成 f32）强，比结构体的整颗写弱（结构体里的分量只是它的字段）。
        /// </summary>
        PrimitiveThis = 5,
        TypedLoad = 4,

        /// <summary>
        /// 成对写（<c>stp</c>）里非首路的那颗引用：只说明这 8 字节装过一颗引用。这一格自己有任何有类型的读写都听它们的
        /// （后来又被 4 字节的 int 写过的那一格是 int 槽，成对写不拆）。
        /// </summary>
        PairLane = 3
    }

    /// <param name="Defines">这次证据是对整颗值的定义（值类型 <c>.ctor</c> 的 this），不只是一次使用。</param>
    /// <param name="Pointer">槽里存的是指向值类型的 8 字节指针（如值类型方法序言把 <c>this:ref Struct</c> 溢出到栈上供 finally/catch 重载）。</param>
    private sealed record Candidate(long Start, TypeKey Type, long Size, EvidenceKind Kind, EvidenceSet Evidence, bool Defines = false, bool Pointer = false);

    /// <summary>
    /// 一格帧变量。<paramref name="Versioned"/> 的槽是编译器复用的 sret 临时缓冲：同一段栈先后装过不同类型的
    /// 返回值（先是 <c>GetEnumerator()</c> 的 Enumerator，后是 <c>get_Item</c> 的结构体）。每种类型一颗局部，
    /// 只在写它的那次调用之后、下一次别的调用覆盖之前有效；由 Rewriter 按控制流跟踪哪一版在生效。
    /// </summary>
    private sealed record Slot(long Start, long Size, TypeKey Type, SemanticExpression.Local Local, bool IsScalar, bool Versioned = false)
    {
        public long End => Start + Size;

        public bool Contains(long offset) => offset >= Start && offset < End;
    }

    /// <summary>一次把结构体返回值写进帧缓冲的调用：缓冲起点与返回类型。</summary>
    private sealed record StructureReturnSite(long Offset, TypeKey Type);

    public static FrameVariableRecoveryResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        JumpTableRegistry? jumpTables = null) =>
        Apply(method, lookup, splitSpillWebs: true, jumpTables);

    /// <summary>
    /// 只拆栈保护（判据同 <see cref="RemoveStackProtector(SemanticMethod, FrameAddressResolver, out int)"/>）。条件折叠之后就跑：
    /// 尾调用前的 canary 比对把「各臂取 vtable 槽」和「跳到汇合后的那次 br」隔成条件分支，下沉调用拆不回各臂、虚分派认不出槽
    /// （Newtonsoft JValue.WriteToAsync 的十几个 <c>writer.WriteValueAsync(…)</c>）。
    /// </summary>
    public static SemanticMethod RemoveStackProtector(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        return RemoveStackProtector(method, new FrameAddressResolver(method), out _);
    }

    /// <summary>
    /// 宽帧读 <c>v = load.compound(sp, off)</c> 仅定义一次且全方法仅被一处窄标量 <c>cast/truncate(v)</c> 消费时，
    /// 小端内存下仅低 <c>sizeof(narrowType)</c> 字节可观测：将读就地收窄为标量宽度的 <c>load.unknown</c>，
    /// 使仅写的其余字段槽成为死存储、有效标量槽得以正常提升为局部变量。
    /// </summary>
    private static (SemanticMethod Method, int Count)? NarrowSingleUseCompoundFrameLoads(
        SemanticMethod method,
        FrameAddressResolver resolver)
    {
        var assignCounts = new Dictionary<int, int>();
        var readCounts = new Dictionary<int, int>();
        var compoundLoads = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>();
        var narrowTargets = new Dictionary<int, (TypeConstraint Type, int Width)>();

        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned })
                {
                    assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
                    if (assigned is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments.Length: 1 or 2 } load
                        && resolver.TryOffset(load.Arguments[0], out _)
                        && (load.Arguments.Length == 1 || SemanticConstants.TryInt64(load.Arguments[1], out _)))
                    {
                        compoundLoads[target.Id] = load;
                    }

                    ScanReads(assigned);
                }
                else
                {
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        ScanReads(root);
                    }
                }
            }
        }

        void ScanReads(SemanticExpression expr)
        {
            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                if (node is SemanticExpression.Local loc)
                {
                    readCounts[loc.Id] = readCounts.GetValueOrDefault(loc.Id) + 1;
                }
                else if (node is SemanticExpression.Unary { Operator: "cast" or "truncate", Operand: SemanticExpression.Local inner, Type: var narrowType })
                {
                    var width = narrowType switch
                    {
                        TypeConstraint.Integer { Width: 1 or 8 } => 1,
                        TypeConstraint.Integer { Width: 16 } => 2,
                        TypeConstraint.Integer { Width: 32 } => 4,
                        TypeConstraint.Integer { Width: 64 } => 8,
                        TypeConstraint.Float { Width: 32 } => 4,
                        TypeConstraint.Float { Width: 64 } => 8,
                        _ => 0
                    };
                    if (width > 0)
                    {
                        narrowTargets[inner.Id] = (narrowType, width);
                    }
                }
            }
        }

        var eligible = new Dictionary<int, (TypeConstraint Type, int Width)>();
        foreach (var (id, _) in compoundLoads)
        {
            if (assignCounts.GetValueOrDefault(id) == 1
                && readCounts.GetValueOrDefault(id) == 1
                && narrowTargets.TryGetValue(id, out var target))
            {
                eligible[id] = target;
            }
        }

        if (eligible.Count == 0)
        {
            return null;
        }

        var count = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var i = 0; i < statements.Count; i++)
            {
                if (statements[i] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } load
                    } assign
                    && eligible.TryGetValue(target.Id, out var info))
                {
                    statements[i] = assign with
                    {
                        Target = target with { Type = info.Type },
                        Value = load with { Name = "load.unknown", Type = info.Type, AccessWidth = info.Width }
                    };
                    changed = true;
                    count++;
                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(statements[i], expr =>
                    expr is SemanticExpression.Unary { Operator: "cast" or "truncate", Operand: SemanticExpression.Local loc, Type: var castType }
                    && eligible.TryGetValue(loc.Id, out var locInfo)
                    && TypeConstraintShape.Same(castType, locInfo.Type)
                        ? loc with { Type = locInfo.Type }
                        : expr);
                if (!ReferenceEquals(mapped, statements[i]))
                {
                    statements[i] = mapped;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return count == 0 ? null : (SemanticReachability.KeepReachable(method, rewritten), count);
    }

    private static FrameVariableRecoveryResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        bool splitSpillWebs,
        JumpTableRegistry? jumpTables,
        int regionRounds = RegionRounds,
        int wideCopyRounds = WideCopyRounds)
    {
        var resolver = new FrameAddressResolver(method);
        var definitions = SemanticDefinitions.Collect(method);
        // 先拆掉 clang 的栈保护（canary 存帧、返回前比对、__stack_chk_fail）：那是编译器插桩，不是源码。
        // 帧指针已经收成普通整数时也要拆，否则失败边会留在产物里。
        var protectorFree = RemoveStackProtector(method, resolver, out var protectorFolded);
        if (protectorFolded > 0)
        {
            method = protectorFree;
            resolver = new FrameAddressResolver(method);
        }

        // 存进帧的小结构体 φ（`x8 = tmp` / `x8 = 0` 汇合再 `str x8, [sp, #24]`）先按定义定成那种结构体，整颗写才认得出。
        if (lookup is not null && RetypeStoredStructPhis(method, lookup) is { } retyped)
        {
            method = retyped.Method;
            protectorFolded += retyped.Count;
            resolver = new FrameAddressResolver(method);
        }

        if (lookup is not null && TrailingHfaLanes(method, resolver, lookup) is { } narrowed)
        {
            method = narrowed;
            resolver = new FrameAddressResolver(method);
        }

        // 16 字节帧读（`ldr q0, [sp, #off]`）只被一处窄标量截断/转型消费（如 `completed = (bool)v0`）时，
        // 仅有低 sizeof(T) 字节可观测，收窄为对应标量宽度的 `load.unknown` 让帧变量恢复与死槽清理自然提升。
        if (NarrowSingleUseCompoundFrameLoads(method, resolver) is { } narrowedLoads)
        {
            method = narrowedLoads.Method;
            protectorFolded += narrowedLoads.Count;
            resolver = new FrameAddressResolver(method);
            definitions = SemanticDefinitions.Collect(method);
        }

        if (!resolver.HasFrame)
        {
            return new FrameVariableRecoveryResult(method, protectorFolded);
        }

        var candidates = new List<Candidate>();
        var structureReturns = new Dictionary<SemanticExpression.Call, StructureReturnSite>(ReferenceEqualityComparer.Instance);
        var sretReceiverArguments = new Dictionary<long, ImmutableArray<TypeKey>>();
        var copies = new List<FrameCopy>();
        var valueCopies = new List<ValueCopy>();
        var returnedStorage = ReturnedStorageLocals(method);
        var moves = FrameBlockMoves.Collect(method, resolver);
        foreach (var block in method.Blocks)
        {
            CollectImplicitStructureReturns(block, resolver, lookup, candidates, structureReturns);
            // 同一块内最近一次赋值：Goto 形态 / 寄存器复用让同一个局部编号有多处定义，方法级的唯一定义查不到时用它。
            var reaching = new Dictionary<int, SemanticExpression>();
            for (var order = 0; order < block.Statements.Length; order++)
            {
                var statement = block.Statements[order];
                CollectEvidence(
                    statement,
                    resolver,
                    lookup,
                    candidates,
                    sretReceiverArguments,
                    structureReturns,
                    reaching,
                    definitions,
                    moves);
                CollectFrameCopy(statement, resolver, reaching, copies, block.Id, order);
                CollectValueCopy(statement, resolver, reaching, valueCopies);
                CollectMemcpyCopy(
                    statement,
                    resolver,
                    lookup,
                    method.Method.DeclaringType,
                    candidates,
                    copies,
                    block.Id,
                    order,
                    returnedStorage,
                    definitions);
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } assign)
                {
                    reaching[assigned.Id] = assign.Value;
                }
            }
        }

        CollectReturnedPairLoads(method, resolver, lookup, definitions, candidates);
        TypeFramesCopiedIntoValues(candidates, valueCopies, lookup);
        PropagateTypesAlongCopies(candidates, copies, ReachingReturnTypes(method, copies, structureReturns, lookup));
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            foreach (var copy in copies)
            {
                Console.Error.WriteLine($"[frame] 帧拷贝 {copy.Source} -> {copy.Destination} 宽={copy.Width}");
            }

            foreach (var candidate in candidates)
            {
                Console.Error.WriteLine($"[frame] 候选表 @{candidate.Start} {candidate.Type}<{string.Join(",", candidate.Type.Arguments.Select(a => a.Name))}> {candidate.Kind} size={candidate.Size}");
            }
        }

        var refined = RefineSharedInstantiations(candidates, sretReceiverArguments, lookup);
        // 没有任何读连得上的帧写先删掉：槽转发把读换成了写进去的值，写还留着。留到定型之后，它们落在哪颗值的槽上就成了对那颗值的字段的写——
        // bd UniTask.WhenAll：Materialize 的 sret 缓冲抄走以后那一段接着装返回的 UniTask（`stp x19, xzr, [sp, #8]`），返回值的两路早已转发，
        // 这两句写却成了 `rentArray.Array = (UniTask[])((object)promise); rentArray.Length = 0;`，改的是 using 里还要 Dispose 的那颗。
        if (regionRounds > 0
            && lookup is not null
            && SplitRegionWebs(method, resolver, refined, lookup, jumpTables, everySegment: true, deadOnly: true) is { } swept)
        {
            var again = Apply(swept.Method, lookup, splitSpillWebs, jumpTables, regionRounds, wideCopyRounds);
            return new FrameVariableRecoveryResult(again.Method, again.Folded + swept.Split + protectorFolded);
        }

        // 结构体临时量共用一段栈（栈着色）：按字节到达定义分网、各搬一段位移，再从头恢复一遍（那一遍里溢出格照常拆）。
        // 搬了是否更好看结果：剩下的裸帧访问比不搬时少才要（搬走的网自己仍有类型冲突时提升不出来，只是换了位移）。
        // 两次调用给出两种类型的段不搬也「没有裸访问」，但那是把一颗值的写读成了另一颗的字段：两边都干净时也要搬。
        // 标量候选的那一格上另有一次比它宽的写（4 字节的 int 临时量那格先溢出过一颗 8 字节的指针）：两颗值共用这一格，先把这几格按网拆开再恢复。
        // 不拆的话宽的那次写被收成对这颗标量的赋值，高位丢了（UniTask WhenAnyPromise`3 的续体：alloca 的数据指针溢出在
        // `new ValueTuple<int, …>(2, …)` 那个 int 实参的格上，读回来的指针断了，FGS 的块一个都认不出）。这不是「哪份好看」的取舍，拆得开就拆。
        if (regionRounds > 0
            && lookup is not null
            && WiderStoredScalars(method, resolver, refined, lookup) is { Count: > 0 } shared
            && SplitRegionWebs(method, resolver, refined, lookup, jumpTables, only: shared) is { } untangled)
        {
            var again = Apply(untangled.Method, lookup, splitSpillWebs, jumpTables, regionRounds - 1, wideCopyRounds);
            return new FrameVariableRecoveryResult(again.Method, again.Folded + untangled.Split + protectorFolded);
        }

        if (regionRounds > 0 && lookup is not null)
        {
            var regions = SplitRegionWebs(method, resolver, refined, lookup, jumpTables);
            // 同一段栈上证得出不止一颗值（同一起点两次调用给出两种值类型、一颗候选切开了另一颗的字段）：不拆就是把它们并成一个变量、
            // 一颗的写读成另一颗的字段。那不是「哪份好看」的取舍——不拆的结果不进比较。以前只在两边都没有裸访问时才强制拆，
            // 拆开后还剩一处裸访问就退回不拆（Cinemachine DestroyRigs：foreach 的清理记录写成了后面 List 枚举器的 `_current = FromPointer(…)`）。
            var distinctValues = ColoredSlots(refined, lookup).Count > 0 || HasCutFields(refined, lookup, method.Method.DeclaringType);
            // 有冲突时把每一段都按网拆开试一遍：冲突可能是别的段传过来的（一颗 int 溢出格被借去装字符串，读字符串的那一头就被定成了 int）。
            var colored = regions is not null
                || AbandonedSlots(refined, lookup).Count > 0
                || distinctValues
                || HasFloatOverReference(method, resolver, refined, lookup)
                    ? SplitRegionWebs(method, resolver, refined, lookup, jumpTables, everySegment: true)
                    : null;
            if (regions is not null || colored is not null)
            {
                var plain = Apply(method, lookup, splitSpillWebs, jumpTables, regionRounds: 0, wideCopyRounds);
                var bestScore = distinctValues && colored is not null ? int.MaxValue : UnsettledFrameAccesses(plain.Method, lookup);
                var best = new FrameVariableRecoveryResult(plain.Method, plain.Folded + protectorFolded);
                if (TraceFrame)
                {
                    Console.Error.WriteLine($"[frame] {method.Method} 不拆：未落位 {bestScore}");
                }

                if (regions is { } moved)
                {
                    var again = Apply(moved.Method, lookup, splitSpillWebs, jumpTables, regionRounds - 1);
                    if (TraceFrame)
                    {
                        Console.Error.WriteLine($"[frame] {method.Method} 按网拆：未落位 {UnsettledFrameAccesses(again.Method, lookup)}");
                    }

                    if (UnsettledFrameAccesses(again.Method, lookup) is var score && score < bestScore)
                    {
                        bestScore = score;
                        best = new FrameVariableRecoveryResult(again.Method, again.Folded + moved.Split + protectorFolded);
                    }
                }

                if (colored is { } split)
                {
                    var again = Apply(split.Method, lookup, splitSpillWebs, jumpTables, regionRounds - 1);
                    if (TraceFrame)
                    {
                        Console.Error.WriteLine($"[frame] {method.Method} 每段按网拆：未落位 {UnsettledFrameAccesses(again.Method, lookup)}");
                    }

                    if (UnsettledFrameAccesses(again.Method, lookup) is var score && (score < bestScore || score == 0 && bestScore == 0))
                    {
                        best = new FrameVariableRecoveryResult(again.Method, again.Folded + split.Split + protectorFolded);
                    }
                }

                return best;
            }
        }

        // 溢出格复用（同一格先后装过不同类型的变量）：按到达定义拆成各自的局部，再从头恢复一遍。
        if (splitSpillWebs && lookup is not null && SplitSpillWebs(method, resolver, refined, lookup, jumpTables) is { } webs)
        {
            var again = Apply(webs.Method, lookup, splitSpillWebs: false, jumpTables, Math.Max(regionRounds, 1), wideCopyRounds);
            return new FrameVariableRecoveryResult(again.Method, again.Folded + webs.Split + protectorFolded);
        }

        var slots = BuildSlots(refined, lookup, method);
        // 帧地址交给了一个解不出的局部（汇合处的 φ：正常路径 `x8 = sp + 40`、落地点 `x8 = 重载的捕获指针`），又经它读写：
        // 那几次访问这里改不到，槽一旦提升成局部，它们读的就是再没人写的内存，地址那一路还会被换成槽的值。这样的槽不提升。
        if (AliasedThroughUnresolvedLocals(method, resolver) is { Count: > 0 } aliased)
        {
            slots = slots.Where(slot => !aliased.Exists(slot.Contains)).ToList();
        }

        // 帧地址交给了元数据声明成非托管指针的形参（`UIntFromBytes((byte*)&ret, …)`）：被调方经指针读写的范围由它自己的指针运算定，
        // 这里只知道起点。与 FrameSlotPromotion 同一个模型——[e, ∞) 上的槽都不提升，留成内存读写。
        if (lookup is not null && PointerEscapedOffsets(method, resolver, lookup) is { Count: > 0 } escaped)
        {
            var lowest = escaped.Min();
            slots = slots.Where(slot => slot.End <= lowest).ToList();
        }

        // 窄标量槽（1/2/4 字节）被一次更宽的帧读覆盖、且那次读超出槽尾的字节上有非零写（如两个 4 字节写拼成 8 字节 long 再一次 ldr x 读回）：
        // 这几格合起来是一颗复合值，不是独立的窄标量；把低半提升成标量槽会把宽读截断成窄局部并让高半写变成死写被删（静默错码）。
        if (NarrowScalarsUnderWrittenWideLoad(method, resolver, slots) is { Count: > 0 } compositeParts)
        {
            slots = slots.Where(slot => !compositeParts.Contains(slot.Local.Id)).ToList();
        }

        // 宽读写按类型拆成字段。要在分网之后：一段栈上有几颗值时，槽和搬运链给的类型未必是这一颗的。
        // 拆出的字段读（例如原 16 字节清零槽 `store.compound(0:i128, sp, 32)` 里暴露出的 `load.unknown(sp, 44):f32`）
        // 在此立即做一次只读前递，使常量/已写入子切片在下一轮帧槽恢复与死写消除前还原为真实值。
        if (wideCopyRounds > 0 && lookup is not null && SplitWideCopies(method, resolver, slots, lookup) is { } splitCopies)
        {
            var propagated = FrameCopyPropagation.Apply(splitCopies, lookup, forwardOnly: true, jumpTables).Method;
            var again = Apply(propagated, lookup, splitSpillWebs, jumpTables, regionRounds, wideCopyRounds - 1);
            return new FrameVariableRecoveryResult(again.Method, again.Folded + 1 + protectorFolded);
        }

        if (slots.Count == 0)
        {
            return new FrameVariableRecoveryResult(method, protectorFolded);
        }

        Trace(method, slots);
        var (rewritten, folded) = RewriteDefinedSlots(
            method,
            slots,
            kept => new Rewriter(method, resolver, kept, structureReturns, WholeSlotCopies(kept, copies), lookup));
        return folded + protectorFolded == 0
            ? new FrameVariableRecoveryResult(method, 0)
            : new FrameVariableRecoveryResult(rewritten, folded + protectorFolded);
    }

    /// <summary>
    /// 交给元数据声明成非托管指针（<c>T*</c>、<c>void*</c>、<c>IntPtr</c>）的形参的帧地址。那是 unsafe 的 <c>&amp;局部</c>，不是 byref：
    /// 被调方可以按自己的指针运算读写那颗对象的任何一处，也可以把指针留下来，槽恢复看不到这些读写。
    /// </summary>
    private static List<long> PointerEscapedOffsets(SemanticMethod method, FrameAddressResolver resolver, IInstanceFieldLookup lookup)
    {
        var escaped = new List<long>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            switch (expression)
            {
                case SemanticExpression.Call call:
                {
                    if (FrameByteIntervals.CallMayRetainFramePointer(call, lookup))
                    {
                        if (call.Receiver is { } receiver && resolver.TryOffset(receiver, out var recvOff))
                        {
                            escaped.Add(recvOff);
                        }

                        foreach (var arg in call.Arguments)
                        {
                            if (resolver.TryOffset(arg, out var argOff))
                            {
                                escaped.Add(argOff);
                            }
                        }

                        break;
                    }

                    var pointers = DeclaredPointerParameters(call, lookup);
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        // 元数据签名存在时以元数据为准（script.json 的 C 签名会把 ref string 写成 String_t** 即 NativePointer）；
                        // 仅在元数据缺失时回退到调用自身的 ParameterTypes。
                        var isPointer = pointers is not null
                            ? index < pointers.Length && pointers[index]
                            : !call.ParameterTypes.IsDefaultOrEmpty
                                && index < call.ParameterTypes.Length
                                && IsUnmanagedPointerConstraint(call.ParameterTypes[index]);
                        if (isPointer && resolver.TryOffset(call.Arguments[index], out var offset))
                        {
                            escaped.Add(offset);
                        }
                    }

                    break;
                }

                case SemanticExpression.NewObject created:
                {
                    if (FrameByteIntervals.NewObjectMayRetainFramePointer(created, lookup))
                    {
                        foreach (var arg in created.Arguments)
                        {
                            if (resolver.TryOffset(arg, out var argOff))
                            {
                                escaped.Add(argOff);
                            }
                        }

                        break;
                    }

                    if (!created.ParameterTypes.IsDefaultOrEmpty)
                    {
                        for (var index = 0; index < Math.Min(created.ParameterTypes.Length, created.Arguments.Length); index++)
                        {
                            if (IsUnmanagedPointerConstraint(created.ParameterTypes[index])
                                && resolver.TryOffset(created.Arguments[index], out var offset))
                            {
                                escaped.Add(offset);
                            }
                        }
                    }

                    break;
                }

                case SemanticExpression.AddressOf { Target: var addrTarget }
                    when resolver.TryOffset(addrTarget, out var addrOffset):
                    escaped.Add(addrOffset);
                    break;
            }
        }

        // 传递性指针表逃逸：若帧槽地址 &slotA 被存入另一帧槽（如 `stp &s1, &s2, [sp, #tab]` 指针表），
        // 且该指针表（或其所在连续区间）逃逸给调用/取址，则被指向的 &slotA 同样已逃逸！
        var pointerTable = new List<(long CellOffset, long PointeeOffset)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryStoreAccess(store, resolver, out var cellBase, out var storedValues))
            {
                for (var i = 0; i < storedValues.Length; i++)
                {
                    if (resolver.TryOffset(storedValues[i], out var pointeeOffset))
                    {
                        pointerTable.Add((cellBase + i * 8L, pointeeOffset));
                    }
                }
            }
        }

        if (pointerTable.Count > 0)
        {
            // 同时收集传给未知调用（call.unknown / call.indirect）的指针表基址。
            foreach (var expr in method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All))
            {
                if (expr is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" } callInt)
                {
                    foreach (var arg in callInt.Arguments)
                    {
                        if (resolver.TryOffset(arg, out var argOff)
                            && pointerTable.Any(entry => entry.CellOffset >= argOff && entry.CellOffset < argOff + 128))
                        {
                            escaped.Add(argOff);
                        }
                    }
                }
            }

            if (escaped.Count > 0)
            {
                var seen = escaped.ToHashSet();
                var queue = new Queue<long>(seen);
                while (queue.Count > 0)
                {
                    var tableBase = queue.Dequeue();
                    foreach (var (cellOff, pointeeOff) in pointerTable)
                    {
                        if (cellOff >= tableBase && cellOff < tableBase + 128 && seen.Add(pointeeOff))
                        {
                            escaped.Add(pointeeOff);
                            queue.Enqueue(pointeeOff);
                        }
                    }
                }
            }
        }

        return escaped;

        static bool IsUnmanagedPointerConstraint(TypeConstraint parameter) =>
            parameter is TypeConstraint.NativePointer
            || parameter is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } };
    }

    /// <summary>
    /// 找出被更宽的单路帧读覆盖、且宽读尾部 [slot.End, slot.Start + width) 上另有非零帧写的窄标量槽。
    /// 这种段是按片写进栈再整宽读出的值（例如两次 4 字节写拼一颗 8 字节整数），不能把低半提升成窄标量槽。
    /// </summary>
    private static HashSet<int> NarrowScalarsUnderWrittenWideLoad(
        SemanticMethod method,
        FrameAddressResolver resolver,
        List<Slot> slots)
    {
        var narrowScalars = slots.Where(slot => slot.IsScalar && slot.Size is 1 or 2 or 4).ToList();
        if (narrowScalars.Count == 0)
        {
            return [];
        }

        var nonZeroStores = new List<(long Start, long End)>();
        var wideLoads = new List<(long Start, int Width)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryStoreAccess(store, resolver, out var storeOffset, out var values)
                && values.Length > 0)
            {
                var laneBytes = store.AccessWidth > 0 ? store.AccessWidth / values.Length : 0;
                var cursor = storeOffset;
                foreach (var value in values)
                {
                    var bytes = laneBytes > 0 ? laneBytes : StoredWidth(store, value);
                    if (value is not (SemanticExpression.Unknown or SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0f or 0d }))
                    {
                        nonZeroStores.Add((cursor, cursor + bytes));
                    }

                    cursor += bytes;
                }
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                    && TryLoadAccess(load, resolver, out var loadOffset, out var width)
                    && width > 1)
                {
                    wideLoads.Add((loadOffset, width));
                }
            }
        }

        if (nonZeroStores.Count == 0 || wideLoads.Count == 0)
        {
            return [];
        }

        var rejected = new HashSet<int>();
        foreach (var slot in narrowScalars)
        {
            foreach (var (loadOffset, width) in wideLoads)
            {
                if (loadOffset == slot.Start
                    && width > slot.Size
                    && nonZeroStores.Any(written => written.Start < loadOffset + width && written.End > slot.End))
                {
                    rejected.Add(slot.Local.Id);
                    break;
                }
            }
        }

        return rejected;
    }

    /// <summary>元数据签名里每一位是不是非托管指针（ELEMENT_TYPE_PTR、<c>IntPtr</c> / <c>UIntPtr</c>）；签名查不到时为空。</summary>
    private static bool[]? DeclaredPointerParameters(SemanticExpression.Call call, IInstanceFieldLookup lookup)
    {
        if (call.Method is not { } method
            || lookup is not IMethodReturnTypeLookup returns
            || returns.MethodParameterTypes(method) is not { } parameters)
        {
            return null;
        }

        return [.. parameters.Select(parameter => parameter is TypeConstraint.NativePointer
            || parameter is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } })];
    }

    /// <summary>
    /// 被赋了帧地址、自己却解不出偏移（多处赋值、各处不是同一个帧地址）、又被当作读写基址的局部：返回那些帧地址。
    /// </summary>
    private static List<long> AliasedThroughUnresolvedLocals(SemanticMethod method, FrameAddressResolver resolver)
    {
        var dereferenced = new HashSet<int>();
        void CollectAddressBaseLocals(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    dereferenced.Add(local.Id);
                    return;
                case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub", Left: var left, Right: var right }:
                    CollectAddressBaseLocals(left);
                    if (right is not SemanticExpression.Constant)
                    {
                        CollectAddressBaseLocals(right);
                    }

                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub", Arguments: [var first, ..] }:
                    CollectAddressBaseLocals(first);
                    return;
                case SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert", Operand: var inner }:
                    CollectAddressBaseLocals(inner);
                    return;
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store)
            {
                var addressArg = SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3
                    ? store.Arguments[^2]
                    : store.Arguments[^1];
                CollectAddressBaseLocals(addressArg);
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound",
                        Arguments: [var loadBase, ..]
                    })
                {
                    CollectAddressBaseLocals(loadBase);
                }
                else if (expression is SemanticExpression.Dereference deref)
                {
                    CollectAddressBaseLocals(deref.Pointer);
                }
            }
        }

        var aliased = new List<long>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && dereferenced.Contains(target.Id))
            {
                if (resolver.TryOffset(value, out var offset)
                    && !(resolver.TryOffset(target, out var resolved) && resolved == offset))
                {
                    aliased.Add(offset);
                }
                else if (value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }
                    && !resolver.TryOffset(target, out _))
                {
                    if (resolver.TryOffset(whenTrue, out var trueOffset))
                    {
                        aliased.Add(trueOffset);
                    }

                    if (resolver.TryOffset(whenFalse, out var falseOffset))
                    {
                        aliased.Add(falseOffset);
                    }
                }
            }
        }

        return aliased;
    }

    /// <summary>
    /// 槽换成帧变量之后，槽上的读都得读到一次认出来的写。写若是经逃逸的地址发生的（地址交给调用让被调方填、
    /// 存进别处再间接写），这里看不见：那个帧变量「被读却无定义」，值就丢成 default。这样的槽不提升，保持原来的
    /// 内存读——SSA 构造里地址逃逸的栈槽不进寄存器，是同一条规则。排除之后重做，几轮内收敛。
    /// </summary>
    private static (SemanticMethod Method, int Folded) RewriteDefinedSlots(
        SemanticMethod method,
        List<Slot> slots,
        Func<List<Slot>, Rewriter> create)
    {
        var before = SemanticDefUse.UndefinedReads(method);
        var kept = slots;
        for (var attempt = 0; attempt < 4 && kept.Count > 0; attempt++)
        {
            var rewriter = create(kept);
            var rewritten = rewriter.Run();
            var undefined = SemanticDefUse.UndefinedReads(rewritten);
            undefined.ExceptWith(before);
            var broken = kept.Where(slot => undefined.Contains(slot.Local.Id)).ToHashSet();
            broken.UnionWith(BlockAccessedSlots(method, kept, rewriter.StructureReturnOffsets, rewriter.Lookup));
            broken.UnionWith(StrandedReadSlots(method, rewritten, kept, rewriter.StructureReturnOffsets));
            if (broken.Count == 0)
            {
                return (rewritten, rewriter.Folded);
            }

            if (TraceFrame)
            {
                Console.Error.WriteLine(
                    $"[frame] {method.Method} 不提升无定义的槽：{string.Join(",", broken.Select(slot => $"@{slot.Start}{(undefined.Contains(slot.Local.Id) ? "(读无定义)" : "(被整块访问)")}"))}");
            }

            kept = kept.Where(slot => !broken.Contains(slot)).ToList();
        }

        return (method, 0);
    }

    /// <summary>
    /// 反方向同理：经帧地址整块读写的区间（<c>memcpy</c> / <c>memmove</c> 的两端、<c>memset</c> 的目的，体积是常数）盖到的槽，
    /// 槽上的写那块读看不见、那块写槽也看不见。g3 MaxMediationAdapter.BuildAdInfo 在帧上逐字段造好 160 字节的返回值、末尾整块
    /// memcpy 出去：区域没定成一颗结构体时，里面的字段各成了标量槽，整块读看不到它们，这些写全被当成死写删掉（静默丢数据）。
    /// 这样的槽同样不提升，留成内存读写。按改写之前的方法查（改写会把落在槽起点的地址换成槽局部，看不出拷了多宽）；
    /// 整块访问恰好就是一颗槽（起点相同、体积对得上）时是整颗拷贝 / 清零，不算。
    /// sret 缓冲（<paramref name="returnBuffers"/>，含按调用分版本的）也不算：它被整颗搬走之后编译器把这段栈借给别的值，
    /// Rewriter 记着「已搬走」，之后的访问原样留着，直到下一次 sret 再整颗写它（g2 Extensions.ToMesh、g3 SplineParser 的 foreach：
    /// GetEnumerator 的结果拷进枚举器之后，循环里同一段栈装 List.Add 的结构体再整块 memcpy）。整颗不提升反倒让 GetEnumerator
    /// 的结果也留在内存里，后面按偏移被认成循环里那颗结构体的字段（错码）。
    /// </summary>
    private static HashSet<Slot> BlockAccessedSlots(SemanticMethod method, List<Slot> slots, IReadOnlySet<long> returnBuffers, IInstanceFieldLookup? lookup = null)
    {
        var touched = new HashSet<Slot>();
        var resolver = new FrameAddressResolver(method);
        if (!resolver.HasFrame)
        {
            return touched;
        }

        var definitions = SemanticDefinitions.Collect(method);
        List<(long Start, long End)>? accessRanges = null;
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: var name } call
                || BlockAccessOperands(name) is not { } operands)
            {
                continue;
            }

            var arguments = MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(call.Arguments);
            var size = 0L;
            var hasConstSize = arguments.Length >= 3 && SemanticConstants.TryInt64(arguments[2], out size) && size > 0;
            if (!hasConstSize)
            {
                // 动态或未知长度的整块拷贝/清零：绝不能静默忽略，否则被覆盖的帧槽会错提成局部或丢失写。
                foreach (var index in operands)
                {
                    if (index >= arguments.Length)
                    {
                        continue;
                    }

                    if (resolver.TryOffset(arguments[index], out var dynStart))
                    {
                        touched.UnionWith(slots.Where(slot => !slot.Versioned
                            && !returnBuffers.Contains(slot.Start)
                            && slot.End > dynStart));
                    }
                    else if (Analyst.AddressForm.Of(arguments[index], definitions).Terms.ContainsKey(Analyst.AddressForm.FrameAtom))
                    {
                        touched.UnionWith(slots.Where(slot => !slot.Versioned
                            && !returnBuffers.Contains(slot.Start)));
                    }
                }

                continue;
            }

            foreach (var index in operands)
            {
                // 清零落在一颗结构体槽里面、边界和字段对齐：就是那几个字段的 default，Rewriter 逐字段改写（见 IsFieldAlignedZeroFill）。
                if (name is "call.memset" or "memset"
                    && SemanticConstants.TryInt64(arguments[1], out var filled) && filled == 0
                    && resolver.TryOffset(arguments[index], out var zeroed)
                    && (slots.Exists(slot => IsFieldAlignedZeroFill(slot, zeroed, size, lookup, method.Method.DeclaringType))
                        || SlotsTilingZeroFill(slots, zeroed, size, accessRanges ??= ZeroFillAccessRanges(method, resolver)) is not null))
                {
                    continue;
                }

                if (resolver.TryOffset(arguments[index], out var start))
                {
                    // 结构体内部与嵌套值类型字段完全对齐的 memcpy/memmove（如 `Settings` 中偏移 192、长度 72 的 `curves` 字段赋值）：
                    // Rewriter 会把该地址改写为 `ptr.add(slot, fieldOffset)`，随后由 ValueTypeCopyFolding 折叠为 `slot.field = val`，
                    // 不应视为破坏整槽的未定型整块访问。
                    var isWholeOrFieldCopy = slots.Any(slot =>
                        (slot.Start == start && SizesAgree(size, slot.Size))
                        || (name is "call.memcpy" or "memcpy" or "call.memmove" or "memmove"
                            && IsFieldAlignedBlockCopy(slot, start, size, lookup, method.Method.DeclaringType)));
                    if (!isWholeOrFieldCopy)
                    {
                        touched.UnionWith(slots.Where(slot => !slot.Versioned
                            && !returnBuffers.Contains(slot.Start)
                            && slot.Start < start + size
                            && start < slot.End));
                    }
                }
                else if (index < arguments.Length
                    && Analyst.AddressForm.Of(arguments[index], definitions).Terms.ContainsKey(Analyst.AddressForm.FrameAtom))
                {
                    touched.UnionWith(slots.Where(slot => !slot.Versioned
                        && !returnBuffers.Contains(slot.Start)));
                }
            }
        }

        return touched;
    }

    private static bool IsFieldAlignedBlockCopy(
        Slot slot,
        long start,
        long size,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (lookup is null
            || slot.IsScalar
            || start < slot.Start
            || start + size > slot.End)
        {
            return false;
        }

        var relativeOffset = start - slot.Start;
        var field = lookup.FindInstanceField(slot.Type, relativeOffset, context);
        if (field is null)
        {
            return false;
        }

        var fieldType = field.Type switch
        {
            TypeConstraint.ManagedValue { Type: var mv } => (TypeKey?)mv,
            TypeConstraint.ManagedReference { Type: { } mr } when lookup.IsValueType(mr, context) == true => mr,
            _ => null
        };
        return fieldType is { } ft
            && lookup.UnboxedInstanceSize(ft, context) is { } fieldSize
            && SizesAgree(size, fieldSize);
    }

    /// <summary>
    /// 改写之后还在读内存、又盖到已提升槽的读：槽上的写已经改成了对局部的赋值，这几个字节要是再没有留在内存里的写，读到的就是旧值（静默错码）。
    /// 成对读（<c>ldp</c>）只有一路落在提升的槽上、另一路没有槽时就是这样：改写器只拆两路都是指针槽的整对。这样的槽不提升。
    /// 落在这几个字节上的写一次都没被改走时不算（q 宽的写读一起留在内存里，见 <c>_vectorStoredStarts</c>）：只要有一次被改成了对局部的赋值，
    /// 留下的读就可能读不到它——留着的别的写不能顶替（UniTask AsyncTriggerHandler：<c>str xzr, [sp, #8]</c> 清零留在内存里、
    /// <c>strh w22, [sp, #0xa]</c> 的 token 提成了局部，随后那次 8 字节的读读到的全是零）。
    /// sret 缓冲、按调用分版本的槽不算（理由同 <see cref="BlockAccessedSlots"/>）。
    /// </summary>
    private static HashSet<Slot> StrandedReadSlots(SemanticMethod original, SemanticMethod rewritten, List<Slot> slots, IReadOnlySet<long> returnBuffers)
    {
        var stranded = new HashSet<Slot>();
        var resolver = new FrameAddressResolver(rewritten);
        if (!resolver.HasFrame)
        {
            return stranded;
        }

        // 改写之前落在帧上的写：和改写之后留下的比，少了的就是改成了对局部赋值的。
        var originalResolver = new FrameAddressResolver(original);
        var originalWrites = new List<(long Start, long End)>();
        foreach (var statement in original.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryStoreAccess(store, originalResolver, out var stored, out var values)
                && values.Length > 0)
            {
                originalWrites.Add((stored, stored + (store.AccessWidth > 0 ? store.AccessWidth : values.Sum(value => StoredWidth(store, value)))));
            }
        }

        var reads = new List<(long Start, long End)>();
        var writes = new List<(long Start, long End)>();
        // 读出来没人用的那次读不算（成对读的两路各自改写之后，原来那句 `p = load.compound(帧)` 只剩一个没人读的定义，随后就删）。
        var used = new HashSet<int>();
        foreach (var statement in rewritten.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var assigned }
                         ? SemanticExpressionWalk.All(assigned)
                         : SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local read)
                {
                    used.Add(read.Id);
                }
            }
        }

        // 读进局部的那次读，只算真被用到的字节：局部只当窄值用（`ldr x1, [sp]` 读 8 字节，x1 定成 32 位、只有低半被用，
        // 取高半的那几处已经改成了槽局部）时高半读到什么没人看。g3 TournamentManager.SyncPlayers：id、score 两格一次读回，
        // score 那格提成了局部，留下的读只剩 id 在用——以前按整次读的宽度算，score 那格被判成「读不到提升的写」退回帧上（11 处残留）。
        // 整颗被用（当 64 位的值、当实参）的照整次读的宽度算；取某一路的（load.compound_part）算那一路。
        var partUses = new Dictionary<int, HashSet<(long Lane, int Width)>>();
        var wholeUses = new HashSet<int>();
        foreach (var statement in rewritten.Blocks.SelectMany(block => block.Statements))
        {
            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                ? [value]
                : SemanticExpressionWalk.Roots(statement);
            foreach (var root in roots)
            {
                CollectUses(root);
            }
        }

        void CollectUses(SemanticExpression expression)
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local part, var lane] } taken
                && SemanticConstants.TryInt64(lane, out var index))
            {
                if (!partUses.TryGetValue(part.Id, out var lanes))
                {
                    partUses[part.Id] = lanes = [];
                }

                lanes.Add((index, taken.AccessWidth));
                return;
            }

            if (expression is SemanticExpression.Local whole)
            {
                wholeUses.Add(whole.Id);
                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                CollectUses(child);
            }
        }

        foreach (var statement in rewritten.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryStoreAccess(store, resolver, out var stored, out var values)
                && values.Length > 0)
            {
                writes.Add((stored, stored + (store.AccessWidth > 0 ? store.AccessWidth : values.Sum(value => StoredWidth(store, value)))));
            }

            var holder = statement is SemanticStatement.Assign { Target: SemanticExpression.Local held, Value: SemanticExpression.RuntimeIntrinsic } ? held : null;
            var dead = statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target }, Value: var unread } && !used.Contains(target)
                ? unread
                : null;
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                    && !ReferenceEquals(load, dead)
                    && TryLoadAccess(load, resolver, out var loaded, out var width)
                    && width > 0)
                {
                    // 两路各占一半的读（8 字节读成两个 4 字节的字、16 字节读成两个 8 字节的字）。
                    if (holder is not null
                        && statement is SemanticStatement.Assign { Value: var direct } && ReferenceEquals(direct, load)
                        && width is 8 or 16
                        && UsedBytes(holder, width) is { } consumed)
                    {
                        reads.AddRange(consumed.Select(range => (loaded + range.Start, loaded + range.End)));
                        continue;
                    }

                    reads.Add((loaded, loaded + width));
                }
            }
        }

        // 承载这次读的局部被用到的字节；说不清（整颗当宽值用）为 null。
        List<(long Start, long End)>? UsedBytes(SemanticExpression.Local holder, long width)
        {
            var half = width / 2;
            var ranges = new List<(long Start, long End)>();
            if (wholeUses.Contains(holder.Id))
            {
                // 整颗用到时只有定成一路宽的整数才是「只用低半」（W 寄存器的使用不看高 32 位）。
                if (holder.Type is not TypeConstraint.Integer { Width: var bits } || bits <= 0 || bits / 8 > half)
                {
                    return null;
                }

                ranges.Add((0, half));
            }

            foreach (var (lane, laneWidth) in partUses.GetValueOrDefault(holder.Id) ?? [])
            {
                // 每路多宽要指令上记着（一条 `ldr q` 读回来的「第 1 路」可能是向量里 +4 的那条 lane）：说不清就按整次读算。
                if (lane is not (0 or 1) || laneWidth != half)
                {
                    return null;
                }

                ranges.Add((lane * half, (lane + 1) * half));
            }

            return ranges;
        }

        foreach (var slot in slots)
        {
            if (slot.Versioned || returnBuffers.Contains(slot.Start))
            {
                continue;
            }

            foreach (var (start, end) in reads)
            {
                var low = Math.Max(start, slot.Start);
                var high = Math.Min(end, slot.End);
                if (low < high
                    && writes.Count(write => write.Start < high && low < write.End) < originalWrites.Count(write => write.Start < high && low < write.End))
                {
                    stranded.Add(slot);
                    break;
                }

                if (low < high && !writes.Exists(write => write.Start < high && low < write.End))
                {
                    stranded.Add(slot);
                    break;
                }
            }
        }

        return stranded;
    }

    /// <summary>整块访问的内存实参位置：拷贝两端都算，填充只算目的。</summary>
    private static int[]? BlockAccessOperands(string name) => name switch
    {
        "call.memcpy" or "memcpy" or "call.memmove" or "memmove" => [0, 1],
        "call.memset" or "memset" => [0],
        _ => null
    };

    private static readonly bool TraceFrame = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1";

    /// <summary>IL2CPP_TRACE_DEADLANES=1：多路帧写删掉没人读的几路时打一行 <c>[deadlanes]</c>（普查时找落点用，比整份帧跟踪轻）。</summary>
    private static readonly bool TraceDeadLanes = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DEADLANES") == "1";

    private static readonly bool TraceConflicts = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME_CONFLICT") == "1";

    /// <summary>IL2CPP_NO_FIELD_STORAGE_POINTEE=1：整颗拷贝的另一端写成值类型字段（存储路径）时不拿它给帧上那一格定型（对照用）。</summary>
    private static readonly bool DisabledFieldStoragePointee = Environment.GetEnvironmentVariable("IL2CPP_NO_FIELD_STORAGE_POINTEE") == "1";

    /// <summary>IL2CPP_NO_USAGE_RECEIVER_INSTANCE=1：值类型接收者的帧槽只按方法键上的声明类型定型，不看 usage 写明的实例（对照用）。</summary>
    private static readonly bool DisabledUsageReceiverInstance = Environment.GetEnvironmentVariable("IL2CPP_NO_USAGE_RECEIVER_INSTANCE") == "1";

    /// <summary>
    /// 只补「按值传的大结构体」。名字较晚才从 <c>call.Method</c> 落到调用上时，
    /// 早一趟帧恢复还看不见形参类型，实参仍是 <c>sp+N</c>。
    /// 这里不再收集别的证据，避免把已经折好的 sret 再拆开。
    /// </summary>
    public static FrameVariableRecoveryResult ApplyPassedByValue(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new FrameVariableRecoveryResult(method, 0);
        }

        var resolver = new FrameAddressResolver(method);
        if (!resolver.HasFrame)
        {
            return new FrameVariableRecoveryResult(method, 0);
        }

        var candidates = new List<Candidate>();
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Call call)
            {
                CollectPassedByValue(call.Arguments, call.ParameterTypes, call.Evidence, resolver, lookup, candidates);
            }
        }

        if (candidates.Count == 0)
        {
            return new FrameVariableRecoveryResult(method, 0);
        }

        var slots = BuildSlots(candidates, lookup, method);
        if (slots.Count == 0)
        {
            return new FrameVariableRecoveryResult(method, 0);
        }

        var (rewritten, folded) = RewriteDefinedSlots(
            method,
            slots,
            kept => new Rewriter(
                method,
                resolver,
                kept,
                new Dictionary<SemanticExpression.Call, StructureReturnSite>(ReferenceEqualityComparer.Instance),
                new Dictionary<SemanticStatement, SemanticStatement?>(ReferenceEqualityComparer.Instance),
                lookup));
        return folded == 0
            ? new FrameVariableRecoveryResult(method, 0)
            : new FrameVariableRecoveryResult(rewritten, folded);
    }

    /// <summary>
    /// 大于 16 字节的聚合按值传：调用方在帧上放一份副本、传它的地址（AAPCS64 B.4）。构造合成之后的 <c>new T(…)</c> 同样如此
    /// （trench <c>new Path(…, gizmoColor)</c> 的 <c>Color?</c>：以前只认调用，副本那格没定型，拷进去的写跟着丢了）。
    /// </summary>
    private static void CollectPassedByValue(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameterTypes,
        EvidenceSet evidence,
        FrameAddressResolver resolver,
        IInstanceFieldLookup lookup,
        List<Candidate> candidates)
    {
        if (parameterTypes.IsDefaultOrEmpty)
        {
            return;
        }

        var count = Math.Min(arguments.Length, parameterTypes.Length);
        for (var index = 0; index < count; index++)
        {
            if (parameterTypes[index] is not TypeConstraint.ManagedValue { Type: var valueType }
                || IsPrimitive(valueType)
                || IsTypeParameter(valueType)
                || lookup.IsValueType(valueType) != true
                || lookup.UnboxedInstanceSize(valueType) is not int size
                || size is <= 16 or > 4096
                || !resolver.TryOffset(arguments[index], out var argumentOffset))
            {
                continue;
            }

            AddCandidate(candidates, argumentOffset, valueType, EvidenceKind.ByValueArgument, evidence, lookup);
        }
    }

    // ------------------------------------------------------------------ 栈保护

    /// <summary>
    /// clang <c>-fstack-protector</c>：入口 <c>mrs x8, tpidr_el0; ldr x8, [x8, #C]; str x8, [sp, #off]</c>，
    /// 返回前 <c>ldr a, [sp, #off]; ldr b, [tp, #C]; cmp; b.ne __stack_chk_fail</c>。
    /// 判据有两种，都要求其中一条后继（可隔着只做寄存器拷贝的跳板）调 <c>__stack_chk_fail</c>：
    /// 一边是帧槽读、另一边是从 <c>arm64.mrs</c> 读出的字；或者帧槽读已经被拷贝传播换成同一份 TLS canary，
    /// 比较变成 canary 自己跟自己比。位移 <c>C</c> 随版本变，只认 <c>mrs</c> 这个基址。
    /// 把分支改成直走通过边，删 canary 的存帧；失败块变成不可达由 KeepReachable 收走。与 Unity 版本无关。
    /// </summary>
    private static SemanticMethod RemoveStackProtector(SemanticMethod method, FrameAddressResolver resolver, out int folded)
    {
        folded = 0;
        var definitions = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                definitions[target.Id] = assign.Value;
            }
        }

        SemanticExpression Traced(SemanticExpression expression)
        {
            var current = expression;
            for (var depth = 0; depth < 4; depth++)
            {
                if (current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition))
                {
                    current = definition;
                    continue;
                }

                break;
            }

            return current;
        }

        // TLS 基址自己也可能溅到帧上：有运行期大小栈分配的方法（完全共享泛型里装 T 的栈槽）帧走 x29，`mrs` 读出来先存一格，
        // 比对前再读回（`load(load(fp, -96), 40) != load(fp, -16)`，UniTask 的 WhenAny / GetAwaiter）。这一格只存过 TLS 基址时，读回的就是它。
        var tlsSlots = new HashSet<long>();
        var otherSlots = new HashSet<long>();
        foreach (var store in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.StoreIntrinsic>())
        {
            if (TryStoreAccess(store, resolver, out var stored, out var values) && values.Length > 0)
            {
                // 成对写（`stp x9, x8, [sp, #-200]`）逐格算位置：TLS 基址常是和别的值一起溅出去的。
                var lane = store.AccessWidth > 0 ? store.AccessWidth / values.Length : 8;
                for (var index = 0; index < values.Length; index++)
                {
                    (Traced(values[index]) is SemanticExpression.RuntimeIntrinsic { Name: "arm64.mrs" } ? tlsSlots : otherSlots).Add(stored + index * lane);
                }
            }
        }

        tlsSlots.ExceptWith(otherSlots);

        bool IsGuardWord(SemanticExpression expression)
        {
            if (Traced(expression) is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 2 } load)
            {
                return false;
            }

            return Traced(load.Arguments[0]) is SemanticExpression.RuntimeIntrinsic { Name: "arm64.mrs" }
                || Traced(load.Arguments[0]) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } spilled
                    && TryLoadAccess(spilled, resolver, out var slot, out _)
                    && tlsSlots.Contains(slot);
        }

        bool IsFrameWord(SemanticExpression expression, out long offset)
        {
            offset = 0;
            var current = expression;
            for (var depth = 0; depth < 4; depth++)
            {
                if (current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition))
                {
                    current = definition;
                    continue;
                }

                break;
            }

            return current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                && TryLoadAccess(load, resolver, out offset, out _);
        }

        var blocksById = method.Blocks.ToDictionary(block => block.Id);
        bool CallsStackCheckFail(int blockId)
        {
            // 失败边可能先经过一个只含 goto 的空跳板。
            var visited = new HashSet<int>();
            while (visited.Add(blockId) && blocksById.TryGetValue(blockId, out var block))
            {
                if (block.Statements.SelectMany(SemanticExpressionWalk.All).Any(expression =>
                        expression is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.Contains("__stack_chk_fail", StringComparison.Ordinal)
                        || expression is SemanticExpression.Call call && (call.Method?.Name ?? call.DisplayName).Contains("__stack_chk_fail", StringComparison.Ordinal)))
                {
                    return true;
                }

                // φ 拷贝块：几条局部赋值 + goto。
                if (block.Statements.Length > 0
                    && block.Statements[^1] is SemanticStatement.Branch jump
                    && block.Statements[..^1].All(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local }))
                {
                    blockId = jump.TargetBlock;
                    continue;
                }

                return false;
            }

            return false;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            foreach (var block in method.Blocks)
            {
                if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch traced
                    && SemanticExpressionWalk.All(traced.Condition).Any(expression => expression is SemanticExpression.RuntimeIntrinsic { Name: "arm64.mrs" }
                        || expression is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition) && definition is SemanticExpression.RuntimeIntrinsic { Name: "arm64.mrs" }))
                {
                    Console.Error.WriteLine($"[frame] 疑似 canary 分支 B{block.Id}: {SemanticDump.Expression(traced.Condition)} true=B{traced.TrueBlock} false=B{traced.FalseBlock}");
                }
            }
        }

        var canarySlots = new HashSet<long>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || branch.Condition is not SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" } comparison)
            {
                continue;
            }

            int? keepBlock = null;
            if ((IsGuardWord(comparison.Left) && IsFrameWord(comparison.Right, out var slotOffset)
                    || IsGuardWord(comparison.Right) && IsFrameWord(comparison.Left, out slotOffset))
                && CallsStackCheckFail(comparison.Operator is "==" or "eq" ? branch.FalseBlock : branch.TrueBlock))
            {
                canarySlots.Add(slotOffset);
                keepBlock = comparison.Operator is "==" or "eq" ? branch.TrueBlock : branch.FalseBlock;
            }
            else if (IsGuardWord(comparison.Left) && IsGuardWord(comparison.Right))
            {
                // 帧上的 canary 被拷贝传播换成了刚存进去的 TLS 字，比较两边都是 mrs 的加载。
                // 不相等的那条边才是失败边；相等边是原来的返回或抛异常。
                var failOnTrue = CallsStackCheckFail(branch.TrueBlock);
                var failOnFalse = CallsStackCheckFail(branch.FalseBlock);
                if (failOnTrue != failOnFalse)
                {
                    keepBlock = failOnTrue ? branch.FalseBlock : branch.TrueBlock;
                }
            }

            if (keepBlock is int keep)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    [.. block.Statements[..^1], new SemanticStatement.Branch(keep, branch.Evidence)],
                    block.ExceptionSuccessors);
                folded++;
            }
        }

        if (folded == 0)
        {
            return method;
        }

        // 删掉 canary 存帧。
        foreach (var block in method.Blocks)
        {
            var source = rewritten.TryGetValue(block.Id, out var replaced) ? replaced : block;
            var kept = source.Statements
                .Where(statement => !(statement is SemanticStatement.StoreIntrinsic store
                    && TryStoreAccess(store, resolver, out var offset, out var values)
                    && canarySlots.Contains(offset)
                    && values.Length == 1
                    && IsGuardWord(values[0])))
                .ToImmutableArray();
            if (kept.Length != source.Statements.Length)
            {
                folded++;
                rewritten[block.Id] = new SemanticBlock(block.Id, kept, block.ExceptionSuccessors);
            }
        }

        return SemanticReachability.KeepReachable(method, rewritten);
    }

    private static void Trace(SemanticMethod method, List<Slot> slots)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") != "1")
        {
            return;
        }

        Console.Error.WriteLine($"[frame {method.Method}] {slots.Count} slots");
        foreach (var slot in slots)
        {
            Console.Error.WriteLine($"   [{slot.Start}, {slot.End}) {slot.Type}<{string.Join(",", slot.Type.Arguments.Select(argument => argument.Name))}> scalar={slot.IsScalar}{(slot.Versioned ? " versioned" : string.Empty)} -> #{slot.Local.Id}");
        }
    }

    // ------------------------------------------------------------------ 证据收集

    /// <summary>
    /// 返回大于 16 字节结构体的调用，降层时若没把 x8 绑成 <see cref="SemanticExpression.Call.StructureReturn"/>
    /// （被调返回类型的体积那时量不出），调用前最近一次给 x8 赋的帧地址就是结果缓冲（AAPCS64 §6.9：
    /// 间接结果位置寄存器）。
    /// </summary>
    private static void CollectImplicitStructureReturns(
        SemanticBlock block,
        FrameAddressResolver resolver,
        IInstanceFieldLookup lookup,
        List<Candidate> candidates,
        Dictionary<SemanticExpression.Call, StructureReturnSite> structureReturns)
    {
        long? pendingX8 = null;
        int? pendingX8LocalId = null;
        long pendingX8MaxAccessOffset = -1;
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { PreferredName: "x8" } x8Local, Value: var address })
            {
                pendingX8 = resolver.TryOffset(address, out var offset) ? offset : null;
                pendingX8LocalId = pendingX8 is not null ? x8Local.Id : null;
                pendingX8MaxAccessOffset = -1;
                continue;
            }

            var call = statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.Call direct } => direct,
                SemanticStatement.Assign { Value: SemanticExpression.Call assigned } => assigned,
                _ => null
            };
            if (call is null)
            {
                // 若 x8 在调用前被当作某大结构体的基址做字段写/子偏移取址（如 `store(..., x8, 60)` / `192 + x8`），
                // 记录通过 x8 访问到的最大偏移：若远超后续调用返回值体积，说明 x8 只是通用地址暂存寄存器而非本次调用的 sret 缓冲。
                if (pendingX8LocalId is { } trackedId)
                {
                    if (statement is SemanticStatement.StoreIntrinsic { Arguments: var storeArgs }
                        && storeArgs.Length >= 2)
                    {
                        for (var i = 0; i < storeArgs.Length; i++)
                        {
                            if (storeArgs[i] is SemanticExpression.Local { Id: var id } && id == trackedId)
                            {
                                var off = i + 1 < storeArgs.Length && SemanticConstants.TryInt64(storeArgs[i + 1], out var disp)
                                    ? disp
                                    : 0L;
                                pendingX8MaxAccessOffset = Math.Max(pendingX8MaxAccessOffset, off);
                            }
                        }
                    }
                    else
                    {
                        foreach (var expr in SemanticExpressionWalk.All(statement))
                        {
                            if (expr is SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local { Id: var lid }, Right: var r }
                                && lid == trackedId
                                && SemanticConstants.TryInt64(r, out var rOff))
                            {
                                pendingX8MaxAccessOffset = Math.Max(pendingX8MaxAccessOffset, rOff);
                            }
                            else if (expr is SemanticExpression.Binary { Operator: "+", Right: SemanticExpression.Local { Id: var rid }, Left: var l }
                                && rid == trackedId
                                && SemanticConstants.TryInt64(l, out var lOff))
                            {
                                pendingX8MaxAccessOffset = Math.Max(pendingX8MaxAccessOffset, lOff);
                            }
                        }
                    }
                }

                continue;
            }

            // 已经由降层或早趟 FrameVariableRecovery 收成 `tN:val T = call(...)` 的调用不再有待认领的隐式 x8 sret 缓冲：
            // 早趟清掉 call.StructureReturn 后，块里先前用来初始化外层大结构体的通用寄存器 `x8 = sp + 72` 绝不可被误当成本次调用的 sret！
            var alreadyBoundToValueLocal = statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var assignedType } }
                }
                && ValueTypeKeyOf(call.Type) is { } retKey
                && SameType(assignedType, retKey);

            if (pendingX8 is { } buffer && call.StructureReturn is null && !alreadyBoundToValueLocal)
            {
                var returned = ValueTypeKeyOf(call.Type);
                var size = returned is { } key && !IsPrimitive(key) ? lookup.UnboxedInstanceSize(key) : null;
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
                {
                    Console.Error.WriteLine($"[frame] x8={buffer} 之后的调用 {call.DisplayName} 返回类型={call.Type} 键={returned} 体积={size}");
                }

                if (returned is { } type
                    && size is > 16
                    && lookup.IsValueType(type) == true
                    && (pendingX8MaxAccessOffset < 0 || pendingX8MaxAccessOffset < size.Value))
                {
                    structureReturns[call] = new StructureReturnSite(buffer, type);
                    AddCandidate(candidates, buffer, type, EvidenceKind.StructureReturn, call.Evidence, lookup);
                }
            }

            // 任何调用都会破坏 x8。
            pendingX8 = null;
            pendingX8LocalId = null;
            pendingX8MaxAccessOffset = -1;
        }
    }

    private static void CollectEvidence(
        SemanticStatement statement,
        FrameAddressResolver resolver,
        IInstanceFieldLookup lookup,
        List<Candidate> candidates,
        Dictionary<long, ImmutableArray<TypeKey>> sretReceiverArguments,
        Dictionary<SemanticExpression.Call, StructureReturnSite> structureReturns,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        FrameBlockMoves moves)
    {
        // 按值类型 T 定型的局部被赋了一个帧地址：大于 16 字节的聚合按值传时实参寄存器装的是帧上副本的地址（AAPCS64 B.4），
        // 那一格是一整颗 T。实参在几条路上各赋一次（`x1 = sp + 64` / `x1 = 另一颗`）时调用那头解不成单一位移，证据从每次赋值收
        // （g1 TaaComponent.SetProjectionMatrix：没有它，64 字节的 Matrix4x4 副本被里面两次 16 字节的写定成两颗 Vector4，
        // 交给 set_projectionMatrix 的成了 default）。
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var heldType } },
                Value: SemanticExpression.Binary heldAddress
            }
            && !IsPrimitive(heldType)
            && !IsTypeParameter(heldType)
            && lookup.IsValueType(heldType) == true
            && lookup.UnboxedInstanceSize(heldType) is > 16 and <= 65536
            && resolver.TryOffset(heldAddress, out var heldOffset))
        {
            AddCandidate(candidates, heldOffset, heldType, EvidenceKind.ByValueArgument, statement.Evidence, lookup);
        }

        // 浮点写落在整块搬运、又装着别的数据的区间里（见 FrameBlockMoves）不算这一格的证据：那是一颗更大的值的字段，建成独立的浮点槽，
        // 整块读就被当成这颗标量往各 lane 的广播（SurfaceEvents.Dispatch 的 Normal 成了 `(intensity, intensity, intensity)`）。
        // 整数写不挡：跨几颗整数槽的整块读按字节前递接得上；FrameBlockMoves 不分先后，栈着色复用的一段（g2 GlbBuilder.Build 的 sp+240
        // 先后装几颗 glTF 结构）里每次整数写都会被别的寿命里的整块读挡掉，整段退回裸访存。
        if (statement is SemanticStatement.StoreIntrinsic store
            && TryStoreAccess(store, resolver, out var storeOffset, out var values)
            && TryTypedStoreValue(WithDefinedReferenceTypes(values, reaching, definitions), out var stored, out var storedLane)
            && !(IsFloatPrimitive(stored) && moves.CarriesOtherData(storeOffset, storeOffset + WrittenWidth(store, values)))
            && !(store is { Name: "store.unknown", AccessWidth: 8 } && values is [var spilled] && IndirectResultAbi.IsPointerToCallerCopy(spilled, lookup)))
        {
            // 往帧上写一颗有类型的值：单路 `store.unknown(v: T, sp, o)`，或 AAPCS64
            // `stp` 把整颗值 / 托管引用和第一字段、零占位捆在一起。引用走 x0，
            // 帧上那格是指针本身。
            // 一条 str/stp 写不完的值类型不是整颗槽。8 字节的 str x 被定成 Bounds
            // 时若按 24 字节占坑，会吞掉旁边保存的 this。
            // 定了型的值在成对写的后一路上（`stp x30, x3`：前一路是返回地址，后一路才是那颗 CancellationToken）：它在那一路自己的地址上，
            // 宽一路（宽度按指令）。首路上的整颗值（`stp x0, x1` 写一颗两寄存器的结构体，整颗挂在首路）照旧从起点算；
            // 但首路若不是值类型聚合（例如 `stp w28, w26, [sp, #8]` 里宽 8 字节的两路 4 字节标量，首路是零扩展来的 i64），
            // 该标量只写单路宽（4 字节），绝不能按整条 stp 的 8 字节冒充 System.UInt64 吞掉相邻槽。
            var singleLaneOnly = storedLane > 0
                || values.Length >= 2 && values[storedLane].Type is not TypeConstraint.ManagedValue;
            var laneBytes = singleLaneOnly && store.AccessWidth > 0 && store.AccessWidth % values.Length == 0
                ? store.AccessWidth / values.Length
                : 0;
            var isStructThisPointer = values[storedLane] is SemanticExpression.Parameter { Index: -1, Type: TypeConstraint.ManagedReference };
            AddCandidate(
                candidates,
                storeOffset + (long)storedLane * laneBytes,
                stored,
                EvidenceKind.TypedStore,
                store.Evidence,
                lookup,
                laneBytes > 0 ? laneBytes : WrittenWidth(store, values),
                pointer: isStructThisPointer);
        }
        // 成对写的每一路都是正好一路宽的浮点（`stp s0, s1` / `stp d0, d1`，宽度按指令）：每一路是它自己那几个字节上的一颗浮点。
        // 整颗 HFA 另有证据；落在它区间里的标量在建槽时当它的 lane，不与它竞争（见 BuildSlots）。以前两路都是浮点时一路都不认，
        // 没有别的证据的那几格建不出槽（g3 WaveformGenerator.Generate 把方向向量按 z、y、x 存进帧上做叉乘：`str s, [sp, #72]`、
        // `stp s, s, [sp, #76]`）：改写时那一路的写被丢，8 字节读回 [72, 80) 又被当成 @72 那颗槽带着残值，读出来的 y 成了 z（错码）。
        // 这几个字节又跟着别的数据被整块读走时不算（FrameBlockMoves）：那是一颗更大的值里的字段，各路的浮点不是独立变量；
        // 建成独立槽，整块读就成了跨几颗槽的读（g2 SurfaceEvents.Dispatch 在栈上逐字段拼 SurfaceContactEvent，`stp s12, s11` 一次写
        // Position.z 与 Velocity.x，再 `ldp q1, q0` 整块拷去按值实参区：Velocity 成了 `new Vector3(pos.y, pos.z, …)`）。
        else if (statement is SemanticStatement.StoreIntrinsic { Name: "store.compound", AccessWidth: > 0 } pair
            && TryStoreAccess(pair, resolver, out var pairOffset, out var lanes)
            && lanes.Length >= 2
            && pair.AccessWidth % lanes.Length == 0
            && pair.AccessWidth / lanes.Length is (4 or 8 or 16) and var laneBytes
            && lanes.All(lane => TryFrameSlotType(lane.Type, out var laneKey)
                && IsFloatPrimitive(laneKey)
                && (laneBytes == 16 ? PrimitiveSize(laneKey) <= laneBytes : PrimitiveSize(laneKey) == laneBytes))
            && !moves.CarriesOtherData(pairOffset, pairOffset + pair.AccessWidth))
        {
            for (var index = 0; index < lanes.Length; index++)
            {
                TryFrameSlotType(lanes[index].Type, out var laneKey);
                AddCandidate(candidates, pairOffset + index * laneBytes, laneKey, EvidenceKind.TypedStore, pair.Evidence, lookup, PrimitiveSize(laneKey));
            }
        }

        // 两颗引用一起溢出（`stp x11, x9, [sp, #8]`）：上面按第一路定了那一格（引用走 x0，帧上那格是指针本身），后一路是它自己那 8 字节上的另一颗引用。
        // 没有这条证据，后一格建不出槽：改写只把低槽收成局部、高半的写留在内存，`ldp` 读回的整对两头都落不了地
        // （AnyRPG PlayerManagerClient.HandleReceiveCombatTextEvent 的两颗字符串，读回成 `load.compound(sp, 8)`）。
        if (statement is SemanticStatement.StoreIntrinsic { Name: "store.compound", AccessWidth: 16 } references
            && TryStoreAccess(references, resolver, out var referencesOffset, out var referenceLanes)
            && WithDefinedReferenceTypes(referenceLanes, reaching, definitions) is [var low, var high]
            && low.Type is TypeConstraint.ManagedReference
            && high.Type is TypeConstraint.ManagedReference
            && TryFrameSlotType(low.Type, out var lowKey)
            && lookup.IsValueType(lowKey) == false
            && TryFrameSlotType(high.Type, out var highKey)
            && lookup.IsValueType(highKey) == false)
        {
            AddCandidate(candidates, referencesOffset + 8, highKey, EvidenceKind.PairLane, references.Evidence, lookup, 8);
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            switch (expression)
            {
                case SemanticExpression.Call call:
                    CollectCallEvidence(call, resolver, lookup, candidates, sretReceiverArguments, structureReturns);
                    break;
                case SemanticExpression.NewObject created when created.Members.IsDefaultOrEmpty:
                    CollectPassedByValue(created.Arguments, created.ParameterTypes, created.Evidence, resolver, lookup, candidates);
                    break;
                // box(typeof(T), &slot)：帧上那段就是一颗 T，哪怕它是分几次写的（`str d0, [sp, #48]; str s1, [sp, #56]` 写一颗 Vector3）
                // 或被栈着色复用到另一颗结构体的槽上（如 BsonReader 里同一栈段先后放 decimal 与装箱的 long）。
                case SemanticExpression.RuntimeIntrinsic
                {
                    Operation: RuntimeOperation.Box,
                    Arguments: [var boxedKlass, var boxedData, ..]
                } box
                    when BoxedTypeOf(boxedKlass, definitions) is { } boxedType
                        && !IsTypeParameter(boxedType)
                        && (IsPrimitive(boxedType) || lookup.IsValueType(boxedType) == true)
                        && resolver.TryOffset(boxedData, out var boxedOffset):
                    AddCandidate(
                        candidates,
                        boxedOffset,
                        boxedType,
                        IsPrimitive(boxedType) ? EvidenceKind.PrimitiveThis : EvidenceKind.ByValueArgument,
                        box.Evidence,
                        lookup);
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                    when TryLoadAccess(load, resolver, out var loadOffset, out var loadedWidth):
                    if (TryFrameSlotType(load.Type, out var read))
                    {
                        AddCandidate(
                            candidates,
                            loadOffset,
                            read,
                            EvidenceKind.TypedLoad,
                            load.Evidence,
                            lookup,
                            loadedWidth);
                    }

                    break;
            }
        }

        CollectTypedLoadAssignment(statement, reaching, resolver, lookup, candidates);
        CollectThrownLoad(statement, reaching, definitions, resolver, lookup, candidates);
    }

    /// <summary>
    /// 抛出的一定是托管异常：<c>throw v</c> 的 v 读自帧上一格，那一格就是一颗 <c>Exception</c> 引用。
    /// il2cpp 2021+ 的 FinallyHelper 把 <c>m_Exception</c> 放在 helper 里，析构 <c>if (m_Exception) RethrowException(m_Exception)</c>；
    /// 6000 把析构描成原生函数、helper 只能落在栈上。这一格的写（构造时清零、落地点存下捕到的异常）都没有类型，
    /// 不认它整格就不提升，try / finally 结构化之后开头那句清零剩成 <c>store.unknown(0, sp, off)</c>。
    /// </summary>
    private static void CollectThrownLoad(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        FrameAddressResolver resolver,
        IInstanceFieldLookup lookup,
        List<Candidate> candidates)
    {
        if (statement is not SemanticStatement.Throw { Value: var thrown })
        {
            return;
        }

        // 读与 throw 常隔着判空分在两块（`x = load(sp, 8); if (x != 0) …; throw x`）：块内找不到就按方法里唯一的定义。
        var value = thrown is SemanticExpression.Local local
            && !reaching.ContainsKey(local.Id)
            && definitions.TryGetValue(local.Id, out var defined)
                ? defined
                : UnwrapAssigned(thrown, reaching);
        if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
            && TryLoadAccess(load, resolver, out var offset, out var width)
            && width == 8)
        {
            AddCandidate(
                candidates,
                offset,
                Structuring.StructuredCxxPersonality.SystemException,
                EvidenceKind.TypedLoad,
                statement.Evidence,
                lookup,
                width);
        }
    }

    /// <summary>
    /// 存进帧的局部本身还没定型（<c>x0#486:Unknown</c>），定义却是有返回类型的调用 / 字段读 / new
    /// （<c>anArray.GetEnumerator()</c>：foreach 的枚举器因为 finally 要取它的地址而住在帧上）：按定义的引用类型算这次写的证据。
    /// 只看引用类型——整数局部的符号未知是有意不认的（见 <see cref="TryIntegerPrimitive"/>）。
    /// </summary>
    private static ImmutableArray<SemanticExpression> WithDefinedReferenceTypes(
        ImmutableArray<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        ImmutableArray<SemanticExpression>.Builder? typed = null;
        for (var index = 0; index < values.Length; index++)
        {
            if (values[index] is SemanticExpression.Local { Type: TypeConstraint.Unknown } local
                && (reaching.TryGetValue(local.Id, out var definition) || definitions.TryGetValue(local.Id, out definition))
                && definition.Type is TypeConstraint.ManagedReference
                && StoredFrameValueType(definition.Type) is not null)
            {
                typed ??= values.ToBuilder();
                typed[index] = local with { Type = definition.Type };
            }
        }

        return typed?.ToImmutable() ?? values;
    }

    /// <summary>
    /// 存进帧的局部是一颗小结构体的 φ：`float? r = c ? new float?(v) : null` 编成 `x8 = tmp`（栈槽转发后）/ `x8 = 0`，
    /// 汇合后 `str x8, [sp, #24]` 再 `get_Value(&sp+24)`。寄存器类型还是 64 位整数，这次写认不出是整颗值，
    /// 后面被当成首字段写（`r.hasValue = x8`，值那一半丢了；AdDisplayConditions.OnApplicationPause）。
    /// 每处赋值都是同一种（非基元）值类型 S 的值或常量 0、每次出现都是弱类型（Unknown / 符号未知的整数）时，它就是一颗 S：
    /// 各次出现改成 S，赋的 0 改成 default(S)。
    /// </summary>
    private static (SemanticMethod Method, int Count)? RetypeStoredStructPhis(SemanticMethod method, IInstanceFieldLookup lookup)
    {
        var stored = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.StoreIntrinsic>()
            .SelectMany(store => store.Arguments)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        if (stored.Count == 0)
        {
            return null;
        }

        var types = new Dictionary<int, TypeKey?>();
        foreach (var assign in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.Assign>())
        {
            if (assign.Target is not SemanticExpression.Local { Id: var id } || !stored.Contains(id) || types.TryGetValue(id, out var seen) && seen is null)
            {
                continue;
            }

            if (IsZeroPlaceholder(assign.Value))
            {
                types.TryAdd(id, default(TypeKey));
                continue;
            }

            types[id] = assign.Value.Type is TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } valueType }
                && !IsPrimitive(valueType)
                && lookup.IsValueType(valueType) == true
                && (!types.TryGetValue(id, out var earlier) || earlier is not { } known || string.IsNullOrEmpty(known.Name) || SameType(known, valueType))
                    ? valueType
                    : null;
        }

        var retype = types
            .Where(pair => pair.Value is { Name.Length: > 0 })
            .ToDictionary(pair => pair.Key, pair => pair.Value!.Value);
        foreach (var local in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
        {
            if (retype.ContainsKey(local.Id)
                && local.Type is not (TypeConstraint.Unknown or TypeConstraint.Integer { Signedness: Signedness.Unknown }))
            {
                retype.Remove(local.Id);
            }
        }

        if (retype.Count == 0)
        {
            return null;
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        result.CopyMetadataFrom(method);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var original in block.Statements)
            {
                var statement = SemanticExpressionMap.Map(original, expression =>
                    expression is SemanticExpression.Local local && retype.TryGetValue(local.Id, out var type)
                        ? local with { Type = new TypeConstraint.ManagedValue(type, local.Evidence) }
                        : expression);
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var zero } assign
                    && retype.ContainsKey(target.Id)
                    && IsZeroPlaceholder(zero))
                {
                    statement = assign with { Value = new SemanticExpression.RuntimeIntrinsic("Default", [], target.Type, zero.Evidence) };
                }

                statements.Add(statement);
            }

            result.AddBlock(block with { Statements = statements.MoveToImmutable() });
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return (result, retype.Count);
    }

    /// <summary>
    /// 两个寄存器字返回的值类型（9–16 字节）：方法在帧上逐字段拼好返回值，再用一条 <c>ldp x0, x1, [帧]</c> 整颗读进返回寄存器
    /// （<c>return insert(insert(Default(T), 0, 第 0 路), 1, 第 1 路)</c>）。那 16 字节就是一颗 T——和
    /// <see cref="CollectTypedLoadAssignment"/> 同一种证据，定型的是返回类型。帧上逐字节的到达定义（FrameCopyPropagation）常已把其中一路换成
    /// 写进去的值（第 1 路，或指针那一路的第 0 路：UniTask AsyncTriggerHandler 的 `new UniTask<bool>(source, core.Version)`），所以只要求有一路
    /// 还是那次成对读的同号那一路；成对读的结果除了给这条 return 的两路不能有别的去处（两个不相干的溢出格凑成一条 ldp 的不算）。
    /// </summary>
    private static void CollectReturnedPairLoads(
        SemanticMethod method,
        FrameAddressResolver resolver,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<Candidate> candidates)
    {
        if (method.ReturnType is not TypeConstraint.ManagedValue { Type: { } returned }
            || IsPrimitive(returned)
            || IsTypeParameter(returned)
            || lookup.IsValueType(returned) != true
            || lookup.UnboxedInstanceSize(returned, method.Method.DeclaringType) is not (> 8 and <= 16))
        {
            return;
        }

        (int Pair, long Lane)? Part(SemanticExpression? word)
        {
            for (var depth = 0; depth < 4 && word is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined); depth++)
            {
                word = defined;
            }

            return word is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local pair, var index] }
                && SemanticConstants.TryInt64(index, out var lane)
                    ? (pair.Id, lane)
                    : null;
        }

        var statements = method.Blocks.SelectMany(block => block.Statements).ToList();
        foreach (var statement in statements)
        {
            if (statement is not SemanticStatement.Return { Value: { } value }
                || ReturnedWords(value) is not { } words
                || (Part(words[0]) is (var first, 0) ? first : Part(words[1]) is (var last, 1) ? last : (int?)null) is not { } pair
                || !definitions.TryGetValue(pair, out var read)
                || read is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } load
                || !TryLoadAccess(load, resolver, out var start, out var width)
                || width != 2 * RegisterLanes.LaneBytes)
            {
                continue;
            }

            // 成对读的结果只经 `load.compound_part(它, k)` 用；每一路要么也是这条 return 的同号那一路，要么已经没人读。
            var leading = Part(words[0]) is (var head, 0) && head == pair;
            var second = Part(words[1]) is (var owner, 1) && owner == pair;
            var reads = 0;
            var parts = 0;
            var misplaced = false;
            foreach (var other in statements)
            {
                foreach (var expression in SemanticExpressionWalk.All(other))
                {
                    switch (expression)
                    {
                        case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local { Id: var used }, var index] }
                            when used == pair:
                            parts++;
                            misplaced |= !SemanticConstants.TryInt64(index, out var lane) || !(lane == 0 && leading || lane == 1 && second);
                            break;
                        case SemanticExpression.Local { Id: var used } when used == pair:
                            reads++;
                            break;
                    }
                }

                // 被赋值的那一次不是读。
                if (other is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } && target == pair)
                {
                    reads--;
                }
            }

            if (!misplaced && reads == parts)
            {
                AddCandidate(candidates, start, returned, EvidenceKind.TypedLoad, statement.Evidence, lookup);
            }
        }
    }

    /// <summary><c>insert.register_lane(insert.register_lane(Default(T), 0, a), 1, b)</c> 的两路（后插的盖先插的）；不是这个形状就是 null。</summary>
    private static SemanticExpression?[]? ReturnedWords(SemanticExpression value)
    {
        var words = new SemanticExpression?[2];
        var current = value;
        var inserted = 0;
        while (current is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Insert, Arguments: [var aggregate, var index, var word] }
            && SemanticConstants.TryInt64(index, out var lane)
            && lane is 0 or 1)
        {
            words[lane] ??= word;
            inserted++;
            current = aggregate;
        }

        return inserted > 0 && current is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.Length: 0 }
            ? words
            : null;
    }

    /// <summary>
    /// 帧上整颗值被赋给有类型的局部或字段：<c>this.settings = (T)load.compound(sp)</c>。
    /// load 自己的类型经常还是 Unknown，定型证据在赋值目标上。
    /// 2020–6000 的值类型 Reset / 默认 Settings 都是这个形状。
    /// </summary>
    private static void CollectTypedLoadAssignment(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        FrameAddressResolver resolver,
        IInstanceFieldLookup lookup,
        List<Candidate> candidates)
    {
        if (statement is not SemanticStatement.Assign assign)
        {
            return;
        }

        TypeKey? typed = assign.Target switch
        {
            SemanticExpression.Field { Type: TypeConstraint.ManagedValue { Type: { } fieldType } } =>
                fieldType,
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } localType } } =>
                localType,
            SemanticExpression.Field { Type: var fieldType }
                when TryFloatPrimitive(fieldType, out var fieldFloat) => fieldFloat,
            SemanticExpression.Local { Type: var localType }
                when TryFloatPrimitive(localType, out var localFloat) => localFloat,
            SemanticExpression.Field field => FieldValueType(field, lookup),
            _ => null
        };
        if (typed is not { } assignedType || IsPrimitive(assignedType) && !IsFloatPrimitive(assignedType))
        {
            return;
        }

        var value = UnwrapAssigned(assign.Value, reaching);
        if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
            && TryLoadAccess(load, resolver, out var assignedOffset, out _))
        {
            AddCandidate(
                candidates,
                assignedOffset,
                assignedType,
                EvidenceKind.TypedLoad,
                statement.Evidence,
                lookup);
        }
    }

    private static TypeKey? FieldValueType(
        SemanticExpression.Field field,
        IInstanceFieldLookup lookup)
    {
        foreach (var name in FieldNameCandidates(field.Key.Name))
        {
            if (lookup.FindInstanceFieldByName(field.Key.DeclaringType, name) is
                {
                    Type: TypeConstraint.ManagedValue { Type: { } typed }
                }
                && !IsPrimitive(typed))
            {
                return typed;
            }
        }

        return null;
    }

    private static IEnumerable<string> FieldNameCandidates(string name)
    {
        yield return name;
        yield return "m_" + name;
        if (name.Length > 0)
        {
            yield return "m_" + char.ToUpperInvariant(name[0]) + name[1..];
        }
    }

    private static SemanticExpression UnwrapAssigned(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> reaching)
    {
        var current = value;
        for (var depth = 0; depth < 6; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local when reaching.TryGetValue(local.Id, out var definition):
                    current = definition;
                    continue;
                case SemanticExpression.Unary unary:
                    current = unary.Operand;
                    continue;
                default:
                    return current;
            }
        }

        return current;
    }

    private static void CollectCallEvidence(
        SemanticExpression.Call call,
        FrameAddressResolver resolver,
        IInstanceFieldLookup lookup,
        List<Candidate> candidates,
        Dictionary<long, ImmutableArray<TypeKey>> sretReceiverArguments,
        Dictionary<SemanticExpression.Call, StructureReturnSite> structureReturns)
    {
        if (call.StructureReturn is { } tracedSret && Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            Console.Error.WriteLine($"[frame] sret 调用 {call.DisplayName} 缓冲={SemanticDump.Expression(tracedSret)} 帧偏移={(resolver.TryOffset(tracedSret, out var traced) ? traced : (long?)null)} 返回类型={call.Type}");
        }

        if (call.StructureReturn is { } sret && resolver.TryOffset(sret, out var sretOffset))
        {
            TypeKey? resolvedReturn = null;
            var recorded = false;
            // 调用自带的类型是共享实现的形（`List<object>.Enumerator`、`Dictionary<Vector3i, object>.Enumerator`）而接收者是闭合实例时，不拿它：
            // 按接收者的闭合实例问 metadata 才是这次调用真正返回的类型（按接收者重定签名那一趟在整条流水线之后才跑）。
            if (ValueTypeKeyOf(call.Type) is { } returned
                && !IsTypeParameter(returned)
                && !(IsSharedForm(returned, lookup) && ConstructedReceiverType(call) is not null))
            {
                resolvedReturn = returned;
            }
            else if (call.InstanceValueReturn is { } proven)
            {
                // 隐藏 MethodInfo* 证明了这次调用的实例：接收者还没定型（虚调用的结果）时，缓冲里的类型由它定。
                // 编译器把同一段 sret 缓冲先后借给 `List<AB>.GetEnumerator` 与 `Dictionary<string, string>.GetEnumerator`，
                // 第二次认不出类型，两颗枚举器就并成一个变量、按第一颗的布局读第二颗。
                resolvedReturn = proven;

                // 接收者本身就是这个实例：和下面按接收者问出来的是同一件事，同槽上共享形的 this 照样要按它换，
                // 两颗枚举器共用循环格时也要按这条记录退回共享形（RefineSharedInstantiations）。
                if (ConstructedReceiverType(call) is { } closedReceiver && proven.Arguments.SequenceEqual(closedReceiver.Arguments))
                {
                    RecordSretReceiver(sretReceiverArguments, sretOffset, closedReceiver.Arguments);
                    recorded = true;
                }
            }
            else if (ReturnsTypeParameter(call.Type) && ReceiverElementType(call) is { } element)
            {
                // `List<CasterEntry>.get_Item` 在 metadata 里返回 T：接收者只有一个类型实参时 T 就是它。
                // 返回类型完全未知的（`GetEnumerator` 返回嵌套的 Enumerator<T>）不能这么猜。
                resolvedReturn = element;
            }
            else if (ConstructedReceiverType(call) is { } source)
            {
                // 返回类型不明但接收者是 List<ItemTileSlot> 这种已实例化的集合：问 metadata 该方法返回什么、
                // 把 T 换成接收者的实参（`GetEnumerator` → `List<ItemTileSlot>.Enumerator`）。
                if (call.Method is { } key
                    && lookup is IMethodReturnTypeLookup returns
                    && returns.MethodReturnType(key with { DeclaringType = source }) is TypeConstraint.ManagedValue { Type: var precise })
                {
                    resolvedReturn = precise;
                }

                // 同一槽上后面按共享形 `Enumerator<object>` 认出的 this 类型也要换成接收者的实参。
                RecordSretReceiver(sretReceiverArguments, sretOffset, source.Arguments);
                recorded = true;
            }

            // 同一段 sret 缓冲又借给了一次结果停在共享形、实例没证出来的调用（内层 foreach 遍历外层元素上的字段，接收者还没定型）：
            // 别的调用按这一格记下的接收者实参管不到它，这一格作废（default），按偏移补实参时不用。
            if (!recorded && resolvedReturn is { } shared && IsSharedForm(shared, lookup))
            {
                sretReceiverArguments[sretOffset] = default;
            }

            if (resolvedReturn is { } sretType && lookup.IsValueType(sretType) == true)
            {
                structureReturns[call] = new StructureReturnSite(sretOffset, sretType);
                AddCandidate(candidates, sretOffset, sretType, EvidenceKind.StructureReturn, call.Evidence, lookup);
            }
        }

        if (call.Receiver is { } tracedReceiver
            && resolver.TryOffset(tracedReceiver, out var tracedThis)
            && Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            Console.Error.WriteLine($"[frame] 帧地址接收者 {call.DisplayName} @{tracedThis} method={call.Method} valueType={(call.Method is { } m ? lookup.IsValueType(m.DeclaringType) : null)}");
        }

        // 声明类型是 System.Enum / System.ValueType 时，帧上那块是装箱形状的假对象（klass 头 + 值），
        // 供 Enum.ToString 之类走虚表用，不是一颗结构体局部，留给装箱调用折叠认。
        // 接收者指着的是调用点那个实例的值（Call.DeclaringInstance）：完全共享体里对栈块调 `ValueTuple<T7>..ctor`，方法键上只有定义，
        // 实参在 usage 的 MethodSpec 上；按定义定型的局部发射时只能补成 `ValueTuple<object>`，接不到要 `ValueTuple<T7>` 的去处上。
        if (call.Receiver is { } receiver
            && resolver.TryOffset(receiver, out var thisOffset))
        {
            var declaring = DisabledUsageReceiverInstance ? call.Method?.DeclaringType : call.DeclaringInstance;
            // 受限接口调用（例如 `constrained. _PlayBoost_d__5 callvirt IAsyncStateMachine::MoveNext()`）：
            // `call.Method.DeclaringType` 是接口，真实的栈值类型记录在接收者的 `ManagedByRef(T)` 类型上。
            var receiverValueType = declaring is { Name.Length: > 0 } nonNullDeclaring
                && !IsPrimitive(nonNullDeclaring)
                && !IsAbstractValueBase(nonNullDeclaring)
                && lookup.IsValueType(nonNullDeclaring) == true
                    ? WithReceiverArguments(nonNullDeclaring, receiver)
                    : receiver.Type is TypeConstraint.ManagedByRef { Type: { Name.Length: > 0 } constrainedStruct }
                        && !IsPrimitive(constrainedStruct)
                        && !IsAbstractValueBase(constrainedStruct)
                        && lookup.IsValueType(constrainedStruct) == true
                        ? constrainedStruct
                        : (TypeKey?)null;
            if (receiverValueType is { } resolvedThisType)
            {
                AddCandidate(candidates, thisOffset, resolvedThisType, EvidenceKind.ValueThis, call.Evidence, lookup, defines: call.Method?.Name == ".ctor");
            }
        }

        // 基元的实例方法（`float.ToString()`）读的就是 this 指着的那颗值：落在结构体槽里（`v.y.ToString()`）时它只是
        // 那颗结构体的字段，不跟它抢（见 PrimitiveThis）。`"x:" + p.x + " y:" + p.y` 被编成 `stp s0, s1, [sp, #16]`
        // 再以 `sp+16`、`(sp+16)|4` 各调一次 ToString：成对写的两路标量不定型，两格别无证据，以前不提升，x 那次写成了
        // `0L.ToString()`；协程里 `"a" + i` 让循环变量 i 留在栈上，它又被 `(float)i` 的 `ldr s0` 读成 f32，两种读同强度相争、整格放弃。
        if (call.Receiver is { } primitiveReceiver
            && resolver.TryOffset(primitiveReceiver, out var primitiveThis)
            && call.Method is { DeclaringType: { Name.Length: > 0 } primitive }
            && IsPrimitive(primitive))
        {
            AddCandidate(candidates, primitiveThis, primitive, EvidenceKind.PrimitiveThis, call.Evidence, lookup);
        }

        var declared = DeclaredByRefTypes(call, lookup);
        // 元数据声明成非托管指针的那几位：帧地址是 `&局部`，指针的元素类型不是那一格的类型（`(byte*)&uintLocal`），也不是 out / ref。
        var pointers = DeclaredPointerParameters(call, lookup);
        if (call.ParameterTypes.IsDefaultOrEmpty)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1"
                && call.Arguments.Any(argument => resolver.TryOffset(argument, out _)))
            {
                Console.Error.WriteLine($"[frame] 帧地址实参但调用没有形参类型：{call.DisplayName} method={call.Method}");
            }

            CollectInferredFrameByRefs(call, resolver, lookup, candidates, declared, pointers);
            return;
        }

        var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
        for (var index = 0; index < count; index++)
        {
            if (!resolver.TryOffset(call.Arguments[index], out var argumentOffset))
            {
                // 按值传的大结构体，几条路各拷一份到自己的临时格、尾部合并成一次调用（TapAction 的 `Physics.RaycastNonAlloc(ray, …)`）：每一格都是一份实参。
                if (resolver.PhiOffsets(call.Arguments[index]) is { } copies
                    && call.ParameterTypes[index] is TypeConstraint.ManagedValue { Type: var byValue }
                    && !IsPrimitive(byValue)
                    && !IsTypeParameter(byValue)
                    && lookup.IsValueType(byValue) == true
                    && lookup.UnboxedInstanceSize(byValue) is > 16)
                {
                    foreach (var copy in copies)
                    {
                        AddCandidate(candidates, copy, byValue, EvidenceKind.ByValueArgument, call.Evidence, lookup);
                    }
                }

                continue;
            }

            // 元数据的签名说这一位是 `ref X`：帧上那格就是一颗 X，不再按调用上残缺的 C 签名去猜。
            if (declared?[index] is { } declaredByRef)
            {
                AddCandidate(candidates, argumentOffset, declaredByRef, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                continue;
            }

            if (pointers is { } declaredPointers && index < declaredPointers.Length && declaredPointers[index])
            {
                continue;
            }

            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
            {
                var constructed = ConstructedTypeArguments(call);
                Console.Error.WriteLine($"[frame] 帧地址实参 {call.DisplayName}[{index}] 形参类型={call.ParameterTypes[index]} 方法泛型={string.Join(",", call.Method?.GenericArguments.IsDefault == false ? call.Method.Value.GenericArguments.Select(argument => argument.ToString()) : [])} 构造实参={string.Join(",", constructed.Select(argument => argument.Name))}");
            }

            switch (call.ParameterTypes[index])
            {
                case TypeConstraint.ManagedByRef { Type: { } byRefType }:
                    if (SubstituteGenericParameter(byRefType, call) is { Name.Length: > 0 } concrete)
                    {
                        AddCandidate(candidates, argumentOffset, concrete, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }
                    else if (InferFrameByRefPointee(call, index, resolver) is { } inferredByRef)
                    {
                        AddCandidate(candidates, argumentOffset, inferredByRef, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }

                    break;
                case TypeConstraint.NativePointer { Pointee: { } pointee } when ManagedArrayType.KeyOf(pointee) is { Name.Length: > 0 } pointeeKey && !IsTypeParameter(pointeeKey):
                    // script.json 里 `out int` 写成 `int32_t*`：指针指到的类型就是槽的类型。
                    AddCandidate(candidates, argumentOffset, pointeeKey, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    break;
                case TypeConstraint.ManagedByRef { Type: null }
                    or TypeConstraint.ManagedReference { Type: null }
                    or TypeConstraint.NativePointer { Pointee: null }:
                    // 形参类型没解出来（`Start<TStateMachine>(ref TStateMachine)` 的 MVAR、`TryGetData<T>(string, out T)` 的
                    // `T*`）。帧地址不可能是托管对象引用，只能是 byref。
                    // 一参泛型方法用那个 T；`Dictionary<TKey,TValue>.TryGetValue` 这类把 T 写在
                    // 接收者类型上，按「非帧实参吃掉已绑定的实参，剩下的给 out」配对。
                    if (call.Method is { GenericArguments: { IsDefaultOrEmpty: false, Length: 1 } single })
                    {
                        AddCandidate(candidates, argumentOffset, single[0], EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }
                    // 按地址直接调的实例：方法表的名字里写着实参（`Start<InitializableSingleton.<Initialize>d__4<object>>`），键上没有。
                    else if (call.Method is { Name: var printedName }
                        && PrintedGenericTypeKeys.TryParse(new TypeKey(string.Empty, string.Empty, printedName), out var printedMethod)
                        && printedMethod.Arguments is [var printedArgument])
                    {
                        AddCandidate(candidates, argumentOffset, printedArgument, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }
                    else if (InferFrameByRefPointee(call, index, resolver) is { } inferredOpen)
                    {
                        AddCandidate(candidates, argumentOffset, inferredOpen, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }
                    else if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef { ErasedReference: true })
                    {
                        // 共享泛型引用形参的 out/ref 槽（如 `SerializableDictionary<TKey, TValue>.TryGetValue(key, out value)`）：
                        // 元数据已明确它是按引用共享擦除的 8 字节引用指针槽，立 System.Object 标量槽供后续恢复为 `out TValue`。
                        AddCandidate(candidates, argumentOffset, new TypeKey("mscorlib.dll", "System", "Object"), EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }

                    break;
                case TypeConstraint.ManagedReference { Type: { } reference }
                    when !IsTypeParameter(reference) && lookup.IsValueType(reference) != true:
                    // VAR/CLASS 的 byref 位丢了：形参被收成 `TValue` 而不是 `out TValue`。
                    // 帧地址仍然只能是 byref。types 表把 TKey/TValue 都收成同一个 `T`
                    // 再代换成 TKey 时，声明类型会变成键的类型；推断按构造实参配对，优先于声明。
                    if (InferFrameByRefPointee(call, index, resolver) is { } inferredReference)
                    {
                        AddCandidate(candidates, argumentOffset, inferredReference, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }
                    else
                    {
                        AddCandidate(candidates, argumentOffset, reference, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }

                    break;
                case TypeConstraint.ManagedReference { Type: { } valueReference }
                    when !IsTypeParameter(valueReference) && lookup.IsValueType(valueReference) == true:
                    // 值类型的 T*（`TryGetValue(key, out TextState)` 的 C 签名 `TextState_t*` 被收成了 `TextState`）：
                    // 帧地址只能是 byref，那一格就是一颗 T。声明可能被 TKey/TValue 合并代换带偏，构造实参配得出来时以它为准。
                    AddCandidate(
                        candidates,
                        argumentOffset,
                        InferFrameByRefPointee(call, index, resolver) ?? valueReference,
                        EvidenceKind.ByRefParameter,
                        call.Evidence,
                        lookup);
                    break;
                case TypeConstraint.ManagedReference { Type: { } open } when IsTypeParameter(open):
                    // 调用带着 usage 说的实例时，这一位在实例上是什么类型就是什么：完全共享的被调方按指针收它的 T，
                    // `new ValueTuple<T[], int>(array, count)` 的第二位交进去的帧地址就是一颗 int 临时量。按名字猜（TKey / TValue / 只有一个实参）
                    // 猜不出这一种，这格帧以前没有类型，留给后面按被调方的形参名铸成 `T1 t1`（UniTask ArrayUtil.Materialize）。
                    if (ClosedByUsageInstance(call, index, lookup) is { } instanced)
                    {
                        AddCandidate(candidates, argumentOffset, instanced, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }
                    else if (SubstituteGenericParameter(open, call) is { Name.Length: > 0 } substituted)
                    {
                        AddCandidate(candidates, argumentOffset, substituted, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }
                    else if (InferFrameByRefPointee(call, index, resolver) is { } inferredVar)
                    {
                        AddCandidate(candidates, argumentOffset, inferredVar, EvidenceKind.ByRefParameter, call.Evidence, lookup);
                    }

                    break;
                case TypeConstraint.ManagedValue { Type: var valueType }
                    when !IsPrimitive(valueType) && !IsTypeParameter(valueType):
                    // 大于 16 字节的聚合按值传：调用方在帧上放一份副本再传地址。
                    if (lookup.IsValueType(valueType) == true && lookup.UnboxedInstanceSize(valueType) is > 16)
                    {
                        AddCandidate(candidates, argumentOffset, valueType, EvidenceKind.ByValueArgument, call.Evidence, lookup);
                    }

                    break;
            }
        }
    }

    /// <summary>
    /// 调用的 usage 实例上第 <paramref name="index"/> 位形参的类型（按实例的声明类型 / 方法类型实参代换之后）；
    /// 没有实例、代换不出、或那一位在实例上仍是类型形参时为空。
    /// </summary>
    private static TypeKey? ClosedByUsageInstance(SemanticExpression.Call call, int index, IInstanceFieldLookup lookup) =>
        call.UsageInstance is { } instance
        && lookup is IMethodReturnTypeLookup signatures
        && (signatures.MethodParameterTypes(instance) ?? signatures.MethodParameterTypesInScope(instance)) is { } closed
        && closed.Length == call.ParameterTypes.Length
        && ManagedArrayType.KeyOf(closed[index] is TypeConstraint.ManagedByRef { Type: { } referent } ? new TypeConstraint.ManagedReference(referent, call.Evidence) : closed[index]) is { Name.Length: > 0 } key
        && !IsTypeParameter(key)
        && !FactDbSemanticAdapters.IsBareTypeParameter(key)
            ? key
            : null;

    /// <summary>
    /// 元数据签名里每一位 byref 形参指向的类型（类型形参已按调用点代换）；不是 byref、代换不出、仍是类型形参的位置为空。
    /// 调用上带的形参类型来自 C 签名（<c>String_t**</c>），引用的 byref 常只剩一枚未知指针。
    /// 指向 <c>object</c> 的也为空：共享代码里被擦掉的类型形参就代换成它，交给按实参的推断。
    /// </summary>
    private static TypeKey?[]? DeclaredByRefTypes(SemanticExpression.Call call, IInstanceFieldLookup lookup)
    {
        if (call.Method is not { } method
            || lookup is not IMethodReturnTypeLookup returns
            || returns.MethodParameterTypes(method) is not { } parameters)
        {
            return null;
        }

        var declared = new TypeKey?[Math.Max(parameters.Length, call.Arguments.Length)];
        for (var index = 0; index < parameters.Length; index++)
        {
            declared[index] = parameters[index] is TypeConstraint.ManagedByRef { Type: { Name.Length: > 0 } pointee }
                              && !IsTypeParameter(pointee)
                              && pointee is not { Namespace: "System", Name: "Object" }
                ? pointee
                : null;
        }

        return declared;
    }

    /// <summary>
    /// 形参表空着、但实参里有帧地址：按构造泛型实参给 out 槽定型。
    /// <c>dict.TryGetValue(key, sp+N)</c> 在 usage 折成名字之后经常还没有
    /// <c>ParameterTypes</c>（TKey/TValue 在 types 表对成空引用）。
    /// </summary>
    private static void CollectInferredFrameByRefs(
        SemanticExpression.Call call,
        FrameAddressResolver resolver,
        IInstanceFieldLookup lookup,
        List<Candidate> candidates,
        TypeKey?[]? declared,
        bool[]? pointers)
    {
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (pointers is { } declaredPointers && index < declaredPointers.Length && declaredPointers[index])
            {
                continue;
            }

            if (!resolver.TryOffset(call.Arguments[index], out var argumentOffset)
                || (declared?[index] ?? InferFrameByRefPointee(call, index, resolver)) is not { } pointee)
            {
                continue;
            }

            AddCandidate(candidates, argumentOffset, pointee, EvidenceKind.ByRefParameter, call.Evidence, lookup);
        }
    }

    /// <summary>
    /// 返回值 / 形参是接收者类型的类型形参（<c>List&lt;T&gt;.get_Item</c> 返回 T）时，接收者带且只带一个类型实参
    /// 就取它；实参个数不是 1 需要形参位置，暂不代换。
    /// </summary>
    private static bool ReturnsTypeParameter(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => IsTypeParameter(key),
            TypeConstraint.ManagedValue { Type: var key } => IsTypeParameter(key),
            _ => false
        };

    /// <summary>
    /// 帧到帧的整块搬运：<c>store(load(sp, src), sp, dst)</c>（值可以先落到一个局部里）。
    /// sret 结果先写进临时缓冲再拷到真正的局部、结构体局部之间的赋值，机器码都是这种形状。
    /// </summary>
    private static void CollectFrameCopy(
        SemanticStatement statement,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        List<FrameCopy> copies,
        int blockId,
        int order)
    {
        if (statement is not SemanticStatement.StoreIntrinsic store
            || !TryStoreAccess(store, resolver, out var destination, out var values)
            || values.Length == 0)
        {
            return;
        }

        // 一条 `stp` / `str q` 写两路时，两路各占一段连续的槽（低地址是 ABI 的第一条寄存器）。
        // 旧写法一看见两路就整条放弃，于是 `ldp`/`stp` 链上一段"类型已被确认"的搬运
        // （sret 结果 → 暂存 → 按值实参）在帧表里断了，后面那些转发全部读不出值。
        // 逐颗记一条 `FrameCopy`：
        //  · 目的位移：两路各自的写偏移（`stp q0, q1` 打头的是 +0、第二路 +16；两条独立
        //    `str q` 各自是 +0，靠"两路的源偏移相同"区分）；
        //  · 宽度：该路自己的读宽（`load.compound` 是 16，`load.unknown` 看类型），
        //    与"下一路的源偏移差"取小——相邻两片之间才是它真正独占的那段。
        var resolvedPieces = new List<(long Source, long SourceOffset, long Width)>();
        for (var index = 0; index < values.Length; index++)
        {
            var value = values[index];
            if (value is SemanticExpression.Local local)
            {
                if (reaching.TryGetValue(local.Id, out var inBlock))
                {
                    value = inBlock;
                }
                else if (resolver.TryDefinition(local.Id, out var definition))
                {
                    value = definition;
                }
            }

            if (value is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                || !TryLoadAccess(load, resolver, out var source, out var loadWidth))
            {
                return;
            }

            var sourceOffset = 0L;
            if (load.Arguments.Length >= 2 && !SemanticConstants.TryInt64(load.Arguments[1], out sourceOffset))
            {
                return;
            }

            resolvedPieces.Add((source, sourceOffset, loadWidth));
        }

        // 两路的源偏移相同（`stp q0, q1` 读同一段相邻 16 字节）时，目的偏移按 ABI 顺序：
        // 第一条寄存器写在低地址。源偏移严格递增时按源偏移差还原目的位移（`ldp`/`stp` 平移链）。
        var increasing = resolvedPieces.Count > 1
            && resolvedPieces.Zip(resolvedPieces.Skip(1)).All(pair => pair.Second.SourceOffset > pair.First.SourceOffset);
        for (var index = 0; index < values.Length; index++)
        {
            var piece = resolvedPieces[index];
            var relative = 0L;
            if (increasing)
            {
                relative = index == 0 ? 0 : resolvedPieces[index].SourceOffset - resolvedPieces[0].SourceOffset;
            }
            else if (index > 0)
            {
                relative = resolvedPieces.Take(index).Sum(item => item.Width);
            }

            // 这次写实际只覆盖它自己的宽度：读宽（`load.compound` 是 16）比写宽大时
            // （`str` 只写 8 字节）必须按写宽截断，否则一条"半个槽的搬运"会被当成整槽搬运，
            // 下游 `WholeSlotCopies` 用它去盖满整颗槽 ⇒ 把两颗不同的局部并成一颗。
            // 实测 `TrackSection::UpdateTrackMeshes` 的枚举器链就是这样被并掉的。
            var width = Math.Min(piece.Width, StoredWidth(store, values[index]));
            if (index + 1 < resolvedPieces.Count)
            {
                var gap = increasing
                    ? resolvedPieces[index + 1].SourceOffset - piece.SourceOffset
                    : Math.Min(resolvedPieces[index + 1].Width, StoredWidth(store, values[index + 1]));
                width = Math.Min(width, Math.Max(1, gap));
            }

            copies.Add(new FrameCopy(
                destination + relative,
                piece.Source,
                width,
                statement,
                blockId,
                order));
        }
    }

    /// <summary>帧上一片被写进一颗有类型的值（不在帧上）：目的值、它的类型、写在它的哪个位移、源帧位移、宽度。</summary>
    private sealed record ValueCopy(SemanticExpression.Local Destination, TypeKey Type, long Offset, long Source, long Width);

    /// <summary>
    /// 帧上的字节被逐片写进一颗有类型的值类型局部（本方法的返回缓冲 <c>t: val T</c>，或别的结构体局部）：
    /// <c>store(load(sp, src), t, off)</c>，值可以先落到一个局部里。宽度取指令给的访问宽度。
    /// </summary>
    private static void CollectValueCopy(
        SemanticStatement statement,
        FrameAddressResolver resolver,
        IReadOnlyDictionary<int, SemanticExpression> reaching,
        List<ValueCopy> copies)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", AccessWidth: > 0 } store
            || store.Arguments.Length < 2)
        {
            return;
        }

        var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
        var displacement = 0L;
        if (addressCount == 2)
        {
            SemanticConstants.TryInt64(store.Arguments[^1], out displacement);
        }

        var values = store.Arguments[..^addressCount];
        if (store.Arguments[^addressCount] is not SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var type } } destination
            || resolver.TryOffset(destination, out _)
            || values.Length == 0
            || store.AccessWidth % values.Length != 0)
        {
            return;
        }

        var width = store.AccessWidth / values.Length;
        for (var index = 0; index < values.Length; index++)
        {
            var value = values[index];
            if (value is SemanticExpression.Local local)
            {
                if (reaching.TryGetValue(local.Id, out var inBlock))
                {
                    value = inBlock;
                }
                else if (resolver.TryDefinition(local.Id, out var definition))
                {
                    value = definition;
                }
            }

            if (value is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                || !TryLoadAccess(load, resolver, out var source, out var loadWidth))
            {
                return;
            }

            copies.Add(new ValueCopy(destination, type, displacement + index * width, source, Math.Min(width, loadWidth)));
        }
    }

    /// <summary>
    /// 一颗 T 的全部字节都来自同一段帧（各片的「源 − 目的」位移一致、合起来盖住 T 的体积）：那段帧就是一颗 T，
    /// 与帧到帧整颗搬运（<see cref="PropagateTypesAlongCopies"/>）同一条定型规则，只是目的地不在帧上。
    /// 结构体先在栈上按字段拼好、再整颗拷进返回缓冲，机器码就是这样。
    /// </summary>
    private static void TypeFramesCopiedIntoValues(List<Candidate> candidates, List<ValueCopy> copies, IInstanceFieldLookup lookup)
    {
        foreach (var group in copies.GroupBy(copy => (copy.Destination.Id, copy.Source - copy.Offset)))
        {
            var type = group.First().Type;
            if (group.Any(copy => !TypeKey.SameDefinition(copy.Type, type))
                || lookup.IsValueType(type) != true
                || lookup.UnboxedInstanceSize(type) is not { } size
                || size <= 0
                || !Covers(group.Select(copy => (copy.Offset, copy.Offset + copy.Width)).ToList(), 0, size))
            {
                continue;
            }

            AddCandidate(candidates, group.Key.Item2, type, EvidenceKind.TypedStore, group.First().Destination.Evidence, lookup);
        }
    }

    /// <summary>
    /// 大于寄存器的 T，il2cpp 不拆 <c>stp</c>，而是
    /// <c>il2cpp_codegen_memcpy(dest, src, sizeof(T))</c>。两端都落在同一帧根上时，
    /// 这就是整颗赋值，体积来自 metadata，不写死 72/112。
    /// </summary>
    private static void CollectMemcpyCopy(
        SemanticStatement statement,
        FrameAddressResolver resolver,
        IInstanceFieldLookup lookup,
        TypeKey context,
        List<Candidate> candidates,
        List<FrameCopy> copies,
        int blockId,
        int order,
        IReadOnlySet<int> returnedStorage,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryMemcpyOperands(statement, out var dest, out var src, out var size, out var evidence)
            || size is < 16 or > 4096)
        {
            return;
        }

        var destinationOnFrame = resolver.TryOffset(dest, out var destination);
        var sourceOnFrame = resolver.TryOffset(src, out var source);
        if (destinationOnFrame != sourceOnFrame)
        {
            // 一端是帧槽、另一端是指向值类型 T 的指针（结构体方法的 this、byref 形参、值类型数组的元素）：整颗拷进 / 拷出的那一格就是一颗 T
            // （`JsonUtility.ToJson(this)` 先 memcpy(sp+8, this, 136) 再装箱 &sp+8）。体积要对得上 T。
            // 这是另一端的静态类型给的整颗证据，与按值实参同一档，比落在它开头的一次窄写（那是它的字段）强：
            // g2 StaticShadowMap.BakeRoutine 在 sp+672 逐字段拼一颗 Tile（center / rt / matrix）再 memmove 进 `_tiles[index]`，
            // 以前开头那次 Vector3 写（TypedStore）压过这条（TypedLoad），槽定成 Vector3，拷贝写成了 `_tiles[index] = (Tile)vector3`（错码）。
            // 同起点上与另一种类型的强证据冲突（栈着色：这一格先当按值实参的 Matrix4x4、后装 List.Add 的 CombineInstance）就整组放弃，交给按到达定义拆网。
            if (PointeeValueType(destinationOnFrame ? src : dest, lookup, context, returnedStorage, definitions, size) is { } pointee
                && lookup.UnboxedInstanceSize(pointee, context) is { } measured
                && SizesAgree(size, measured))
            {
                AddCandidate(
                    candidates,
                    destinationOnFrame ? destination : source,
                    pointee,
                    EvidenceKind.ByValueArgument,
                    evidence,
                    lookup);
            }

            return;
        }

        if (!destinationOnFrame || destination == source)
        {
            return;
        }

        copies.Add(new FrameCopy(destination, source, size, statement, blockId, order));
        if (TypeForMemcpySize(destination, source, size, candidates) is not { } type)
        {
            return;
        }

        AddCandidate(candidates, destination, type, EvidenceKind.TypedStore, evidence, lookup);
        AddCandidate(candidates, source, type, EvidenceKind.TypedLoad, evidence, lookup);
    }

    /// <summary>
    /// 指针指向的值类型：值类型的 this（<c>ref T</c>）、byref 形参；对象 / 结构体内部字段指针（<c>obj + fieldOffset</c>）；
    /// 或值类型数组里写死下标的元素地址 <c>arr + 0x20 + k·sizeof(T)</c>（降层把这种内部指针也定成了数组类型：<c>points[4] = points[0]</c> 经帧上临时 memcpy 两次）。
    /// 指向引用类型或类型说不清的不算。
    /// </summary>
    private static TypeKey? PointeeValueType(
        SemanticExpression pointer,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlySet<int>? returnedStorage = null,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        long? expectedSize = null)
    {
        switch (pointer.Type)
        {
            case TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } reference }
                when !ManagedArrayType.IsArray(reference) && lookup.IsValueType(reference, context) == true:
                return reference;
            case TypeConstraint.ManagedByRef { Type: { Name.Length: > 0 } byRef }
                when lookup.IsValueType(byRef, context) == true:
                return byRef;
            // 按值传的大结构体形参（AAPCS64：大于 16 字节的聚合由调用方拷进内存、传地址）：寄存器里是那份拷贝的地址
            // （`IsExcluded(DebugAnalyticsLog log)` 先 memcpy(sp+8, log, 72) 再交给闭包）。sret 收成的返回存储同理：方法整颗返回的那颗局部
            // 就是调用方那块内存（g3 MaxMediationAdapter.BuildAdInfo 在帧上逐字段造好 160 字节的 VoodooAdInfo，末尾 `memcpy(返回值, sp+32, 160)`）。
            // 别的同型局部不算——那可能只是错定了类型的寄存器值。体积由调用方核对。
            case TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } byValue }
                when (pointer is SemanticExpression.Parameter
                      || pointer is SemanticExpression.Local { Id: var storage } && returnedStorage?.Contains(storage) == true)
                     && lookup.IsValueType(byValue, context) == true:
                return byValue;
            // 拷贝另一端是一颗已经恢复成值类型变量的局部（帧上那段先前定成了 T、改写成了变量）：memcpy 的实参是地址，值类型的局部出现在这里
            // 只能是「那颗变量的存储」。局部唯一的定义本身就是一颗 T（default(T)、new T、T 的字段 / 返回值），不是被错定了类型的寄存器值。
            // ootii SceneFlags.AddFlag：帧上逐字段拼好的 SceneFlag 整颗 memcpy 进 List.Add 的按值实参 `item`（以前靠「方法里唯一的 72 字节值类型」
            // 那条猜测定型，271 删掉后整段留成帧上的 store / memcpy）。
            case TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } valueLocal }
                when pointer is SemanticExpression.Local { Id: var held }
                     && definitions is not null
                     && definitions.TryGetValue(held, out var heldDefinition)
                     && heldDefinition.Type is TypeConstraint.ManagedValue { Type: var definedType }
                     && TypeKey.SameDefinition(definedType, valueLocal)
                     && lookup.IsValueType(valueLocal, context) == true:
                return valueLocal;
            // 拷贝另一端写的就是一处值类型字段（存储路径）：memcpy 的实参是地址，一颗大于寄存器的值类型不可能装在实参寄存器里，
            // 字段出现在这里只能是「那个字段的存储」——与上一条同一件事，只是地址没有先存进一颗局部（内部地址别名在使用点上就写成那处存储，
            // InteriorAddressAliasFolding）。体积由调用方核对（8 字节的 IntPtr / 指针字段对不上 16 字节起的拷贝）。
            case TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } fieldStorage }
                when pointer is SemanticExpression.Field
                     && !DisabledFieldStoragePointee
                     && lookup.IsValueType(fieldStorage, context) == true:
                return fieldStorage;
        }

        // 对象或结构体内部字段地址（`ptr.add(376, obj)` / `x1 = ptr.add(376, obj)`）：按元数据布局逐层下钻到对应偏移的值类型字段。
        if (InteriorFieldPointee(pointer, lookup, context, returnedStorage, definitions, expectedSize) is { } interiorField)
        {
            return interiorField;
        }

        // 降层两种写法都有：`arr + 32`、`ptr.add(32, arr)`（常数在前）。位移里还可以有循环里的字节游标
        // （Spline.Break：`memcpy(sp+152, ptr.add(points, off), 72)`，off 从 32 起每轮 += 72）：位置说不清，
        // 可在 T[] 的元素区里整颗搬 sizeof(T) 字节只能是一整格（C# 写不出跨两格的拷贝），体积由调用方核对。
        if (ArrayTerm(pointer, definitions) is not var (array, displacement, variable)
            || !ManagedArrayType.TryElement(array.Type, out var element)
            || ManagedArrayType.KeyOf(element) is not { Name.Length: > 0 } elementKey
            || lookup.IsValueType(elementKey, context) != true
            || lookup.UnboxedInstanceSize(elementKey, context) is not { } stride
            || stride <= 0)
        {
            return null;
        }

        return variable
            || displacement >= CollectionAddFolding.ArrayDataOffset
                && (displacement - CollectionAddFolding.ArrayDataOffset) % stride == 0
                ? elementKey
                : null;
    }

    /// <summary>
    /// 指向托管对象或结构体存储内部固定偏移的指针（<c>ptr.add(obj, off)</c> / <c>obj + off</c>，允许穿透单赋值局部定义）：
    /// 按元数据布局在该偏移处定位值类型字段（含嵌套值类型字段），体积与 <paramref name="expectedSize"/> 一致时返回字段类型。
    /// </summary>
    private static TypeKey? InteriorFieldPointee(
        SemanticExpression pointer,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlySet<int>? returnedStorage,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        long? expectedSize)
    {
        SemanticExpression? ownerExpression = null;
        var displacement = 0L;
        var pending = new Stack<SemanticExpression>();
        var visited = new HashSet<int>();
        pending.Push(pointer);
        for (var guard = 0; pending.Count > 0 && guard < 16; guard++)
        {
            var term = pending.Pop();
            if (term is SemanticExpression.Local interior
                && definitions is not null
                && visited.Add(interior.Id)
                && definitions.TryGetValue(interior.Id, out var defined)
                && defined is SemanticExpression.Binary { Operator: "+" or "-" }
                    or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" }
                    or SemanticExpression.Local)
            {
                term = defined;
            }

            switch (term)
            {
                case SemanticExpression.Binary { Operator: "+" } sum:
                    pending.Push(sum.Left);
                    pending.Push(sum.Right);
                    continue;
                case SemanticExpression.Binary { Operator: "-" } diff
                    when SemanticConstants.TryInt64(diff.Right, out var subtracted):
                    displacement -= subtracted;
                    pending.Push(diff.Left);
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] }:
                    pending.Push(first);
                    pending.Push(second);
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract", Arguments: [var subBase, var subAmt] }
                    when SemanticConstants.TryInt64(subAmt, out var subConst):
                    displacement -= subConst;
                    pending.Push(subBase);
                    continue;
            }

            if (SemanticConstants.TryInt64(term, out var constant))
            {
                displacement += constant;
            }
            else if (ownerExpression is null)
            {
                ownerExpression = term;
            }
            else
            {
                return null;
            }
        }

        if (ownerExpression is null || pending.Count > 0 || displacement < 0)
        {
            return null;
        }

        TypeKey? ownerType = ownerExpression.Type switch
        {
            TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } refType }
                when !ManagedArrayType.IsArray(refType) => refType,
            TypeConstraint.ManagedByRef { Type: { Name.Length: > 0 } byRefType } => byRefType,
            TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } valType }
                when (ownerExpression is SemanticExpression.Parameter or SemanticExpression.Field
                      || ownerExpression is SemanticExpression.Local { Id: var id }
                         && (returnedStorage?.Contains(id) == true
                             || definitions is not null
                                && definitions.TryGetValue(id, out var def)
                                && def.Type is TypeConstraint.ManagedValue))
                     && lookup.IsValueType(valType, context) == true => valType,
            _ => null
        };
        if (ownerType is not { } currentOwner)
        {
            return null;
        }

        var remaining = displacement;
        for (var depth = 0; depth < 6; depth++)
        {
            if (lookup.FindInstanceField(currentOwner, remaining, context) is { Type: TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } fieldType } }
                && lookup.IsValueType(fieldType, context) == true)
            {
                if (expectedSize is not { } wanted)
                {
                    return fieldType;
                }

                if (lookup.UnboxedInstanceSize(fieldType, context) is { } measured)
                {
                    if (SizesAgree(wanted, measured))
                    {
                        return fieldType;
                    }

                    if (measured > wanted)
                    {
                        currentOwner = fieldType;
                        remaining = 0;
                        continue;
                    }
                }
            }

            if (lookup.FindEnclosingValueField(currentOwner, remaining, out var start, context) is
                {
                    Type: TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } enclosingType }
                }
                && remaining >= start
                && lookup.IsValueType(enclosingType, context) == true)
            {
                if (expectedSize is { } wantedSize
                    && remaining == start
                    && lookup.UnboxedInstanceSize(enclosingType, context) is { } encSize
                    && SizesAgree(wantedSize, encSize))
                {
                    return enclosingType;
                }

                currentOwner = enclosingType;
                remaining -= start;
                continue;
            }

            break;
        }

        return null;
    }

    /// <summary>
    /// 地址和（<c>+</c> / <c>ptr.add</c> 嵌套）里恰好一项是数组、其余都是整数：那个数组、常数位移之和、有没有非常数的位移。
    /// 还有别的引用 / 地址项（两个数组相加之类）时不认。
    /// </summary>
    /// <remarks>
    /// 元素地址先算进一个局部再交出去时（g3 SVG.PathArcTo：`x21 = points + 104; memcpy(sp+256, x21, 72)`），那颗局部也被定成了数组类型——
    /// 它是内部指针，不是数组本身：经它唯一的定义看穿到地址和（否则当成「数组、位移 0」，落在头部里，整颗元素拷贝认不出）。
    /// </remarks>
    private static (SemanticExpression Array, long Displacement, bool Variable)? ArrayTerm(
        SemanticExpression pointer,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        SemanticExpression? array = null;
        var displacement = 0L;
        var variable = false;
        var pending = new Stack<SemanticExpression>();
        pending.Push(pointer);
        for (var guard = 0; pending.Count > 0 && guard < 16; guard++)
        {
            var term = pending.Pop();
            if (term is SemanticExpression.Local interior
                && definitions is not null
                && definitions.TryGetValue(interior.Id, out var defined)
                && defined is SemanticExpression.Binary { Operator: "+" } or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" })
            {
                term = defined;
            }

            switch (term)
            {
                case SemanticExpression.Binary { Operator: "+" } sum:
                    pending.Push(sum.Left);
                    pending.Push(sum.Right);
                    continue;
                case SemanticExpression.Binary { Operator: "-" } diff
                    when SemanticConstants.TryInt64(diff.Right, out var subtracted):
                    displacement -= subtracted;
                    pending.Push(diff.Left);
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] }:
                    pending.Push(first);
                    pending.Push(second);
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract", Arguments: [var subBase, var subAmt] }
                    when SemanticConstants.TryInt64(subAmt, out var subConst):
                    displacement -= subConst;
                    pending.Push(subBase);
                    continue;
            }

            if (SemanticConstants.TryInt64(term, out var constant))
            {
                displacement += constant;
            }
            else if (ManagedArrayType.IsArray(term.Type))
            {
                if (array is not null)
                {
                    return null;
                }

                array = term;
            }
            else if (term.Type is TypeConstraint.Integer or TypeConstraint.Unknown)
            {
                variable = true;
            }
            else
            {
                return null;
            }
        }

        return array is null || pending.Count > 0 ? null : (array, displacement, variable);
    }

    /// <summary>帧里两格之间的 memcpy：任一端已有同起点、体积对得上的候选时，两端都是那种类型。</summary>
    private static TypeKey? TypeForMemcpySize(long destination, long source, long size, List<Candidate> candidates)
    {
        foreach (var candidate in candidates)
        {
            if ((candidate.Start == destination || candidate.Start == source)
                && SizesAgree(size, candidate.Size))
            {
                return candidate.Type;
            }
        }

        return null;
    }

    /// <summary>方法整颗返回的值类型局部（<c>return t</c> / <c>return load.compound(t)</c>）：sret 收成的那块返回存储。</summary>
    private static HashSet<int> ReturnedStorageLocals(SemanticMethod method)
    {
        var locals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var returned = statement switch
            {
                SemanticStatement.Return { Value: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local } => local,
                SemanticStatement.Return
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound" or "load.unknown",
                        Arguments: [SemanticExpression.Local { Type: TypeConstraint.ManagedValue } loaded]
                    }
                } => loaded,
                _ => null
            };
            if (returned is not null)
            {
                locals.Add(returned.Id);
            }
        }

        return locals;
    }

    private static bool SizesAgree(long memcpySize, long typeSize) =>
        memcpySize == typeSize
        || typeSize > 0 && memcpySize > typeSize && memcpySize - typeSize < 8 && memcpySize % 8 == 0;

    private static bool TryMemcpyOperands(
        SemanticStatement statement,
        out SemanticExpression dest,
        out SemanticExpression src,
        out long size,
        out EvidenceSet evidence)
    {
        dest = default!;
        src = default!;
        size = 0;
        evidence = default!;
        SemanticExpression.RuntimeIntrinsic? call = statement switch
        {
            SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic candidate
            } when IsMemcpyName(candidate.Name) => candidate,
            SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic candidate
            } when IsMemcpyName(candidate.Name) => candidate,
            _ => null
        };
        if (call is null)
        {
            return false;
        }

        var arguments = MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(call.Arguments);
        if (arguments.Length < 3
            || !SemanticConstants.TryInt64(arguments[2], out size)
            || size < 8)
        {
            return false;
        }

        dest = arguments[0];
        src = arguments[1];
        evidence = call.Evidence;
        return true;
    }

    private static bool IsMemcpyName(string name) =>
        name is "call.unknown" or "call.indirect" or "call.memcpy" or "memcpy"
            or "call.memmove" or "memmove";

    /// <summary>
    /// 有类型的槽被整颗搬到另一处（所有片段的目的-源位移一致、合起来盖住整个槽）→ 目的地也是同类型的一颗值。
    /// 双向都算：源有类型给目的，目的有类型给源。整颗 memcpy 也是一次 FrameCopy。
    /// </summary>
    private sealed record FrameCopy(long Destination, long Source, long Width, SemanticStatement Store, int BlockId, int Order);

    /// <summary>
    /// 同一块 sret 缓冲先后装几种返回值（几个 foreach 共用一格：List&lt;GameObject&gt;.Enumerator、List&lt;MeshFilter&gt;.Enumerator……再抄进各自的枚举器局部）：
    /// 每次搬运时缓冲里装的是哪一版——从搬运处往回（同一块里往前、再沿唯一前驱往上）找最近一次往这一段写返回值的调用。
    /// 不分版本地把缓冲上所有类型都沿搬运带过去，每个枚举器局部都会定成第一版（RayfireCombine.SetData 的五个循环都成了
    /// List&lt;GameObject&gt;.Enumerator，后几个循环 MoveNext 的是 objects 的枚举器，<b>错码</b>）。只有缓冲上真有不同类型的写时才算。
    /// </summary>
    private static Dictionary<FrameCopy, TypeKey> ReachingReturnTypes(
        SemanticMethod method,
        List<FrameCopy> copies,
        Dictionary<SemanticExpression.Call, StructureReturnSite> structureReturns,
        IInstanceFieldLookup lookup)
    {
        var result = new Dictionary<FrameCopy, TypeKey>(ReferenceEqualityComparer.Instance);
        if (copies.Count == 0 || structureReturns.Count == 0)
        {
            return result;
        }

        var writes = new Dictionary<int, List<(int Order, long Start, long End, TypeKey Type)>>();
        foreach (var block in method.Blocks)
        {
            for (var order = 0; order < block.Statements.Length; order++)
            {
                foreach (var expression in SemanticExpressionWalk.All(block.Statements[order]))
                {
                    if (expression is SemanticExpression.Call call
                        && structureReturns.TryGetValue(call, out var site)
                        && lookup.UnboxedInstanceSize(site.Type) is > 0 and var size)
                    {
                        if (!writes.TryGetValue(block.Id, out var list))
                        {
                            writes[block.Id] = list = [];
                        }

                        list.Add((order, site.Offset, site.Offset + size, site.Type));
                    }
                }
            }
        }

        var all = writes.Values.SelectMany(list => list).ToList();
        if (!all.Any(write => all.Any(other => other.Start == write.Start && !SameType(other.Type, write.Type))))
        {
            return result;
        }

        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block).Concat(block.ExceptionSuccessors).Distinct())
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block.Id);
            }
        }

        foreach (var copy in copies)
        {
            var blockId = copy.BlockId;
            var before = copy.Order;
            var visited = new HashSet<int>();
            for (var depth = 0; depth < 16 && visited.Add(blockId); depth++)
            {
                var reaching = writes.TryGetValue(blockId, out var list)
                    ? list.Where(write => write.Order < before && write.Start <= copy.Source && copy.Source + copy.Width <= write.End)
                        .OrderByDescending(write => write.Order)
                        .Select(write => (TypeKey?)write.Type)
                        .FirstOrDefault()
                    : null;
                if (reaching is { } type)
                {
                    result[copy] = type;
                    break;
                }

                if (!predecessors.TryGetValue(blockId, out var from) || from.Count != 1)
                {
                    break;
                }

                blockId = from[0];
                before = int.MaxValue;
            }
        }

        return result;
    }

    private static void PropagateTypesAlongCopies(
        List<Candidate> candidates,
        List<FrameCopy> copies,
        IReadOnlyDictionary<FrameCopy, TypeKey>? reachingReturns = null)
    {
        if (copies.Count == 0)
        {
            return;
        }

        // 沿整颗拷贝链求传递闭包（如 tmp0 -> tmp1 -> arg0 -> arg1）：单跳只传一层，链首槽就会丢型。
        for (var round = 0; round < 16; round++)
        {
            var added = new List<Candidate>();
            foreach (var candidate in candidates.ToArray())
            {
                foreach (var (from, to) in new[] { (Source: true, Destination: false), (Source: false, Destination: true) })
                {
                    // 源头是一块轮流装几种返回值的 sret 缓冲时，这次搬走的只是搬运前最近写进去的那一版。
                    // 整颗 memcpy 常含 C++ 结构体尾部对齐填充（SizesAgree(copy.Width, candidate.Size)）：起点对齐时也算覆盖整颗。
                    var pieces = copies
                        .Where(copy =>
                        {
                            var anchor = from ? copy.Source : copy.Destination;
                            return anchor >= candidate.Start
                                && (anchor + copy.Width <= candidate.Start + candidate.Size
                                    || anchor == candidate.Start && SizesAgree(copy.Width, candidate.Size));
                        })
                        .Where(copy => !from
                            || reachingReturns is null
                            || !reachingReturns.TryGetValue(copy, out var reaching)
                            || SameType(reaching, candidate.Type))
                        .ToArray();
                    if (pieces.Length == 0)
                    {
                        continue;
                    }

                    foreach (var delta in pieces.Select(copy => copy.Destination - copy.Source).Distinct())
                    {
                        var aligned = pieces.Where(copy => copy.Destination - copy.Source == delta).ToArray();
                        var covered = aligned.Select(copy => from
                            ? (copy.Source, copy.Source + copy.Width)
                            : (copy.Destination, copy.Destination + copy.Width)).ToList();
                        // 基元/标量（如 Int64/Double/引用）不存在结构体尾部填充：4 字节截断写（如 `str w8, [sp]` 装箱 `(int)length`）
                        // 绝不能被当成盖满 8 字节 Int64 的整槽拷贝传播过去，否则会把紧邻的 4 字节局部吞进 Int64 槽内。
                        var full = IsPrimitive(candidate.Type)
                            ? CoversExactly(covered, candidate.Start, candidate.Start + candidate.Size)
                            : Covers(covered, candidate.Start, candidate.Start + candidate.Size);
                        if (!full)
                        {
                            continue;
                        }

                        var target = from ? candidate.Start + delta : candidate.Start - delta;
                        if (candidates.Exists(existing => existing.Start == target && existing.Size == candidate.Size && SameType(existing.Type, candidate.Type))
                            || added.Exists(existing => existing.Start == target && existing.Size == candidate.Size && SameType(existing.Type, candidate.Type)))
                        {
                            continue;
                        }

                        added.Add(new Candidate(target, candidate.Type, candidate.Size, EvidenceKind.TypedStore, candidate.Evidence));
                    }
                }
            }

            if (added.Count == 0)
            {
                break;
            }

            candidates.AddRange(added);
        }
    }


    /// <summary>
    /// 两个同类型槽之间盖住整颗值的搬运：第一片改成 <c>dst = src</c>，其余片段删掉。
    /// 返回：语句 → 替换（null 表示删）。
    /// </summary>
    private static Dictionary<SemanticStatement, SemanticStatement?> WholeSlotCopies(List<Slot> slots, List<FrameCopy> copies)
    {
        var result = new Dictionary<SemanticStatement, SemanticStatement?>(ReferenceEqualityComparer.Instance);
        foreach (var destination in slots.Where(slot => !slot.IsScalar && !slot.Versioned))
        {
            // 整颗搬运只对**多次写同一段槽**的那类搬运有意义（枚举器 `_list` 字段这种
            // 同一片槽被不同来源反复借用的地方，硬把它当整颗值会让字段重写与整颗赋值互相打架：
            // 实测 `CopyMaterialProperties::CopyProperties` 的 `List<T>.Enumerator` 槽被
            // 折成 `store.compound(…, enumerator, enumerator._list, …)`，连 try/finally 都拆了）。
            // 判据纯结构：同一次整颗搬运的片段必须来自**同一组**语句，且该组语句只写这一颗槽。
            var pieces = copies
                .Where(copy => copy.Destination >= destination.Start
                    && (copy.Destination + copy.Width <= destination.End
                        || copy.Destination == destination.Start && SizesAgree(copy.Width, destination.Size))
                    && copy.Source >= destination.Start - Math.Abs(copy.Destination - copy.Source) - destination.Size
                    && copy.Source + copy.Width <= destination.End + Math.Abs(copy.Destination - copy.Source) + destination.Size + 8)
                .Where(copy => !IsFieldwiseReuse(copy, slots))
                .ToArray();
            // 同一处搬运的片段在同一块里、位移一致；同一个目的地可以在方法里被搬进好几次（两个 foreach 各自
            // 拿一次 GetEnumerator），每一次都得单独换成一句赋值，不能把后几次当成第一次的多余片段删掉。
            foreach (var group in pieces.GroupBy(copy => (copy.BlockId, Delta: copy.Destination - copy.Source)))
            {
                var source = slots
                    .Where(slot => slot.Start == destination.Start - group.Key.Delta && !slot.IsScalar && slot != destination)
                    .FirstOrDefault(slot => SameType(slot.Type, destination.Type) && slot.Size == destination.Size);
                if (source is null)
                {
                    continue;
                }

                // 按语句顺序累积片段；严格盖满整颗、或下一片又从已盖住的地方重新开始（新的一次搬运），就把这一次收掉。
                var run = new List<FrameCopy>();
                void Flush()
                {
                    if (run.Count > 0
                        && Covers(run.Select(copy => (copy.Destination, copy.Destination + copy.Width)).ToList(), destination.Start, destination.End))
                    {
                        result[run[0].Store] = new SemanticStatement.Assign(destination.Local, source.Local, run[0].Store.Evidence);
                        // 同一条 `stp` 的两路共用一条语句：它已经在 run[0] 上换成赋值了，
                        // 再按"多余片段"把它抹掉，整颗搬运就退化成删除（实测 Enumerator 拷贝链）。
                        var extras = run.Skip(1)
                            .Select(copy => copy.Store)
                            .Where(store => !ReferenceEquals(store, run[0].Store))
                            .Distinct<SemanticStatement>(ReferenceEqualityComparer.Instance)
                            .ToArray();
                        foreach (var extra in extras)
                        {
                            result[extra] = null;
                        }
                    }

                    run.Clear();
                }

                foreach (var piece in group.OrderBy(copy => copy.Order))
                {
                    if (run.Exists(existing => existing.Destination < piece.Destination + piece.Width && piece.Destination < existing.Destination + existing.Width))
                    {
                        Flush();
                    }

                    run.Add(piece);
                    var covered = run.Select(copy => (copy.Destination, copy.Destination + copy.Width)).ToList();
                    if (CoversExactly(covered, destination.Start, destination.End))
                    {
                        Flush();
                    }
                }

                Flush();
            }
        }

        return result;
    }

    /// <summary>
    /// 这次片段落在一段"被字段级复用"的槽里？同一位移在方法里出现过**多条不同语句**跨类型的
    /// 整颗或字段写时，这段槽是编译器拿来当临时寄存器的，不是源码里的一颗值。
    /// 判据只看"同一段字节上有几次写、来自几条语句"，与类型名、脚本无关。
    /// </summary>
    private static bool IsFieldwiseReuse(FrameCopy copy, List<Slot> slots)
    {
        var store = copy.Store;
        var owners = slots
            .Where(slot => slot.Start < copy.Destination + copy.Width && copy.Destination < slot.End)
            .ToArray();
        return owners.Any(slot => slot.IsScalar || slot.Versioned);
    }

    private static bool CoversExactly(List<(long Start, long End)> ranges, long start, long end)
    {
        var cursor = start;
        foreach (var range in ranges.OrderBy(range => range.Start))
        {
            if (range.Start > cursor)
            {
                return false;
            }

            cursor = Math.Max(cursor, range.End);
        }

        return cursor >= end;
    }

    /// <summary>
    /// 片段从 <paramref name="start"/> 起无缝盖到 <paramref name="end"/>。结构体末尾的对齐填充编译器不搬
    /// （24 字节的 Enumerator 只搬 20 字节：两个引用 + 一个 int），所以差不到 8 字节的尾巴也算盖住。
    /// </summary>
    private static bool Covers(List<(long Start, long End)> ranges, long start, long end)
    {
        var cursor = start;
        foreach (var range in ranges.OrderBy(range => range.Start))
        {
            if (range.Start > cursor)
            {
                return false;
            }

            cursor = Math.Max(cursor, range.End);
        }

        return cursor >= end || (cursor > start && end - cursor < 8);
    }

    private static TypeKey? ConstructedReceiverType(SemanticExpression.Call call) =>
        call.Receiver?.Type switch
        {
            TypeConstraint.ManagedReference { Type: { IsConstructed: true } key } => key,
            TypeConstraint.ManagedValue { Type: { IsConstructed: true } key } => key,
            _ => null
        };

    /// <summary>
    /// 共享泛型的 this 类型（<c>List&lt;T&gt;.Enumerator&lt;object&gt;</c>）只是运行时代码共用的形；同一槽由
    /// <c>List&lt;ItemTileSlot&gt;.GetEnumerator()</c> 的 sret 填进去，实参就该是 ItemTileSlot。
    /// 共享形（<see cref="IsSharedForm"/>）的实参、和 sret 接收者的实参对得上（<see cref="Concretizes"/>）时换成接收者的。
    /// </summary>
    private static List<Candidate> RefineSharedInstantiations(
        List<Candidate> candidates,
        Dictionary<long, ImmutableArray<TypeKey>> sretReceiverArguments,
        IInstanceFieldLookup? lookup)
    {
        if (sretReceiverArguments.Count == 0)
        {
            return candidates;
        }

        var refined = new List<Candidate>(candidates.Count);
        foreach (var candidate in candidates)
        {
            if (sretReceiverArguments.TryGetValue(candidate.Start, out var arguments)
                && !arguments.IsDefault
                && IsSharedForm(candidate.Type, lookup)
                && Concretizes(arguments, candidate.Type, lookup))
            {
                refined.Add(candidate with { Type = candidate.Type with { GenericArguments = arguments } });
                continue;
            }

            refined.Add(candidate);
        }

        // 编译器把枚举器从 sret 缓冲拷到循环用的另一格（两个 foreach 共用一段缓冲）：那一格的候选（拷进去的写、MoveNext 的值类型 this）
        // 仍是共享形。同一个泛型定义在本方法里经 sret 只出现过一种闭合实参时，别的格上这个定义的共享形也就是它
        // （sanandreas RagdollBuilder 的 `foreach (var item in bones)`，bones 是 List<BoneInfo>）；出现过两种就说不清，不动。
        var proven = refined
            .Where(candidate => candidate.Kind == EvidenceKind.StructureReturn
                && sretReceiverArguments.ContainsKey(candidate.Start)
                && candidate.Type.IsConstructed
                && !IsSharedForm(candidate.Type, lookup))
            .Select(candidate => candidate.Type)
            .ToList();
        // 同一定义还有经 sret 写进来、实例没证出的共享形（中层 foreach 遍历的是外层元素上的字段，接收者还没定型）：
        // 方法里只出现过一种闭合实例，说明不了它也是那一种。
        var unproven = refined
            .Where(candidate => candidate.Kind == EvidenceKind.StructureReturn && IsSharedForm(candidate.Type, lookup))
            .Select(candidate => candidate.Type)
            .ToList();
        // 「只出现过一种」按所有闭合的 sret 候选算，不只按接收者证出来的那些：内层 foreach 遍历外层元素上的字段，接收者还没定型，
        // 它的 sret 缓冲是靠返回类型闭合的。只看按接收者证出来的话，方法里就「只有」外层那一种，内层循环那一格也被补成外层的实例
        // （g3 ConsentWrapperAndroid.Initialize：内层 `Enumerator<TargetingParam>` 成了 `Enumerator<SpCampaign>`，
        // Current 的字段按 SpCampaign 的布局读——错码）。
        var closedReturns = refined
            .Where(candidate => candidate.Kind == EvidenceKind.StructureReturn && candidate.Type.IsConstructed && !IsSharedForm(candidate.Type, lookup))
            .Select(candidate => candidate.Type)
            .ToList();
        for (var index = 0; index < refined.Count && proven.Count > 0; index++)
        {
            var candidate = refined[index];
            if (!IsSharedForm(candidate.Type, lookup))
            {
                continue;
            }

            var matches = proven
                .Where(type => Concretizes(type.Arguments, candidate.Type, lookup)
                    && TypeKey.SameDefinition(type, candidate.Type))
                .Select(type => type.Arguments)
                .ToList();
            if (matches.Count > 0
                && matches.All(arguments => arguments.SequenceEqual(matches[0]))
                && !closedReturns.Exists(type => type.Arguments.Length == candidate.Type.Arguments.Length
                    && TypeKey.SameDefinition(type, candidate.Type)
                    && !type.Arguments.SequenceEqual(matches[0]))
                && !unproven.Exists(type => TypeKey.SameDefinition(type, candidate.Type)))
            {
                refined[index] = candidate with { Type = candidate.Type with { GenericArguments = matches[0] } };
            }
        }

        // 出现过两种（trench SoundManager.UpdateMusic 先后遍历 List<LoopingAudioSource> 与 List<AudioSource>，两颗枚举器的 sret 缓冲
        // 各一段，循环用的那一格共用）：循环那格只能留共享形，sret 那几格也退回共享形。一个按闭合类型、一个按共享形，
        // 两头的整颗拷贝就对不上，拷贝成了 store.compound、catch 里还把异常写进枚举器的字段。
        // 两种落在同一段 sret 缓冲里（sanandreas MiscStats.GetStats 先后 `foreach` Wheels 与 Seats，sret 缓冲共用、循环格各一格）
        // 不算：那一格按版本各给一颗局部，退成共享形反倒让两版并成一颗、Wheel 的循环按 Seat 的字段读。
        var provenAt = refined
            .Where(candidate => candidate.Kind == EvidenceKind.StructureReturn
                && sretReceiverArguments.ContainsKey(candidate.Start)
                && candidate.Type.IsConstructed
                && !IsSharedForm(candidate.Type, lookup))
            .ToList();
        for (var index = 0; index < refined.Count; index++)
        {
            var candidate = refined[index];
            // 值类型实参不共享代码也不共享布局（Enumerator<Vector3> 32 字节、Enumerator<object> 24 字节）：没有共享形可退。
            if (!sretReceiverArguments.ContainsKey(candidate.Start)
                || !candidate.Type.IsConstructed
                || IsSharedForm(candidate.Type, lookup)
                || candidate.Type.Arguments.Any(argument => lookup?.IsValueType(argument) == true))
            {
                continue;
            }

            var rivals = provenAt
                .Where(other => other.Start != candidate.Start
                    && other.Type.Arguments.Length == candidate.Type.Arguments.Length
                    && TypeKey.SameDefinition(other.Type, candidate.Type))
                .Select(other => other.Type)
                .ToList();
            var copy = refined.FirstOrDefault(other => !sretReceiverArguments.ContainsKey(other.Start)
                && IsSharedForm(other.Type, lookup)
                && other.Type.Arguments.Length == candidate.Type.Arguments.Length
                && TypeKey.SameDefinition(other.Type, candidate.Type));
            if (copy is not null && rivals.Exists(type => !type.Arguments.SequenceEqual(candidate.Type.Arguments)))
            {
                refined[index] = candidate with { Type = candidate.Type with { GenericArguments = copy.Type.Arguments } };
            }
        }

        return refined;
    }

    /// <summary>
    /// 同一段 sret 缓冲先后借给几次调用：几次记下的接收者实参不一样、或已经因为一次没证出实例的共享形作废（default），这一格就一直是作废的，
    /// 不按调用先后被后来那次写回去（EnvironmentalEffectArea.PerformAbilityEffects：外层 `GetValidTargets()` 的实例没证出、内层是
    /// `List<AbilityEffect>`，外层那颗枚举器被补成了 AbilityEffect）。
    /// </summary>
    private static void RecordSretReceiver(Dictionary<long, ImmutableArray<TypeKey>> record, long offset, ImmutableArray<TypeKey> arguments) =>
        record[offset] = record.TryGetValue(offset, out var known) && (known.IsDefault || !known.SequenceEqual(arguments)) ? default : arguments;

    /// <summary>
    /// 共享实现的形：引用类型实参擦成 object、枚举实参擦成 Int32Enum 一族（<see cref="IsObjectKey"/>），值类型实参原样留着——值类型各有各的代码，
    /// 和引用实参混着的实例只在引用那几位上共用（<c>Dictionary&lt;Vector3i, Chunk&gt;</c> 的共享形是 <c>Dictionary&lt;Vector3i, object&gt;</c>）。
    /// 所以判据是「有占位，其余的都是值类型」，不是「全是 object」：只认全是 object 的话，键是 int / 枚举 / 结构体的字典、元组这一大片
    /// 共享形都被当成另一个具体实例，同一格上和真正的实例各算一种类型。还留着别的引用类型实参的不是共享形
    /// （<c>Dictionary&lt;string, object&gt;</c> 是它自己：共享的话 string 那一位也擦了）；说不清一位实参是不是值类型时不认。
    /// </summary>
    private static TypeKey? BoxedTypeOf(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        while (current is SemanticExpression.Unary { Operator: "cast" } cast)
        {
            current = SemanticDefinitions.Deref(cast.Operand, definitions);
        }

        if (current.Type is TypeConstraint.ManagedReference { Type: { } direct }
            && !(direct.Namespace == "System" && direct.Name is "Type" or "RuntimeType"))
        {
            return direct;
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && (name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || name.StartsWith("typeof:", StringComparison.Ordinal)))
        {
            var raw = name[(name.IndexOf(':') + 1)..];
            var colon = raw.IndexOf(':');
            if (colon > 0 && colon + 1 < raw.Length)
            {
                var assembly = raw[..colon];
                var fullName = raw[(colon + 1)..];
                if (!fullName.Contains('<'))
                {
                    var dot = fullName.LastIndexOf('.');
                    var ns = dot > 0 ? fullName[..dot] : "";
                    var typeName = dot > 0 ? fullName[(dot + 1)..] : fullName;
                    return new TypeKey(assembly, ns, typeName);
                }
            }
        }

        return null;
    }

    private static bool IsSharedForm(TypeKey type, IInstanceFieldLookup? lookup) =>
        type.IsConstructed
        && type.Arguments.Any(argument => IsObjectKey(argument) || IsSharedForm(argument, lookup))
        && type.Arguments.All(argument => IsObjectKey(argument) || IsSharedForm(argument, lookup) || lookup?.IsValueType(argument) == true);

    /// <summary>
    /// 这张具体实参表是不是共享形 <paramref name="shared"/> 擦之前的样子：个数相同，原样留着的那几位逐个相同；占位的那几位顶替的得是
    /// 会被擦成它的那一类——object 顶引用类型，枚举占位顶枚举（值类型），嵌套泛型值类型按实参递归匹配（如 <c>ValueTuple&lt;ValueTuple&lt;Vector3, object&gt;, RaycastHit&gt;</c>
    /// 对应 <c>ValueTuple&lt;ValueTuple&lt;Vector3, Transform&gt;, RaycastHit&gt;</c>）。<c>Dictionary&lt;Vector3i, object&gt;</c> 不是
    /// <c>Dictionary&lt;Vector3i, int&gt;</c> 的共享形：int 那一位不擦。
    /// </summary>
    private static bool Concretizes(ImmutableArray<TypeKey> concrete, TypeKey shared, IInstanceFieldLookup? lookup) =>
        concrete.Length == shared.Arguments.Length
        && concrete.Zip(shared.Arguments).All(pair => IsObjectKey(pair.Second)
            ? lookup?.IsValueType(pair.First) != (pair.Second.Name == "Object")
            : IsSharedForm(pair.Second, lookup)
                ? pair.First.IsConstructed && TypeKey.SameDefinition(pair.First, pair.Second) && Concretizes(pair.First.Arguments, pair.Second, lookup)
                : SharedGenericPlaceholders.SameKeptArgument(pair.Second, pair.First));

    private static TypeKey? ReceiverElementType(SemanticExpression.Call call)
    {
        var receiverType = call.Receiver?.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: var key } => key,
            _ => (TypeKey?)null
        };
        var declaring = call.Method?.DeclaringType;
        var constructed = receiverType is { IsConstructed: true } ? receiverType : declaring is { IsConstructed: true } ? declaring : null;
        return constructed is { Arguments.Length: 1 } single && !IsTypeParameter(single.Arguments[0])
            ? single.Arguments[0]
            : null;
    }

    /// <summary>
    /// 泛型方法的 byref 形参（<c>Start&lt;TStateMachine&gt;(ref TStateMachine)</c>）：形参类型是类型形参。
    /// 方法只带一个类型实参时就是它；写在接收者上的
    /// <c>Dictionary&lt;TKey,TValue&gt;.TryGetValue</c> 按名字（TKey/TValue/!n）或只剩一个实参来代换。
    /// </summary>
    private static TypeKey? SubstituteGenericParameter(TypeKey type, SemanticExpression.Call call)
    {
        if (!IsTypeParameter(type))
        {
            return type;
        }

        var arguments = call.Method?.GenericArguments ?? default;
        if (!arguments.IsDefaultOrEmpty && arguments.Length == 1)
        {
            return arguments[0];
        }

        var constructed = ConstructedTypeArguments(call);
        if (constructed.Length == 1)
        {
            return constructed[0];
        }

        if (constructed.Length >= 2 && type.Name is "TValue")
        {
            return constructed[1];
        }

        if (constructed.Length >= 1 && type.Name is "TKey")
        {
            return constructed[0];
        }

        if (type.Name.StartsWith('!')
            && int.TryParse(type.Name.AsSpan(1), out var index)
            && (uint)index < (uint)constructed.Length)
        {
            return constructed[index];
        }

        return null;
    }

    /// <summary>
    /// 帧地址实参对应的被引用类型。AAPCS64 里 <c>sp+N</c> 不可能是托管对象，只能是
    /// <c>out/ref T</c>。T 写在构造泛型接收者上（<c>Dictionary&lt;string, ViewBase&gt;</c>），
    /// 不是方法自己的 method_inst：非帧实参若已经是某个实参类型，就把它从剩余表里拿掉，
    /// 剩下唯一的（或按帧实参出现顺序）就是 out 槽。
    /// 2020–6000 的 <c>TryGetValue</c> / <c>TryRemove</c> / <c>TryDequeue</c> 都是这个形状。
    /// </summary>
    private static TypeKey? InferFrameByRefPointee(
        SemanticExpression.Call call,
        int parameterIndex,
        FrameAddressResolver resolver)
    {
        var constructed = ConstructedTypeArguments(call);
        if (constructed.Length == 0)
        {
            return null;
        }

        var unused = constructed.ToList();
        var frameIndices = new List<int>();
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (resolver.TryOffset(call.Arguments[index], out _))
            {
                frameIndices.Add(index);
                continue;
            }

            if (ConcreteArgumentType(call, index) is { } used)
            {
                var match = unused.FindIndex(candidate => TypeKey.SameDefinition(candidate, used));
                if (match >= 0)
                {
                    unused.RemoveAt(match);
                }
            }
        }

        if (unused.Count == 1)
        {
            return unused[0];
        }

        // 形参个数与构造实参个数相同：第 i 个形参对第 i 个 T。
        // `Dictionary<TKey,TValue>.TryGetValue(TKey, out TValue)` 在键的类型还没进
        // 实参 Type 时（`type.Name` 仍是 i64），不能按「第一个剩余 T」把 out 收成 TKey。
        if (constructed.Length == call.Arguments.Length
            && (uint)parameterIndex < (uint)constructed.Length
            && unused.Exists(candidate => TypeKey.SameDefinition(candidate, constructed[parameterIndex])))
        {
            return constructed[parameterIndex];
        }

        // 最后一个实参是帧地址：out/ref 写的是最后一个还没被值实参吃掉的 T（TValue）。
        if (parameterIndex == call.Arguments.Length - 1 && unused.Count > 0)
        {
            return unused[^1];
        }

        var rank = frameIndices.IndexOf(parameterIndex);
        return rank >= 0 && rank < unused.Count ? unused[rank] : null;
    }

    private static ImmutableArray<TypeKey> ConstructedTypeArguments(SemanticExpression.Call call)
    {
        var declaring = call.Method is { DeclaringType.IsConstructed: true }
            ? call.Method.Value.DeclaringType.Arguments
            : [];
        var receiver = ManagedTypeOfReceiver(call.Receiver) is { IsConstructed: true } typed
            ? typed.Arguments
            : ImmutableArray<TypeKey>.Empty;

        // 共享泛型方法的声明类型是 `Dictionary<object, object>`：T 在接收者上
        // （字段 `Dictionary<string, ViewBase>`）。声明侧全是 object / 类型形参时听接收者；值类型实参原样留着的共享形
        // （`Dictionary<Vector3i, object>`）留着的那几位和接收者相同时也听接收者。
        if (receiver.Length > 0 && (declaring.Length == 0 || IsSharedGenericArguments(declaring, receiver)))
        {
            return receiver;
        }

        if (declaring.Length > 0)
        {
            return declaring;
        }

        return call.Method?.GenericArguments is { IsDefaultOrEmpty: false } generic
            ? generic
            : [];
    }

    private static bool IsSharedGenericArguments(ImmutableArray<TypeKey> declaring, ImmutableArray<TypeKey> receiver) =>
        declaring.Length > 0
        && (declaring.All(argument => IsObjectKey(argument) || IsTypeParameter(argument))
            || declaring.Length == receiver.Length
                && declaring.Zip(receiver).All(pair => IsObjectKey(pair.First) || IsTypeParameter(pair.First) || SharedGenericPlaceholders.SameKeptArgument(pair.First, pair.Second)));

    private static TypeKey? ManagedTypeOfReceiver(SemanticExpression? receiver) =>
        receiver?.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: var key } => key,
            TypeConstraint.ManagedByRef { Type: { } key } => key,
            _ => null
        };

    private static TypeKey? ConcreteArgumentType(SemanticExpression.Call call, int index)
    {
        if (!call.ParameterTypes.IsDefaultOrEmpty
            && index < call.ParameterTypes.Length
            && ManagedArrayType.KeyOf(call.ParameterTypes[index]) is { Name.Length: > 0 } declared
            && !IsTypeParameter(declared))
        {
            return declared;
        }

        return call.Arguments[index].Type switch
        {
            TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key } when !IsTypeParameter(key) => key,
            TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } value } when !IsTypeParameter(value) => value,
            _ => null
        };
    }

    private static bool IsAbstractValueBase(TypeKey type) =>
        type.Namespace == "System" && type.Name is "Enum" or "ValueType" or "Object";

    internal static bool IsTypeParameter(TypeKey type) =>
        string.IsNullOrEmpty(type.Assembly)
        && string.IsNullOrEmpty(type.Namespace)
        && (type.Name is "T" or "TResult" or "TKey" or "TValue" or "TSource" or "TElement" or "TStateMachine"
            || type.Name.StartsWith("!", StringComparison.Ordinal)
            || (type.Name.Length <= 2 && type.Name.StartsWith("T", StringComparison.Ordinal)));

    /// <summary>接收者若已带泛型实参（<c>Enumerator&lt;object&gt;</c>），声明类型也带上，布局才按实参算。</summary>
    private static TypeKey WithReceiverArguments(TypeKey declaring, SemanticExpression receiver)
    {
        if (declaring.IsConstructed)
        {
            return declaring;
        }

        return receiver.Type switch
        {
            TypeConstraint.ManagedValue { Type: var typed } when TypeKey.SameDefinition(typed, declaring) && typed.IsConstructed => typed,
            TypeConstraint.ManagedByRef { Type: { } typed } when TypeKey.SameDefinition(typed, declaring) && typed.IsConstructed => typed,
            _ => declaring
        };
    }

    private static void AddCandidate(
        List<Candidate> candidates,
        long offset,
        TypeKey type,
        EvidenceKind kind,
        EvidenceSet evidence,
        IInstanceFieldLookup lookup,
        long? writtenBytes = null,
        bool defines = false,
        bool pointer = false)
    {
        // System.Object 不当槽类型（值类型方法的 this 是装箱形状的假对象；未定型的引用不带信息），
        // 但签名说是 `out object` / `ref object` 时，那一格就是一枚 object 引用（`Dictionary<string, object>.TryGetValue`）。
        // 共享泛型体里 `out TValue`：TValue 这个实例里是引用，那一格就是一枚指针（值类型实参各有自己的方法体，那里 TValue 已代换成具体类型）。
        var sharedParameter = kind == EvidenceKind.ByRefParameter && IsTypeParameter(type);
        if (string.IsNullOrEmpty(type.Name)
            || IsTypeParameter(type) && !sharedParameter
            || IsAbstractValueBase(type) && !(kind == EvidenceKind.ByRefParameter && type is { Namespace: "System", Name: "Object" }))
        {
            return;
        }

        // script.json 那侧的 `Enumerator<object>` 先拆成带实参的键，才能和 metadata 那侧比对、换实参。
        type = PrintedGenericTypeKeys.Normalize(type);

        // 基元按宽度；引用类型（`out Material m` 的槽里放的是一枚指针）或值类型方法的 `this` 指针按指针宽；结构体按 metadata 体积；
        // 值类型性判不出来的不猜。
        long? size = sharedParameter || pointer
            ? 8
            : IsPrimitive(type)
            ? PrimitiveSize(type)
            : lookup.IsValueType(type) switch
            {
                false => 8,
                true => lookup.UnboxedInstanceSize(type),
                null => null
            };
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            Console.Error.WriteLine($"[frame] 候选 @{offset} {type} kind={kind} valueType={lookup.IsValueType(type)} size={size} ptr={pointer}");
        }

        if (size is not > 0)
        {
            return;
        }

        // 寄存器写的宽度小于 metadata 体积：这次访存不是整颗值。
        // sret / by-value 实参以及值类型方法的 `this` 指针仍按槽宽占坑。
        if (!pointer
            && writtenBytes is { } written
            && kind is EvidenceKind.TypedStore or EvidenceKind.TypedLoad
            && lookup.IsValueType(type) == true
            && written < size
            && !CoversLeadingFields(lookup, type, written, size.Value))
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
            {
                Console.Error.WriteLine($"[frame-reject] @{offset} {type} written={written} size={size} kind={kind}");
            }

            return;
        }

        candidates.Add(new Candidate(offset, type, size.Value, kind, evidence, defines, pointer));
    }


    /// <summary>
    /// 写进去的 <c>[0, written)</c> 恰好是这颗值类型**开头几个字段**拼出来的（起点都落在字段边界、
    /// 中间不留空档）：编译器把整颗值按字段逐条写——<c>stp s0, s1</c> 写 x/y、<c>str s2</c> 写 z——
    /// 每条都是 <c>TypedStore</c>，合起来才是整颗 <c>Vector3</c>。只看布局，与字段名 / 类型名 /
    /// Unity 版本无关。对不齐就还是"这次访存不是整颗值"，照旧不认。
    /// </summary>
    private static bool CoversLeadingFields(IInstanceFieldLookup lookup, TypeKey type, long written, long size)
    {
        var at = 0L;
        while (at < written)
        {
            if (lookup.FindInstanceField(type, at, type) is not { } field)
            {
                return false;
            }

            if (FieldStartOf(lookup, type, field.Key.Name, size) != at)
            {
                return false;
            }

            var width = FieldWidth(field.Type, lookup);
            if (width <= 0)
            {
                return false;
            }

            at += width;
        }

        return at == written;
    }

    /// <summary>字段起点：从 0 扫到它的第一段（与 <c>AccessPathResolver.OffsetOf</c> 同一手法）。</summary>
    private static long FieldStartOf(IInstanceFieldLookup lookup, TypeKey type, string name, long size)
    {
        for (long offset = 0; offset < size; offset++)
        {
            if (lookup.FindInstanceField(type, offset, type) is { } binding && binding.Key.Name == name)
            {
                return offset;
            }
        }

        return -1;
    }

    /// <summary>
    /// 两个字段绑定的类型是不是同一颗：引用 / 值类型比类型键，标量比位宽（整数还要比有无符号）。
    /// 只用字段表里能观察到的东西，与类型名 / 脚本 / Unity 版本无关。
    /// </summary>
    private static bool SameFieldType(TypeConstraint left, TypeConstraint right) => (left, right) switch
    {
        (TypeConstraint.ManagedValue { Type: { } l }, TypeConstraint.ManagedValue { Type: { } r }) => SameType(l, r),
        (TypeConstraint.ManagedReference { Type: { } l }, TypeConstraint.ManagedReference { Type: { } r }) => SameType(l, r),
        (TypeConstraint.Float { Width: var l }, TypeConstraint.Float { Width: var r }) => l == r,
        (TypeConstraint.Integer { Width: var l, Signedness: var ls },
         TypeConstraint.Integer { Width: var r, Signedness: var rs }) => l == r && ls == rs,
        (TypeConstraint.NativePointer, TypeConstraint.NativePointer) => true,
        _ => false
    };

    /// <summary>
    /// <paramref name="narrow"/> 的字段表是不是 <paramref name="wide"/> 的"前缀"：从偏移 0 起逐个字段
    /// 比名字 + 类型，直到铺满窄类型的体积为止。任一处对不上、或字段表缺失，都返回 <c>false</c>
    /// （保守：说不清就仍按竞争处理，整组放弃）。
    /// </summary>
    private static bool IsLayoutPrefix(Candidate narrow, Candidate wide, IInstanceFieldLookup lookup)
    {
        var at = 0L;
        while (at < narrow.Size)
        {
            if (lookup.FindInstanceField(narrow.Type, at) is not { } inner
                || lookup.FindInstanceField(wide.Type, at) is not { } outer
                || inner.Key.Name != outer.Key.Name
                || !SameFieldType(inner.Type, outer.Type))
            {
                return false;
            }

            var width = FieldWidth(inner.Type, lookup);
            if (width <= 0 || at + width > narrow.Size)
            {
                return false;
            }

            at += width;
        }

        return at == narrow.Size;
    }

    /// <summary>字段在帧上占几字节：值类型按未装箱体积，引用 / 指针按指针宽，其余按位宽。</summary>
    private static long FieldWidth(TypeConstraint type, IInstanceFieldLookup lookup) => type switch
    {
        TypeConstraint.ManagedValue { Type: { } key } =>
            lookup.UnboxedInstanceSize(key) is { } size and > 0 ? size : 0,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        TypeConstraint.Integer { Width: var width } => width / 8,
        TypeConstraint.Float { Width: var width } => width / 8,
        _ => 0
    };

    // ------------------------------------------------------------------ 槽划分

    private static List<(long Start, List<Candidate> Strong)> AbandonedSlots(
        List<Candidate> candidates,
        IInstanceFieldLookup lookup)
    {
        var abandoned = new List<(long Start, List<Candidate> Strong)>();
        foreach (var rawGroup in candidates.GroupBy(candidate => candidate.Start))
        {
            var group = RefineSharedArgumentsWithin(rawGroup.ToList(), lookup);
            var best = group.OrderByDescending(candidate => (int)candidate.Kind).ThenByDescending(candidate => candidate.Size).First();
            var rivals = RivalsOf(group, best, lookup);
            if (!rivals.Any(rival => (int)rival.Kind >= (int)best.Kind))
            {
                continue;
            }

            var strong = group.Where(candidate => (int)candidate.Kind >= (int)best.Kind).ToList();
            if (strong.All(candidate => candidate.Kind == EvidenceKind.StructureReturn) || IsReusedReferenceWord(strong, lookup))
            {
                continue;
            }

            abandoned.Add((rawGroup.Key, strong));
        }

        return abandoned;
    }

    private static Candidate[] RivalsOf(List<Candidate> group, Candidate best, IInstanceFieldLookup lookup)
    {
        var rivals = group.Where(candidate => !SameType(candidate.Type, best.Type)).ToArray();
        if (lookup.IsValueType(best.Type) == true)
        {
            rivals = rivals
                .Where(rival => !(rival.Size < best.Size
                    && !(rival.Kind == EvidenceKind.StructureReturn && best.Kind == EvidenceKind.StructureReturn)
                    && IsFieldAt(best, rival, lookup)))
                .ToArray();
            rivals = rivals
                .Where(rival => !(lookup.IsValueType(rival.Type) == true
                    && rival.Size < best.Size
                    && IsLayoutPrefix(rival, best, lookup)))
                .ToArray();
        }

        return rivals;
    }

    private static List<Slot> BuildSlots(
        List<Candidate> candidates,
        IInstanceFieldLookup lookup,
        SemanticMethod method)
    {
        var chosen = new List<Candidate>();
        var versionedGroups = new List<List<Candidate>>();
        var referenceReuseGroups = new List<List<Candidate>>();
        foreach (var rawGroup in candidates.GroupBy(candidate => candidate.Start).OrderBy(group => group.Key))
        {
            // 同一起点上，共享形 `Enumerator<object>` 与带具体实参的 `Enumerator<ItemTileSlot>`（来自 sret / 拷贝）是同一个类型：
            // 用具体实参替掉 object。
            var group = RefineSharedArgumentsWithin(rawGroup.ToList(), lookup);
            var best = group.OrderByDescending(candidate => (int)candidate.Kind).ThenByDescending(candidate => candidate.Size).First();
            // 结构体在栈上逐字段拼好再整颗读走：开头那次写只是它的首字段，整颗的读才说明这一段是什么。
            if (group
                    .Where(candidate => candidate.Kind == EvidenceKind.TypedLoad
                        && candidate.Size > best.Size
                        && !IsPrimitive(candidate.Type)
                        && lookup.IsValueType(candidate.Type) == true
                        && IsFieldAt(candidate, best, lookup))
                    .MaxBy(candidate => candidate.Size) is { } wholeRead)
            {
                // 同起点上比它窄、又正好是它字段的那些也就不是对手了。
                group = [.. group.Where(candidate => SameType(candidate.Type, wholeRead.Type)
                    || candidate.Size >= wholeRead.Size
                    || !IsFieldAt(wholeRead, candidate, lookup))];
                best = wholeRead;
            }

            var rivals = group.Where(candidate => !SameType(candidate.Type, best.Type)).ToArray();
            // 同一起点上"整颗值类型"与"落在它区间里的标量"不是竞争关系：那些标量就是它的 lane。
            // `v = Vector3.zero; v.z = …;` 里 `.x/.y/.z` 三颗 Single 与整颗 Vector3 盖在同一段上，
            // 而竞争规则要求"同起点、同强度、不同类型"整组放弃 ⇒ 这段暂存**一颗槽都建不出来**，
            // 写和读全落成 store.unknown / load.unknown（`Track::TrackToWorldDeform` 的两条残留就是它）。
            // 判据只用到"体积包含 + 字段表在相对位移上恰好有同型字段"，与脚本、类型名、Unity 版本无关；
            // "版本化 sret 里的 float/double 车道是字段、不是另一颗独立槽"这条本来就在下面那一趟里，
            // 这里只是让它对普通值类型局部也成立。
            if (lookup.IsValueType(best.Type) == true)
            {
                rivals = rivals
                    .Where(rival => !(rival.Size < best.Size
                        && !(rival.Kind == EvidenceKind.StructureReturn && best.Kind == EvidenceKind.StructureReturn)
                        && IsFieldAt(best, rival, lookup)))
                    .ToArray();
            }

            // 同一起点上，**窄值类型是宽值类型的"前缀视图"**时也不是竞争：窄类型从偏移 0 起每个字段
            // （名字 + 类型 + 偏移）都能在宽类型上原样对上（`Vector2{x@0,y@4}` 对 `Vector3{x@0,y@4,z@8}`），
            // 说明是同一段存储的两种读法。与上面"标量是它的 lane"同一条思路，只是把"字段"放宽到
            // "前缀字段表"；判据仍然只用字段表，与类型名 / 脚本 / Unity 版本无关。
            // 两边都是调用整颗写进来的（sret / out 缓冲）时不是两种读法，是先后两颗值：照常竞争，交给按调用分版本
            // （g2 TMPro CameraController.LateUpdate：同一格先装 get_position 的 Vector3、后装 get_rotation 的 Quaternion）。
            // 两边都是整颗定义（sret / .ctor / out / 整颗写）时不是两种读法，而是栈着色复用的先后两颗不同值类型
            // （如同一格先装 Vector3、后装 Vector2）：照常竞争，交给按定义分版本。
            if (lookup.IsValueType(best.Type) == true)
            {
                rivals = rivals
                    .Where(rival => !(lookup.IsValueType(rival.Type) == true
                        && rival.Size < best.Size
                        && IsLayoutPrefix(rival, best, lookup)
                        && !(rival.Defines && best.Defines)))
                    .ToArray();
            }

            // 同一起点、同等强度却是不同类型：弱证据与强证据不一致时听强证据；强证据之间不一致，只有一种情形能解释——
            // 全都是结构体返回值的缓冲，编译器把同一段栈先后借给了不同调用的返回值。那就按调用分版本，其余的不猜。
            // 值类型的 .ctor 也是一次整颗定义：同一段栈先后借给 `new ValueTuple<int, T[]>(…)` 和 sret 的 UniTask<T>，是两颗值，不能只听 sret
            // （g bdg AdsRewardDialog.UpdateView：元组的 Item1、Item2 写成了 uniTask.source、uniTask.result）。它其实是 best 的外层结构体时不算：best 只是写了它的首字段。
            bool Redefines(Candidate rival) =>
                rival.Defines && !IsFieldAt(rival, best, lookup) && !IsLayoutPrefix(best, rival, lookup);
            if (rivals.Any(rival => (int)rival.Kind >= (int)best.Kind || Redefines(rival)))
            {
                var redefining = rivals.Where(Redefines).ToHashSet();
                var strong = group.Where(candidate => (int)candidate.Kind >= (int)best.Kind || redefining.Contains(candidate)).ToList();
                if (strong.All(candidate => candidate.Kind == EvidenceKind.StructureReturn || candidate.Defines))
                {
                    versionedGroups.Add(strong);
                }
                else if (IsReusedReferenceWord(strong, lookup))
                {
                    // 同一个 8 字节字先后溅过不同的托管引用（贴图、List、Object）。
                    // 不是值类型字段，也不是整数循环下标。每种类型一颗局部，按写入切换。
                    referenceReuseGroups.Add(strong);
                }
                else if (TraceConflicts)
                {
                    // 同一格先后装过不同类型、又不是 sret 缓冲：整组放弃，这一段的读写全留成裸访存。
                    Console.Error.WriteLine(
                        $"[frame-conflict] {method.Method} @{rawGroup.Key} "
                        + string.Join(" | ", strong.Select(candidate => $"{candidate.Type.Name}/{candidate.Kind}/{candidate.Size}").Distinct()));
                }

                continue;
            }

            chosen.Add(best);
        }

        // 重叠：里面那颗是外面那颗的字段就并进外层；否则留强的那个。
        var slots = new List<Candidate>();
        foreach (var candidate in chosen.OrderBy(candidate => candidate.Start).ThenByDescending(candidate => candidate.Size))
        {
            var outer = slots.FirstOrDefault(existing => Overlaps(existing, candidate));
            if (outer is null)
            {
                slots.Add(candidate);
                continue;
            }

            if (candidate.Start >= outer.Start && candidate.Start + candidate.Size <= outer.Start + outer.Size)
            {
                if (IsFieldAt(outer, candidate, lookup))
                {
                    continue;
                }
            }

            // 重叠竞争里"写"和"读"仍然等价：内层落在外层区间里时，它是外层那颗值的一部分
            // （`Settings` 槽里偏移 8 上那 4 字节的 float 写就是它的字段，不是另一颗槽），
            // 只有调用侧给的类型证据（sret / byref / 值类型 this / 按值实参）才算更强。
            // "写比读强一档"只用在**同起点**的候选竞争上（那里决定的是"这一格是什么槽"）。
            if (CompetitionStrength(candidate.Kind) > CompetitionStrength(outer.Kind))
            {
                slots.Remove(outer);
                slots.Add(candidate);
            }
        }

        var nextId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var result = new List<Slot>();
        foreach (var candidate in slots.OrderBy(candidate => candidate.Start))
        {
            // 基元与引用类型（含值类型方法的 this 指针）的槽都是"一格就是整个值"：整宽读写直接成局部；结构体槽按字段解。
            var primitive = !candidate.Pointer && IsPrimitive(candidate.Type);
            var reference = candidate.Pointer || (!primitive && lookup.IsValueType(candidate.Type) == false);
            var type = primitive
                ? PrimitiveConstraint(candidate.Type, candidate.Evidence)
                : reference
                    ? new TypeConstraint.ManagedReference(candidate.Type, candidate.Evidence)
                    : new TypeConstraint.ManagedValue(candidate.Type, candidate.Evidence);
            var local = new SemanticExpression.Local(nextId++, null, type, FrameEvidence(candidate.Evidence));
            result.Add(new Slot(candidate.Start, candidate.Size, candidate.Type, local, primitive || reference));
        }

        // 复用的 sret 缓冲：每种返回类型一颗值类型局部。与某个定型的槽重叠时说不清谁是谁，整组放弃。
        foreach (var group in versionedGroups)
        {
            var versions = new List<Candidate>();
            foreach (var candidate in group)
            {
                if (!versions.Exists(existing => SameType(existing.Type, candidate.Type)))
                {
                    versions.Add(candidate);
                }
            }

            if (versions.Exists(version => IsPrimitive(version.Type) || lookup.IsValueType(version.Type) != true))
            {
                continue;
            }

            // 版本化 sret 里的 float/double 车道是字段，不是另一颗独立槽；留着会和缓冲重叠，整组被放弃。
            var overlapping = result
                .Where(existing => !existing.Versioned && versions.Exists(version => Overlaps(existing, version)))
                .ToList();
            if (overlapping.Exists(existing => !CanYieldToVersioned(existing, versions, lookup)))
            {
                continue;
            }

            foreach (var existing in overlapping)
            {
                result.Remove(existing);
            }

            foreach (var version in versions)
            {
                var local = new SemanticExpression.Local(nextId++, null, new TypeConstraint.ManagedValue(version.Type, version.Evidence), FrameEvidence(version.Evidence));
                result.Add(new Slot(
                    version.Start,
                    version.Size,
                    version.Type,
                    local,
                    IsScalar: false,
                    Versioned: true));
            }
        }

        foreach (var group in referenceReuseGroups)
        {
            var versions = new List<Candidate>();
            foreach (var candidate in group)
            {
                if (!versions.Exists(existing => SameType(existing.Type, candidate.Type)))
                {
                    versions.Add(candidate);
                }
            }

            if (result.Exists(existing => versions.Exists(version => Overlaps(existing, version))))
            {
                continue;
            }

            foreach (var version in versions)
            {
                var local = new SemanticExpression.Local(
                    nextId++,
                    null,
                    new TypeConstraint.ManagedReference(version.Type, version.Evidence),
                    FrameEvidence(version.Evidence));
                result.Add(new Slot(version.Start, version.Size, version.Type, local, IsScalar: true, Versioned: true));
            }
        }

        return result;
    }

    /// <summary>
    /// 同一起点上互相矛盾的强证据全是 8 字节托管引用。编译器复用这一格溅写，
    /// 不是一颗结构体，也不是 4 字节整数下标。
    /// </summary>
    private static bool IsReusedReferenceWord(List<Candidate> strong, IInstanceFieldLookup lookup)
    {
        if (strong.Count < 2 || strong.Exists(candidate => candidate.Size != 8 || IsPrimitive(candidate.Type)))
        {
            return false;
        }

        return strong.All(candidate => lookup.IsValueType(candidate.Type) == false)
            && strong.Select(candidate => candidate.Type).Distinct().Count() > 1;
    }

    private static bool Overlaps(Slot slot, Candidate candidate) =>
        slot.Start < candidate.Start + candidate.Size && candidate.Start < slot.End;

    /// <summary>
    /// 落在复用 sret 缓冲里的标量槽让给缓冲的各版本：那是版本的字段，或缓冲搬走之后借来的别的写。
    /// 枚举同样是一颗标量（metadata 里只有 <c>value__</c>）：枚举 ToString 的 Il2CppFakeBox 把值写在 sret 临时格的 +16 处，
    /// 当成一颗枚举槽就把整组版本挡掉，foreach 的枚举器退成裸访存（CrashReportManager.SelectCrashReporter）。
    /// </summary>
    private static bool CanYieldToVersioned(Slot existing, List<Candidate> versions, IInstanceFieldLookup lookup) =>
        (existing.IsScalar || lookup.FindInstanceFieldByName(existing.Type, "value__") is not null)
        && versions.Exists(version =>
            existing.Start >= version.Start && existing.End <= version.Start + version.Size);

    private static List<Candidate> RefineSharedArgumentsWithin(List<Candidate> group, IInstanceFieldLookup? lookup)
    {
        var concrete = group
            .Where(candidate => candidate.Type.IsConstructed && !IsSharedForm(candidate.Type, lookup))
            .ToArray();
        if (concrete.Length == 0)
        {
            return group;
        }

        // 同一段 sret 缓冲先后装了几次调用的结果，有一次停在共享形（内层 foreach 遍历外层元素上的字段，接收者还没定型）：
        // 那是另一颗值，不是这个具体实例的共享写法。照常按调用分版本，同起点上别的共享形证据也说不清归哪一版，都不补。
        if (concrete.Any(candidate => candidate.Kind == EvidenceKind.StructureReturn)
            && group.Exists(candidate => candidate.Kind == EvidenceKind.StructureReturn && IsSharedForm(candidate.Type, lookup)))
        {
            return group;
        }

        return group.Select(candidate =>
        {
            if (!IsSharedForm(candidate.Type, lookup))
            {
                return candidate;
            }

            var sibling = concrete.FirstOrDefault(other =>
                TypeKey.SameDefinition(other.Type, candidate.Type) && Concretizes(other.Type.Arguments, candidate.Type, lookup));
            // 连键的拼法也用 sibling 的（metadata 一侧带反引号 arity），两个槽的类型才完全一致。
            return sibling is null ? candidate : candidate with { Type = sibling.Type };
        }).ToList();
    }

    /// <summary>
    /// 共享泛型代码里顶替真实类型实参的占位：引用类型共享成 <c>object</c>，枚举按底层整数共享成 il2cpp 的
    /// <c>System.Int32Enum</c> 一族（vm/Runtime.cpp 的 <c>*_shared_enum</c>）。它们只说明"这段代码是共用的"，
    /// 不是槽里真正的类型。
    /// </summary>
    private static bool IsObjectKey(TypeKey key) =>
        (string.IsNullOrEmpty(key.Namespace) || key.Namespace == "System")
        && key.Name is "Object" or "SByteEnum" or "Int16Enum" or "Int32Enum" or "Int64Enum"
            or "ByteEnum" or "UInt16Enum" or "UInt32Enum" or "UInt64Enum";

    private static bool Overlaps(Candidate left, Candidate right) =>
        left.Start < right.Start + right.Size && right.Start < left.Start + left.Size;

    private static bool IsFieldAt(Candidate outer, Candidate inner, IInstanceFieldLookup lookup)
    {
        var relative = inner.Start - outer.Start;
        if (lookup.FindInstanceField(outer.Type, relative) is { } field)
        {
            if (field.Type is TypeConstraint.ManagedValue { Type: var fieldType })
            {
                return SameType(fieldType, inner.Type);
            }

            // 引用字段里放的只能是引用（字段声明成基类、写进来的是子类都算）；整数字段按宽度算，有无符号说明不了什么。
            return field.Type switch
            {
                TypeConstraint.ManagedReference => lookup.IsValueType(inner.Type) == false && !IsPrimitive(inner.Type),
                TypeConstraint.Integer { Width: var bits } => IsPrimitive(inner.Type) && !IsFloatType(inner.Type) && inner.Size == Math.Max(bits / 8, 1),
                _ => TryFloatPrimitive(field.Type, out var floatField) && SameType(floatField, inner.Type)
            };
        }

        return lookup.FindEnclosingValueField(outer.Type, relative, out _) is not null;
    }

    private static bool IsFloatType(TypeKey type) =>
        type is { Namespace: "System", Name: "Single" or "Double" };

    /// <summary>
    /// 同一个类型：打印形（<c>Nullable&lt;int&gt;</c>，实参写在名字里）先拆成带实参的键，实参逐个按同一条比（不比程序集：
    /// <c>int</c> 拆出来是 mscorlib 的，metadata 一侧是 System.Private.CoreLib 的）。以前打印形与带实参的键对不上，
    /// GlbBuilder 构造 GltfMeshDef 时 int? 槽上那次整颗写认不成这颗值，成对写的 List 那一路随之丢了，拼成 `int_.HasValue ? (int?)list : default`（错码）。
    /// </summary>
    private static bool SameType(TypeKey left, TypeKey right)
    {
        var normalizedLeft = PrintedGenericTypeKeys.Normalize(left);
        var normalizedRight = PrintedGenericTypeKeys.Normalize(right);
        return TypeKey.SameDefinition(normalizedLeft, normalizedRight)
            && (normalizedLeft.Arguments.Length == 0
                || normalizedRight.Arguments.Length == 0
                || normalizedLeft.Arguments.Length == normalizedRight.Arguments.Length
                    && normalizedLeft.Arguments.Zip(normalizedRight.Arguments).All(pair => SameArgument(pair.First, pair.Second)));
    }

    /// <summary>
    /// 实参位：转储打印形的实参只有短名（<c>Nullable&lt;DateTime&gt;</c> 拆出来的是 <c>("", "", "DateTime")</c>），metadata 一侧是全名，按名字认
    /// （<see cref="SharedGenericPlaceholders.SameKeptArgument"/>，哪一侧是短名都行）。以前就地构造折出来的 <c>new Nullable(…)</c>（类型取自转储的方法名）
    /// 与读写同一格的 <c>Nullable`1&lt;DateTime&gt;</c> 判成两种类型，整格放弃（Newtonsoft JsonReader.ReadAsDateTime 返回值那一格只剩 hasValue）。
    /// </summary>
    private static bool SameArgument(TypeKey left, TypeKey right) =>
        SameType(left, right)
        || SharedGenericPlaceholders.SameKeptArgument(left, right)
        || SharedGenericPlaceholders.SameKeptArgument(right, left);

    // ------------------------------------------------------------------ 访存形状

    private static bool TryStoreAccess(
        SemanticStatement.StoreIntrinsic store,
        FrameAddressResolver resolver,
        out long offset,
        out ImmutableArray<SemanticExpression> values) =>
        TryStoreAccess(store, resolver, out offset, out values, out _);

    /// <summary>
    /// 帧上被整块读走的区间（q 寄存器：16 字节以上的读，宽度按指令）和所有非占位写（逐路，宽度按指令）。一段字节落在某次整块读里、
    /// 那次读又带走了不属于这段的非占位写时，这段是一颗更大的值的一部分（栈上逐字段拼好的结构体被整块拷走），不是独立的标量变量。
    /// 整块读里只有这一段有数据（float 溢出后按 q 寄存器写、读回，其余 lane 是残值）不算：「别的数据」是起点在这段之外的写。
    /// </summary>
    private sealed record FrameBlockMoves(List<(long Start, long End)> Reads, List<(long Start, long End)> Writes)
    {
        public bool CarriesOtherData(long start, long end) =>
            Reads.Any(read => read.Start < end && start < read.End
                && Writes.Any(write => write.Start < read.End && read.Start < write.End && (write.Start < start || write.Start >= end)));

        public static FrameBlockMoves Collect(SemanticMethod method, FrameAddressResolver resolver)
        {
            var reads = new List<(long Start, long End)>();
            var writes = new List<(long Start, long End)>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && TryStoreAccess(store, resolver, out var storeOffset, out var values)
                    && values.Length > 0)
                {
                    var laneBytes = store.AccessWidth > 0 ? store.AccessWidth / values.Length : 0;
                    var cursor = storeOffset;
                    foreach (var value in values)
                    {
                        var bytes = laneBytes > 0 ? laneBytes : StoredWidth(store, value);
                        if (value is not (SemanticExpression.Unknown or SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0f or 0d }))
                        {
                            writes.Add((cursor, cursor + bytes));
                        }

                        cursor += bytes;
                    }
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                        && TryLoadAccess(load, resolver, out var loadOffset, out var width)
                        && width >= 16)
                    {
                        reads.Add((loadOffset, loadOffset + width));
                    }
                }
            }

            return new FrameBlockMoves(reads, writes);
        }
    }

    /// <summary>
    /// <paramref name="onFrameRoot"/> 表示地址**直接**落在本方法帧上（<c>sp+N</c>，或一个等于
    /// <c>sp</c> 的局部）。`add x0, sp, #0x100` 这种算出别的方法栈指针的地址也算"解析得出偏移"，
    /// 但它指的是**被调方**的帧：把它当本帧的槽会污染帧表（实测 `AsteroidBelt::OnDrawGizmos`
    /// 里按值实参暂存区被算成 +64，四条无关的 `load` 被记成一次 64 字节搬运）。
    /// </summary>
    private static bool TryStoreAccess(
        SemanticStatement.StoreIntrinsic store,
        FrameAddressResolver resolver,
        out long offset,
        out ImmutableArray<SemanticExpression> values,
        out bool onFrameRoot)
    {
        offset = 0;
        values = default;
        onFrameRoot = false;
        if (store.Name is not ("store.unknown" or "store.compound") || store.Arguments.Length < 2)
        {
            return false;
        }

        // 位移为 0 时降层不带偏移实参：`store.unknown(v, addr)`。帧地址不会是常量，所以末参是常量（含纯常量位移式如 `0 << 3`）就是偏移。
        if (SemanticConstants.TryConstantInt64(store.Arguments[^1], out var displacement))
        {
            if (store.Arguments.Length < 3 || !resolver.TryOffset(store.Arguments[^2], out var basis))
            {
                return false;
            }

            offset = basis + displacement;
            values = store.Arguments[..^2];
            onFrameRoot = resolver.OnFrameRoot(store.Arguments[^2], basis);
            return true;
        }

        if (!resolver.TryOffset(store.Arguments[^1], out var plainBasis))
        {
            return false;
        }

        offset = plainBasis;
        values = store.Arguments[..^1];
        onFrameRoot = resolver.OnFrameRoot(store.Arguments[^1], plainBasis);
        return true;
    }

    /// <summary>
    /// 成对写的第二路以后从 +一路宽 起写，不可能是从这次写的起点开始的整颗值；挂在那里的全浮点值类型是 HFA 首 lane 寄存器按约定代表的整颗值
    /// （<c>fdiv s0, s14, s8; fmul s3, s0, s13; stp s0', s3, [sp, #0x68]</c>：HFA 打包把 s0 那颗定成 Vector3，乘积跟着成了 Vector3），
    /// 在帧上只是一路宽的首字段。先换成首字段的读，后面才按一路一格的浮点建槽、改写。以前这一路被当成从写起点开始的整颗 Vector3，
    /// 首路的真值当残值盖掉（sa VehicleDamage.DamageApplication：y 分量丢了，读回时 x、y 对调，错码）。
    /// </summary>
    private static SemanticMethod? TrailingHfaLanes(SemanticMethod method, FrameAddressResolver resolver, IInstanceFieldLookup lookup)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is not SemanticStatement.StoreIntrinsic { Name: "store.compound", AccessWidth: > 0 } store
                    || !TryStoreAccess(store, resolver, out _, out var values)
                    || values.Length < 2
                    || store.AccessWidth % values.Length != 0
                    || !(store.AccessWidth / values.Length is (4 or 8) and var laneBytes))
                {
                    continue;
                }

                var arguments = store.Arguments;
                for (var lane = 1; lane < values.Length; lane++)
                {
                    if (values[lane].Type is TypeConstraint.ManagedValue { Type: { } owner }
                        && lookup.ValueTypeInstanceFields(owner) is { Length: > 0 } fields
                        && fields.All(field => field.Type is TypeConstraint.Float { Width: var bits } && bits == laneBytes * 8)
                        && fields.MinBy(field => field.Offset) is { } first)
                    {
                        arguments = arguments.SetItem(lane, new SemanticExpression.Field(first.Key, values[lane], false, first.Type, values[lane].Evidence));
                    }
                }

                if (arguments != store.Arguments)
                {
                    statements = statements.SetItem(index, store with { Arguments = arguments });
                    rewritten[block.Id] = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
                }
            }
        }

        return rewritten.Count == 0
            ? null
            : AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
    }

    private static bool TryLoadAccess(
        SemanticExpression.RuntimeIntrinsic load,
        FrameAddressResolver resolver,
        out long offset,
        out int width)
    {
        offset = 0;
        // 宽度取自指令（降层记下的访问宽度）；没有时才按类型估。
        width = load.AccessWidth > 0
            ? load.AccessWidth
            : load.Name == "load.compound" ? 16 : Math.Max(1, TypeByteWidth(load.Type));
        if (load.Arguments.Length is < 1 or > 2 || !resolver.TryOffset(load.Arguments[0], out var basis))
        {
            return false;
        }

        var displacement = 0L;
        if (load.Arguments.Length == 2 && !SemanticConstants.TryConstantInt64(load.Arguments[1], out displacement))
        {
            return false;
        }

        offset = basis + displacement;
        return true;
    }

    /// <summary>
    /// 一个被存的值占几个字节。<c>store.compound</c> 只表示"成对 / 宽存储"：<c>stp xzr, xzr</c> 是两个 8 字节，
    /// <c>stp q0, q1</c> 是两个 16 字节——看值的类型宽度，类型不明的宽存储才按 16 算。
    /// </summary>
    private static HashSet<long> VectorStoredStarts(SemanticMethod method, FrameAddressResolver resolver, List<Slot> slots)
    {
        var sizes = new Dictionary<long, long>();
        foreach (var slot in slots.Where(slot => slot.IsScalar && IsFloatPrimitive(slot.Type)))
        {
            sizes.TryAdd(slot.Start, slot.Size);
        }

        var starts = new HashSet<long>();
        if (sizes.Count == 0)
        {
            return starts;
        }

        foreach (var store in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.StoreIntrinsic>())
        {
            if (TryStoreAccess(store, resolver, out var offset, out var values)
                && sizes.TryGetValue(offset, out var size)
                && values is [var value]
                && value.Type is not TypeConstraint.Float { Width: 32 or 64 }
                && !IsZeroPlaceholder(value)
                && StoredWidth(store, value) > size)
            {
                starts.Add(offset);
            }
        }

        return starts;
    }

    /// <summary>
    /// 标量浮点槽的起点上存在比槽宽的读（如 8B/16B <c>load.compound</c>），且有任意消费者经
    /// <c>load.compound_part(..., lane &gt; 0)</c> 读取高位车道：说明这段帧内存承载的是多车道打包值
    /// （如 2×f32 向量），不是单颗标量 float 的宽读残值，不能把它的宽写/宽读折叠成单颗 f32 槽。
    /// </summary>
    private static HashSet<long> MultiLaneLoadedStarts(SemanticMethod method, FrameAddressResolver resolver, List<Slot> slots)
    {
        var sizes = new Dictionary<long, long>();
        foreach (var slot in slots.Where(slot => slot.IsScalar && IsFloatPrimitive(slot.Type)))
        {
            sizes.TryAdd(slot.Start, slot.Size);
        }

        var starts = new HashSet<long>();
        if (sizes.Count == 0)
        {
            return starts;
        }

        var multiLaneHolders = new HashSet<int>();
        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var source, var laneExpr, ..]
                }
                && SemanticConstants.TryInt64(laneExpr, out var lane)
                && lane > 0)
            {
                if (source is SemanticExpression.Local holder)
                {
                    multiLaneHolders.Add(holder.Id);
                }
                else if (source is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } inlineLoad
                    && TryLoadAccess(inlineLoad, resolver, out var inlineOffset, out var inlineWidth)
                    && sizes.TryGetValue(inlineOffset, out var inlineSize)
                    && inlineWidth > inlineSize)
                {
                    starts.Add(inlineOffset);
                }
            }
        }

        if (multiLaneHolders.Count == 0)
        {
            return starts;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } load
                }
                && multiLaneHolders.Contains(target.Id)
                && TryLoadAccess(load, resolver, out var offset, out var width)
                && sizes.TryGetValue(offset, out var size)
                && width > size)
            {
                starts.Add(offset);
            }
        }

        return starts;
    }

    /// <summary>
    /// 一条写落下的字节数：指令记了宽度就按它（`stp` 记两路的总宽；值类型构造写回帧格的那条整颗写记的是实例体积，
    /// 24 字节的 Nullable&lt;DateTimeOffset&gt; 不是一颗 q 的 16），否则按各路的值算。
    /// </summary>
    private static long WrittenWidth(SemanticStatement.StoreIntrinsic store, IReadOnlyList<SemanticExpression> values) =>
        store.AccessWidth > 0 ? store.AccessWidth : values.Sum(value => StoredWidth(store, value));

    private static long StoredWidth(SemanticStatement.StoreIntrinsic store, SemanticExpression value)
    {
        var typeWidth = value.Type switch
        {
            TypeConstraint.Integer { Width: var bits } when bits > 0 => Math.Max(1, bits / 8),
            TypeConstraint.Float { Width: var bits } when bits > 0 => bits / 8,
            _ => 0L
        };
        // 单路存储的 AccessWidth 是 ARM64 指令物理写宽（strb=1 / strh=2 / str w=4 / str x=8 / str q=16）：
        // 把 64 位寄存器截成 4 字节写进栈槽（如 `str w8, [sp]` 装箱 `(int)length`）绝不可能写满 8 字节，
        // 必须取指令写宽与值类型宽的较小值，避免半槽截断写被误认成 8 字节整槽拷贝吞掉相邻局部。
        if (store is { Name: "store.unknown", AccessWidth: > 0 })
        {
            return typeWidth > 0 ? Math.Min(store.AccessWidth, typeWidth) : store.AccessWidth;
        }

        return typeWidth > 0 ? typeWidth : store.Name == "store.compound" ? 16 : 8;
    }

    private static int TypeByteWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: var bits } => bits / 8,
        TypeConstraint.Integer { Width: var bits } => Math.Max(1, bits / 8),
        TypeConstraint.Enum { Underlying.Width: var bits } => Math.Max(1, bits / 8),
        _ => 8
    };

    private static TypeKey? ValueTypeKeyOf(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } key } && !IsVoid(key) ? key : null;

    /// <summary>
    /// 成对 <c>stp</c> 经常把整颗值类型 / 托管引用和它的第一字段或 ABI 占位写在一起。
    /// 只认单值会丢掉这条最强的整颗写入证据。两路都是 float 时不猜 Single——
    /// 那是更大 HFA 的两条车道。
    /// </summary>
    /// <param name="lane">定了型的那颗值在第几路。</param>
    private static bool TryTypedStoreValue(
        ImmutableArray<SemanticExpression> values,
        out TypeKey stored,
        out int lane)
    {
        TypeKey? valueType = null;
        TypeKey? reference = null;
        TypeKey? floating = null;
        var (valueLane, referenceLane) = (0, 0);
        lane = 0;
        for (var index = 0; index < values.Length; index++)
        {
            var item = values[index];
            // 零占位不提供类型证据：常量 0 能写进任何标量槽（`stp xzr, x0` 的第一路就是这样）。
            // 按它的"类型"造候选，会在同一格上跟真正的值类型 / 引用候选抢，把整组顶掉
            // （实测：`store.compound(0, <引用>, sp)` 与 `store.compound(0, 0, sp)` 两族因此建不出槽）。
            if (IsZeroPlaceholder(item))
            {
                continue;
            }

            if (!TryFrameSlotType(item.Type, out var key))
            {
                continue;
            }

            if (IsFloatPrimitive(key))
            {
                floating ??= key;
                continue;
            }

            if (item.Type is TypeConstraint.ManagedValue)
            {
                valueType = key;
                valueLane = index;
            }
            else if (reference is null)
            {
                reference = key;
                referenceLane = index;
            }
        }

        if (valueType is { } chosenValue)
        {
            stored = chosenValue;
            lane = valueLane;
            return true;
        }

        if (reference is { } chosenReference)
        {
            stored = chosenReference;
            lane = referenceLane;
            return true;
        }

        if (values.Length == 1 && floating is { } chosenFloat)
        {
            stored = chosenFloat;
            return true;
        }

        stored = default;
        return false;
    }

    private static bool WritesWholeSlot(ImmutableArray<SemanticExpression> values, TypeKey slotType)
    {
        foreach (var value in values)
        {
            switch (value.Type)
            {
                case TypeConstraint.ManagedValue { Type: var valueType } when SameType(valueType, slotType):
                    return true;
                case TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } referenceType }
                    when SameType(referenceType, slotType):
                    return true;
            }
        }

        return false;
    }

    private static bool TryWholeStoredValue(
        ImmutableArray<SemanticExpression> values,
        Slot slot,
        out SemanticExpression whole)
    {
        whole = null!;
        SemanticExpression? found = null;
        foreach (var value in values)
        {
            if (value.Type is TypeConstraint.ManagedValue { Type: var valueType }
                && SameType(valueType, slot.Type))
            {
                found = value;
                break;
            }

            if (slot.IsScalar
                && value.Type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } reference }
                && SameType(reference, slot.Type))
            {
                found = value;
                break;
            }

            if (slot.IsScalar
                && IsFloatPrimitive(slot.Type)
                && TryFloatPrimitive(value.Type, out var floating)
                && SameType(floating, slot.Type))
            {
                found = value;
                break;
            }
        }

        if (found is null || !OtherLanesAreLeftover(values, found))
        {
            return false;
        }

        whole = found;
        return true;
    }

    private static bool OtherLanesAreLeftover(
        ImmutableArray<SemanticExpression> values,
        SemanticExpression whole)
    {
        foreach (var value in values)
        {
            if (SameStoredValue(value, whole) || IsAbiLeftoverLane(value, whole))
            {
                continue;
            }

            return false;
        }

        return true;
    }

    private static bool SameStoredValue(SemanticExpression left, SemanticExpression right) =>
        ReferenceEquals(left, right)
        || left is SemanticExpression.Local first
            && right is SemanticExpression.Local second
            && first.Id == second.Id;

    /// <summary>
    /// AAPCS64 成对写的另一路：零占位、整颗值的字段，或旁边还活着的标量 / 引用。
    /// 两颗同类型的值类型不按 leftover 收——那是两次独立写入。
    /// </summary>
    private static bool IsAbiLeftoverLane(SemanticExpression lane, SemanticExpression whole)
    {
        if (SemanticConstants.TryInt64(lane, out var zero) && zero == 0)
        {
            return true;
        }

        if (lane is SemanticExpression.Constant { Value: float and 0 or double and 0 })
        {
            return true;
        }

        if (IsFieldOf(lane, whole))
        {
            return true;
        }

        return whole.Type switch
        {
            TypeConstraint.ManagedValue =>
                lane.Type is TypeConstraint.Float
                    or TypeConstraint.Integer
                    or TypeConstraint.Enum
                    or TypeConstraint.ManagedReference
                    or TypeConstraint.NativePointer
                    or TypeConstraint.Unknown,
            TypeConstraint.ManagedReference =>
                lane.Type is TypeConstraint.Float
                    or TypeConstraint.Integer
                    or TypeConstraint.Enum
                    or TypeConstraint.Unknown
                    or TypeConstraint.ManagedValue,
            TypeConstraint.Float =>
                lane.Type is TypeConstraint.Integer
                    or TypeConstraint.ManagedReference
                    or TypeConstraint.NativePointer
                    or TypeConstraint.Unknown,
            _ => false
        };
    }

    private static bool IsFieldOf(SemanticExpression expression, SemanticExpression owner) =>
        expression is SemanticExpression.Field { Receiver: var receiver }
        && (SameStoredValue(receiver, owner) || IsFieldOf(receiver, owner));

    /// <summary>
    /// 帧槽类型：值类型 / 托管引用，以及 AAPCS64 溅到栈上的 float/double。
    /// 整数不当槽——帧上的 4/8 字节经常是指针或 cookie。
    /// </summary>
    private static bool TryFrameSlotType(TypeConstraint type, out TypeKey key)
    {
        if (TryFloatPrimitive(type, out key))
        {
            return true;
        }

        if (TryIntegerPrimitive(type, out key))
        {
            return true;
        }

        if (StoredFrameValueType(type) is { } stored && !IsPrimitive(stored))
        {
            key = stored;
            return true;
        }

        key = default;
        return false;
    }

    /// <summary>
    /// 整数 / 布尔槽：<c>int</c> / <c>long</c> / <c>bool</c> / 枚举底层整数在不同调用之间
    /// 溅到栈上、再从栈上读回来的次数不比结构体少，但值一侧只带"宽度 + 符号 + 是否字符"
    /// （<c>i32:Signed</c>、6000 画像上更常见的是 <c>i64:Unknown</c>），没有类型名，于是
    /// <see cref="StoredFrameValueType"/> 这条只认值类型的路把它们全挡在外面——这一格建不出槽，
    /// 写和读就永远停在 <c>store.unknown</c> / <c>load.unknown</c>。按宽度 / 符号 / 字符位对回
    /// System 里的那个名字，槽局部才有 C# 类型可用；符号未知时取有符号那个名字（宽度是事实，
    /// 符号只是发射出来的 C# 类型名，读点的 <c>Integer{宽度, Unknown}</c> 不受影响）。
    /// 三样都写在值自己的类型里，与脚本、类型名、Unity 版本无关。
    /// </summary>
    private static bool TryIntegerPrimitive(TypeConstraint type, out TypeKey key)
    {
        key = default;
        // 符号未知（6000 画像上 `i32:Unknown` / `i64:Unknown` 很常见）**不认**：那一类里
        // 混着寄存器存档、无类型暂存和指针本身，按宽度硬造一颗整数槽会跟已有的折法抢同一段访问
        // （实测 g2：`Car.cs` 14→33、`TerrainGLBExporter.cs` 75→92，全库 +87）。
        // 只认"值自己声明了符号"的那一类（`i32:Signed` / `i64:Unsigned`…），宽度和符号都是事实。
        if (type is not TypeConstraint.Integer { Width: > 0, Signedness: Signedness.Signed or Signedness.Unsigned } integer)
        {
            return false;
        }

        var name = (integer.Width, integer.Signedness, integer.IsCharacter) switch
        {
            (1, _, _) => "Boolean",
            (8, Signedness.Signed, _) => "SByte",
            (8, _, _) => "Byte",
            (16, _, true) => "Char",
            (16, Signedness.Signed, _) => "Int16",
            (16, _, _) => "UInt16",
            (32, Signedness.Unsigned, _) => "UInt32",
            (32, _, _) => "Int32",
            (64, Signedness.Unsigned, _) => "UInt64",
            (64, _, _) => "Int64",
            _ => null
        };
        if (name is null)
        {
            return false;
        }

        key = new TypeKey("mscorlib.dll", "System", name);
        return true;
    }

    private static readonly TypeKey SystemSingle = new("mscorlib.dll", "System", "Single");
    private static readonly TypeKey SystemDouble = new("mscorlib.dll", "System", "Double");

    /// <summary>常量 0 / null / 0f —— 写进任何标量槽都成立，说明不了这一格是什么。</summary>
    /// <summary>重叠竞争用的强度：与 <see cref="EvidenceKind"/> 同序，但写入 / 读取在同一档。</summary>
    private static int CompetitionStrength(EvidenceKind kind) => kind switch
    {
        EvidenceKind.StructureReturn or EvidenceKind.ByRefParameter => 5,
        EvidenceKind.ValueThis => 4,
        EvidenceKind.ByValueArgument => 3,
        _ => 2
    };

    private static bool IsZeroPlaceholder(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0f or 0d };

    private static bool TryFloatPrimitive(TypeConstraint type, out TypeKey key)
    {
        switch (type)
        {
            case TypeConstraint.Float { Width: 32 }:
                key = SystemSingle;
                return true;
            case TypeConstraint.Float { Width: 64 }:
                key = SystemDouble;
                return true;
            case TypeConstraint.ManagedValue { Type: { Name: "Single" or "Double" } named }
                when named.Namespace is "System" or "":
                key = named;
                return true;
            default:
                key = default;
                return false;
        }
    }

    private static bool IsFloatPrimitive(TypeKey type) =>
        type.Namespace is "System" or "" && type.Name is "Single" or "Double";

    private static TypeKey? StoredFrameValueType(TypeConstraint type) =>
        ValueTypeKeyOf(type)
        ?? (type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key }
            && !IsTypeParameter(key)
            && !IsVoid(key)
                ? key
                : null);

    private static bool IsVoid(TypeKey key) => key.Namespace == "System" && key.Name == "Void";

    private static readonly Dictionary<string, (int Size, Func<EvidenceSet, TypeConstraint> Constraint)> Primitives = new(StringComparer.Ordinal)
    {
        ["Boolean"] = (1, evidence => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence)),
        ["Byte"] = (1, evidence => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence)),
        ["SByte"] = (1, evidence => new TypeConstraint.Integer(8, Signedness.Signed, evidence)),
        ["Char"] = (2, evidence => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, true)),
        ["Int16"] = (2, evidence => new TypeConstraint.Integer(16, Signedness.Signed, evidence)),
        ["UInt16"] = (2, evidence => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence)),
        ["Int32"] = (4, evidence => new TypeConstraint.Integer(32, Signedness.Signed, evidence)),
        ["UInt32"] = (4, evidence => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence)),
        ["Int64"] = (8, evidence => new TypeConstraint.Integer(64, Signedness.Signed, evidence)),
        ["UInt64"] = (8, evidence => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence)),
        ["IntPtr"] = (8, evidence => new TypeConstraint.Integer(64, Signedness.Signed, evidence)),
        ["UIntPtr"] = (8, evidence => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence)),
        ["Single"] = (4, evidence => new TypeConstraint.Float(32, evidence)),
        ["Double"] = (8, evidence => new TypeConstraint.Float(64, evidence))
    };

    private static bool IsPrimitive(TypeKey type) =>
        type.Namespace == "System" && !type.IsConstructed && Primitives.ContainsKey(type.Name);

    private static long PrimitiveSize(TypeKey type) => Primitives[type.Name].Size;

    private static TypeConstraint PrimitiveConstraint(TypeKey type, EvidenceSet evidence) =>
        Primitives[type.Name].Constraint(evidence);

    // ------------------------------------------------------------------ 帧地址

    /// <summary>
    /// 把地址表达式折算到入口 sp 的偏移。<c>sub sp, sp, #N</c> 之后的帧指针是 <c>live-in sp - N</c>；
    /// 局部只在整个方法里恰有一次赋值时才顺着定义走（Goto 形态里同名局部可能被多处赋值）。
    /// </summary>
    private sealed partial class FrameAddressResolver
    {
        private readonly Dictionary<int, SemanticExpression> _definitions = [];

        /// <summary>
        /// 多次赋值、但**每一处赋值都解到帧上同一个位移**的局部（编译器复用寄存器，复用的一直是同一格）。
        /// 这种局部在使用点的值唯一，可以当那颗帧地址用；有一处对不上就不记。
        /// </summary>
        private readonly Dictionary<int, long> _agreeing = [];
        private readonly Dictionary<int, HashSet<long>> _phis = [];
        private readonly List<(int Local, SemanticExpression Value)> _multiAssigned = [];
        private readonly Dictionary<int, long?> _cache = [];
        private readonly HashSet<int> _visiting = [];
        private readonly HashSet<int> _slotRoots = [];

        /// <summary>帧上只被写过一次、写的是帧地址的格：格的偏移 → 它装着的那个帧地址的偏移。</summary>
        private readonly Dictionary<long, long> _addressCells = [];

        /// <summary>
        /// 写过不止一次的格上的读（栈着色：同一格先后装过两条清理记录、或后来借给了别的值）：读它的那个节点 → 它读到的帧地址。
        /// 每条路上到达这次读的写都得是 8 字节的一路、写的是同一个帧地址（见 <see cref="CollectReusedCellLoads"/>）。
        /// </summary>
        private readonly Dictionary<SemanticExpression, long> _addressLoads = new(ReferenceEqualityComparer.Instance);

        public FrameAddressResolver(SemanticMethod method)
        {
            var counts = new Dictionary<int, int>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    counts[target.Id] = counts.GetValueOrDefault(target.Id) + 1;
                    _definitions[target.Id] = assign.Value;
                }
            }

            foreach (var (id, count) in counts)
            {
                if (count != 1)
                {
                    _definitions.Remove(id);
                }
            }

            // 帧上只被写过一次、写的是帧地址的那一格（il2cpp 2021+ FinallyHelper 的 [&] 捕获：`stp xzr, &V_1, [sp]`）：
            // 读这一格读到的就是那个地址。落地点经它重载 &V_1，与正常路径的 `sp + 40` 汇合成一个 φ；
            // 认得这一格，那个 φ 才和下面的多次赋值局部一样解得出，经它的读写才改得到。
            CollectAddressCells(method);
            _cache.Clear();

            // 多次赋值的地址局部、select、经溢出格转手的地址：乐观的不动点（见 SolvePointers）。解出新的东西之后再收一遍帧格：
            // 写过不止一次的格按路径找到达写时，写进去的局部这下解得出了。
            SolvePointers(method, counts);
            if (_agreeing.Count > 0 || _solvedCells.Count > 0)
            {
                _cache.Clear();
                _addressCells.Clear();
                _addressLoads.Clear();
                CollectAddressCells(method);
                foreach (var (cell, pointee) in _solvedCells)
                {
                    _addressCells.TryAdd(cell, pointee);
                }

                _cache.Clear();
            }

            HasFrame = method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .Any(expression => IsStackPointer(expression) || FramePointerAddressFolding.IsLostStackAllocation(expression));
        }

        public bool HasFrame { get; private set; }

        /// <summary>几条路上各是一个帧地址的 φ：它可能指的那些位移。</summary>
        public IReadOnlyCollection<long>? PhiOffsets(SemanticExpression expression) =>
            expression is SemanticExpression.Local { Id: var id } && _phis.TryGetValue(id, out var offsets) ? offsets : null;

        public bool IsSlotRoot(int localId) => _slotRoots.Contains(localId);

        /// <summary>
        /// 入口 sp 已经收成普通长整数时，仍把「大结构体 memcpy 的同一基址」当成帧根。
        /// </summary>
        public void AddSlotRoot(int localId)
        {
            if (!_slotRoots.Add(localId))
            {
                return;
            }

            HasFrame = true;
            _cache.Remove(localId);
        }

        public bool IsAddressDefinition(int localId) =>
            _definitions.TryGetValue(localId, out var definition) && TryOffset(definition, out _);

        /// <summary>整个方法里恰有一次赋值的局部的定义。</summary>
        public bool TryDefinition(int localId, out SemanticExpression definition) =>
            _definitions.TryGetValue(localId, out definition!);

        /// <summary>
        /// 地址表达式解析出的偏移就是**本帧**的偏移：基址部分必须是帧根（<c>sp</c> / 认下来的
        /// 槽根），或者一个被 <c>sp + 0</c>/<c>sp</c> 定义的别名。算出来的其它局部
        /// （`add x0, sp, #0x100` 之类）不算——那是被调方的栈。
        /// </summary>
        public bool OnFrameRoot(SemanticExpression expression, long resolved)
        {
            _ = resolved;
            return expression switch
            {
                SemanticExpression.Unknown unknown => IsStackPointerLiveIn(unknown.Reason),
                SemanticExpression.Local local => IsFrameRootLocal(local),
                SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" or "|" or "or" } binary =>
                    OnFrameRoot(binary.Left, 0) || OnFrameRoot(binary.Right, 0),
                SemanticExpression.Unary unary => OnFrameRoot(unary.Operand, 0),
                _ => false
            };
        }

        private bool IsFrameRootLocal(SemanticExpression.Local local)
        {
            if (_slotRoots.Contains(local.Id) || IsStackPointerName(local.PreferredName))
            {
                return true;
            }

            if (!_definitions.TryGetValue(local.Id, out var definition))
            {
                return false;
            }

            return definition switch
            {
                SemanticExpression.Local source => IsFrameRootLocal(source),
                SemanticExpression.Unknown unknown => IsStackPointerLiveIn(unknown.Reason),
                SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" or "|" or "or" } binary
                    when SemanticConstants.TryInt64(binary.Right, out var addend) && addend == 0 =>
                    OnFrameRoot(binary.Left, 0),
                _ => false
            };
        }

        public bool TryOffset(SemanticExpression expression, out long offset)
        {
            offset = 0;
            switch (expression)
            {
                case SemanticExpression.Unknown unknown when IsStackPointerLiveIn(unknown.Reason):
                    return true;
                case SemanticExpression.Local local:
                    if (_slotRoots.Contains(local.Id))
                    {
                        return true;
                    }

                    if (IsStackPointerName(local.PreferredName) && !_definitions.ContainsKey(local.Id))
                    {
                        return true;
                    }

                    return TryLocal(local.Id, out offset);
                case SemanticExpression.Unary { Operator: "cast" or "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" } unary:
                    return TryOffset(unary.Operand, out offset);
                case SemanticExpression.Binary { Operator: "+" or "add" } add:
                    if (TryConstant(add.Right, out var addend) && TryOffset(add.Left, out offset))
                    {
                        offset += addend;
                        return true;
                    }

                    if (TryConstant(add.Left, out addend) && TryOffset(add.Right, out offset))
                    {
                        offset += addend;
                        return true;
                    }

                    return false;
                case SemanticExpression.Binary { Operator: "-" or "sub" } subtract:
                    if (TryConstant(subtract.Right, out var subtrahend))
                    {
                        if (TryOffset(subtract.Left, out offset))
                        {
                            offset -= subtrahend;
                            return true;
                        }

                        // live-in sp 丢成 0 / default / caller-saved 占位之后的开帧：`占位 - N`。
                        if (FramePointerAddressFolding.IsLostStackAllocation(subtract))
                        {
                            offset = -subtrahend;
                            return true;
                        }
                    }

                    return false;
                case SemanticExpression.Binary { Operator: "|" or "or" } or:
                    // 入口 sp 16 字节对齐；clang 知道低 4 位为零时用 orr 代替 add。
                    if (TryConstant(or.Right, out var bits) && TryOffset(or.Left, out offset) && OrIsAdd(offset, bits))
                    {
                        offset += bits;
                        return true;
                    }

                    if (TryConstant(or.Left, out bits) && TryOffset(or.Right, out offset) && OrIsAdd(offset, bits))
                    {
                        offset += bits;
                        return true;
                    }

                    return false;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments.Length: 2 } add:
                    if (TryConstant(add.Arguments[1], out var delta) && TryOffset(add.Arguments[0], out offset))
                    {
                        offset += delta;
                        return true;
                    }

                    if (TryConstant(add.Arguments[0], out delta) && TryOffset(add.Arguments[1], out offset))
                    {
                        offset += delta;
                        return true;
                    }

                    return false;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments.Length: 2 } sub:
                    if (TryConstant(sub.Arguments[1], out var minus) && TryOffset(sub.Arguments[0], out offset))
                    {
                        offset -= minus;
                        return true;
                    }

                    return false;
                case SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback, Arguments.Length: >= 2 } writeback:
                    if (!SemanticConstants.TryInt64(writeback.Arguments[1], out var shift))
                    {
                        return false;
                    }

                    if (TryOffset(writeback.Arguments[0], out offset))
                    {
                        offset += shift;
                        return true;
                    }

                    // 入口 sp 丢成 default / 0 之后：`str xzr, [sp, #-N]!`。
                    if (FramePointerAddressFolding.TryLostStackPointer(writeback, out offset))
                    {
                        return true;
                    }

                    return false;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } cellLoad
                    when (cellLoad.AccessWidth is 0 or 8 || cellLoad is { Name: "load.compound", AccessWidth: 16 })
                        && TryAddressCell(cellLoad, out offset):
                    return true;
                // 两臂是同一个帧地址的 select（csel 选的两路算的是同一格）。
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }:
                    return TryOffset(whenTrue, out offset) && TryOffset(whenFalse, out var otherwise) && otherwise == offset;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var whole, var lane] }
                    when SemanticConstants.TryInt64(lane, out var laneIndex) && laneIndex is 0 or 1
                        && (whole is SemanticExpression.Local { Id: var wholeId } && _definitions.TryGetValue(wholeId, out var wholeDefinition) ? wholeDefinition : whole)
                            is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } wholeLoad
                        && TryAddressCell(wholeLoad, laneIndex * 8, out offset):
                    return true;
                default:
                    return FramePointerAddressFolding.TryLostStackPointer(expression, out offset);
            }
        }

        private static bool OrIsAdd(long offset, long bits) => bits > 0 && bits < 16 && ((offset & 15) & bits) == 0;

        /// <summary>
        /// 求值编译期整型常量表达式（含单赋值局部，如完全共享体里固定 8 字节的 <c>alloca</c> 对齐量
        /// <c>x9 = 0x1fffffff0 &amp; (15 + 8)</c> → <c>16</c>），使定长栈分配还原为普通帧偏移。
        /// </summary>
        private bool TryConstant(SemanticExpression expression, out long value, int depth = 0)
        {
            if (SemanticConstants.TryConstantInt64(expression, out value))
            {
                return true;
            }

            if (depth >= 8)
            {
                value = 0;
                return false;
            }

            switch (expression)
            {
                case SemanticExpression.Local local when _definitions.TryGetValue(local.Id, out var defined):
                    return TryConstant(defined, out value, depth + 1);
                case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate", Operand: var operand } unary
                    when unary.Type is not TypeConstraint.Float
                        && operand.Type is not TypeConstraint.Float
                        && TryConstant(operand, out var inner, depth + 1):
                    value = unary.Type is TypeConstraint.Integer { Width: > 0 and < 64 } target
                        ? SemanticConstants.LowBits(inner, target.Width, unary.Operator == "sign_extend" || (unary.Operator == "cast" && target.Signedness == Signedness.Signed))
                        : inner;
                    return true;
                case SemanticExpression.Binary { Operator: var op, Left: var left, Right: var right }
                    when TryConstant(left, out var l, depth + 1)
                        && TryConstant(right, out var r, depth + 1):
                    switch (op)
                    {
                        case "+" or "add":
                            value = unchecked(l + r);
                            return true;
                        case "-" or "sub":
                            value = unchecked(l - r);
                            return true;
                        case "*" or "mul":
                            value = unchecked(l * r);
                            return true;
                        case "<<" or "shl" when r is >= 0 and < 64:
                            value = unchecked(l << (int)r);
                            return true;
                        case ">>" or "asr" when r is >= 0 and < 64:
                            value = l >> (int)r;
                            return true;
                        case ">>u" or "lsr" when r is >= 0 and < 64:
                            value = unchecked((long)((ulong)l >> (int)r));
                            return true;
                        case "&" or "and":
                            value = l & r;
                            return true;
                        case "|" or "or":
                            value = l | r;
                            return true;
                        case "^" or "xor":
                            value = l ^ r;
                            return true;
                    }

                    break;
            }

            value = 0;
            return false;
        }

        /// <summary>
        /// 记下帧上装着帧地址的格：一条写（<c>str</c> / <c>stp</c>，每路 8 字节）的某一路是帧地址，而整个方法里盖到这 8 字节的写只有这一条。
        /// 经逃逸指针的写这里看不见——与槽恢复本身承担的是同一种风险。
        /// </summary>
        private void CollectAddressCells(SemanticMethod method)
        {
            var writes = new List<(long Start, long End)>();
            var cells = new List<(long Cell, long Pointee)>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is not SemanticStatement.StoreIntrinsic store
                    || !TryStoreAccess(store, this, out var offset, out var values)
                    || values.Length == 0)
                {
                    continue;
                }

                var lane = store.AccessWidth > 0 && store.AccessWidth % values.Length == 0 ? store.AccessWidth / values.Length : 8;
                writes.Add((offset, offset + lane * values.Length));
                for (var index = 0; index < values.Length; index++)
                {
                    if (lane == 8 && TryOffset(values[index], out var pointee))
                    {
                        cells.Add((offset + index * 8, pointee));
                    }
                }
            }

            var reused = new HashSet<long>();
            foreach (var (cell, pointee) in cells)
            {
                if (writes.Count(write => write.Start < cell + 8 && cell < write.End) == 1)
                {
                    _addressCells[cell] = pointee;
                }
                else
                {
                    reused.Add(cell);
                }
            }

            if (reused.Count > 0)
            {
                CollectReusedCellLoads(method, reused);
            }
        }

        /// <summary>
        /// 写过不止一次的格：对每一次读，从读的位置往上找到达它的写。每条路上最后盖到这一格的那次写都是 8 字节的一路、写的是同一个帧地址，
        /// 这次读读到的就是那个地址（cd MMPSBToUIConverter.ConvertToCanvas：<c>stp xzr, &amp;枚举器, [sp, #8]</c> 是第一个 foreach 的清理记录，
        /// 后面 <c>stp xzr, x21, [sp, #8]</c> 把同一格借给了下一条记录；清理块里 <c>ldp x8, x23, [sp, #16]; ldr x0, [x8]</c> 读到的只能是前一条）。
        /// 说不清的一律不记：别的宽度 / 别的值盖到这一格、走到入口还没人写、路上有调用拿了不高于这一格的帧地址（它写多宽不知道）、
        /// 有间接跳转。异常前驱块里哪一句都可能抛：块里盖到这一格的写都得是那个地址，过了它还要接着往上找。
        /// </summary>
        private void CollectReusedCellLoads(SemanticMethod method, HashSet<long> reused)
        {
            if (method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)))
            {
                return;
            }

            var blocks = method.Blocks.ToDictionary(block => block.Id);
            var normal = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
            var exceptional = method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
            foreach (var block in method.Blocks)
            {
                foreach (var successor in SemanticReachability.StatementSuccessors(block).Distinct())
                {
                    normal.GetValueOrDefault(successor)?.Add(block.Id);
                }

                foreach (var successor in block.ExceptionSuccessors.Distinct())
                {
                    exceptional.GetValueOrDefault(successor)?.Add(block.Id);
                }
            }

            var unclear = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    foreach (var node in SemanticExpressionWalk.All(block.Statements[index]))
                    {
                        var shift = 0L;
                        if (node is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2 } load
                            || unclear.Contains(load)
                            || !TryOffset(load.Arguments[0], out var cell)
                            || load.Arguments.Length == 2 && !SemanticConstants.TryInt64(load.Arguments[1], out shift)
                            || !reused.Contains(cell + shift))
                        {
                            continue;
                        }

                        // 同一个节点出现在两处：两处读到的得是同一个地址。
                        if (Reaching(block.Id, index, cell + shift) is { } pointee
                            && (!_addressLoads.TryGetValue(load, out var known) || known == pointee))
                        {
                            _addressLoads[load] = pointee;
                        }
                        else
                        {
                            _addressLoads.Remove(load);
                            unclear.Add(load);
                        }
                    }
                }
            }

            long? Reaching(int from, int before, long cell)
            {
                long? found = null;
                var pending = new Stack<(int Block, int Before, bool Thrown)>();
                var seen = new HashSet<(int Block, bool Thrown)>();
                pending.Push((from, before, false));
                while (pending.Count > 0)
                {
                    var (id, limit, thrown) = pending.Pop();
                    var statements = blocks[id].Statements;
                    var settled = false;
                    for (var index = Math.Min(limit, statements.Length) - 1; index >= 0 && !settled; index--)
                    {
                        if (Written(statements[index], cell) is not { } written)
                        {
                            continue;
                        }

                        if (written == Unclear || found is { } other && other != written)
                        {
                            return null;
                        }

                        found = written;
                        settled = !thrown;
                    }

                    if (settled)
                    {
                        continue;
                    }

                    if (id == method.EntryBlockId)
                    {
                        return null;
                    }

                    foreach (var predecessor in normal[id])
                    {
                        if (seen.Add((predecessor, false)))
                        {
                            pending.Push((predecessor, int.MaxValue, false));
                        }
                    }

                    foreach (var predecessor in exceptional[id])
                    {
                        if (seen.Add((predecessor, true)))
                        {
                            pending.Push((predecessor, int.MaxValue, true));
                        }
                    }
                }

                return found;
            }

            // 这一句对这一格做了什么：没碰（null）、写进了帧地址（那个地址）、说不清（Unclear）。
            long? Written(SemanticStatement statement, long cell)
            {
                if (statement is SemanticStatement.StoreIntrinsic store && TryStoreAccess(store, this, out var offset, out var values) && values.Length > 0)
                {
                    var lane = store.AccessWidth > 0 && store.AccessWidth % values.Length == 0 ? store.AccessWidth / values.Length : 8;
                    if (offset >= cell + 8 || cell >= offset + lane * values.Length)
                    {
                        return null;
                    }

                    return lane == 8 && (cell - offset) % 8 == 0 && TryOffset(values[(int)((cell - offset) / 8)], out var pointee) ? pointee : Unclear;
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    var (receiver, arguments, buffer) = node switch
                    {
                        SemanticExpression.Call call => (call.Receiver, call.Arguments, call.StructureReturn),
                        SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } intrinsic => (null, intrinsic.Arguments, intrinsic.StructureReturn),
                        _ => ((SemanticExpression?)null, ImmutableArray<SemanticExpression>.Empty, (SemanticExpression?)null)
                    };
                    foreach (var operand in arguments.Concat(new[] { receiver, buffer }.OfType<SemanticExpression>()))
                    {
                        if (TryOffset(operand, out var passed) && passed <= cell)
                        {
                            return Unclear;
                        }
                    }
                }

                return null;
            }
        }

        private const long Unclear = long.MinValue;

        /// <summary>这次读读的是一格装着帧地址的格：读出来的就是那个地址。</summary>
        private bool TryAddressCell(SemanticExpression.RuntimeIntrinsic load, out long pointee) =>
            TryAddressCell(load, 0, out pointee);

        internal bool TryAddressCellLane(SemanticExpression.RuntimeIntrinsic load, long laneOffset, out long pointee) =>
            TryAddressCell(load, laneOffset, out pointee);

        private bool TryAddressCell(SemanticExpression.RuntimeIntrinsic load, long laneOffset, out long pointee)
        {
            if (laneOffset == 0 && _addressLoads.TryGetValue(load, out pointee))
            {
                return true;
            }

            pointee = 0;
            if (_addressCells.Count == 0
                || load.Arguments.Length is < 1 or > 2
                || !TryOffset(load.Arguments[0], out var cell))
            {
                return false;
            }

            if (load.Arguments.Length == 2)
            {
                if (!SemanticConstants.TryInt64(load.Arguments[1], out var displacement))
                {
                    return false;
                }

                cell += displacement;
            }

            return _addressCells.TryGetValue(cell + laneOffset, out pointee);
        }

        private bool TryLocal(int id, out long offset)
        {
            offset = 0;
            if (_cache.TryGetValue(id, out var cached))
            {
                if (cached is { } value)
                {
                    offset = value;
                    return true;
                }

                return false;
            }

            if (_agreeing.TryGetValue(id, out var agreeing))
            {
                offset = agreeing;
                _cache[id] = agreeing;
                return true;
            }

            if (!_definitions.TryGetValue(id, out var definition) || !_visiting.Add(id))
            {
                return false;
            }

            var resolved = TryOffset(definition, out offset);

            _visiting.Remove(id);
            _cache[id] = resolved ? offset : null;
            return resolved;
        }

        private static bool IsStackPointer(SemanticExpression expression) =>
            expression is SemanticExpression.Unknown unknown && IsStackPointerLiveIn(unknown.Reason)
            || expression is SemanticExpression.Local local && IsStackPointerName(local.PreferredName);

        private static bool IsStackPointerName(string? name) =>
            string.Equals(name, "sp", StringComparison.Ordinal) || string.Equals(name, "wsp", StringComparison.Ordinal);

        private static bool IsStackPointerLiveIn(string reason)
        {
            if (!reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
            {
                return false;
            }

            var variable = reason[LiveInPrefix.Length..];
            return variable.StartsWith("sp#", StringComparison.Ordinal)
                || variable.StartsWith("wsp#", StringComparison.Ordinal)
                || variable is "sp" or "wsp";
        }
    }

    // ------------------------------------------------------------------ 改写

    private sealed class Rewriter(
        SemanticMethod method,
        FrameAddressResolver resolver,
        List<Slot> slots,
        Dictionary<SemanticExpression.Call, StructureReturnSite> structureReturns,
        Dictionary<SemanticStatement, SemanticStatement?> wholeSlotCopies,
        IInstanceFieldLookup? lookup = null)
    {
        public IInstanceFieldLookup? Lookup => lookup;

        private List<(long Start, long End)>? _accessRanges;

        private readonly HashSet<int> _wholeAssigned = [];

        /// <summary>正在改写的块的原语句、当前语句在其中的下标：整颗写比槽窄时看同块别的写补没补上尾巴（<see cref="CompletesSlot"/>）。</summary>
        private ImmutableArray<SemanticStatement> _blockStatements = [];
        private int _statementIndex = -1;

        private readonly HashSet<SemanticStatement> _droppedZeroStores = new(ReferenceEqualityComparer.Instance);
        private readonly List<Slot> _static = slots.Where(slot => !slot.Versioned).ToList();
        private readonly List<Slot> _versioned = slots.Where(slot => slot.Versioned).ToList();

        /// <summary>走到当前语句时，各复用缓冲上正在生效的那一版（按起点）。</summary>
        private Dictionary<long, Slot> _active = [];

        /// <summary>
        /// 已经被整颗搬走的 sret 临时缓冲（槽局部编号）。搬走之后编译器会把这几格借给别的东西（异常记账、地址溢出），
        /// 那些读写不再是这颗结构体的字段：留成原样交给标量帧槽转发，直到下一次 sret 再整颗写它。
        /// </summary>
        private HashSet<int> _consumed = [];

        /// <summary>
        /// 帧上溢出的"某颗槽的地址"（按帧偏移记槽局部编号）：编译器把 <c>&amp;enumerator</c> 存进一格，
        /// 在落地点里再读出来调 Dispose。读到这一格就还成那颗槽本身。别的写到同一格就作废。
        /// </summary>
        private Dictionary<long, int> _spills = [];

        /// <summary>
        /// 局部的定义是一次盖住两颗 8 字节指针槽的 <c>ldp</c>。
        /// 整次读取收成低槽之后，<c>compound_part(local, 1)</c> 仍要能回到高槽。
        /// </summary>
        private readonly Dictionary<int, long> _pairOrigins = [];

        /// <summary>局部的定义是一次成对读，两路里一路是 8 字节标量槽、另一路不是槽（见 <see cref="TryMixedPairOrigin"/>）。</summary>
        private readonly Dictionary<int, (long Origin, SemanticExpression Base, long Displacement)> _mixedPairOrigins = [];

        /// <summary>
        /// 所有 sret 缓冲的帧偏移：包括返回类型没解析出来（嵌套两层的 <c>Dictionary.KeyCollection.Enumerator</c>）、
        /// 只靠后面的整颗拷贝定出类型的那些——搬走之后它们同样是"用完的临时缓冲"。
        /// </summary>
        private readonly HashSet<long> _structureReturnOffsets = CollectStructureReturnOffsets(method, resolver, structureReturns);

        public IReadOnlySet<long> StructureReturnOffsets => _structureReturnOffsets;

        /// <summary>
        /// 标量浮点槽的起点上有过一次比槽宽、存的又不是这颗浮点本身的写：g2 TrackTerrainLine.PerformRaycast 先把 raycastStartHeight
        /// 按 q 溢出到 sp+0x30，两条分支后来各把命中点的 x、y（`str q1`，两条 lane 都有用）存进同一格，汇合后 `ldr q3` 读回。
        /// 那两次写改不成对槽局部的赋值、原样留在这格上；q 宽读回要是收成槽局部，读到的是最早那颗 raycastStartHeight（错码）。
        /// </summary>
        private readonly HashSet<long> _vectorStoredStarts = VectorStoredStarts(method, resolver, slots);

        private readonly HashSet<long> _multiLaneLoadedStarts = MultiLaneLoadedStarts(method, resolver, slots);

        /// <summary>
        /// 同一段 sret 缓冲被同一种值类型反复借用时，每次调用一颗局部。
        /// 共用一颗的话，后一次 <c>op_Implicit</c> 的结果会被收成第一次写进数组的那颗。
        /// </summary>
        private readonly Dictionary<SemanticExpression.Call, Slot> _returnLocals =
            DedicatedReturnLocals(method, slots, structureReturns);

        /// <summary>
        /// 专用局部的合并（并查集，按局部编号指向代表）。同一段 sret 缓冲在不同路径上各被一次调用写入、到汇合处都还生效：
        /// 缓冲同一时刻只装一颗值，这些版本的生命期互不重叠——它们是同一个变量在各条路径上的定义
        /// （源码的 <c>T x = c ? A() : B()</c>，clang 甚至会把两次调用并成一次 <c>blr</c>）。合并成一颗，
        /// 汇合之后对缓冲的读才有着落；以前在汇合处直接丢掉生效版本，那些读就留成裸访存。
        /// </summary>
        private readonly Dictionary<int, Slot> _mergedVersions = [];

        private Slot Representative(Slot slot)
        {
            while (_mergedVersions.TryGetValue(slot.Local.Id, out var parent))
            {
                slot = parent;
            }

            return slot;
        }

        /// <summary>汇合处两个前驱上生效的版本：同一模板的两颗专用局部就并成一颗（编号小的作代表）；否则返回 null。</summary>
        private Slot? MergeVersions(Slot left, Slot right)
        {
            left = Representative(left);
            right = Representative(right);
            if (left == right)
            {
                return left;
            }

            if (left.Start != right.Start
                || left.Size != right.Size
                || !SameType(left.Type, right.Type)
                || !_returnLocals.Values.Any(dedicated => dedicated.Local.Id == left.Local.Id)
                || !_returnLocals.Values.Any(dedicated => dedicated.Local.Id == right.Local.Id))
            {
                return null;
            }

            var (keep, drop) = left.Local.Id <= right.Local.Id ? (left, right) : (right, left);
            _mergedVersions[drop.Local.Id] = keep;
            if (TraceFrame)
            {
                Console.Error.WriteLine($"[frame] 汇合处合并 sret 版本 @{keep.Start}：#{drop.Local.Id} → #{keep.Local.Id}");
            }

            return keep;
        }

        /// <summary>
        /// 每次 sret 都有专用局部的缓冲，其模板槽本身从不装值：开头就当「已用完」，缓冲在两次调用之间被借去
        /// 存别的（il2cpp 2021+ 的 <c>FinallyHelper</c>：<c>stp xzr, &amp;enumerator, [sp, #buf]</c>）就是溢出，
        /// 不是往这颗值里写。整颗写回 / 清零照常让它重新生效。
        /// </summary>
        private HashSet<int> _dedicatedTemplates => _templateIds ??= slots
            .Where(slot => _returnLocals.Values.Any(dedicated => dedicated.Start == slot.Start && dedicated.Local.Id != slot.Local.Id)
                && !slot.IsScalar
                && !slot.Versioned)
            .Select(slot => slot.Local.Id)
            .ToHashSet();

        private HashSet<int>? _templateIds;

        private static HashSet<long> CollectStructureReturnOffsets(
            SemanticMethod method,
            FrameAddressResolver resolver,
            Dictionary<SemanticExpression.Call, StructureReturnSite> structureReturns)
        {
            var offsets = structureReturns.Values.Select(site => site.Offset).ToHashSet();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var call in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Call>())
                {
                    if (call.StructureReturn is { } sret && resolver.TryOffset(sret, out var offset))
                    {
                        offsets.Add(offset);
                    }
                }
            }

            return offsets;
        }

        /// <summary>
        /// 同一偏移、同一种返回类型、不止一次 sret：每次调用单独一颗局部。
        /// 类型不同的复用已经按版本槽分开，这里不重复分。
        /// </summary>
        private static Dictionary<SemanticExpression.Call, Slot> DedicatedReturnLocals(
            SemanticMethod method,
            List<Slot> slots,
            Dictionary<SemanticExpression.Call, StructureReturnSite> structureReturns)
        {
            var dedicated = new Dictionary<SemanticExpression.Call, Slot>(ReferenceEqualityComparer.Instance);
            var next = method.Blocks
                .SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .Concat(slots.Select(slot => slot.Local.Id))
                .DefaultIfEmpty(0)
                .Max() + 1;
            foreach (var group in structureReturns.GroupBy(pair => pair.Value.Offset))
            {
                var calls = group.ToArray();
                if (calls.Length < 2
                    || calls.Select(pair => pair.Value.Type).Distinct().Count() != 1)
                {
                    continue;
                }

                var template = slots.FirstOrDefault(slot =>
                    slot.Start == group.Key && !slot.IsScalar && !slot.Versioned);
                if (template is null)
                {
                    continue;
                }

                foreach (var (call, _) in calls)
                {
                    dedicated[call] = template with
                    {
                        Local = template.Local with { Id = next++ }
                    };
                }
            }

            return dedicated;
        }

        /// <summary>按块顺序走到当前语句时已经被写过（非清零）的槽：决定 byref 实参写 out 还是 ref。</summary>
        private readonly HashSet<int> _writtenSlots = [];

        /// <summary>
        /// 用作多槽帧锚点的局部（ARM64 大帧里 <c>add x27, sp, #off</c> 既落在本槽起点、又作为 <c>[x27, #disp]</c>
        /// 读写超出本槽边界的其它栈槽，且目标槽尚未落位）：把 <c>x27 = sp + off</c> 改写成 <c>x27 = slotA</c>
        /// 会永久破坏帧锚点，后续趟再也认不出 <c>load.compound(slotA, disp)</c> 是另一个栈变量。
        /// </summary>
        private HashSet<int>? _outOfBoundsAnchors;

        private HashSet<int> OutOfBoundsAnchors()
        {
            if (_outOfBoundsAnchors is not null)
            {
                return _outOfBoundsAnchors;
            }

            var anchors = new HashSet<int>();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments.Length: >= 3 } store
                    && store.Arguments[^2] is SemanticExpression.Local storeBase
                    && SemanticConstants.TryInt64(store.Arguments[^1], out var storeDisp)
                    && storeDisp != 0)
                {
                    CheckAnchor(storeBase, storeDisp, anchors);
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: [SemanticExpression.Local loadBase, var dispExpr]
                        }
                        && SemanticConstants.TryInt64(dispExpr, out var loadDisp)
                        && loadDisp != 0)
                    {
                        CheckAnchor(loadBase, loadDisp, anchors);
                    }
                }
            }

            return _outOfBoundsAnchors = anchors;

            void CheckAnchor(SemanticExpression.Local anchor, long disp, HashSet<int> target)
            {
                if (!resolver.TryOffset(anchor, out var baseOffset))
                {
                    return;
                }

                var baseSlot = slots.FirstOrDefault(slot => slot.Contains(baseOffset));
                if (baseSlot is null)
                {
                    return;
                }

                var effective = baseOffset + disp;
                if (!baseSlot.Contains(effective) && !slots.Exists(slot => slot.Contains(effective)))
                {
                    target.Add(anchor.Id);
                }
            }
        }

        /// <summary>调用的结果缓冲：显式绑定的 StructureReturn，或调用前给 x8 的帧地址。</summary>
        private bool TryStructureReturnSlot(SemanticExpression.Call call, out Slot slot)
        {
            slot = null!;
            long offset;
            if (_returnLocals.TryGetValue(call, out var dedicated))
            {
                dedicated = Representative(dedicated);
                _consumed.Remove(dedicated.Local.Id);
                _active[dedicated.Start] = dedicated;
                slot = dedicated;
                return true;
            }

            if (structureReturns.TryGetValue(call, out var site))
            {
                offset = site.Offset;
            }
            else if (call.StructureReturn is not { } sret || !resolver.TryOffset(sret, out offset))
            {
                return false;
            }

            // 整颗写回：用完的临时缓冲这时重新开始一段生命。
            if (SlotAtIgnoringConsumed(offset) is not { } found || found.Start != offset || found.IsScalar)
            {
                return false;
            }

            _consumed.Remove(found.Local.Id);
            slot = found;
            return true;
        }

        private Slot? SlotAtIgnoringConsumed(long offset)
        {
            foreach (var active in _active.Values)
            {
                if (active.Contains(offset))
                {
                    return active;
                }
            }

            return _static.FirstOrDefault(slot => slot.Contains(offset));
        }

        /// <summary>
        /// 这条语句里的调用往复用缓冲写返回值：从这里起该缓冲上生效的是返回类型对应的那一版，
        /// 与之重叠的旧版本失效。
        /// </summary>
        private void ActivateVersions(SemanticStatement statement)
        {
            if (_versioned.Count == 0)
            {
                return;
            }

            var call = statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.Call direct } => direct,
                SemanticStatement.Assign { Value: SemanticExpression.Call assigned } => assigned,
                _ => null
            };
            if (call is null)
            {
                return;
            }

            Slot? version = null;
            if (structureReturns.TryGetValue(call, out var site))
            {
                version = _versioned.FirstOrDefault(slot => slot.Start == site.Offset && SameType(slot.Type, site.Type));
            }
            else if (call is { Method: { Name: ".ctor", DeclaringType: var declaring }, Receiver: { } receiver }
                && resolver.TryOffset(receiver, out var constructed))
            {
                // 值类型的 .ctor 打在缓冲上：也是一次整颗定义。
                version = _versioned.FirstOrDefault(slot => !slot.IsScalar && slot.Start == constructed && TypeKey.SameDefinition(slot.Type, declaring));
                if (version is not null)
                {
                    _consumed.Remove(version.Local.Id);
                }
            }

            if (version is null)
            {
                return;
            }

            foreach (var start in _active.Where(pair => pair.Value.Start < version.End && version.Start < pair.Value.End).Select(pair => pair.Key).ToArray())
            {
                _active.Remove(start);
            }

            _active[version.Start] = version;
        }

        /// <summary>
        /// 复用缓冲上整颗写进一颗值类型的值：从这里起生效的是这个类型的那一版，与之重叠的旧版本失效（同 sret 调用写返回值）。
        /// g2 Track.TrackToWorldDeform：循环前三个 Matrix4x4 sret 用过的 sp+0xe8，循环里整颗写进 trackFwdWS、取址交给 FromToRotation；
        /// 以前仍按矩阵那一版写，成了 `worldToLocalMatrix2.m00 = vector3.x; FromToRotation((Vector3)worldToLocalMatrix2, …)`（错码）。
        /// </summary>
        private void ActivateValueStoreVersion(SemanticStatement statement)
        {
            if (_versioned.Count == 0
                || statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                || !TryStoreAccess(store, resolver, out var offset, out var values)
                || values.Length != 1
                || values[0].Type is not TypeConstraint.ManagedValue { Type: { } key })
            {
                return;
            }

            var version = _versioned.FirstOrDefault(slot => !slot.IsScalar && slot.Start == offset && SameType(slot.Type, key));
            if (version is null)
            {
                return;
            }

            foreach (var start in _active.Where(pair => pair.Value.Start < version.End && version.Start < pair.Value.End).Select(pair => pair.Key).ToArray())
            {
                _active.Remove(start);
            }

            _consumed.Remove(version.Local.Id);
            _active[version.Start] = version;
        }

        /// <summary>
        /// 逐 lane 写进复用缓冲时，生效的应是接下来那次使用的类型（按 ref T / 值类型 this 交给调用、按 T 整颗读）。g2 TMPro CameraController.LateUpdate
        /// 同一格先作 Internal_LookRotation 的 ref Vector3（forward 逐分量写进去）、后作 Lerp 的 ref Quaternion；以前 forward 写进的是当时生效的
        /// Quaternion 那一版，成了 `rotation.x = …; LookRotation((Vector3)rotation, …)`，后面 Lerp 读到的 rotation 已被盖过（错码）。
        /// 整颗写由 <see cref="ActivateValueStoreVersion"/> 管。
        /// </summary>
        private void ActivateByNextUse(SemanticStatement statement, Dictionary<long, TypeKey>? after)
        {
            if (after is not { Count: > 0 }
                || statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                || !TryStoreAccess(store, resolver, out var offset, out var values)
                || values.Length == 1 && values[0].Type is TypeConstraint.ManagedValue)
            {
                return;
            }

            foreach (var (start, type) in after)
            {
                var version = _versioned.FirstOrDefault(slot => !slot.IsScalar && slot.Start == start && SameType(slot.Type, type));
                if (version is null
                    || !version.Contains(offset)
                    || _active.TryGetValue(start, out var current) && ReferenceEquals(current, version))
                {
                    continue;
                }

                foreach (var overlapping in _active.Where(pair => pair.Value.Start < version.End && version.Start < pair.Value.End).Select(pair => pair.Key).ToArray())
                {
                    _active.Remove(overlapping);
                }

                _consumed.Remove(version.Local.Id);
                _active[version.Start] = version;
            }
        }

        /// <summary>
        /// 每条语句之后，各复用缓冲起点「下一次按类型用到它」是什么类型：往后各条路上碰到的头一次使用都是同一个类型才算；
        /// 先被 sret / 整颗写重新定义了的那条路不算数。按原方法算一次（改写不改控制流）。
        /// </summary>
        private Dictionary<int, Dictionary<long, TypeKey>[]>? _nextUses;

        private Dictionary<long, TypeKey>? NextUseAfter(SemanticBlock block, int index)
        {
            if (!_versioned.Exists(slot => !slot.IsScalar))
            {
                return null;
            }

            _nextUses ??= ComputeNextUses();
            return _nextUses.TryGetValue(block.Id, out var after) && index < after.Length ? after[index] : null;
        }

        private Dictionary<int, Dictionary<long, TypeKey>[]> ComputeNextUses()
        {
            var starts = _versioned.Where(slot => !slot.IsScalar).Select(slot => slot.Start).ToHashSet();
            var entries = method.Blocks.ToDictionary(block => block.Id, _ => new Dictionary<long, TypeKey?>());
            var changed = true;
            var guard = 0;
            while (changed && guard++ < method.Blocks.Count * 4 + 4)
            {
                changed = false;
                for (var position = method.Blocks.Count - 1; position >= 0; position--)
                {
                    var block = method.Blocks[position];
                    var state = MeetNextUses(block, entries);
                    for (var index = block.Statements.Length - 1; index >= 0; index--)
                    {
                        TransferNextUse(block.Statements[index], state, starts);
                    }

                    if (!SameNextUses(entries[block.Id], state))
                    {
                        entries[block.Id] = state;
                        changed = true;
                    }
                }
            }

            var result = new Dictionary<int, Dictionary<long, TypeKey>[]>();
            foreach (var block in method.Blocks)
            {
                var after = new Dictionary<long, TypeKey>[block.Statements.Length];
                var state = MeetNextUses(block, entries);
                for (var index = block.Statements.Length - 1; index >= 0; index--)
                {
                    after[index] = state
                        .Where(pair => pair.Value is not null)
                        .ToDictionary(pair => pair.Key, pair => pair.Value!.Value);
                    TransferNextUse(block.Statements[index], state, starts);
                }

                result[block.Id] = after;
            }

            return result;
        }

        /// <summary>出口处：各后继入口上的头一次使用；后继之间类型不一致记成 null（说不清），没用到的后继不算。</summary>
        private static Dictionary<long, TypeKey?> MeetNextUses(SemanticBlock block, Dictionary<int, Dictionary<long, TypeKey?>> entries)
        {
            var met = new Dictionary<long, TypeKey?>();
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!entries.TryGetValue(successor, out var incoming))
                {
                    continue;
                }

                foreach (var (start, type) in incoming)
                {
                    met[start] = met.TryGetValue(start, out var existing)
                        ? existing is { } left && type is { } right && SameType(left, right) ? left : null
                        : type;
                }
            }

            return met;
        }

        private static bool SameNextUses(Dictionary<long, TypeKey?> left, Dictionary<long, TypeKey?> right) =>
            left.Count == right.Count
            && left.All(pair => right.TryGetValue(pair.Key, out var other)
                && (pair.Value is null ? other is null : other is { } type && SameType(pair.Value.Value, type)));

        /// <summary>往回走过一条语句：重新定义（sret 写进去、整颗值写进去）之前的写不归它；用到（ref T / 值类型 this 实参、按 T 整颗读）就记那个类型。</summary>
        private void TransferNextUse(SemanticStatement statement, Dictionary<long, TypeKey?> state, HashSet<long> starts)
        {
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } whole
                && TryStoreAccess(whole, resolver, out var wholeOffset, out var wholeValues)
                && wholeValues.Length == 1
                && wholeValues[0].Type is TypeConstraint.ManagedValue
                && starts.Contains(wholeOffset))
            {
                state.Remove(wholeOffset);
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Call returned
                    && structureReturns.TryGetValue(returned, out var site)
                    && starts.Contains(site.Offset))
                {
                    state.Remove(site.Offset);
                }
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.Call call:
                        for (var index = 0; index < call.Arguments.Length; index++)
                        {
                            if (!call.ParameterTypes.IsDefault
                                && index < call.ParameterTypes.Length
                                && ReferentOrValue(call.ParameterTypes[index]) is { } referent
                                && resolver.TryOffset(call.Arguments[index], out var argumentOffset)
                                && starts.Contains(argumentOffset))
                            {
                                state[argumentOffset] = referent;
                            }
                        }

                        if (call.Receiver is { } receiver
                            && call.Method is { DeclaringType: var owner }
                            && resolver.TryOffset(receiver, out var receiverOffset)
                            && starts.Contains(receiverOffset)
                            && _versioned.Exists(slot => slot.Start == receiverOffset && SameType(slot.Type, owner)))
                        {
                            state[receiverOffset] = owner;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Type: TypeConstraint.ManagedValue { Type: var loaded } } load
                        when TryLoadAccess(load, resolver, out var loadOffset, out _) && starts.Contains(loadOffset):
                        state[loadOffset] = loaded;
                        break;
                }
            }
        }

        private static TypeKey? ReferentOrValue(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedByRef { Type: { } referent } => referent,
            TypeConstraint.ManagedValue { Type: var value } => value,
            _ => null
        };

        /// <summary>
        /// 复用的引用字：<c>store.unknown(list, sp, off)</c> 之后这一格是 list，
        /// 下一次写成别的引用或写成 0 就换掉。整数溅写不进这些版本。
        /// </summary>
        private void ActivateReferenceReuse(SemanticStatement statement)
        {
            if (!_versioned.Exists(slot => slot.IsScalar)
                || statement is not SemanticStatement.StoreIntrinsic store
                || store.Name != "store.unknown"
                || !TryStoreAccess(store, resolver, out var offset, out var values)
                || values.Length != 1)
            {
                return;
            }

            var value = values[0];
            if (SemanticConstants.TryInt64(value, out var zero) && zero == 0)
            {
                if (_active.TryGetValue(offset, out var active) && active.Versioned && active.IsScalar)
                {
                    _active.Remove(offset);
                }

                return;
            }

            if (value.Type is not TypeConstraint.ManagedReference { Type: { } key })
            {
                return;
            }

            var version = _versioned.FirstOrDefault(slot =>
                slot.IsScalar && slot.Start == offset && SameType(slot.Type, key));
            if (version is null)
            {
                return;
            }

            _consumed.Remove(version.Local.Id);
            _active[offset] = version;
        }

        public int Folded { get; private set; }

        public SemanticMethod Run()
        {
            var rewritten = new Dictionary<int, SemanticBlock>();
            var blocks = method.Blocks.ToDictionary(block => block.Id);
            var order = ReversePostOrder(method, blocks);
            var entryStates = ComputeEntryStates(blocks, order);
            foreach (var blockId in order)
            {
                var block = blocks[blockId];
                (_active, _consumed, _spills) = entryStates[blockId];
                // 不动点里后来才并起来的版本：入口状态里可能还记着被并掉的那颗。
                _active = _active.ToDictionary(pair => pair.Key, pair => Representative(pair.Value));
                _consumed = new HashSet<int>(_consumed);
                _spills = new Dictionary<long, int>(_spills);
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1" && (_consumed.Count > 0 || _spills.Count > 0 || _active.Count > 0))
                {
                    Console.Error.WriteLine($"[frame] B{blockId} 入口 active=[{string.Join(",", _active.Keys)}] consumed=[{string.Join(",", _consumed)}] spills=[{string.Join(",", _spills.Select(pair => $"{pair.Key}→#{pair.Value}"))}]");
                }
                var statements = new List<SemanticStatement>(block.Statements.Length);
                var changed = false;
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    (_blockStatements, _statementIndex) = (block.Statements, index);
                    ActivateVersions(statement);
                    ActivateValueStoreVersion(statement);
                    ActivateByNextUse(statement, NextUseAfter(block, index));
                    ActivateReferenceReuse(statement);
                    if (_droppedZeroStores.Contains(statement))
                    {
                        changed = true;
                        continue;
                    }

                    if (wholeSlotCopies.TryGetValue(statement, out var copyReplacement))
                    {
                        copyReplacement = ActiveCopySource(copyReplacement);
                        Folded++;
                        changed = true;
                        if (copyReplacement is SemanticStatement.Assign { Target: SemanticExpression.Local copied })
                        {
                            _wholeAssigned.Add(copied.Id);
                            _writtenSlots.Add(copied.Id);
                            statements.Add(copyReplacement);
                        }

                        ApplyCopyConsumption(copyReplacement);
                        continue;
                    }

                    if (TryCollapseZeroFill(block.Statements, ref index, out var filled))
                    {
                        statements.Add(filled);
                        changed = true;
                        continue;
                    }

                    if (TryCollapseMultiSlotZeroFill(block.Statements, index, out var zeroedMany))
                    {
                        statements.AddRange(zeroedMany);
                        changed = true;
                        continue;
                    }

                    if (RewriteZeroFill(statement) is { } zeroFields)
                    {
                        statements.AddRange(zeroFields);
                        changed = true;
                        continue;
                    }

                    // 帧地址的定义原样留着：用途大多改写成了槽，没改写掉的（落在没有槽的格上）还要靠它。
                    // 改写完仍没人读的由 RemoveDeadAddressDefinitions 删。
                    if (IsDeadAddressDefinition(statement))
                    {
                        statements.Add(statement);
                        continue;
                    }

                    var next = RewriteStatement(statement, statements);
                    changed |= !ReferenceEquals(next, statement);
                    if (next is not null)
                    {
                        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var captured }
                            && resolver.TryOffset(captured, out var capturedOffset)
                            && SlotAt(capturedOffset) is { } capturedSlot
                            && capturedSlot.Start == capturedOffset
                            && next is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Local { Id: var capturedId } }
                            && capturedId == capturedSlot.Local.Id)
                        {
                            _addressCaptures.Add(next);
                        }

                        statements.Add(next);
                    }
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors);
                }
            }

            if (Folded == 0)
            {
                return method;
            }

            var result = SemanticReachability.KeepReachable(method, rewritten);
            return DeclareSlots(RemoveDeadSlotStores(SinkAddressCaptures(RemoveDeadAddressDefinitions(RemoveDeadPieceLoads(result)))));
        }

        /// <summary>原句右边是某颗槽起点的地址、改写后成了取这颗槽的值的赋值（见 <see cref="SinkAddressCaptures"/>）。</summary>
        private readonly HashSet<SemanticStatement> _addressCaptures = new(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 局部装的是一颗槽的地址（按值传的大结构体实参寄存器装的是帧上副本的地址），用到它的时候读的是那时槽里的内容。
        /// 改写成「取槽的值」之后，同一块里随后对这颗槽的写就落在取值之后，按值语义成了死写，被 <see cref="RemoveDeadSlotStores"/> 删掉
        /// （g1 TaaComponent.SetProjectionMatrix：`x1 = sp + 64` 在四段写之前，交给 set_projectionMatrix 的成了 default）。
        /// 这颗局部在块里不再被读时，把取值挪到同块里对这颗槽的最后一次写之后。
        /// </summary>
        private SemanticMethod SinkAddressCaptures(SemanticMethod current)
        {
            if (_addressCaptures.Count == 0)
            {
                return current;
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in current.Blocks)
            {
                var statements = block.Statements.ToList();
                var moved = false;
                for (var index = statements.Count - 1; index >= 0; index--)
                {
                    if (!_addressCaptures.Contains(statements[index])
                        || statements[index] is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local holder,
                            Value: SemanticExpression.Local { Id: var slotId }
                        } capture)
                    {
                        continue;
                    }

                    // 块里对这颗局部的读要都在最后一次写之后：读在中间的话，它看到的是那时的内容，一份值拷贝顾不了前后两头。
                    var lastWrite = -1;
                    var firstRead = int.MaxValue;
                    for (var later = index + 1; later < statements.Count; later++)
                    {
                        if (firstRead == int.MaxValue
                            && SemanticExpressionWalk.All(statements[later]).OfType<SemanticExpression.Local>().Any(local => local.Id == holder.Id))
                        {
                            firstRead = later;
                        }

                        if (statements[later] is SemanticStatement.StoreIntrinsic store && StoreBaseSlot(store) == slotId
                            || statements[later] is SemanticStatement.Assign { Target: var target } && WrittenRoot(target) == slotId)
                        {
                            lastWrite = later;
                        }
                    }

                    if (lastWrite < 0 || firstRead < lastWrite)
                    {
                        continue;
                    }

                    statements.RemoveAt(index);
                    statements.Insert(lastWrite, capture);
                    moved = true;
                }

                if (moved)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors);
                }
            }

            return rewritten.Count == 0 ? current : SemanticReachability.KeepReachable(current, rewritten);

            static int? WrittenRoot(SemanticExpression target)
            {
                while (target is SemanticExpression.Field { Receiver: { } receiver })
                {
                    target = receiver;
                }

                return target is SemanticExpression.Local { Id: var id } ? id : null;
            }
        }

        /// <summary>
        /// 编译器把已经搬走的 sret 临时区借给别的东西用（il2cpp 的 try/finally 记账：<c>stp xzr, &amp;slot</c>），
        /// 那次写落在槽里就成了对枚举器局部的一次乱写；之后到下一次整颗赋值之前没人读这颗槽，这样的写是死的。
        /// 只删"到下一次整颗赋值 / 方法结束前无人读"的写，读过一次就留着。
        /// </summary>
        private SemanticMethod RemoveDeadSlotStores(SemanticMethod current)
        {
            var slotIds = slots.Select(slot => slot.Local.Id).ToHashSet();
            if (slotIds.Count == 0)
            {
                return current;
            }

            var blocks = current.Blocks.ToDictionary(block => block.Id);
            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in current.Blocks)
            {
                var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    if (statement is SemanticStatement.StoreIntrinsic store
                        && StoreBaseSlot(store) is { } slotId
                        && slotIds.Contains(slotId)
                        && IsSlotDeadAfter(blocks, block, index, slotId))
                    {
                        continue;
                    }

                    kept.Add(statement);
                }

                if (kept.Count != block.Statements.Length)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            return rewritten.Count == 0 ? current : SemanticReachability.KeepReachable(current, rewritten);
        }

        /// <summary>`store.*(values…, base, offset)` / `store.*(values…, base)` 的 base 若是槽局部，给出它的编号。</summary>
        private static int? StoreBaseSlot(SemanticStatement.StoreIntrinsic store)
        {
            if (store.Name is not ("store.unknown" or "store.compound") || store.Arguments.Length < 2)
            {
                return null;
            }

            var basis = SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3
                ? store.Arguments[^2]
                : store.Arguments[^1];
            return basis is SemanticExpression.Local { Id: var id } ? id : null;
        }

        private static bool Mentions(SemanticExpression expression, int localId) =>
            SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => local.Id == localId);

        /// <summary>这处部分写之后，到方法结束或下一次整颗赋值之前，没有任何路径（含异常边）读这颗槽。</summary>
        private static bool IsSlotDeadAfter(IReadOnlyDictionary<int, SemanticBlock> blocks, SemanticBlock block, int index, int slotId)
        {
            // (Result: true=读到了（活）, false=先被整颗覆盖（死）, null=块末未定; SawThrow: 在覆盖前是否存在可抛语句)
            static (bool? Result, bool SawThrow) Scan(SemanticBlock block, int from, int id)
            {
                var sawThrow = false;
                for (var cursor = from; cursor < block.Statements.Length; cursor++)
                {
                    var statement = block.Statements[cursor];
                    switch (statement)
                    {
                        case SemanticStatement.Assign { Target: SemanticExpression.Local target } assign when target.Id == id:
                            return (Mentions(assign.Value, id) ? true : false, sawThrow || DeadLocalElimination.MayThrowStatement(statement));
                        case SemanticStatement.StoreIntrinsic store when StoreBaseSlot(store) == id:
                            var valueCount = store.Arguments.Length - (SemanticConstants.TryInt64(store.Arguments[^1], out _) && store.Arguments.Length >= 3 ? 2 : 1);
                            if (store.Arguments.Take(valueCount).Any(argument => Mentions(argument, id)))
                            {
                                return (true, sawThrow);
                            }

                            sawThrow = true;
                            continue;
                        default:
                            if (SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(local => local.Id == id))
                            {
                                return (true, sawThrow);
                            }

                            if (DeadLocalElimination.MayThrowStatement(statement))
                            {
                                sawThrow = true;
                            }

                            break;
                    }
                }

                return (null, sawThrow);
            }

            var visited = new HashSet<int> { block.Id };
            var pending = new Stack<int>();
            var (initial, initialThrow) = Scan(block, index + 1, slotId);
            if (initial == true)
            {
                return false;
            }

            if (initial == false)
            {
                // 正常路径已被覆盖，但若覆盖前存在可抛语句且本块有异常后继，必须检查异常处理器是否读取该槽。
                if (!initialThrow || block.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    return true;
                }

                foreach (var handler in block.ExceptionSuccessors)
                {
                    pending.Push(handler);
                }
            }
            else
            {
                foreach (var succ in SemanticReachability.Successors(block))
                {
                    pending.Push(succ);
                }
            }

            while (pending.Count > 0)
            {
                var next = pending.Pop();
                if (!visited.Add(next) || !blocks.TryGetValue(next, out var successor))
                {
                    continue;
                }

                var (decided, sawThrow) = Scan(successor, 0, slotId);
                switch (decided)
                {
                    case true:
                        return false;
                    case false:
                        if (sawThrow && !successor.ExceptionSuccessors.IsDefaultOrEmpty)
                        {
                            foreach (var handler in successor.ExceptionSuccessors)
                            {
                                pending.Push(handler);
                            }
                        }

                        continue;
                    default:
                        foreach (var following in SemanticReachability.Successors(successor))
                        {
                            pending.Push(following);
                        }

                        break;
                }
            }

            return true;
        }

        /// <summary>
        /// 指向复用缓冲的地址定义改写时留了下来；它们的用途（sret 的 x8、被换成局部的读写）都已经改掉，
        /// 没人再读的就删。
        /// </summary>
        private SemanticMethod RemoveDeadAddressDefinitions(SemanticMethod current)
        {
            if (slots.Count == 0)
            {
                return current;
            }

            var reads = new HashSet<int>();
            foreach (var statement in current.Blocks.SelectMany(block => block.Statements))
            {
                foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
                {
                    if (!(statement is SemanticStatement.Assign assign && ReferenceEquals(assign.Target, local)))
                    {
                        reads.Add(local.Id);
                    }
                }
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in current.Blocks)
            {
                var kept = block.Statements
                    .Where(statement => statement is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var value }
                        || reads.Contains(id)
                        || !resolver.IsAddressDefinition(id)
                        || !resolver.TryOffset(value, out var offset)
                        || !slots.Exists(slot => slot.Contains(offset)))
                    .ToImmutableArray();
                if (kept.Length != block.Statements.Length)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, kept, block.ExceptionSuccessors);
                }
            }

            return rewritten.Count == 0 ? current : SemanticReachability.KeepReachable(current, rewritten);
        }

        /// <summary>
        /// 整颗拷贝的片段删掉之后，给片段供值的那些 <c>v = load(src 片段)</c> 就没人读了；不删的话会剩下
        /// <c>_ = enumerator.Current</c> 一类无意义的读。
        /// </summary>
        private SemanticMethod RemoveDeadPieceLoads(SemanticMethod current)
        {
            var pieceValues = new HashSet<int>();
            foreach (var store in wholeSlotCopies.Keys.OfType<SemanticStatement.StoreIntrinsic>())
            {
                if (store.Arguments.Length >= 2 && store.Arguments[0] is SemanticExpression.Local value)
                {
                    pieceValues.Add(value.Id);
                }
            }

            if (pieceValues.Count == 0)
            {
                return current;
            }

            // 值可能先经过一次改名（`w9 = x8; store(w9)`）：删掉一层后，它读的局部也可能变成死的，做到不动点。
            // 局部编号在 Goto 形态里会被多处定义，所以不能按"全方法没人读"判，要看这一处定义之后到下一次
            // 定义之前有没有人读（跨块沿后继走）。
            while (true)
            {
                var blocks = current.Blocks.ToDictionary(block => block.Id);
                var rewritten = new Dictionary<int, SemanticBlock>();
                var exposed = new HashSet<int>();
                foreach (var block in current.Blocks)
                {
                    var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                    for (var index = 0; index < block.Statements.Length; index++)
                    {
                        var statement = block.Statements[index];
                        if (statement is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local { Id: var id },
                                Value: var value and (SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } or SemanticExpression.Field or SemanticExpression.Local)
                            }
                            && pieceValues.Contains(id)
                            && IsDeadAfter(blocks, block, index, id))
                        {
                            foreach (var operand in SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>())
                            {
                                exposed.Add(operand.Id);
                            }

                            continue;
                        }

                        kept.Add(statement);
                    }

                    if (kept.Count != block.Statements.Length)
                    {
                        rewritten[block.Id] = new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors);
                    }
                }

                if (rewritten.Count == 0)
                {
                    return current;
                }

                current = SemanticReachability.KeepReachable(current, rewritten);
                pieceValues.UnionWith(exposed);
            }
        }

        /// <summary>这处定义之后、下一次给同一局部赋值之前，没有任何路径（含异常边）读它。</summary>
        private static bool IsDeadAfter(IReadOnlyDictionary<int, SemanticBlock> blocks, SemanticBlock block, int index, int localId)
        {
            static bool Reads(SemanticStatement statement, int id) =>
                SemanticExpressionWalk.All(statement)
                    .OfType<SemanticExpression.Local>()
                    .Any(local => local.Id == id && !(statement is SemanticStatement.Assign assign && ReferenceEquals(assign.Target, local)));

            static bool Writes(SemanticStatement statement, int id) =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && target.Id == id;

            // 返回：(true=读到了, false=先被改写, null=块末未定; SawThrow=覆盖前是否存在可抛语句)。
            static (bool? Result, bool SawThrow) Scan(SemanticBlock block, int from, int id)
            {
                var sawThrow = false;
                for (var cursor = from; cursor < block.Statements.Length; cursor++)
                {
                    var statement = block.Statements[cursor];
                    if (Reads(statement, id))
                    {
                        return (true, sawThrow);
                    }

                    if (Writes(statement, id))
                    {
                        return (false, sawThrow || DeadLocalElimination.MayThrowStatement(statement));
                    }

                    if (DeadLocalElimination.MayThrowStatement(statement))
                    {
                        sawThrow = true;
                    }
                }

                return (null, sawThrow);
            }

            var visited = new HashSet<int> { block.Id };
            var pending = new Stack<int>();
            var (initial, initialThrow) = Scan(block, index + 1, localId);
            if (initial == true)
            {
                return false;
            }

            if (initial == false)
            {
                if (!initialThrow || block.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    return true;
                }

                foreach (var handler in block.ExceptionSuccessors)
                {
                    pending.Push(handler);
                }
            }
            else
            {
                foreach (var succ in SemanticReachability.Successors(block))
                {
                    pending.Push(succ);
                }
            }

            while (pending.Count > 0)
            {
                var next = pending.Pop();
                if (!visited.Add(next) || !blocks.TryGetValue(next, out var successor))
                {
                    continue;
                }

                var (decided, sawThrow) = Scan(successor, 0, localId);
                switch (decided)
                {
                    case true:
                        return false;
                    case false:
                        if (sawThrow && !successor.ExceptionSuccessors.IsDefaultOrEmpty)
                        {
                            foreach (var handler in successor.ExceptionSuccessors)
                            {
                                pending.Push(handler);
                            }
                        }

                        continue;
                    default:
                        foreach (var following in SemanticReachability.Successors(successor))
                        {
                            pending.Push(following);
                        }

                        break;
                }
            }

            return true;
        }

        /// <summary>
        /// 整颗拷贝对"已用完"状态的影响：目的槽重新开始一段生命；源是 sret 临时缓冲的话，搬走即用完
        /// （真正的变量被抄一份不算）。
        /// </summary>
        private void ApplyCopyConsumption(SemanticStatement? copyReplacement)
        {
            if (copyReplacement is not SemanticStatement.Assign { Target: SemanticExpression.Local copied, Value: SemanticExpression.Local source })
            {
                return;
            }

            _consumed.Remove(copied.Id);
            if ((slots.FirstOrDefault(slot => slot.Local.Id == source.Id)
                    ?? _active.Values.FirstOrDefault(slot => slot.Local.Id == source.Id)) is { } sourceSlot
                && _structureReturnOffsets.Contains(sourceSlot.Start))
            {
                _consumed.Add(source.Id);
            }
        }

        /// <summary>
        /// 整颗搬运的源是 sret 缓冲时，此刻缓冲里生效的是那次调用的专用局部（<see cref="DedicatedReturnLocals"/>），
        /// 不是做模板的槽局部：搬运读的是它，用完的也是它。
        /// </summary>
        private SemanticStatement? ActiveCopySource(SemanticStatement? replacement)
        {
            if (replacement is SemanticStatement.Assign { Value: SemanticExpression.Local source } assign
                && slots.FirstOrDefault(slot => slot.Local.Id == source.Id) is { } template
                && _active.TryGetValue(template.Start, out var active)
                && active.Local.Id != source.Id
                && active.Size == template.Size
                && SameType(active.Type, template.Type)
                && !_consumed.Contains(active.Local.Id))
            {
                return assign with { Value = active.Local };
            }

            return replacement;
        }

        /// <summary>
        /// 各块入口的（生效版本，已用完缓冲）状态：按 CFG 迭代到不动点。汇合取"所有前驱一致"（版本）与
        /// 交集（已用完）；没算过的前驱当作"什么都有"（顶），所以循环头第一轮不会被回边清空，
        /// 回边带回不同状态时再收缩。异常边也是边：落地点入口状态由整段受保护块决定。
        /// </summary>
        private Dictionary<int, (Dictionary<long, Slot> Active, HashSet<int> Consumed, Dictionary<long, int> Spills)> ComputeEntryStates(
            IReadOnlyDictionary<int, SemanticBlock> blocks,
            List<int> order)
        {
            var predecessors = Predecessors(method);
            var entry = new Dictionary<int, (Dictionary<long, Slot> Active, HashSet<int> Consumed, Dictionary<long, int> Spills)>();
            var exit = new Dictionary<int, (Dictionary<long, Slot> Active, HashSet<int> Consumed, Dictionary<long, int> Spills)>();
            var allSlots = slots.Select(slot => slot.Local.Id).ToHashSet();
            for (var round = 0; round < 8; round++)
            {
                var changed = false;
                foreach (var blockId in order)
                {
                    var block = blocks[blockId];
                    Dictionary<long, Slot>? active = null;
                    HashSet<int>? consumed = null;
                    Dictionary<long, int>? spills = null;
                    if (blockId == method.EntryBlockId || predecessors[blockId].IsDefaultOrEmpty)
                    {
                        active = [];
                        consumed = new HashSet<int>(_dedicatedTemplates);
                        spills = [];
                    }
                    else
                    {
                        foreach (var (predecessor, isException) in predecessors[blockId])
                        {
                            // 异常边不能继承受保护块出口处（抛出之后才可能发生）的版本切换与已消费标记：
                            // 仅合并受保护块入口与出口一致的稳定状态（即块内未变更部分），避免 catch/finally 错用版本。
                            var sourceMap = isException ? entry : exit;
                            if (!sourceMap.TryGetValue(predecessor, out var state))
                            {
                                continue;
                            }

                            if (isException && exit.TryGetValue(predecessor, out var predExit))
                            {
                                // 异常可能发生在 try 块任意一条语句处，仅保留入口与出口均一致的槽版本/spill 及两者的已消费交集。
                                var stableActive = new Dictionary<long, Slot>();
                                foreach (var (start, slot) in state.Active)
                                {
                                    if (predExit.Active.TryGetValue(start, out var exitSlot) && Representative(exitSlot) == Representative(slot))
                                    {
                                        stableActive[start] = slot;
                                    }
                                }

                                var stableConsumed = new HashSet<int>(state.Consumed);
                                stableConsumed.IntersectWith(predExit.Consumed);
                                var stableSpills = new Dictionary<long, int>();
                                foreach (var (off, spillId) in state.Spills)
                                {
                                    if (predExit.Spills.TryGetValue(off, out var exitSpill) && exitSpill == spillId)
                                    {
                                        stableSpills[off] = spillId;
                                    }
                                }

                                state = (stableActive, stableConsumed, stableSpills);
                            }

                            if (active is null)
                            {
                                active = new Dictionary<long, Slot>(state.Active);
                                consumed = new HashSet<int>(state.Consumed);
                                spills = new Dictionary<long, int>(state.Spills);
                                continue;
                            }

                            foreach (var start in active.Keys.ToArray())
                            {
                                if (!state.Active.TryGetValue(start, out var other))
                                {
                                    active.Remove(start);
                                }
                                else if (Representative(other) != Representative(active[start]))
                                {
                                    if (MergeVersions(active[start], other) is { } merged)
                                    {
                                        active[start] = merged;
                                    }
                                    else
                                    {
                                        active.Remove(start);
                                    }
                                }
                            }

                            consumed!.IntersectWith(state.Consumed);
                            foreach (var offset in spills!.Keys.ToArray())
                            {
                                if (!state.Spills.TryGetValue(offset, out var other) || other != spills[offset])
                                {
                                    spills.Remove(offset);
                                }
                            }
                        }

                        // 所有前驱都还没算过：入口块以外这种块只会在第一轮出现，先按"顶"处理。
                        active ??= [];
                        consumed ??= new HashSet<int>(allSlots);
                        spills ??= [];
                    }

                    entry[blockId] = (active, consumed, spills);
                    _active = new Dictionary<long, Slot>(active);
                    _consumed = new HashSet<int>(consumed);
                    _spills = new Dictionary<long, int>(spills);
                    SimulateBlock(block);
                    var next = (Active: _active, Consumed: _consumed, Spills: _spills);
                    if (!exit.TryGetValue(blockId, out var previous)
                        || !SameState(previous, next))
                    {
                        exit[blockId] = next;
                        changed = true;
                    }
                }

                if (!changed)
                {
                    break;
                }
            }

            return entry;
        }

        private static bool SameState(
            (Dictionary<long, Slot> Active, HashSet<int> Consumed, Dictionary<long, int> Spills) left,
            (Dictionary<long, Slot> Active, HashSet<int> Consumed, Dictionary<long, int> Spills) right) =>
            left.Consumed.SetEquals(right.Consumed)
            && left.Active.Count == right.Active.Count
            && left.Active.All(pair => right.Active.TryGetValue(pair.Key, out var other) && other == pair.Value)
            && left.Spills.Count == right.Spills.Count
            && left.Spills.All(pair => right.Spills.TryGetValue(pair.Key, out var other) && other == pair.Value);

        /// <summary>
        /// 没落在任何槽里的帧写：存的若是某颗槽的地址（<c>stp xzr, &amp;enumerator, [sp, #8]</c> 里的第二个），
        /// 记下这一格装着谁的地址；别的值就把这一格的记录作废。成对存时两格各 8 字节。
        /// </summary>
        private void RecordSpills(SemanticStatement.StoreIntrinsic store, long offset, ImmutableArray<SemanticExpression> values)
        {
            for (var index = 0; index < values.Length; index++)
            {
                var at = offset + index * 8;
                if (resolver.TryOffset(values[index], out var pointee)
                    && SlotAtIgnoringConsumed(pointee) is { } pointed
                    && pointed.Start == pointee)
                {
                    _spills[at] = pointed.Local.Id;
                }
                else
                {
                    _spills.Remove(at);
                    if (StoredWidth(store, values[index]) > 8)
                    {
                        _spills.Remove(at + 8);
                    }
                }
            }
        }

        private void SimulateBlock(SemanticBlock block)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                ActivateVersions(statement);
                ActivateValueStoreVersion(statement);
                ActivateByNextUse(statement, NextUseAfter(block, index));
                ActivateReferenceReuse(statement);
                if (wholeSlotCopies.TryGetValue(statement, out var copyReplacement))
                {
                    ApplyCopyConsumption(ActiveCopySource(copyReplacement));
                    continue;
                }

                var call = statement switch
                {
                    SemanticStatement.Expression { Value: SemanticExpression.Call direct } => direct,
                    SemanticStatement.Assign { Value: SemanticExpression.Call assigned } => assigned,
                    _ => null
                };
                if (call is not null)
                {
                    TryStructureReturnSlot(call, out _);
                    continue;
                }

                switch (statement)
                {
                    case SemanticStatement.StoreIntrinsic store
                        when TryStoreAccess(store, resolver, out var offset, out var values):
                        if (SlotAt(offset) is null
                            && SlotAtIgnoringConsumed(offset) is { } consumedSlot
                            && consumedSlot.Start == offset
                            && WritesWholeSlot(values, consumedSlot.Type))
                        {
                            _consumed.Remove(consumedSlot.Local.Id);
                        }
                        else if (TryZeroStore(statement, out var zeroed, out var zeroStart, out _)
                            && zeroStart == zeroed.Start)
                        {
                            _consumed.Remove(zeroed.Local.Id);
                        }
                        else if (SlotAt(offset) is null)
                        {
                            RecordSpills(store, offset, values);
                        }

                        break;
                }
            }
        }

        private static Dictionary<int, ImmutableArray<(int Id, bool IsException)>> Predecessors(SemanticMethod method)
        {
            var predecessors = method.Blocks.ToDictionary(block => block.Id, _ => ImmutableArray.CreateBuilder<(int Id, bool IsException)>());
            foreach (var block in method.Blocks)
            {
                foreach (var successor in SemanticReachability.StatementSuccessors(block))
                {
                    if (predecessors.TryGetValue(successor, out var list))
                    {
                        list.Add((block.Id, false));
                    }
                }

                foreach (var handler in block.ExceptionSuccessors)
                {
                    if (predecessors.TryGetValue(handler, out var list))
                    {
                        list.Add((block.Id, true));
                    }
                }
            }

            return predecessors.ToDictionary(entry => entry.Key, entry => entry.Value.ToImmutable());
        }

        /// <summary>
        /// 先按正常边走逆后序，落地点（只经异常边可达）排在后面：落地点的前驱是整段受保护的块，
        /// 只有它们全处理完，落地点入口的"生效版本 / 已用完缓冲"才算得出来。
        /// </summary>
        private static List<int> ReversePostOrder(SemanticMethod method, IReadOnlyDictionary<int, SemanticBlock> blocks)
        {
            var seen = new HashSet<int>();
            var order = new List<int>();
            void Walk(IEnumerable<int> roots, bool exceptionEdges)
            {
                // 所有根共用一份后序：落地点之间的 φ 拷贝块 → 处理器入口这种边，逆后序才会把前者排在前面。
                var post = new List<int>();
                void Visit(int current)
                {
                    if (!seen.Add(current) || !blocks.TryGetValue(current, out var block))
                    {
                        return;
                    }

                    var successors = exceptionEdges
                        ? SemanticReachability.Successors(block)
                        : SemanticReachability.StatementSuccessors(block);
                    foreach (var successor in successors)
                    {
                        Visit(successor);
                    }

                    post.Add(current);
                }

                foreach (var root in roots)
                {
                    Visit(root);
                }

                post.Reverse();
                order.AddRange(post);
            }

            Walk([method.EntryBlockId], exceptionEdges: false);
            // 落地点：从所有受保护块的异常边出发，一次逆后序补上（落地点之间还有 φ 拷贝块与再挂的异常边）。
            Walk(
                method.Blocks
                    .Where(block => !block.ExceptionSuccessors.IsDefaultOrEmpty)
                    .SelectMany(block => block.ExceptionSuccessors)
                    .Distinct()
                    .ToArray(),
                exceptionEdges: true);

            foreach (var block in method.Blocks)
            {
                if (seen.Add(block.Id))
                {
                    order.Add(block.Id);
                }
            }

            return order;
        }

        /// <summary>从没整颗赋过值的槽（逐字段写的 async 状态机）在入口声明成 <c>default</c>。</summary>
        private SemanticMethod DeclareSlots(SemanticMethod current)
        {
            var declarations = _static
                .Where(slot => !_wholeAssigned.Contains(slot.Local.Id) && !slot.IsScalar)
                .Select(slot => (SemanticStatement)new SemanticStatement.Assign(
                    slot.Local,
                    new SemanticExpression.RuntimeIntrinsic("Default", [], slot.Local.Type, slot.Local.Evidence),
                    slot.Local.Evidence))
                .ToArray();
            if (declarations.Length == 0 || current.Blocks.FirstOrDefault(block => block.Id == current.EntryBlockId) is not { } entry)
            {
                return current;
            }

            return SemanticReachability.KeepReachable(
                current,
                new Dictionary<int, SemanticBlock>
                {
                    [entry.Id] = new SemanticBlock(entry.Id, [.. declarations, .. entry.Statements], entry.ExceptionSuccessors)
                });
        }

        /// <summary>偏移落在哪个槽里：复用缓冲只认当前生效的那一版，其它槽是方法级的。</summary>
        /// <summary>
        /// <c>load.compound_part(X, k)</c> 的 4×lane 处是不是**另一颗标量槽**的起点。
        /// 三种基址都认：槽局部本身、槽局部的前身（唯一赋值是帧读）、直接写出来的帧地址。
        /// 只认"落在另一颗标量槽起点"这一种：落在基址自己那颗槽里的是值内部的 lane
        /// （`Vector4.y` 之类，交给字段/lane 折叠），落在大槽中间的不动。
        /// 例外是一次帧读（<c>ldp s2, s1, [sp, #76]</c>）的 4 字节 lane 越过起点那颗槽、落进旁边一颗结构体槽：栈着色让 float 的溢出格
        /// 和后来的一颗 Vector4 共用这几格，这一路读的是那颗槽在这个位移上的 4 字节（sa VehicleDamage.DamageApplication 的
        /// <c>damageForce.normalized</c> 三个分量）。整次读改写到起点那颗 float 上，这一路就成了越过 float 去读，值丢了。
        /// </summary>
        private bool TryLaneNeighbourSlot(
            SemanticExpression expression,
            out SemanticExpression? neighbour)
        {
            neighbour = null;
            // 两种形状一起认：`load.compound_part(槽, k)` 的 k 是 **4 字节 lane 序号**，
            // `load.unknown/load.compound(槽, off)` 的 off 是**字节位移**——
            // 两者都是"基址 + 常量"，落到另一颗标量槽起点时读的就是那颗槽。
            long addressDelta;
            SemanticExpression laneBase;
            Slot? owner = null;
            var laneRead = false;
            // 一路的宽度：降层按指令记在读宽上（`ldp s6, s0` 每路 4 字节、`ldp d8, d9` 每路 8 字节）；没记的按 4 字节 lane。
            var laneBytes = 4;
            var laneWidthKnown = false;
            switch (expression)
            {
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var part, var laneArgument]
                } lanePart when SemanticConstants.TryInt64(laneArgument, out var laneIndex)
                    && laneIndex is >= 0 and <= 7:
                    laneBase = part;
                    laneBytes = lanePart.AccessWidth is 4 or 8 ? lanePart.AccessWidth : 4;
                    laneWidthKnown = lanePart.AccessWidth is 4 or 8;
                    addressDelta = laneBytes * laneIndex;
                    laneRead = true;
                    break;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 2
                } whole when SemanticConstants.TryInt64(whole.Arguments[1], out var byteOffset):
                    laneBase = whole.Arguments[0];
                    addressDelta = byteOffset;
                    break;
                default:
                    return false;
            }

            long? origin = null;
            if (laneBase is SemanticExpression.Local laneLocal)
            {
                owner = SlotOfLocal(laneLocal.Id);
                if (owner is not null)
                {
                    origin = owner.Start;
                }
                else if (resolver.TryDefinition(laneLocal.Id, out var definition))
                {
                    // 前身是帧读（`load_result = load.compound(sp, 56)`）时，lane 读读的是
                    // **被读进来的那段内存**的 lane：地址就是那次读的帧位移。经这颗值去读（`load.unknown(X, 16)`）
                    // 读的是 X 指向的内存，不是 X 所在那一格往后：只有 lane 读能这样看穿。
                    if (laneRead
                        && definition is SemanticExpression.RuntimeIntrinsic load
                        && TryLoadAccess(load, resolver, out var loadedOffset, out _))
                    {
                        origin = loadedOffset;
                    }
                    else if (resolver.TryOffset(definition, out var definitionOffset))
                    {
                        origin = definitionOffset;
                    }
                }
            }
            else if (resolver.TryOffset(laneBase, out var directOffset))
            {
                origin = directOffset;
            }

            if (origin is not { } start)
            {
                return false;
            }

            var address = start + addressDelta;

            // 一路按指令宽度正好盖住一整颗槽：这一路就是那颗槽的值，不论槽是标量还是结构体，起点那颗也一样（读宽等于槽宽，不是它的首字段）。
            // Newtonsoft JsonSerializer.PopulateInternal 的 `ldp x4, x3, [sp, #0x20]` 读回两颗相邻的 8 字节 Nullable 出参、各自整颗交给 ResetReader：
            // 以前第 0 路被解成起点那颗的 hasValue，第 1 路成了「越过它再读 8 字节」（结构体槽不算邻居）。
            if (laneRead
                && laneWidthKnown
                && SlotAt(address) is { } exact
                && exact.Start == address
                && exact.End - exact.Start == laneBytes)
            {
                neighbour = exact.Local;
                return true;
            }

            if (owner is not null && owner.Contains(address))
            {
                return false;
            }

            // 落在另一颗结构体槽里的一路（`ldp s6, s0, [sp, #0xfc]`：s6 是 rotation.w，s0 已经是紧挨着的 position.x）：读那颗槽在那个位移上的字段。
            // 类型还没定的一路按指令记的宽度认（Cinemachine InternalUpdateCameraState 以前把这一路写成 `rotation.w.y`，CS1061）。
            if (laneRead
                && SlotAt(address) is { IsScalar: false } enclosing
                && !ReferenceEquals(enclosing, owner)
                && !ReferenceEquals(enclosing, SlotAt(start))
                && (TypeByteWidth(expression.Type) == 4 && expression.Type is TypeConstraint.Float or TypeConstraint.Integer
                    || expression.Type is TypeConstraint.Unknown && expression is SemanticExpression.RuntimeIntrinsic { AccessWidth: 4 })
                && address + 4 <= enclosing.End)
            {
                neighbour = new SemanticExpression.RuntimeIntrinsic(
                    "load.unknown",
                    [enclosing.Local, Constant(address - enclosing.Start, expression.Evidence)],
                    expression.Type,
                    expression.Evidence)
                {
                    AccessWidth = 4
                };
                return true;
            }

            if (SlotAt(address) is not { } candidate
                || candidate.Start != address
                || !candidate.IsScalar
                || candidate.End - candidate.Start > 8
                || ReferenceEquals(candidate, owner))
            {
                return false;
            }

            neighbour = candidate.Local;
            return true;
        }

        /// <summary>这颗局部是哪一颗槽（lane 读要按槽地址回推邻居）。</summary>
        private Slot? SlotOfLocal(int localId) =>
            _active.Values.FirstOrDefault(slot => slot.Local.Id == localId)
            ?? _static.FirstOrDefault(slot => slot.Local.Id == localId)
            ?? _versioned.FirstOrDefault(slot => slot.Local.Id == localId);

        private Slot? SlotAt(long offset)
        {
            foreach (var active in _active.Values)
            {
                if (active.Contains(offset) && !_consumed.Contains(active.Local.Id))
                {
                    return active;
                }
            }

            return _static.FirstOrDefault(slot => slot.Contains(offset) && !_consumed.Contains(slot.Local.Id));
        }

        /// <summary>
        /// 局部的定义就是落在某个槽里的帧地址：所有使用都已按地址改写，定义本身是死的。
        /// 复用缓冲不算——版本没生效的地方读它仍是原样，定义还得留着。
        /// </summary>
        private bool IsDeadAddressDefinition(SemanticStatement statement) =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
            && resolver.IsAddressDefinition(target.Id)
            && resolver.TryOffset(value, out var offset)
            && _static.Exists(slot => slot.Contains(offset))
            && !_versioned.Exists(slot => slot.Contains(offset));

        /// <summary>
        /// 帧上一次清零落在一颗结构体槽里（见 <see cref="IsFieldAlignedZeroFill"/>）：整颗时 <c>slot = default</c>，否则落在里面的每个字段各写一次 default
        /// （相对槽局部的写，后面的字段折叠收成 <c>slot.f = default</c>）。
        /// </summary>
        private List<SemanticStatement>? RewriteZeroFill(SemanticStatement statement)
        {
            if (!TryFrameZeroFill(statement, resolver, out var start, out var size, out var evidence))
            {
                return null;
            }

            if (SlotAt(start) is not { } slot
                || !IsFieldAlignedZeroFill(slot, start, size, lookup, method.Method.DeclaringType))
            {
                // 区间由几颗整槽铺成：各自清成 default。
                if (SlotsTilingZeroFill(_static, start, size, _accessRanges ??= ZeroFillAccessRanges(method, resolver)) is not { } tiling
                    || tiling.Exists(tile => !ReferenceEquals(SlotAt(tile.Start), tile)))
                {
                    return null;
                }

                Folded++;
                foreach (var tile in tiling)
                {
                    _wholeAssigned.Add(tile.Local.Id);
                }

                return [.. tiling.Select(tile => (SemanticStatement)new SemanticStatement.Assign(
                    tile.Local,
                    new SemanticExpression.RuntimeIntrinsic("Default", [], tile.Local.Type, evidence),
                    evidence))];
            }

            Folded++;
            if (start == slot.Start && SizesAgree(size, slot.Size))
            {
                _wholeAssigned.Add(slot.Local.Id);
                return [new SemanticStatement.Assign(slot.Local, new SemanticExpression.RuntimeIntrinsic("Default", [], slot.Local.Type, evidence), evidence)];
            }

            _writtenSlots.Add(slot.Local.Id);
            return [.. FieldsCovering(slot.Type, start - slot.Start, Math.Min(start + size - slot.Start, slot.Size), lookup!, method.Method.DeclaringType)!
                .Select(field => (SemanticStatement)new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    [new SemanticExpression.RuntimeIntrinsic("Default", [], field.Type, evidence), slot.Local, Constant(field.Offset, evidence)],
                    evidence)
                {
                    AccessWidth = field.Size
                })];
        }

        /// <summary>连续几条把常量 0 写进同一个槽、合起来盖住整槽 → <c>slot = default</c>。</summary>
        private bool TryCollapseZeroFill(ImmutableArray<SemanticStatement> statements, ref int index, out SemanticStatement filled)
        {
            filled = null!;
            if (!TryZeroStore(statements[index], out var slot, out var start, out var end))
            {
                return false;
            }

            // `str xzr, [sp]; str wzr, [sp, #8]` 之间常夹着别的语句（读实参、算地址）；只要那些语句不碰这个槽，
            // 零写就还是同一次清零。
            var covered = new List<(long Start, long End)> { (start, end) };
            var zeroIndices = new List<int> { index };
            for (var next = index + 1; next < statements.Length; next++)
            {
                if (TryZeroStore(statements[next], out var other, out var otherStart, out var otherEnd) && other == slot)
                {
                    covered.Add((otherStart, otherEnd));
                    zeroIndices.Add(next);
                    continue;
                }

                if (TouchesSlot(statements[next], slot))
                {
                    break;
                }
            }

            if (!Covers(covered, slot.Start, slot.End))
            {
                return false;
            }

            Folded += zeroIndices.Count;
            _wholeAssigned.Add(slot.Local.Id);
            foreach (var dropped in zeroIndices.Skip(1))
            {
                _droppedZeroStores.Add(statements[dropped]);
            }

            filled = new SemanticStatement.Assign(
                slot.Local,
                new SemanticExpression.RuntimeIntrinsic("Default", [], slot.Local.Type, statements[index].Evidence),
                statements[index].Evidence);
            return true;
        }

        /// <summary>
        /// 合并同块内连续/重叠的帧清零写（如编译器针对未对齐子缓冲展开的 <c>stp qzr, qzr</c> + 尾部重叠 <c>str xzr</c>）：
        /// 单条指令可能起止于结构体填充字节或切在某颗槽中间，但并集区间 <c>[minStart, maxEnd)</c> 完整覆盖了区间内每一颗未分版本槽
        /// 且区间外无原始帧读时，整段还原为各槽的 <c>0 / null / default</c> 赋值。
        /// </summary>
        private bool TryCollapseMultiSlotZeroFill(
            ImmutableArray<SemanticStatement> statements,
            int index,
            out List<SemanticStatement> assignments)
        {
            assignments = null!;
            if (!TryAnyFrameZeroStore(statements[index], out var minStart, out var maxEnd))
            {
                return false;
            }

            var candidates = new List<(int Index, long Start, long End)>();
            for (var next = index + 1; next < statements.Length; next++)
            {
                if (_droppedZeroStores.Contains(statements[next]))
                {
                    continue;
                }

                if (TryAnyFrameZeroStore(statements[next], out var otherStart, out var otherEnd))
                {
                    candidates.Add((next, otherStart, otherEnd));
                    continue;
                }

                if (!IsFrameIndependentStatement(statements[next]))
                {
                    break;
                }
            }

            var used = new List<int> { index };
            var merged = true;
            while (merged)
            {
                merged = false;
                for (var i = candidates.Count - 1; i >= 0; i--)
                {
                    var candidate = candidates[i];
                    if (candidate.Start <= maxEnd && candidate.End >= minStart)
                    {
                        minStart = Math.Min(minStart, candidate.Start);
                        maxEnd = Math.Max(maxEnd, candidate.End);
                        used.Add(candidate.Index);
                        candidates.RemoveAt(i);
                        merged = true;
                    }
                }
            }

            if (used.Count < 2 && SlotAt(minStart) is not null)
            {
                return false;
            }

            var span = maxEnd - minStart;
            if (span is <= 0 or > int.MaxValue
                || ZeroedSlots(minStart, (int)span) is not { Count: > 0 } zeroed
                || HasExternalFrameReadOutsideSlots(minStart, maxEnd, zeroed))
            {
                return false;
            }

            var evidence = statements[index].Evidence;
            var zero = new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Unknown, evidence), evidence);
            assignments = new List<SemanticStatement>(zeroed.Count);
            foreach (var target in zeroed)
            {
                _consumed.Remove(target.Local.Id);
                _wholeAssigned.Add(target.Local.Id);
                var value = target.IsScalar
                    ? StoredIntoScalar(target, zero, (int)target.Size)
                    : new SemanticExpression.RuntimeIntrinsic("Default", [], target.Local.Type, evidence);
                assignments.Add(new SemanticStatement.Assign(target.Local, value, evidence));
            }

            Folded += used.Count;
            foreach (var dropped in used)
            {
                if (dropped != index)
                {
                    _droppedZeroStores.Add(statements[dropped]);
                }
            }

            return true;
        }

        private bool TryAnyFrameZeroStore(SemanticStatement statement, out long start, out long end)
        {
            start = end = 0;
            if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                || !TryStoreAccess(store, resolver, out var offset, out var values)
                || values.Length == 0
                || !values.All(value => SemanticConstants.TryInt64(value, out var zero) && zero == 0))
            {
                return false;
            }

            var width = store.AccessWidth > 0 ? store.AccessWidth : values.Sum(value => StoredWidth(store, value));
            if (width <= 0)
            {
                return false;
            }

            start = offset;
            end = offset + width;
            return true;
        }

        private bool IsFrameIndependentStatement(SemanticStatement statement)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local } assign)
            {
                return false;
            }

            foreach (var expr in SemanticExpressionWalk.All(assign.Value))
            {
                if (expr is SemanticExpression.Call or SemanticExpression.NewObject
                    || expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" }
                    || resolver.TryOffset(expr, out _))
                {
                    return false;
                }
            }

            return true;
        }

        private bool HasExternalFrameReadOutsideSlots(long start, long end, List<Slot> covered)
        {
            foreach (var block in method.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    foreach (var expr in SemanticExpressionWalk.All(statement))
                    {
                        if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                            && TryLoadAccess(load, resolver, out var loaded, out var width))
                        {
                            var loadEnd = loaded + width;
                            if (loaded < end && start < loadEnd
                                && !covered.Exists(slot => slot.Start <= loaded && loadEnd <= slot.End))
                            {
                                return true;
                            }
                        }
                        else if (expr is SemanticExpression.Call call)
                        {
                            if (call.Receiver is { } r && resolver.TryOffset(r, out var ro) && ro >= start && ro < end
                                && !covered.Exists(slot => slot.Contains(ro)))
                            {
                                return true;
                            }

                            foreach (var arg in call.Arguments)
                            {
                                if (resolver.TryOffset(arg, out var ao) && ao >= start && ao < end
                                    && !covered.Exists(slot => slot.Contains(ao)))
                                {
                                    return true;
                                }
                            }
                        }
                        else if (expr is SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                                 && name.StartsWith("call.", StringComparison.Ordinal))
                        {
                            foreach (var arg in intrinsic.Arguments)
                            {
                                if (resolver.TryOffset(arg, out var ao) && ao >= start && ao < end
                                    && !covered.Exists(slot => slot.Contains(ao)))
                                {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }

            return false;
        }

        /// <summary>语句里有没有落进这个槽的帧地址（读写基址、取址实参都算）。</summary>
        private bool TouchesSlot(SemanticStatement statement, Slot slot)
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (resolver.TryOffset(expression, out var offset) && slot.Contains(offset))
                {
                    return true;
                }

                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                    && TryLoadAccess(load, resolver, out var loadOffset, out _)
                    && slot.Contains(loadOffset))
                {
                    return true;
                }
            }

            return statement is SemanticStatement.StoreIntrinsic store
                && TryStoreAccess(store, resolver, out var storeOffset, out _)
                && slot.Contains(storeOffset);
        }

        /// <summary>
        /// 这条写把槽写满了：写宽未知（0）或不小于槽宽；或者比槽窄（寄存器约定：首寄存器 / 首 lane 代表整颗值），没盖住的
        /// [起点 + 写宽, 槽尾) 由同块别的写补上——往后看，头一条碰到这颗槽的语句就是落进这段的写（什么值都算：整颗赋值多写的那段随后被盖掉，
        /// 比一对 q 寄存器宽的 Matrix4x4、List 枚举器、ObscuredDouble 都这样分几次写完）；往前看，最近一条碰到这颗槽的语句往这段里写的是
        /// 这颗值往后的那一段（调度把尾巴排到了头前面）。尾巴先写成了别的值（g2 GameCamera.HandleIntroSequence：<c>str wzr</c> 先清 z、
        /// <c>str d0</c> 再写 x、y）、补上之前槽先被用了（读、取址），或同块没人写时都不算：收成整颗会拿寄存器里没写出去的旧 lane 当尾巴（错码）。
        /// 整颗值不在首路时不是这种窄写（trench SoundManager.UpdateMusic 里 il2cpp try/finally 记账的 <c>stp xzr, &amp;enumerator</c>：
        /// 第二路是按地址交出的那颗枚举器），照旧。
        /// </summary>
        private bool CompletesSlot(
            SemanticStatement.StoreIntrinsic store,
            Slot slot,
            long offset,
            ImmutableArray<SemanticExpression> values,
            SemanticExpression whole)
        {
            if (store.AccessWidth == 0 || store.AccessWidth >= slot.Size || !SameStoredValue(values[0], whole))
            {
                return true;
            }

            var tail = offset + store.AccessWidth;
            for (var index = _statementIndex + 1; index < _blockStatements.Length; index++)
            {
                if (TailStore(_blockStatements[index], slot, tail) is not null)
                {
                    return true;
                }

                if (TouchesSlot(_blockStatements[index], slot))
                {
                    break;
                }
            }

            for (var index = _statementIndex - 1; index >= 0; index--)
            {
                if (TailStore(_blockStatements[index], slot, tail) is { } earlier)
                {
                    return TryStoreAccess(earlier, resolver, out var at, out var written) && ContinuesWhole(written[0], whole, at - offset);
                }

                if (TouchesSlot(_blockStatements[index], slot))
                {
                    break;
                }
            }

            return false;
        }

        /// <summary>落进槽里 [<paramref name="tail"/>, 槽尾) 的写。</summary>
        private SemanticStatement.StoreIntrinsic? TailStore(SemanticStatement statement, Slot slot, long tail) =>
            statement is SemanticStatement.StoreIntrinsic store
            && TryStoreAccess(store, resolver, out var at, out _)
            && at < slot.End
            && at + Math.Max(store.AccessWidth, 1) > tail
                ? store
                : null;

        /// <summary><paramref name="lane"/> 是 <paramref name="whole"/> 往后 <paramref name="delta"/> 字节的那一段：它的字段、它的 lane，或同一基址上接着读出的那一段。</summary>
        private bool ContinuesWhole(SemanticExpression lane, SemanticExpression whole, long delta) =>
            Defined(lane) is var defined
            && (IsFieldOf(defined, whole)
                || defined is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var aggregate, ..] } && SameStoredValue(aggregate, whole)
                || ContinuesRead(lane, whole, delta));

        private bool TryZeroStore(SemanticStatement statement, out Slot slot, out long start, out long end)
        {
            slot = null!;
            start = end = 0;
            if (statement is not SemanticStatement.StoreIntrinsic store
                || !TryStoreAccess(store, resolver, out var offset, out var values)
                || !values.All(value => SemanticConstants.TryInt64(value, out var zero) && zero == 0))
            {
                return false;
            }

            var width = values.Sum(value => StoredWidth(store, value));
            // 清零常按 16 字节对齐多写几个填充字节（56 字节的结构体用 32+16+8 清）：越过槽尾的部分只要还在
            // 该槽按 16 对齐的填充里，仍算清这一槽。
            if (SlotAt(offset) is not { } found
                || found.IsScalar
                || offset + width > found.Start + (found.Size + 15) / 16 * 16)
            {
                return false;
            }

            slot = found;
            start = offset;
            end = Math.Min(offset + width, found.End);
            return true;
        }

        /// <summary>
        /// 成对的 q 寄存器写（一路 16 字节）把比一路宽的结构体当整颗写进槽：按「lane 0 寄存器 = 整颗值」，第一路就是那颗值，
        /// 落在结构体范围里的其余各路得是同一颗值往后的那几段——同一基址上相隔一路宽的读，或那颗值的字段——才是整颗拷贝
        /// （sa CrouchAimState.UpdateAnimsAll：<c>ldp q1, q0, [x0, #0x80]; stp q1, q0, [sp, #0x20]</c> 拷 32 字节的 AnimId）。
        /// 别的路是另一颗值（改了后半的字段再写回）时，当成残值丢掉就丢了真数据，不当整颗写；整颗值不在第一路时更不是。
        /// </summary>
        private bool WideLanesContinue(
            SemanticStatement.StoreIntrinsic store,
            ImmutableArray<SemanticExpression> values,
            Slot slot,
            SemanticExpression whole)
        {
            var lane = values.Length > 1 ? store.AccessWidth / values.Length : 0;
            if (lane < 16)
            {
                return true;
            }

            if (!SameStoredValue(values[0], whole))
            {
                return false;
            }

            for (var index = 1; index < values.Length && (long)index * lane < slot.Size; index++)
            {
                if (!IsFieldOf(values[index], whole) && !ContinuesRead(values[index], whole, (long)index * lane))
                {
                    return false;
                }
            }

            return true;
        }

        /// <summary>成对写里落在槽内的路数（一路宽取自指令）：结构体比一路窄时只有第 0 路；不知道一路多宽时算全部。</summary>
        private static int LanesInSlot(SemanticStatement.StoreIntrinsic store, int valueCount, Slot slot)
        {
            if (valueCount < 2 || store.AccessWidth <= 0 || store.AccessWidth % valueCount != 0 || slot.Size <= 0)
            {
                return valueCount;
            }

            var lane = store.AccessWidth / valueCount;
            return (int)Math.Clamp((slot.Size + lane - 1) / lane, 1, valueCount);
        }

        /// <summary>
        /// 整颗值之后、落在槽外的各路（<c>stp q0, q1</c> 的 q0 是整颗 Vector3、q1 是旁边另一颗槽的 float；<c>stp d0, d1</c> 是相邻两颗 Vector2）
        /// 是别的帧格的写：各拆成一条单路写重走一遍改写，落在槽上就是那颗槽的赋值，落空留成原地址的写（之后由帧暂存死写消除判死活）。
        /// 当残值丢掉的话那颗槽就少了这次定义（tr LTBezier..ctor：序言 <c>stp q0, q1, [sp, #0x40]</c> 溢出 a 和 a.y，循环里
        /// <c>ldp q0, q1</c> 读回上一点的 x / y；丢了 a.y 那一路，y 槽只剩循环末尾一个定义，被当成单定义代入，第一圈读错）。
        /// </summary>
        private SemanticStatement? TrailingLanes(
            SemanticStatement.StoreIntrinsic store,
            ImmutableArray<SemanticExpression> values,
            int first,
            SemanticStatement assigned,
            List<SemanticStatement> output)
        {
            var lane = store.AccessWidth / values.Length;
            output.Add(assigned);
            for (var index = first; index < values.Length - 1; index++)
            {
                if (RewriteStatement(SingleLaneStore(store, values.Length, values[index], (long)index * lane, lane), output) is { } rewritten)
                {
                    output.Add(rewritten);
                }
            }

            return RewriteStatement(SingleLaneStore(store, values.Length, values[^1], (long)(values.Length - 1) * lane, lane), output);
        }

        /// <summary>
        /// 槽外的各路能不能各自当成一条独立写：落在从没有槽碰过的帧格上，或正好落在一颗槽的起点、这一路里没有别的槽，
        /// 而且写的就是那颗槽——同宽、整数常量（按槽宽收窄）、同类型的整颗值、与槽同宽的数（q 寄存器第 0 条 lane 上的 float）。
        /// 8 字节的引用写进 4 字节的 int 槽这种对不上的，整条不拆（宁可留成原写），不然就把指针的低半写成了 int。
        /// </summary>
        private bool TrailingLanesFit(
            SemanticStatement.StoreIntrinsic store,
            ImmutableArray<SemanticExpression> values,
            int first,
            long offset)
        {
            var lane = store.AccessWidth / values.Length;
            for (var index = first; index < values.Length; index++)
            {
                if (!TrailingLaneFits(values[index], offset + (long)index * lane, lane))
                {
                    return false;
                }
            }

            return true;
        }

        private bool TrailingLaneFits(SemanticExpression value, long start, int lane)
        {
            var overlapping = slots.Where(other => other.Start < start + lane && start < other.End).ToList();
            if (overlapping.Count == 0)
            {
                return true;
            }

            // 整个落在旁边一颗结构体槽里（栈着色让 float 溢出格和后来的一颗 Vector4 共用这几格，`stp s0, s1, [sp, #76]` 的第二路
            // 是 76 处 float 之后那颗 Vector4 的头 4 字节）：是那颗值的一次部分写，交给字段折叠。不拆的话整条按起点那颗 float
            // 改写，写越过槽尾，这一路就丢了（sa VehicleDamage.DamageApplication 的 damageForce.normalized）。
            if (overlapping is [{ IsScalar: false } enclosing] && enclosing.Start <= start && start + lane <= enclosing.End)
            {
                return true;
            }

            // 宽清零的一路（`stp qzr, qzr` 的后 16 字节等）盖住一颗或多颗完整槽（槽间/槽尾允许存在无槽填充字节）：
            // 拆成单路清零写后再经 RewriteStatement 的 ZeroedSlots 分支即可把区间内每颗槽各自清成 0 / default。
            if (SemanticConstants.TryInt64(value, out var zeroBits)
                && zeroBits == 0
                && ZeroedSlots(start, lane) is { Count: > 0 })
            {
                return true;
            }

            return overlapping is [var laneSlot]
                && laneSlot.Start == start
                && (laneSlot.Size == lane
                    || value is SemanticExpression.Constant { Type: TypeConstraint.Integer }
                    || value.Type is TypeConstraint.ManagedValue { Type: var valueType } && SameType(valueType, laneSlot.Type)
                    || value.Type is TypeConstraint.Float or TypeConstraint.Integer
                       && TypeByteWidth(value.Type) == laneSlot.Size);
        }

        /// <summary>
        /// 成对写的后几路落在槽外、但某一路与相邻不匹配的槽重叠（例如栈着色把 16 字节 Quaternion 和 12 字节 Vector3 排在同一偏移）：
        /// 绝不能把整条成对写压进前一颗槽（那会静默丢弃槽外那几路的内存写）；落得上槽的路照常改写，不匹配的路拆成原帧地址上的单路写留给下一轮。
        /// </summary>
        private SemanticStatement? SplitLanesKeepingMismatched(
            SemanticStatement.StoreIntrinsic store,
            ImmutableArray<SemanticExpression> values,
            ImmutableArray<SemanticExpression> rewrittenValues,
            int inside,
            long offset,
            List<SemanticStatement> output)
        {
            var lane = store.AccessWidth / values.Length;
            SemanticStatement? last = null;
            for (var index = 0; index < values.Length; index++)
            {
                var laneOffset = (long)index * lane;
                var piece = index < inside || TrailingLaneFits(rewrittenValues[index], offset + laneOffset, lane)
                    ? RewriteStatement(SingleLaneStore(store, values.Length, values[index], laneOffset, lane), output)
                    : SingleLaneStore(store, values.Length, rewrittenValues[index], laneOffset, lane);
                if (piece is null)
                {
                    continue;
                }

                if (last is not null)
                {
                    output.Add(last);
                }

                last = piece;
            }

            return last;
        }

        /// <summary>成对写从 <paramref name="slot"/> 里 <paramref name="relative"/> 处写起，前几路的起点还在槽里（每路的宽度按指令）；不是成对写、宽度说不清为 null。</summary>
        private static int? LanesOn(SemanticStatement.StoreIntrinsic store, int valueCount, Slot slot, long relative)
        {
            if (store.Name != "store.compound" || valueCount < 2 || store.AccessWidth <= 0 || store.AccessWidth % valueCount != 0)
            {
                return null;
            }

            var lane = store.AccessWidth / valueCount;
            return (int)Math.Clamp((slot.Size - relative + lane - 1) / lane, 1, valueCount);
        }

        /// <summary>成对写的每一路单独成一条写，各自重走一遍改写。</summary>
        private SemanticStatement? SplitLanes(SemanticStatement.StoreIntrinsic store, ImmutableArray<SemanticExpression> values, List<SemanticStatement> output)
        {
            var lane = store.AccessWidth / values.Length;
            for (var index = 0; index < values.Length - 1; index++)
            {
                if (RewriteStatement(SingleLaneStore(store, values.Length, values[index], (long)index * lane, lane), output) is { } rewritten)
                {
                    output.Add(rewritten);
                }
            }

            return RewriteStatement(SingleLaneStore(store, values.Length, values[^1], (long)(values.Length - 1) * lane, lane), output);
        }

        /// <summary>成对写的一路单独成一条写：16 字节一路是 q 寄存器的写，和降层给 <c>str q</c> 的形状一样。</summary>
        private static SemanticStatement.StoreIntrinsic SingleLaneStore(
            SemanticStatement.StoreIntrinsic store,
            int valueCount,
            SemanticExpression value,
            long laneOffset,
            int width)
        {
            var single = FrameLaneStore(store, valueCount, value, laneOffset, width);
            return width >= 16 ? single with { Name = "store.compound" } : single;
        }

        /// <summary>
        /// 两颗值都是同一基址上的读（经只赋值一次的局部看过去），<paramref name="lane"/> 正好在 <paramref name="whole"/> 往后 <paramref name="delta"/> 字节。
        /// 整颗值常在降层时就按地址解成了字段（g3 DataTime.LoadData 的 <c>this.days_prev</c>、PatrolRewardsManager.get_ExpPerHour 的静态
        /// <c>NumberCalculator.userExpPerLvl</c>），后面那一路落在字段中间、仍是一次读（<c>load.compound(this, 0x68)</c>）：字段换回它在基址上的起点再比。
        /// </summary>
        private bool ContinuesRead(SemanticExpression lane, SemanticExpression whole, long delta) =>
            ReadAt(lane) is var (laneBase, laneOffset)
            && (ReadAt(whole) is var (wholeBase, wholeOffset)
                    && SemanticDefinitions.StructurallyEqual(laneBase, wholeBase)
                    && laneOffset == wholeOffset + delta
                || FieldStart(whole, laneBase) is { } start && laneOffset == start + delta);

        /// <summary>
        /// 整颗值是字段读、<paramref name="laneBase"/> 正是那个字段所在的基址时，字段在基址上的起点：
        /// 引用类型接收者上的实例字段按含对象头的位移；静态字段按 <c>klass-&gt;static_fields</c> 里的位移，基址得是同一个类的那一格。
        /// </summary>
        private long? FieldStart(SemanticExpression whole, SemanticExpression laneBase)
        {
            if (lookup is null || Defined(whole) is not SemanticExpression.Field field)
            {
                return null;
            }

            var context = method.Method.DeclaringType;
            if (!field.IsStatic)
            {
                return field.Receiver is { Type: TypeConstraint.ManagedReference { Type: { } owner } } receiver
                    && lookup.IsValueType(owner, context) != true
                    && SemanticDefinitions.StructurallyEqual(Defined(receiver), Defined(laneBase))
                        ? lookup.InstanceFieldOffset(field.Key)
                        : null;
            }

            return lookup is IStaticFieldLookup { StaticFieldsDisplacement: { } displacement } statics
                && Defined(laneBase) is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [{ Type: TypeConstraint.ManagedReference { Type: { } klass } }, var slot]
                }
                && SemanticConstants.TryInt64(slot, out var at)
                && at == displacement
                && TypeKey.SameDefinition(klass, field.Key.DeclaringType)
                    ? statics.StaticFieldOffset(field.Key)
                    : null;
        }

        private SemanticExpression Defined(SemanticExpression value)
        {
            for (var depth = 0;
                 depth < 8 && value is SemanticExpression.Local local && resolver.TryDefinition(local.Id, out var defined);
                 depth++)
            {
                value = defined;
            }

            return value;
        }

        private (SemanticExpression Base, long Offset)? ReadAt(SemanticExpression value)
        {
            for (var depth = 0;
                 depth < 8 && value is SemanticExpression.Local local && resolver.TryDefinition(local.Id, out var defined);
                 depth++)
            {
                value = defined;
            }

            if (value is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var basis, .. var rest] })
            {
                return null;
            }

            if (rest.Length == 0)
            {
                return (basis, 0);
            }

            return rest.Length == 1 && SemanticConstants.TryInt64(rest[0], out var offset) ? (basis, offset) : null;
        }

        private SemanticStatement? RewriteStatement(SemanticStatement statement, List<SemanticStatement> output)
        {
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments.Length: >= 2 } through
                && DereferencedStore(through) is { } direct)
            {
                return RewriteStatement(direct, output);
            }

            switch (statement)
            {
                case SemanticStatement.StoreIntrinsic store when TryStoreAccess(store, resolver, out var offset, out var values):
                {
                    var slot = SlotAt(offset);
                    // 用完的临时缓冲被整颗写回同类型的值：重新开始一段生命；别的零碎写留成原样（那是借用这几格的溢出）。
                    if (slot is null
                        && SlotAtIgnoringConsumed(offset) is { } consumed
                        && consumed.Start == offset
                        && WritesWholeSlot(values, consumed.Type))
                    {
                        _consumed.Remove(consumed.Local.Id);
                        slot = consumed;
                    }

                    if (slot is null)
                    {
                        // 成对写的起点不在任何槽上、却有一路正好是一颗标量槽的整颗写（g2 Track.TrackToWorldDeform 的 `right = Vector3.zero`：
                        // `stp s0, s1, [sp, #0xc4]` 写 y、z，只有 z 单独恢复成了标量槽）：那一路就是那颗槽的赋值，其余各路留成原地址的写。
                        // 整条原样留下的话这条路上 z 没有定义，读到的是上一圈的值（错码）。
                        if (store.Name == "store.compound"
                            && values.Length >= 2
                            && values.Select(RewriteExpression).ToImmutableArray() is var straddling
                            && LaneSlots(store, straddling, offset) is var (straddled, straddleWidth)
                            && straddled.Any(lane => lane is not null))
                        {
                            Folded++;
                            return SplitLaneStore(store, values.Length, straddling, straddled, straddleWidth, output);
                        }

                        // 起点不在槽上、后面有一路落在一颗槽上（不限于标量槽：序言 `stp x30, x3` 的后一路是形参那颗结构体槽）：同样各路各写各的。
                        if (store.Name == "store.compound"
                            && values.Length >= 2
                            && store.AccessWidth > 0
                            && store.AccessWidth % values.Length == 0
                            && Enumerable.Range(1, values.Length - 1).Any(lane => SlotAt(offset + (long)lane * (store.AccessWidth / values.Length)) is not null)
                            && TrailingLanesFit(store, values, 0, offset))
                        {
                            Folded++;
                            return SplitLanes(store, values, output);
                        }

                        RecordSpills(store, offset, values);
                        // 写在没有槽的帧格上：地址整颗留原样（理由同 RewriteExpression），只改写写入的值。
                        var written = values.Select(RewriteExpression).ToImmutableArray();
                        return written.Zip(values).All(pair => ReferenceEquals(pair.First, pair.Second))
                            ? statement
                            : store with { Arguments = [.. written, .. store.Arguments[values.Length..]] };
                    }

                    Folded++;
                    var rewrittenValues = values.Select(RewriteExpression).ToImmutableArray();
                    var relative = offset - slot.Start;
                    if (!rewrittenValues.All(value => SemanticConstants.TryInt64(value, out var zero) && zero == 0))
                    {
                        _writtenSlots.Add(slot.Local.Id);
                    }

                    // 复用的引用字：读可以换成这次写入的局部，但 store 本身要留下。
                    // 没被这条版本盖住的读还靠原来的地址，下一趟也要看见「这里还有别的类型」。
                    if (slot.Versioned && slot.IsScalar)
                    {
                        if (relative == 0
                            && rewrittenValues.Length == 1
                            && store.Name == "store.unknown"
                            && rewrittenValues[0].Type is TypeConstraint.ManagedReference { Type: { } writtenKey }
                            && SameType(writtenKey, slot.Type))
                        {
                            _wholeAssigned.Add(slot.Local.Id);
                            output.Add(new SemanticStatement.Assign(slot.Local, rewrittenValues[0], store.Evidence));
                        }

                        return RewriteGeneric(statement);
                    }

                    // `stp x, x` 横跨相邻的标量槽（入口把两个形参一起溢出到帧上、`stp w8, w8` 一次初始化两个 float 局部）：
                    // 每条 lane 恰好是一颗槽的整颗写，拆成逐槽赋值。要排在「整颗写 + 残值 lane」之前——另一条 lane 落在
                    // 一颗真实的槽上时它就是那颗槽的值（`maxX = maxY = float.NegativeInfinity` 的第二个 -Inf 是整数位模式），
                    // 不是残值。留成成对写的话这几颗槽都「被读却无定义」，整颗回退。
                    if (slot.IsScalar
                        && relative == 0
                        && store.Name == "store.compound"
                        && rewrittenValues.Length >= 2
                        && LaneSlots(store, rewrittenValues, offset) is var (laneSlots, laneWidth))
                    {
                        return SplitLaneStore(store, values.Length, rewrittenValues, laneSlots, laneWidth, output);
                    }

                    // `ldr s0` / `fmov s0` 之后 `str q0, [sp, #k]`：写下的是这颗 float，其余字节全是 0（ZeroFrom：写寄存器的标量视图时高位清零）。
                    // 槽是首字段正好是这颗标量的值类型（bdg BrickModel.AddMonster 的 Vector2）：就是 `new T { 首字段 = 值 }`，其余字段为 0；
                    // 写宽超出槽、盖到的别的槽清成 0（部分盖到就不收）。以前一颗 f32 写不进 Vector2 槽，留成 `store.compound(z, vector2, 0)`。
                    if (relative == 0
                        && store.ZeroFrom > 0
                        && rewrittenValues.Length == 1
                        && !slot.IsScalar
                        && store.AccessWidth >= slot.Size
                        && rewrittenValues[0].Type is TypeConstraint.Float { Width: var scalarBits }
                        && scalarBits / 8 == store.ZeroFrom
                        && lookup.FindInstanceField(slot.Type, 0) is { Type: TypeConstraint.Float { Width: var fieldBits } } head
                        && fieldBits == scalarBits
                        && ZeroedSlots(slot.End, (int)(offset + store.AccessWidth - slot.End)) is { } beyond)
                    {
                        var zero = new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Unknown, store.Evidence), store.Evidence);
                        foreach (var other in beyond)
                        {
                            output.Add(new SemanticStatement.Assign(
                                other.Local,
                                other.IsScalar
                                    ? StoredIntoScalar(other, zero, (int)other.Size)
                                    : new SemanticExpression.RuntimeIntrinsic("Default", [], other.Local.Type, store.Evidence),
                                store.Evidence));
                        }

                        _wholeAssigned.Add(slot.Local.Id);
                        return new SemanticStatement.Assign(
                            slot.Local,
                            new SemanticExpression.NewObject(
                                slot.Type,
                                [rewrittenValues[0]],
                                new TypeConstraint.ManagedValue(slot.Type, store.Evidence),
                                store.Evidence,
                                [head.Type])
                            {
                                Members = [head.Key]
                            },
                            store.Evidence);
                    }

                    // 结构体比成对写的一路窄时只有落在槽里的那几路算这颗值（含残值），往后的各路是别的帧格的独立写，见 TrailingLanes。
                    var inSlot = LanesInSlot(store, rewrittenValues.Length, slot);
                    if (relative == 0
                        && (inSlot == values.Length || TrailingLanesFit(store, rewrittenValues, inSlot, offset))
                        && TryWholeStoredValue(rewrittenValues[..inSlot], slot, out var whole)
                        && WideLanesContinue(store, rewrittenValues, slot, whole)
                        && CompletesSlot(store, slot, offset, rewrittenValues, whole))
                    {
                        _wholeAssigned.Add(slot.Local.Id);
                        var assigned = new SemanticStatement.Assign(slot.Local, whole, store.Evidence);
                        return inSlot < values.Length ? TrailingLanes(store, values, inSlot, assigned, output) : assigned;
                    }

                    // 一次宽清零（`str xzr, [sp, #minY]`、`stp xzr, xzr, [sp]`）盖住几颗标量槽：每颗都清成 0，不只第一颗。
                    // 槽之间夹着的填充（bool? 的 hasValue 后面 7 个字节）没有槽，清零写到那里对程序没有影响（见 ZeroedSlots）。
                    if (slot.IsScalar
                        && relative == 0
                        && store.Name is "store.unknown" or "store.compound"
                        && rewrittenValues.Length >= 1
                        && rewrittenValues.All(value => SemanticConstants.TryInt64(value, out var cleared) && cleared == 0)
                        && store.AccessWidth > slot.Size
                        && ZeroedSlots(offset, store.AccessWidth) is { Count: > 0 } zeroed
                        && (zeroed.Count > 1 || store.Name == "store.compound"))
                    {
                        SemanticExpression Cleared(Slot target) =>
                            target.IsScalar
                                ? StoredIntoScalar(target, rewrittenValues[0], (int)target.Size)
                                : new SemanticExpression.RuntimeIntrinsic("Default", [], target.Local.Type, store.Evidence);
                        for (var index = 0; index < zeroed.Count - 1; index++)
                        {
                            output.Add(new SemanticStatement.Assign(zeroed[index].Local, Cleared(zeroed[index]), store.Evidence));
                        }

                        return new SemanticStatement.Assign(zeroed[^1].Local, Cleared(zeroed[^1]), store.Evidence);
                    }

                    if (slot.IsScalar
                        && relative == 0
                        && rewrittenValues.Length == 1
                        && _multiLaneLoadedStarts.Contains(slot.Start)
                        && StoredWidth(store, rewrittenValues[0]) > slot.Size)
                    {
                        Folded--;
                        return store with { Arguments = [.. rewrittenValues, .. store.Arguments[values.Length..]] };
                    }

                    if (slot.IsScalar && relative == 0 && rewrittenValues.Length == 1 && store.Name == "store.unknown")
                    {
                        return new SemanticStatement.Assign(
                            slot.Local,
                            StoredIntoScalar(slot, rewrittenValues[0], store.AccessWidth),
                            store.Evidence);
                    }

                    // `fmov s1, wzr; str q1, [sp, #k]`：一个浮点局部连 q 寄存器整颗溢出，这次的值是 0（另外几路写的是有类型的 float，上面已经收了）。
                    if (slot.IsScalar
                        && relative == 0
                        && rewrittenValues.Length == 1
                        && store.Name == "store.compound"
                        && SemanticConstants.TryInt64(rewrittenValues[0], out var zeroLane)
                        && zeroLane == 0)
                    {
                        return new SemanticStatement.Assign(slot.Local, StoredIntoScalar(slot, rewrittenValues[0], (int)slot.Size), store.Evidence);
                    }

                    if (!slot.IsScalar && relative == 0 && rewrittenValues.Length == 1
                        && rewrittenValues[0].Type is TypeConstraint.ManagedValue { Type: var writtenType }
                        && SameType(writtenType, slot.Type)
                        && CompletesSlot(store, slot, offset, rewrittenValues, rewrittenValues[0]))
                    {
                        _wholeAssigned.Add(slot.Local.Id);
                        return new SemanticStatement.Assign(slot.Local, rewrittenValues[0], store.Evidence);
                    }

                    // 成对写的后几路起点已经出了这颗槽：一条 stp 的每一路各写各的地址（宽度按指令），出了槽的那几路写的是后面的帧格，
                    // 不是这颗值里的字段。序言把返回地址和一个形参一起溢出（`stp x30, x3, [sp, #0x20]`，x3 是 CancellationToken 形参，
                    // 随后 `add x0, sp, #0x28` 取它的地址调实例方法）：整条按起点那颗槽改写的话，后一路成了「前一颗槽 + 8」，落在槽外，
                    // 随后当成写不到字段的溢出删掉，后一格的局部只剩清零——形参的值丢了（UniTask ToUniTask 的 cancellationToken，静默错码）。
                    // 每一路单独成一条写，照它自己的地址重走改写（落在哪颗槽、是不是整颗、要不要留在帧上都按那一格算）。
                    // 出了槽的那几路各自对得上落脚的地方才拆（见 TrailingLanesFit：8 字节的引用落在 4 字节的 int 槽上这种对不上的，整条留着）。
                    if (LanesOn(store, values.Length, slot, relative) is { } inside
                        && inside < values.Length)
                    {
                        return TrailingLanesFit(store, rewrittenValues, inside, offset)
                            ? SplitLanes(store, values, output)
                            : SplitLanesKeepingMismatched(store, values, rewrittenValues, inside, offset, output);
                    }

                    // `stp x, x` / `stp w, w` 写进结构体槽：两个标量各自落在自己的字段上，拆成两条 store.unknown 交给字段折叠；
                    // 保持成对形状的话下游只会把 16 字节压到第一个字段上。q 寄存器（16 字节 lane）不拆。
                    // 注意 ARM64 stp 两路物理宽度严格相等（AccessWidth / 2）：例如 `stp w24, w9` 总宽 8、每路 4 字节，
                    // 即使某路寄存器局部在 SSA 里被标成 i64:Unknown，也绝不能按 8 字节推第二路位移（否则 104+8=112 错写到后续字段）。
                    var compoundPairLane = store.Name == "store.compound"
                        && rewrittenValues.Length == 2
                        && store.AccessWidth is > 0 and var totalPairWidth
                        && totalPairWidth % 2 == 0
                            ? totalPairWidth / 2L
                            : 0L;
                    if (!slot.IsScalar
                        && store.Name == "store.compound"
                        && rewrittenValues.Length == 2
                        && (compoundPairLane is > 0 and <= 8
                            || compoundPairLane == 0 && rewrittenValues.All(value => StoredWidth(store, value) <= 8)))
                    {
                        // 两条单路写各带各的宽度（按指令）：丢了宽度，后面的字段折叠就不知道这一路盖到哪——8 字节的寄存器字落在偏移 0 的 bool 上，
                        // 收成 `v.hasValue = x`，同一个字里的 `v.value.x` 悄悄没了（字节对账要按宽度才看得出来）。
                        var first = compoundPairLane > 0 ? compoundPairLane : StoredWidth(store, rewrittenValues[0]);
                        var second = compoundPairLane > 0 ? compoundPairLane : StoredWidth(store, rewrittenValues[1]);
                        output.Add(new SemanticStatement.StoreIntrinsic(
                            "store.unknown",
                            [rewrittenValues[0], slot.Local, Constant(relative, store.Evidence)],
                            store.Evidence)
                        {
                            AccessWidth = (int)first
                        });
                        return new SemanticStatement.StoreIntrinsic(
                            "store.unknown",
                            [rewrittenValues[1], slot.Local, Constant(relative + first, store.Evidence)],
                            store.Evidence)
                        {
                            AccessWidth = (int)second
                        };
                    }

                    // 一条写从槽起点开始、比这颗槽宽，多出来的字节铺满后面几颗槽：写的是一颗值类型的值，寄存器里是它从头起的这几个字节
                    // （`ldr q0` 搬 24 字节 Rotate 的前 16 字节进帧上的临时量，读回时切成 angle、axis.x、axis.y 三颗槽）。按每颗槽在写里的位移
                    // 从值上取那一段的字段链，各槽各得一次赋值。以前整条按起点那颗槽改写（`store.compound(v, angle, 0)`），后两颗槽的字节
                    // 没写进任何局部，两颗槽「读无定义」不提升，读成帧上的残留（UIElements ComputedStyle.StartAnimation 的 Rotate）。
                    if (relative == 0
                        && rewrittenValues.Length == 1
                        && store.AccessWidth > slot.Size
                        && TiledByValueLeaves(store, rewrittenValues[0], offset) is { Count: >= 2 } tiled)
                    {
                        for (var index = 0; index < tiled.Count - 1; index++)
                        {
                            output.Add(tiled[index]);
                        }

                        return tiled[^1];
                    }

                    return store with
                    {
                        Arguments = [.. rewrittenValues, slot.Local, Constant(relative, store.Evidence)]
                    };
                }

                case SemanticStatement.Expression { Value: SemanticExpression.Call call } expression
                    when TryStructureReturnSlot(call, out var target):
                {
                    Folded++;
                    var rewrittenCall = (SemanticExpression)RewriteCallParts(call with { StructureReturn = null });
                    _wholeAssigned.Add(target.Local.Id);
                    _writtenSlots.Add(target.Local.Id);
                    return new SemanticStatement.Assign(target.Local, rewrittenCall, expression.Evidence);
                }

                case SemanticStatement.Assign { Target: SemanticExpression.Local result, Value: SemanticExpression.Call call } assign
                    when TryStructureReturnSlot(call, out var target):
                {
                    Folded++;
                    var rewrittenCall = (SemanticExpression)RewriteCallParts(call with { StructureReturn = null });
                    _wholeAssigned.Add(target.Local.Id);
                    _writtenSlots.Add(target.Local.Id);
                    if (result.Id == target.Local.Id)
                    {
                        return new SemanticStatement.Assign(target.Local, rewrittenCall, assign.Evidence);
                    }

                    output.Add(new SemanticStatement.Assign(target.Local, rewrittenCall, assign.Evidence));
                    return new SemanticStatement.Assign(result, target.Local, assign.Evidence);
                }

                default:
                    return RewriteGeneric(statement);
            }
        }

        /// <summary>
        /// 写 <c>[offset, offset + 写宽)</c> 由几颗不分版本的槽首尾相接铺满（槽之间只夹着值的填充）、写的值是一颗类型说得清的值类型时，
        /// 按每颗槽在值里那一段的字段链（metadata 布局，<see cref="AccessPathResolver.PiecesInSpan"/>）给出各槽的赋值：标量槽要正好一个同宽、同种的标量叶子，
        /// 结构体槽要正好一个同类型的值类型字段。写的末尾只盖到最后一颗结构体槽的开头几个字节时（clang 搬 28 字节 TextShadow 用两次重叠的 16 字节：
        /// [0,16) 与 [12,28)，前一次盖到 color 槽的 r），那几个字节按叶子各写一次进那颗槽（相对槽局部的写，后面的字段折叠收成 <c>color.r = …</c>）。
        /// 有一颗对不上、或伸出值的末尾就是 null（不切）。
        /// </summary>
        private List<SemanticStatement>? TiledByValueLeaves(SemanticStatement.StoreIntrinsic store, SemanticExpression value, long offset)
        {
            if (lookup is null
                || value.Type is not TypeConstraint.ManagedValue { Type: { } owner }
                || IsTypeParameter(owner)
                || lookup.UnboxedInstanceSize(owner, method.Method.DeclaringType) is not { } valueSize
                || store.AccessWidth > valueSize)
            {
                return null;
            }

            var paths = new AccessPathResolver(lookup, method.Method.DeclaringType);
            var end = offset + store.AccessWidth;
            var result = new List<SemanticStatement>();
            var written = new List<Slot>();
            var cursor = offset;
            while (cursor < end)
            {
                var covering = SlotAt(cursor);
                if (covering is null)
                {
                    // 槽之间的缝隙只能是值的填充（写进去的字节没人当成变量读）。
                    var next = _static.Where(candidate => candidate.Start > cursor && candidate.Start < end).Select(candidate => candidate.Start).DefaultIfEmpty(end).Min();
                    if (!paths.IsPadding(owner, cursor - offset, next - offset))
                    {
                        return null;
                    }

                    cursor = next;
                    continue;
                }

                if (covering.Start == cursor
                    && covering.End > end
                    && !covering.IsScalar
                    && !covering.Versioned
                    && written.Count > 0
                    && paths.PiecesInSpan(owner, cursor - offset, (int)(end - cursor)) is { Count: > 0 } tail
                    && tail.All(piece => piece.Path.Count > 0 && piece.Offset + piece.Width <= end - offset))
                {
                    // 尾巴只盖到这颗结构体槽的开头：这几个字节各按叶子写进槽（槽里的位移 = 值里的位移 - 槽在值里的起点）。
                    foreach (var tailPiece in tail)
                    {
                        result.Add(new SemanticStatement.StoreIntrinsic(
                            "store.unknown",
                            [Projected(tailPiece.Path), covering.Local, Constant(tailPiece.Offset - (cursor - offset), store.Evidence)],
                            store.Evidence)
                        {
                            AccessWidth = tailPiece.Width
                        });
                    }

                    _writtenSlots.Add(covering.Local.Id);
                    cursor = end;
                    break;
                }

                if (covering.Start != cursor
                    || covering.End > end
                    || covering.Versioned
                    || paths.PiecesInSpan(owner, cursor - offset, (int)covering.Size) is not [var piece]
                    || piece.Width != covering.Size
                    || piece.Path.Count == 0)
                {
                    if (TraceFrame)
                    {
                        Console.Error.WriteLine(
                            $"[frame] 宽写不切 @{offset} 宽 {store.AccessWidth}：槽 {covering.Type.FullName}@{covering.Start}+{covering.Size}（游标 {cursor}，{owner.FullName}）");
                    }

                    return null;
                }

                var leaf = piece.Path[^1].Type;
                var fits = covering.IsScalar
                    ? leaf switch
                    {
                        TypeConstraint.Float { Width: var bits } => IsFloatPrimitive(covering.Type) && bits / 8 == covering.Size,
                        TypeConstraint.Integer { Width: var bits } => !IsFloatPrimitive(covering.Type) && bits / 8 == covering.Size,
                        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => !IsFloatPrimitive(covering.Type) && covering.Size == 8,
                        _ => false
                    }
                    : leaf is TypeConstraint.ManagedValue { Type: var fieldType } && SameType(fieldType, covering.Type);
                if (!fits)
                {
                    return null;
                }

                result.Add(new SemanticStatement.Assign(covering.Local, Projected(piece.Path), store.Evidence));
                written.Add(covering);
                cursor = covering.End;
            }

            foreach (var target in written)
            {
                _writtenSlots.Add(target.Local.Id);
                if (!target.IsScalar)
                {
                    _wholeAssigned.Add(target.Local.Id);
                }
            }

            return result;

            SemanticExpression Projected(IReadOnlyList<InstanceFieldBinding> path)
            {
                var projected = value;
                foreach (var binding in path)
                {
                    projected = new SemanticExpression.Field(binding.Key, projected, false, binding.Type, store.Evidence);
                }

                return projected;
            }
        }

        private SemanticStatement RewriteGeneric(SemanticStatement statement)
        {
            switch (statement)
            {
                case SemanticStatement.Assign assign:
                {
                    // 指向复用缓冲的地址定义（下一次 sret 的 x8）不能按"此刻生效的版本"改成某颗局部：它指的是
                    // 之后那次调用的返回值。留原样，改写完若没人再用就删。
                    if (assign is { Target: SemanticExpression.Local addressed }
                        && (OutOfBoundsAnchors().Contains(addressed.Id)
                            || (resolver.IsAddressDefinition(addressed.Id)
                                && resolver.TryOffset(assign.Value, out var addressOffset)
                                && _versioned.Exists(slot => slot.Contains(addressOffset)))))
                    {
                        return statement;
                    }

                    // 赋值目标若是局部，不改（它是被定义的名字，不是地址）；是字段 / 其它表达式就照常改。
                    if (assign.Target is SemanticExpression.Local defined
                        && TryPointerPairOrigin(assign.Value, out var pairOrigin))
                    {
                        _pairOrigins[defined.Id] = pairOrigin;
                    }
                    else if (assign.Target is SemanticExpression.Local mixedPair
                        && TryMixedPairOrigin(assign.Value, out var mixedOrigin, out var mixedBase, out var mixedDisp))
                    {
                        _mixedPairOrigins[mixedPair.Id] = (mixedOrigin, mixedBase, mixedDisp);
                    }

                    var target = assign.Target is SemanticExpression.Local ? assign.Target : RewriteExpression(assign.Target);
                    var value = RewriteExpression(assign.Value);
                    return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
                        ? statement
                        : assign with { Target = target, Value = value };
                }

                case SemanticStatement.Expression expression:
                {
                    var value = RewriteExpression(expression.Value);
                    return ReferenceEquals(value, expression.Value) ? statement : expression with { Value = value };
                }

                case SemanticStatement.Return { Value: { } returned } ret:
                {
                    var value = RewriteExpression(returned);
                    return ReferenceEquals(value, returned) ? statement : ret with { Value = value };
                }

                case SemanticStatement.Throw thrown:
                {
                    var value = RewriteExpression(thrown.Value);
                    return ReferenceEquals(value, thrown.Value) ? statement : thrown with { Value = value };
                }

                case SemanticStatement.StoreIntrinsic store:
                {
                    var arguments = RewriteArguments(store.Arguments);
                    return arguments == store.Arguments ? statement : store with { Arguments = arguments };
                }

                case SemanticStatement.ConditionalBranch branch:
                {
                    var condition = RewriteExpression(branch.Condition);
                    return ReferenceEquals(condition, branch.Condition) ? statement : branch with { Condition = condition };
                }

                case SemanticStatement.IndirectBranch indirect:
                {
                    var target = RewriteExpression(indirect.Target);
                    return ReferenceEquals(target, indirect.Target) ? statement : indirect with { Target = target };
                }

                default:
                    return statement;
            }
        }

        /// <summary>
        /// 这次读取在槽尾之后还盖住了另一颗槽。盖住了就不能把整次读取当成前一颗值。
        /// </summary>
        private bool LaterSlotInLoad(Slot slot, int width)
        {
            var end = slot.Start + width;
            return slots.Any(other => other.Start > slot.Start && other.Start < end);
        }

        /// <summary>
        /// 经一格读出的地址去读写：那格里存的是某颗槽的地址（<c>stp xzr, &amp;slot</c>——il2cpp 2021+ 的
        /// <c>FinallyHelper</c> 按引用捕获 finally 体里的局部，落地点经捕获的指针 <c>ldr x8, [sp, #c]; ldr x0, [x8]</c>
        /// 读回来）时，这次读写落在那颗槽上，偏移是槽起点加上这次的常量位移。<paramref name="arguments"/> 从地址起。
        /// </summary>
        private bool TryDereferencedAccess(ImmutableArray<SemanticExpression> arguments, out long offset)
        {
            offset = 0;
            if (arguments.IsDefaultOrEmpty
                || arguments.Length > 2
                || arguments[0] is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } cell
                || !TryLoadAccess(cell, resolver, out var cellOffset, out var width)
                || width != 8
                || !_spills.TryGetValue(cellOffset, out var pointedId)
                || slots.FirstOrDefault(slot => slot.Local.Id == pointedId) is not { } pointed)
            {
                return false;
            }

            var displacement = 0L;
            if (arguments.Length == 2 && !SemanticConstants.TryInt64(arguments[1], out displacement))
            {
                return false;
            }

            offset = pointed.Start + displacement;
            return true;
        }

        /// <summary>经存着槽地址的那格去写（<c>store(v, load(cell)[, d])</c>）：换成直接对帧地址的写。</summary>
        private SemanticStatement.StoreIntrinsic? DereferencedStore(SemanticStatement.StoreIntrinsic store)
        {
            // 地址在值之后：`store(v…, addr)` 或 `store(v…, addr, d)`。
            var hasDisplacement = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _);
            var addressIndex = store.Arguments.Length - (hasDisplacement ? 2 : 1);
            if (addressIndex < 1
                || !TryDereferencedAccess(store.Arguments[addressIndex..], out var offset)
                || SlotAt(offset) is null)
            {
                return null;
            }

            return store with { Arguments = [.. store.Arguments[..addressIndex], FrameAddress(offset, store.Evidence)] };
        }

        /// <summary>本帧偏移 <paramref name="offset"/> 处的地址（入口 sp 加常量），交回给按帧地址的改写。</summary>
        private static SemanticExpression FrameAddress(long offset, EvidenceSet evidence) =>
            new SemanticExpression.Binary(
                "+",
                new SemanticExpression.Unknown(LiveInPrefix + "sp#0", null, new TypeConstraint.Integer(64, Signedness.Unknown, evidence), evidence),
                Constant(offset, evidence),
                new TypeConstraint.Integer(64, Signedness.Unknown, evidence),
                evidence);

        /// <summary>
        /// <c>ldp</c> 的某一半。父节点可以是帧上的 <c>load.compound</c>，也可以是
        /// 已经记过起点的局部。lane 0 在低地址，lane 1 在 +8。只认两颗 8 字节标量槽。
        /// </summary>
        private bool TryPointerPairPart(SemanticExpression expression, out SemanticExpression laneValue)
        {
            laneValue = expression;
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [var parent, var laneExpression]
                }
                || !SemanticConstants.TryInt64(laneExpression, out var lane))
            {
                return false;
            }

            if (TryPointerPairOrigin(parent, out var origin)
                && TryPointerPairLane(origin, 16, lane) is { } direct)
            {
                laneValue = direct;
                return true;
            }

            if (parent is SemanticExpression.Local local
                && _pairOrigins.TryGetValue(local.Id, out origin)
                && TryPointerPairLane(origin, 16, lane) is { } saved)
            {
                laneValue = saved;
                return true;
            }

            // 一路正好是一颗 8 字节标量槽、另一路不是槽（`ldp x20, x8, [sp, #48]` 一次读回枚举器的溢出格和旁边的 ulong 计数器）：
            // ldp 就是两次各 8 字节的读，各归各的。槽那一路是槽局部，另一路是那 8 个字节上的单路读（溢出格由栈槽转发接着认）。
            // 不拆的话，整对读盖着槽却读不到槽上的写，那颗槽只能不提升（见 StrandedReadSlots）。
            // 16 字节的读也可以是一条 q 寄存器（`ldr q2, [sp, #32]`）：那时的「第 1 路」是向量里的第 1 条 float lane（+4），不是第二个寄存器（+8），
            // 按 +8 拆会读到槽外面去（BrickModel 协程里的 `vector2.y` 读成了下一格）。只认指令上记着「这一路是一个 8 字节寄存器」的读
            // （ldp 降层时按寄存器宽记在这一路上）；取向量分量的那些不记宽度，说不清就不拆。
            if (lane is 0 or 1
                && expression is SemanticExpression.RuntimeIntrinsic { AccessWidth: RegisterLanes.LaneBytes } part
                && (TryMixedPairOrigin(parent, out origin, out var mixedBase, out var mixedDisp)
                    || parent is SemanticExpression.Local mixed && _mixedPairOrigins.TryGetValue(mixed.Id, out var savedMixed) && (origin = savedMixed.Origin) == savedMixed.Origin && (mixedBase = savedMixed.Base) is not null && (mixedDisp = savedMixed.Displacement) == savedMixed.Displacement))
            {
                var at = origin + lane * RegisterLanes.LaneBytes;
                if (IsPointerSlot(at))
                {
                    laneValue = SlotAt(at)!.Local;
                }
                else
                {
                    var laneDisp = mixedDisp + lane * RegisterLanes.LaneBytes;
                    ImmutableArray<SemanticExpression> loadArgs = laneDisp == 0
                        ? [mixedBase]
                        : [mixedBase, Constant(laneDisp, part.Evidence)];
                    laneValue = new SemanticExpression.RuntimeIntrinsic("load.unknown", loadArgs, part.Type, part.Evidence)
                    {
                        AccessWidth = RegisterLanes.LaneBytes
                    };
                }

                return true;
            }

            return false;
        }

        /// <summary>帧上一次 16 字节的成对读，两路里恰好一路落在 8 字节标量槽的起点上。</summary>
        private bool TryMixedPairOrigin(
            SemanticExpression expression,
            out long origin,
            out SemanticExpression loadBase,
            out long loadDisp)
        {
            origin = 0;
            loadBase = null!;
            loadDisp = 0;
            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments.Length: 1 or 2 } load
                || !TryLoadAccess(load, resolver, out origin, out var width)
                || width != 2 * RegisterLanes.LaneBytes
                || IsPointerSlot(origin) == IsPointerSlot(origin + RegisterLanes.LaneBytes)
                // 不是槽的那一路上没有别的槽（落在一颗结构体槽里的交给整颗读的改写）。
                || SlotAt(IsPointerSlot(origin) ? origin + RegisterLanes.LaneBytes : origin) is not null)
            {
                return false;
            }

            loadBase = load.Arguments[0];
            if (load.Arguments.Length == 2)
            {
                if (!SemanticConstants.TryInt64(load.Arguments[1], out loadDisp))
                {
                    return false;
                }
            }

            return true;
        }

        private bool TryPointerPairOrigin(SemanticExpression expression, out long origin)
        {
            origin = 0;
            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                || !TryLoadAccess(load, resolver, out origin, out var width))
            {
                return false;
            }

            return TryPointerPairLane(origin, width, 0) is not null
                && TryPointerPairLane(origin, width, 1) is not null;
        }

        /// <summary>起点对齐的 8 字节标量槽。两颗挨着才是指针 <c>ldp</c>，不是对象头。</summary>
        private SemanticExpression? TryPointerPairLane(long loadOffset, int width, long lane)
        {
            if (width < 16 || lane is < 0 or > 1)
            {
                return null;
            }

            if (!IsPointerSlot(loadOffset) || !IsPointerSlot(loadOffset + 8))
            {
                return null;
            }

            return SlotAt(loadOffset + lane * 8)?.Local;
        }

        private bool IsPointerSlot(long offset) =>
            SlotAt(offset) is { IsScalar: true, Size: 8, Start: var start } && start == offset;

        /// <summary>自顶向下：先看整个表达式是不是帧地址，是就整体替换，不再进到地址算术里面。</summary>
        private SemanticExpression RewriteExpression(SemanticExpression expression)
        {
            if (expression is SemanticExpression.Constant)
            {
                return expression;
            }

            if (TryPointerPairPart(expression, out var pairLane))
            {
                Folded++;
                return pairLane;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } through
                && TryDereferencedAccess(through.Arguments, out var pointedOffset)
                && SlotAt(pointedOffset) is not null)
            {
                return RewriteExpression(through with { Arguments = [FrameAddress(pointedOffset, through.Evidence)] });
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                && TryLoadAccess(load, resolver, out var loadOffset, out var width))
            {
                if (SlotAt(loadOffset) is { } slot)
                {
                    Folded++;
                    var relative = loadOffset - slot.Start;
                    if (slot.IsScalar && relative == 0 && width <= slot.Size)
                    {
                        return slot.Local;
                    }

                    // ldp 一次读两颗指针。低 8 字节就是起点那颗引用，不能再拿它当基址
                    // 去 load.compound(value, 0)。高半由 compound_part 按原帧位移取。
                    if (slot.IsScalar
                        && relative == 0
                        && width > slot.Size
                        && TryPointerPairLane(loadOffset, width, 0) is { } low)
                    {
                        return low;
                    }

                    // 标量槽被更宽的读命中：`ldrsw x9, [sp, #off]` 读的是 4 字节再符号扩展到 64 位，
                    // 语义层记成 8 字节读；int / 枚举 / bool 在 64 位寄存器里往返时也是这样
                    // （`ldr w8` 之后按 x 寄存器用）。低位那 slot.Size 字节就是这颗槽，多出来的是
                    // 扩展 / 对齐填充。下一颗槽落进这次读取里时就不是这个意思——那是真的读了相邻两格。
                    if (slot.IsScalar
                        && relative == 0
                        && slot.Size is 1 or 2 or 4
                        && width > slot.Size
                        && width <= 8
                        && !LaterSlotInLoad(slot, width))
                    {
                        return slot.Local;
                    }

                    // 溢出到帧上的 float / double 按 q 寄存器读回（`ldp q0, q1, [sp, #off]`）：值在第 0 条 lane，往后是寄存器里的残值，
                    // 不是相邻的帧格——只要这次读没有盖到后一颗槽。留成「槽 + 0」的话没有哪一趟再把它收回槽值
                    // （tr LTBezier..ctor 的 <c>load.compound(y, 0)</c>、g3 Spiral.Generate 的 <c>load.compound(num, 0) + stretch * 0.25f</c>）。
                    // 这一格还被整条向量写过（两条 lane 都有用、改不成对槽局部的赋值）时，读回的就不只是那颗 float。
                    if (slot.IsScalar
                        && relative == 0
                        && IsFloatPrimitive(slot.Type)
                        && width > slot.Size
                        && width <= 16
                        && !LaterSlotInLoad(slot, width)
                        && !_vectorStoredStarts.Contains(slot.Start)
                        && !_multiLaneLoadedStarts.Contains(slot.Start))
                    {
                        return slot.Local;
                    }

                    // 从起点整宽读出一颗 16 字节以内的结构体（`ldr q0, [sp, #off]` 读整个 double? / Vector4）就是这个值本身。
                    if (!slot.IsScalar && relative == 0 && width == slot.Size)
                    {
                        return slot.Local;
                    }

                    // 枚举和别的小值类型在语义层常被记成 8 字节读，槽本身只有 4。
                    // 多出来的是对齐填充。下一颗槽要是落在这次读取里，就不是整颗值。
                    if (!slot.IsScalar
                        && relative == 0
                        && slot.Size is > 0 and <= 8
                        && width >= slot.Size
                        && !LaterSlotInLoad(slot, width))
                    {
                        return slot.Local;
                    }

                    // 引用槽里装的是指针，或跨越多颗相邻标量槽 / 越出非浮点标量槽边界的宽读（如 16 字节 q 读覆盖四个 4 字节标量槽），
                    // 都不能改写成「单颗标量槽 + 位移」——否则后续槽的字节被静默丢弃、死写消除还会删掉后续槽的赋值。
                    if (slot.IsScalar
                        && (!IsPrimitive(slot.Type)
                            || LaterSlotInLoad(slot, width)
                            || (width > 0
                                && relative + width > slot.Size
                                && !(relative == 0 && IsFloatPrimitive(slot.Type) && _vectorStoredStarts.Contains(slot.Start)))))
                    {
                        Folded--;
                        return expression;
                    }

                    return load with { Arguments = [slot.Local, Constant(relative, load.Evidence)] };
                }

                // 这一格装的是某颗值类型槽的地址（落地点里 `Dispose(load(sp, 16))`）：读出来就是那颗槽（值类型的地址
                // 按 this / ref 用时就写成局部本身）。标量槽的地址不是它的值，只在再经它读写时才换（见上）。
                if (width == 8 && _spills.TryGetValue(loadOffset, out var spilled)
                    && slots.FirstOrDefault(candidate => candidate.Local.Id == spilled) is { IsScalar: false } pointed)
                {
                    Folded++;
                    return pointed.Local;
                }

                return expression;
            }

            if (resolver.TryOffset(expression, out var offset) && SlotAt(offset) is { } addressed)
            {
                var relative = offset - addressed.Start;
                // 标量槽的地址不是它的值：作为调用的 ref/out 实参、基元实例方法接收者或运行时调用实参由各自调用点处理；
                // 在普通表达式（ssa.select、指针算术、赋值右值）里把裸帧地址换成标量槽局部会把栈指针变成标量值。
                if (addressed.IsScalar)
                {
                    return expression;
                }

                Folded++;
                return relative == 0
                    ? addressed.Local
                    : new SemanticExpression.RuntimeIntrinsic(
                        "ptr.add",
                        [addressed.Local, Constant(relative, expression.Evidence)],
                        new TypeConstraint.NativePointer(null, MemoryRegion.Stack, expression.Evidence),
                        expression.Evidence);
            }

            // `load.compound_part(X, k)`：lane 序号按 **4 字节**算偏移（`RegisterLanes` 的说明），
            // 于是它读的是"X 的地址 + 4k"处的 4 字节。地址正落在**另一颗标量槽**的起点时，
            // 读的就是那颗槽的值——帧上相邻重放的 out 形参就是这种形状
            // （实测 `CarRocket::RecolorColor`：`HSVToRGB(load.compound_part(single#253, 1), …)`
            // 其实是紧挨着的第二颗 out 槽；`load_result#247 = load.compound(sp, 56)` 那条
            // 定义正是帧读，所以这里也要**看穿定义**）。
            // 判据只有"槽地址 + 4×lane + 槽表"，与类型名、脚本、Unity 版本无关。
            if (TryLaneNeighbourSlot(expression, out var laneNeighbour))
            {
                Folded++;
                return laneNeighbour!;
            }

            // 帧地址落在没有槽的格上：整颗留原样。拆开去改写里面的帧基址（它同时是 offset 0 那颗槽的起点）
            // 会把 `96 + sp` 写成「那颗槽的值 + 96」，地址与值就混了。
            if (resolver.TryOffset(expression, out _))
            {
                return expression;
            }

            return expression switch
            {
                SemanticExpression.Field { Receiver: { } receiver } field =>
                    RewriteExpression(receiver) is var next && ReferenceEquals(next, receiver) ? expression : field with { Receiver = next },
                SemanticExpression.Binary binary => RewriteBinary(binary),
                SemanticExpression.Unary unary =>
                    RewriteExpression(unary.Operand) is var operand && ReferenceEquals(operand, unary.Operand) ? expression : unary with { Operand = operand },
                SemanticExpression.Call call => RewriteCallParts(call),
                SemanticExpression.RuntimeIntrinsic intrinsic => RewriteIntrinsic(intrinsic),
                SemanticExpression.NewObject allocation => RewriteNewObject(allocation),
                SemanticExpression.NewArray allocation => RewriteNewArray(allocation),
                SemanticExpression.Await awaited =>
                    RewriteExpression(awaited.Expression) is var inner && ReferenceEquals(inner, awaited.Expression) ? expression : awaited with { Expression = inner },
                SemanticExpression.ArrayElement element => RewriteElement(element),
                SemanticExpression.Lambda lambda => RewriteLambda(lambda),
                _ => expression
            };
        }

        private SemanticExpression RewriteIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            var arguments = RewriteArguments(intrinsic.Arguments);
            // 运行时调用（box(&scalar) / call.unknown(&scalar) / call.indirect(&scalar)）拿走的是标量槽的引用，
            // 与托管调用实参一致；ssa.select / ptr.add / insert.* 等值与地址运算不能把标量槽地址换成标量值。
            if (intrinsic.Operation is not null || intrinsic.Name.StartsWith("call.", StringComparison.Ordinal))
            {
                arguments = BindScalarCallArguments(intrinsic.Arguments, arguments);
            }

            var structure = intrinsic.StructureReturn is { } pending ? RewriteExpression(pending) : null;
            return arguments == intrinsic.Arguments && ReferenceEquals(structure, intrinsic.StructureReturn)
                ? intrinsic
                : intrinsic with { Arguments = arguments, StructureReturn = structure };
        }

        private SemanticExpression RewriteNewObject(SemanticExpression.NewObject allocation)
        {
            var arguments = BindScalarCallArguments(allocation.Arguments, RewriteArguments(allocation.Arguments));
            arguments = LeadingFieldArguments(allocation.Arguments, arguments, allocation.ParameterTypes, allocation.ObjectType);
            return arguments == allocation.Arguments
                ? allocation
                : allocation with { Arguments = arguments };
        }

        private ImmutableArray<SemanticExpression> BindScalarCallArguments(
            ImmutableArray<SemanticExpression> original,
            ImmutableArray<SemanticExpression> rewritten)
        {
            var result = rewritten;
            for (var index = 0; index < result.Length; index++)
            {
                if (ReferenceEquals(result[index], original[index])
                    && resolver.TryOffset(original[index], out var argumentOffset)
                    && SlotAt(argumentOffset) is { IsScalar: true } argumentSlot
                    && argumentSlot.Start == argumentOffset)
                {
                    Folded++;
                    result = result.SetItem(index, argumentSlot.Local);
                }
            }

            return result;
        }

        private SemanticExpression RewriteBinary(SemanticExpression.Binary binary)
        {
            // `sp - ((size + 15) & ~15)`：动态 alloca（完整泛型共享给 T 开栈）。被减的是栈指针本身，它恰好也是某颗槽的起点
            // （g3 ArrayUtility.Add 里 item 溢出在 [sp]）也不是在取那颗槽的地址，换成槽之后再被代成槽里的值就成了 `item - size`。
            var left = binary is { Operator: "-" or "sub", Right: not SemanticExpression.Constant, Left: SemanticExpression.Local }
                && resolver.TryOffset(binary.Left, out _)
                    ? binary.Left
                    : RewriteExpression(binary.Left);
            var right = RewriteExpression(binary.Right);
            return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right) ? binary : binary with { Left = left, Right = right };
        }

        /// <summary>成对写的每条 lane（宽度取自指令）是否各自恰好是一颗不复用的标量槽：是就按 lane 顺序给出那些槽。</summary>
        /// <summary>
        /// 写进标量槽的那几个字节按槽的类型读出来的值。整数立即数写进 float / double 槽是它的 IEEE 位模式
        /// （<c>mov w8, #0xff800000; stp w8, w8</c> 是两个 -Inf），写进 bool / 窄整数槽按槽的宽度定型（0 是 false）；
        /// 只写低 4 字节（<c>str s1, [sp, #maxX]</c>）的是更宽寄存器值的第 0 条 lane，不是整颗。
        /// </summary>
        internal static SemanticExpression StoredIntoScalar(Slot slot, SemanticExpression value, int width)
        {
            var target = slot.Local.Type;
            if (value is SemanticExpression.Constant constant
                && constant.Value is not (float or double)
                && SemanticConstants.TryInt64(constant, out var bits))
            {
                return target switch
                {
                    TypeConstraint.Float { Width: 32 } when width == 4 =>
                        new SemanticExpression.Constant(BitConverter.Int32BitsToSingle(unchecked((int)bits)), target, constant.Evidence),
                    TypeConstraint.Float { Width: 64 } when width == 8 =>
                        new SemanticExpression.Constant(BitConverter.Int64BitsToDouble(bits), target, constant.Evidence),
                    TypeConstraint.Integer { Width: var bitsWide } when bitsWide <= width * 8 =>
                        constant with { Type = target },
                    _ => value
                };
            }

            if (width == 4
                && target is TypeConstraint.Float { Width: 32 }
                && value.Type is TypeConstraint.Float { Width: > 32 } or TypeConstraint.ManagedValue)
            {
                return new SemanticExpression.RuntimeIntrinsic(
                    "load.compound_part",
                    [value, new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, value.Evidence), value.Evidence)],
                    target,
                    value.Evidence);
            }

            // ARM64 窄写（strb/strh/str w/stp w,w）把更宽整数寄存器写入窄标量槽时只写入低 width 字节：保留截断语义。
            if (width is 1 or 2 or 4
                && target is TypeConstraint.Integer { Width: var targetBits }
                && targetBits <= width * 8
                && value is not SemanticExpression.Constant
                && value.Type is TypeConstraint.Integer { Width: var sourceBits }
                && sourceBits > width * 8)
            {
                return new SemanticExpression.Unary("truncate", value, target, value.Evidence);
            }

            return value;
        }

        /// <summary>[offset, offset + width) 恰好由一串首尾相接、不分版本的标量槽铺满时给出它们；否则为 null。</summary>
        /// <summary>
        /// 一次清零写（<c>str xzr</c> / <c>stp xzr, xzr</c>）盖住的槽：区间里碰到的每颗槽都整颗落在里面、没有版本（标量清成 0，值类型清成 default）；
        /// 槽与槽之间可以夹着从没有槽碰过的字节（结构体的填充：bool? 的 hasValue 后面那几个字节）。清零写到填充上对程序没有影响；
        /// 有槽只被盖住一部分、或盖到别的（复用的、已并掉的）槽就不是逐颗清零。
        /// </summary>
        private List<Slot>? ZeroedSlots(long offset, int width)
        {
            var covered = new List<Slot>();
            var end = offset + width;
            var position = offset;
            while (position < end)
            {
                if (SlotAt(position) is { } next)
                {
                    if (next.Versioned || next.Start != position || next.Size <= 0 || next.End > end)
                    {
                        return null;
                    }

                    covered.Add(next);
                    position = next.End;
                    continue;
                }

                if (slots.Any(other => other.Contains(position)))
                {
                    return null;
                }

                position++;
            }

            return covered;
        }

        private List<Slot>? CoveredScalarSlots(long offset, int width)
        {
            var covered = new List<Slot>();
            var start = offset;
            while (start < offset + width)
            {
                if (SlotAt(start) is not { IsScalar: true, Versioned: false } next
                    || next.Start != start
                    || next.Size <= 0)
                {
                    return null;
                }

                covered.Add(next);
                start += next.Size;
            }

            return start == offset + width ? covered : null;
        }

        /// <summary>
        /// 成对写的每一路落在哪几颗槽上：正好一颗同宽的槽；值为 0 的一路也可以铺满几颗相邻的窄槽
        /// （`stp xzr, xzr, [sp]` 一次清零 `double lerp` 和两个 `out int`）；落在从没有槽碰过的帧格上的一路为 null。
        /// </summary>
        private (List<Slot[]?> Lanes, long Width)? LaneSlots(SemanticStatement.StoreIntrinsic store, ImmutableArray<SemanticExpression> values, long offset)
        {
            var width = store.AccessWidth > 0 && store.AccessWidth % values.Length == 0
                ? store.AccessWidth / values.Length
                : StoredWidth(store, values[0]);
            if (width <= 0 || values.Any(value => store.AccessWidth <= 0 && StoredWidth(store, value) != width))
            {
                return null;
            }

            var lanes = new List<Slot[]?>(values.Length);
            for (var lane = 0; lane < values.Length; lane++)
            {
                var start = offset + lane * width;
                if (SlotAt(start) is { IsScalar: true, Versioned: false } laneSlot
                    && laneSlot.Start == start
                    && (laneSlot.Size == width
                        || (width == 16
                            && IsFloatPrimitive(laneSlot.Type)
                            && laneSlot.Size < width
                            && !LaterSlotInLoad(laneSlot, (int)width))))
                {
                    lanes.Add([laneSlot]);
                    continue;
                }

                if (SemanticConstants.TryInt64(values[lane], out var bits)
                    && bits == 0
                    && CoveredScalarSlots(start, (int)width) is { Count: > 1 } zeroed)
                {
                    lanes.Add([.. zeroed]);
                    continue;
                }

                // 这条 lane 落在从没有槽碰过的帧格上（foreach 的枚举器提升走了，`stp xzr, xzr` 清零的另一格就没人再访问）：
                // 不是哪颗槽的值，留成原地址的写。别的情况（盖到一颗槽的一部分、复用的缓冲）说不清，整条不拆。
                if (!slots.Any(slot => slot.Start < start + width && start < slot.End))
                {
                    lanes.Add(null);
                    continue;
                }

                return null;
            }

            return (lanes, width);
        }

        /// <summary>按 <see cref="LaneSlots"/> 的结果把成对写拆开：落在槽上的一路写成那几颗槽的赋值，落在没有槽的帧格上的一路留成原地址的写。</summary>
        private SemanticStatement SplitLaneStore(
            SemanticStatement.StoreIntrinsic store,
            int valueCount,
            ImmutableArray<SemanticExpression> rewrittenValues,
            List<Slot[]?> laneSlots,
            long laneWidth,
            List<SemanticStatement> output)
        {
            var split = new List<SemanticStatement>(laneSlots.Count);
            for (var lane = 0; lane < laneSlots.Count; lane++)
            {
                if (laneSlots[lane] is not { } covering)
                {
                    split.Add(FrameLaneStore(store, valueCount, rewrittenValues[lane], lane * laneWidth, (int)laneWidth));
                    continue;
                }

                foreach (var laneSlot in covering)
                {
                    if (!(SemanticConstants.TryInt64(rewrittenValues[lane], out var laneBits) && laneBits == 0))
                    {
                        _writtenSlots.Add(laneSlot.Local.Id);
                    }

                    split.Add(new SemanticStatement.Assign(
                        laneSlot.Local,
                        StoredIntoScalar(laneSlot, rewrittenValues[lane], (int)laneSlot.Size),
                        store.Evidence));
                }
            }

            output.AddRange(split.Take(split.Count - 1));
            return split[^1];
        }

        /// <summary>成对写里落在没有槽的帧格上的那条 lane：原基址、原位移加上 lane 的偏移，单独一条写（之后由帧暂存死写消除判死活）。</summary>
        private static SemanticStatement.StoreIntrinsic FrameLaneStore(
            SemanticStatement.StoreIntrinsic store,
            int valueCount,
            SemanticExpression value,
            long laneOffset,
            int width)
        {
            var displacement = store.Arguments.Length > valueCount + 1
                && SemanticConstants.TryInt64(store.Arguments[^1], out var original)
                    ? original
                    : 0;
            return new SemanticStatement.StoreIntrinsic(
                "store.unknown",
                [value, store.Arguments[valueCount], Constant(displacement + laneOffset, store.Evidence)],
                store.Evidence)
            {
                AccessWidth = width
            };
        }

        private SemanticExpression.Call RewriteCallParts(SemanticExpression.Call call)
        {
            var receiver = call.Receiver is { } existing ? RewriteExpression(existing) : null;
            // 同下面的实参：帧基址恰是起点那颗基元槽的地址时作接收者，是值类型实例方法的 this 引用
            // （`str d0, [sp]; Double.ToString(sp, "R", …)`），换成那颗槽。不换就写成 `double num = sp; num.ToString(…)`。
            if (call.Receiver is { } frameThis
                && ReferenceEquals(receiver, frameThis)
                && resolver.TryOffset(frameThis, out var receiverOffset)
                && SlotAt(receiverOffset) is { IsScalar: true } receiverSlot
                && receiverSlot.Start == receiverOffset
                && IsPrimitive(receiverSlot.Type))
            {
                receiver = receiverSlot.Local;
            }

            if (call.Receiver is { } original && resolver.TryOffset(original, out var thisOffset) && SlotAt(thisOffset) is { } thisSlot)
            {
                // 值类型实例方法可能改写 this 指向的槽。
                _writtenSlots.Add(thisSlot.Local.Id);
            }

            var structure = call.StructureReturn is { } slot ? RewriteExpression(slot) : null;
            var arguments = RewriteArguments(call.Arguments);
            // 帧基址恰是起点那颗标量槽的地址：作别的地址的基址时不能换成槽（见 RewriteExpression），
            // 但整颗交给托管方法时，被调方拿到的只能是那颗槽的引用（按值传的大结构体副本不会是标量槽）。
            for (var index = 0; index < arguments.Length; index++)
            {
                if (ReferenceEquals(arguments[index], call.Arguments[index])
                    && resolver.TryOffset(call.Arguments[index], out var argumentOffset)
                    && SlotAt(argumentOffset) is { IsScalar: true } argumentSlot
                    && argumentSlot.Start == argumentOffset)
                {
                    arguments = arguments.SetItem(index, argumentSlot.Local);
                }
            }

            arguments = LeadingFieldArguments(call.Arguments, arguments, call.ParameterTypes, call.Method?.DeclaringType);
            var parameterTypes = ByRefParameterTypes(call, arguments);
            return ReferenceEquals(receiver, call.Receiver)
                && ReferenceEquals(structure, call.StructureReturn)
                && arguments == call.Arguments
                && parameterTypes == call.ParameterTypes
                    ? call
                    : call with { Receiver = receiver, StructureReturn = structure, Arguments = arguments, ParameterTypes = parameterTypes };
        }

        /// <summary>
        /// 按值传的实参是槽里那颗大值开头的一个字段：栈着色让同一格先后放过 <c>ValueTuple&lt;PathNode, float&gt;</c>（MinBy 的结果 / Equals 的实参副本）
        /// 和这次只拷了 <c>Item1</c> 去构造的 <c>PathNode?</c>，槽按大的定型。形参类型（类型形参按声明类型的实参代换）正是槽类型偏移 0 处那个字段的类型时，
        /// 实参写成那个字段，不是整颗槽（以前成了 <c>return x;</c>，元组当成了 PathNode）。
        /// </summary>
        private ImmutableArray<SemanticExpression> LeadingFieldArguments(
            ImmutableArray<SemanticExpression> original,
            ImmutableArray<SemanticExpression> rewritten,
            ImmutableArray<TypeConstraint> parameterTypes,
            TypeKey? declaring)
        {
            if (lookup is null || parameterTypes.IsDefaultOrEmpty || original.Length != rewritten.Length)
            {
                return rewritten;
            }

            var result = rewritten;
            for (var index = 0; index < rewritten.Length && index < parameterTypes.Length; index++)
            {
                if (rewritten[index] is not SemanticExpression.Local local
                    || !resolver.TryOffset(original[index], out var offset)
                    || SlotAt(offset) is not { IsScalar: false } slot
                    || slot.Start != offset
                    || slot.Local.Id != local.Id
                    || ClosedParameter(parameterTypes[index], declaring) is not { } parameter
                    || SameType(parameter, slot.Type)
                    || lookup.FindInstanceField(slot.Type, 0) is not { Type: TypeConstraint.ManagedValue { Type: var fieldType } } field
                    || !SameType(fieldType, parameter))
                {
                    continue;
                }

                result = result.SetItem(index, new SemanticExpression.Field(field.Key, local, false, field.Type, local.Evidence));
            }

            return result;

            static TypeKey? ClosedParameter(TypeConstraint declared, TypeKey? owner) => declared switch
            {
                TypeConstraint.ManagedValue { Type: var key } => key,
                TypeConstraint.ManagedReference { Type: { } open } when SharedGenericUseFolding.IsTypeParameter(open)
                    && owner is { IsConstructed: true, Arguments: var arguments }
                    && TypeParameterPosition(open.Name) is { } position
                    && position < arguments.Length => arguments[position],
                _ => null
            };

            static int? TypeParameterPosition(string name) =>
                name == "T" ? 0 : name.Length > 1 && int.TryParse(name[1..], out var number) ? number : null;
        }

        /// <summary>
        /// 帧地址实参换成槽局部之后，形参类型必须标成 byref：后面的 pass 才知道这次调用会写这个局部
        /// （否则只赋过 default 的槽会被常量传播成 0），发射层才写 <c>out</c> / <c>ref</c>。
        /// 调用之前槽还没被写过（il2cpp 给所有局部做的整体清零不算）就是 <c>out</c>，否则 <c>ref</c>。
        /// 已经是 byref 的形参保持原来的方向。
        /// </summary>
        private ImmutableArray<TypeConstraint> ByRefParameterTypes(SemanticExpression.Call call, ImmutableArray<SemanticExpression> rewrittenArguments)
        {
            if (call.Arguments.IsDefaultOrEmpty)
            {
                return call.ParameterTypes;
            }

            ImmutableArray<TypeConstraint>.Builder? builder = null;
            var pointers = lookup is null ? null : DeclaredPointerParameters(call, lookup);
            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (!resolver.TryOffset(call.Arguments[index], out var offset) || SlotAt(offset) is not { } slot)
                {
                    continue;
                }

                // 元数据声明成非托管指针：`&局部` 不是 out / ref（这样的槽本不该提升，见 PointerEscapedOffsets）。
                if (pointers is { } declaredPointers && index < declaredPointers.Length && declaredPointers[index])
                {
                    continue;
                }

                var existing = !call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length ? call.ParameterTypes[index] : null;
                if (existing is TypeConstraint.ManagedByRef)
                {
                    continue;
                }

                // 按值传的大结构体（Matrix4x4 / Bounds）地址是副本，不是 out。
                // 收成 byref 会让这次调用“写穿”槽，前面的字段构造被 DCE 当死写入删掉。
                // 声明成按值的基元拿到地址同理：全共享泛型的实参都经指针传（`list[left]` 的下标是 `&left`）。
                if (existing is TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float)
                {
                    continue;
                }

                builder ??= call.ParameterTypes.IsDefaultOrEmpty
                    ? Enumerable.Repeat<TypeConstraint>(new TypeConstraint.Unknown(call.Evidence), call.Arguments.Length).ToImmutableArray().ToBuilder()
                    : call.ParameterTypes.ToBuilder();
                while (builder.Count < call.Arguments.Length)
                {
                    builder.Add(new TypeConstraint.Unknown(call.Evidence));
                }

                var direction = _writtenSlots.Contains(slot.Local.Id) ? ByRefDirection.Ref : ByRefDirection.Out;
                var referenced = rewrittenArguments[index] is SemanticExpression.Local ? slot.Type : (TypeKey?)null;
                builder[index] = new TypeConstraint.ManagedByRef(referenced, call.Evidence, direction);
                // 被调方经这个引用写了槽：之后再传就是 ref。
                _writtenSlots.Add(slot.Local.Id);
            }

            return builder is null ? call.ParameterTypes : builder.ToImmutable();
        }

        private SemanticExpression RewriteNewArray(SemanticExpression.NewArray allocation)
        {
            var length = RewriteExpression(allocation.Length);
            var extra = RewriteArguments(allocation.ExtraLengths);
            var elements = RewriteArguments(allocation.Elements);
            return ReferenceEquals(length, allocation.Length) && extra == allocation.ExtraLengths && elements == allocation.Elements
                ? allocation
                : allocation with { Length = length, ExtraLengths = extra, Elements = elements };
        }

        private SemanticExpression RewriteElement(SemanticExpression.ArrayElement element)
        {
            var array = RewriteExpression(element.Array);
            var index = RewriteExpression(element.Index);
            var second = element.Second is { } existing ? RewriteExpression(existing) : null;
            return ReferenceEquals(array, element.Array) && ReferenceEquals(index, element.Index) && ReferenceEquals(second, element.Second)
                ? element
                : element with { Array = array, Index = index, Second = second };
        }

        private SemanticExpression RewriteLambda(SemanticExpression.Lambda lambda)
        {
            if (lambda.Body.IsDefaultOrEmpty)
            {
                return lambda;
            }

            var builder = lambda.Body.ToBuilder();
            var changed = false;
            for (var index = 0; index < builder.Count; index++)
            {
                var next = RewriteGeneric(builder[index]);
                changed |= !ReferenceEquals(next, builder[index]);
                builder[index] = next;
            }

            return changed ? lambda with { Body = builder.ToImmutable() } : lambda;
        }

        private ImmutableArray<SemanticExpression> RewriteArguments(ImmutableArray<SemanticExpression> arguments)
        {
            if (arguments.IsDefaultOrEmpty)
            {
                return arguments;
            }

            ImmutableArray<SemanticExpression>.Builder? builder = null;
            for (var index = 0; index < arguments.Length; index++)
            {
                var next = RewriteExpression(arguments[index]);
                if (ReferenceEquals(next, arguments[index]))
                {
                    continue;
                }

                builder ??= arguments.ToBuilder();
                builder[index] = next;
            }

            return builder is null ? arguments : builder.ToImmutable();
        }

        private static SemanticExpression Constant(long value, EvidenceSet evidence) =>
            new SemanticExpression.Constant(
                unchecked((ulong)value),
                new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                evidence);
    }
}
