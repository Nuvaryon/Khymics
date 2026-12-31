using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record HfaReturnUseFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把已经丢掉的值类型返回接回随后同类型的实参。
///
/// HFA（<c>Vector3</c> 走 <c>v0-v2</c>）和 sret（大于 16 字节的结构体经 <c>x8</c> 写回）
/// 在 lowering 时都常被当成副作用丢掉。随后那个形参槽里是占位、全零构造，或定型
/// 对不上的 this / 整数地址。
///
/// AAPCS64 下 HFA 走连续 SIMD 寄存器（三分量就是 <c>v0-v2</c>）。lifting 的
/// result-registers 仍只记 <c>x0,v0</c>，后面的 lane 在 SSA 里是 kill，读到的是
/// 「未绑定的 live-in v1」。那不是垃圾，是返回值的第 1 个分量。
///
/// 接口派发在 lowering 时还是 <c>call.indirect</c>，类型未知，主结果被当成 <c>x0</c>；
/// 真正的返回值在向量寄存器里，随后被标成「调用破坏了 caller-saved」。等
/// <see cref="VirtualDispatchFolding"/> 把调用折完，这里才能按返回类型把那次调用
/// 接到随后同类型的实参上，或把 live-in <c>vN</c> 收成 <c>load.compound_part</c>。
///
/// 沿唯一直落后继扫，中间跳过 clobber 赋值；不靠「v0 是否被用过」这种 SSA 信号。
/// 接口派发折叠常把调用和随后的使用拆到两个块。
/// </summary>
public static class HfaReturnUseFolding
{
    public static HfaReturnUseFoldingResult Apply(
        SemanticMethod method,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (abi is null)
        {
            return new HfaReturnUseFoldingResult(method, 0);
        }

        // 方法里被赋过值的局部：降层记号点名的整值局部若不在其中，那次调用的结果没被写出来，编号无从比对。
        var assignedLocals = method.Blocks
            .SelectMany(block => block.Statements)
            .Select(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } ? target.Id : -1)
            .Where(id => id >= 0)
            .ToHashSet();
        return ApplyCore(method, abi, lookup, assignedLocals);
    }

    private static HfaReturnUseFoldingResult ApplyCore(
        SemanticMethod method,
        IAbiLayoutClassifier abi,
        IInstanceFieldLookup? lookup,
        IReadOnlySet<int> assignedLocals)
    {
        var targetAbi = TargetAbiDescriptor.For(method.Abi);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var nextLocal = NextLocalId(method);
        var assignments = SingleAssignments(method);
        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
        var builders = new Dictionary<int, ImmutableArray<SemanticStatement>.Builder>();
        var folded = 0;
        // 接上了后续使用的 sret 调用：槽地址在所有调用都接完之后再决定摘不摘。同一块缓冲常被一连串调用轮流写
        // （`new T[] { a, b, c }` 每个元素都是一次 op_Implicit），前一次接完时，后一次之后的读还没改。
        var connectedReturns = new List<SemanticExpression.Call>();
        foreach (var block in method.Blocks)
        {
            var statements = Builder(builders, block);
            for (var index = 0; index < statements.Count; index++)
            {
                if (TryProducer(statements[index], abi) is not { } producer)
                {
                    continue;
                }

                var local = producer.Local;
                var boundLaneZero = false;
                if (local is null)
                {
                    // AAPCS64 把 HFA 的第 0 个分量放在 v0。调用类型未知时 lowering 按 x0 收结果，紧跟着把 v0
                    // 记成「调用破坏了 caller-saved 寄存器 v0」——那正是这次返回；lowering 直接收进 v0 时写的就是
                    // `v0 = call`。接到这颗局部上，第 0 条 lane 的读与那种写法一致；另起新局部的话它们留成占位
                    // （`c.r = (float)(default(object)); c.g = color.g; …`）。只读第 0 条 lane 时后面没有别的可改，
                    // 绑定本身就算一次折叠。
                    if (TryLaneZeroClobber(statements, index + 1, producer.Call.Type, abi, out var clobberAt, out var clobbered))
                    {
                        local = clobbered;
                        statements.RemoveAt(clobberAt);
                        assignments[clobbered.Id] = producer.Call;
                        boundLaneZero = true;
                    }
                    else
                    {
                        local = new SemanticExpression.Local(
                            nextLocal,
                            null,
                            producer.Call.Type,
                            producer.Call.Evidence);
                    }

                }

                var used = TryReplaceAlongPath(
                    blocks,
                    predecessors,
                    builders,
                    block.Id,
                    index + 1,
                    producer.Call,
                    producer.Call.Type,
                    local,
                    assignments,
                    lookup,
                    abi,
                    targetAbi,
                    pointerSize,
                    producer.Call.StructureReturn,
                    assignedLocals);
                // 找不到使用点时，sret 地址仍留给栈帧求解器。凭空写入局部会被死代码剪枝立即撤销。
                if (!used && !boundLaneZero)
                {
                    continue;
                }

                if (producer.Local is null)
                {
                    if (!boundLaneZero)
                    {
                        nextLocal++;
                    }

                    statements[index] = new SemanticStatement.Assign(
                        local,
                        producer.Call,
                        statements[index].Evidence);
                }

                folded += (used ? 1 : 0) + (boundLaneZero ? 1 : 0);
                if (used && producer.Call.StructureReturn is not null)
                {
                    connectedReturns.Add(producer.Call);
                }
            }
        }

        // 槽地址只给上面那趟 load 折叠用。留在 Call 上会被当成还活着的局部，
        // 发射出 `long num = sp + 56` 这种源码里没有的式子。
        // 没接上后续使用时不要摘：StackByRef 还要靠它绑 sret 槽。
        // 唯一后继链之外（switch 的别的分支）还有从缓冲区里读的也不摘：留给按字节到达定义的前递去接，接完它再摘。
        foreach (var call in connectedReturns)
        {
            if (StillReadFromBuffer(
                method.Blocks.SelectMany(other => builders.TryGetValue(other.Id, out var edited) ? edited : (IEnumerable<SemanticStatement>)other.Statements),
                call.StructureReturn!,
                call.Type,
                definitions,
                lookup))
            {
                continue;
            }

            StripStructureReturn(method, builders, call);
        }

        folded += NarrowPairLowHalves(method, builders, abi, lookup, pointerSize);
        if (folded == 0)
        {
            return new HfaReturnUseFoldingResult(method, 0);
        }

        var rewritten = builders.ToDictionary(
            entry => entry.Key,
            entry =>
            {
                var block = blocks[entry.Key];
                return new SemanticBlock(
                    block.Id,
                    entry.Value.ToImmutable(),
                    block.ExceptionSuccessors);
            });
        return new HfaReturnUseFoldingResult(
            SemanticReachability.KeepReachable(method, rewritten),
            folded);
    }

    private sealed record Producer(
        SemanticExpression.Call Call,
        SemanticExpression.Local? Local);

    /// <summary>
    /// 9–16 字节的非 HFA 值类型在寄存器里占一对 GPR（AAPCS64：返回在 x0:x1，按值传在 x(n):x(n+1)）。这样的局部被当成一颗
    /// 单寄存器实参（引用 / 指针 / long 形参：<c>AppendFormat("{0}{1}", item, value)</c> 的 <c>object</c>）时，IL 不经装箱不能把
    /// 结构体交给这些类型，那颗寄存器里只是它的 [0, 8)：offset 0 上恰好 8 字节的字段（<c>item.Key</c>），否则第 0 条 lane。
    /// 高半（x1）由调用之后的 lane 改写接到同一颗局部上。形参是没代换的类型形参时（T 可能就是这个结构体）不动。
    /// </summary>
    private static int NarrowPairLowHalves(
        SemanticMethod method,
        IDictionary<int, ImmutableArray<SemanticStatement>.Builder> builders,
        IAbiLayoutClassifier abi,
        IInstanceFieldLookup? lookup,
        int pointerSize = 8)
    {
        var narrowed = 0;
        foreach (var block in method.Blocks)
        {
            IReadOnlyList<SemanticStatement> current = builders.TryGetValue(block.Id, out var edited) ? edited : block.Statements;
            for (var index = 0; index < current.Count; index++)
            {
                var rewritten = SemanticExpressionRewrite.Statement(
                    current[index],
                    expression => expression is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call
                        && call.ParameterTypes.Length == call.Arguments.Length
                            ? NarrowPairArguments(call, abi, lookup, pointerSize)
                            : expression);
                if (ReferenceEquals(rewritten, current[index]))
                {
                    continue;
                }

                var statements = Builder(builders, block);
                statements[index] = rewritten;
                current = statements;
                narrowed++;
            }
        }

        return narrowed;
    }

    private static SemanticExpression NarrowPairArguments(
        SemanticExpression.Call call,
        IAbiLayoutClassifier abi,
        IInstanceFieldLookup? lookup,
        int pointerSize = 8)
    {
        ImmutableArray<SemanticExpression>.Builder? arguments = null;
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            if (call.Arguments[index] is SemanticExpression.Local { Type: TypeConstraint.ManagedValue held } local
                && IsSingleRegisterScalar(call.ParameterTypes[index])
                && IsTwoRegisterReturn(held, abi))
            {
                arguments ??= call.Arguments.ToBuilder();
                arguments[index] = TryExactRegisterField(held, local, 0, lookup, local.Evidence, pointerSize)
                    ?? RegisterLanes.LoadLane(local, 0, local.Evidence);
            }
        }

        return arguments is null ? call : call with { Arguments = arguments.ToImmutable() };
    }

    private static bool IsSingleRegisterScalar(TypeConstraint parameter) =>
        parameter switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => !FactDbSemanticAdapters.IsBareTypeParameter(key),
            TypeConstraint.NativePointer or TypeConstraint.Integer { Width: 64 } => true,
            _ => false
        };

    /// <summary>把这次调用（按引用找）所在语句里的槽地址摘掉。</summary>
    private static void StripStructureReturn(
        SemanticMethod method,
        IDictionary<int, ImmutableArray<SemanticStatement>.Builder> builders,
        SemanticExpression.Call call)
    {
        var stripped = call with { StructureReturn = null };
        foreach (var block in method.Blocks)
        {
            IReadOnlyList<SemanticStatement> current = builders.TryGetValue(block.Id, out var edited) ? edited : block.Statements;
            for (var index = 0; index < current.Count; index++)
            {
                SemanticStatement? replaced = current[index] switch
                {
                    SemanticStatement.Assign assign when ReferenceEquals(assign.Value, call) => assign with { Value = stripped },
                    SemanticStatement.Expression expression when ReferenceEquals(expression.Value, call) => expression with { Value = stripped },
                    _ => null
                };
                if (replaced is not null)
                {
                    Builder(builders, block)[index] = replaced;
                    return;
                }
            }
        }
    }

    /// <summary>
    /// 沿唯一直后继扫到的、带 SSA 版本的 live-in（<c>v1#5</c>）。if/else 臂不在
    /// 唯一直后继上，但同一次 kill 的版本不会变；按完整理由串全局再收一次，
    /// 不会碰到下一次调用新产生的 <c>v1#8</c>。
    /// </summary>
    private sealed class LaneRewriteState
    {
        public HashSet<string>? Captured { get; init; }

        public IReadOnlySet<string>? OnlyReasons { get; init; }

        public IReadOnlySet<int>? AssignedLocals { get; init; }

        public SemanticExpression.Call? ProducerCall { get; init; }
    }

    private static Producer? TryProducer(SemanticStatement statement, IAbiLayoutClassifier abi)
    {
        var (call, local) = statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call value } =>
                (value, (SemanticExpression.Local?)null),
            SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.Call value
            } => (value, target),
            _ => ((SemanticExpression.Call?)null, null)
        };
        return call is not null && IsReturnedValueType(call.Type, abi)
            ? new Producer(call, local)
            : null;
    }

    private static bool TryReplaceAlongPath(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        IDictionary<int, ImmutableArray<SemanticStatement>.Builder> builders,
        int startBlock,
        int startIndex,
        SemanticExpression.Call producerCall,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier abi,
        TargetAbiDescriptor targetAbi,
        int pointerSize,
        SemanticExpression? structureReturn,
        IReadOnlySet<int> assignedLocals)
    {
        var currentId = startBlock;
        var index = startIndex;
        var seen = new HashSet<int>();
        var replaced = false;
        var captured = new HashSet<string>();
        var capture = new LaneRewriteState { Captured = captured, AssignedLocals = assignedLocals, ProducerCall = producerCall };
        var twoRegister = IsTwoRegisterReturn(returnType, abi);
        var stop = false;
        var crossedProducer = false;
        SemanticExpression? pendingResultBuffer = null;
        while (!stop && seen.Add(currentId) && blocks.TryGetValue(currentId, out var block))
        {
            var statements = Builder(builders, block);
            for (; index < statements.Count; index++)
            {
                // 结果在 sret 缓冲里时，之后一次调用若经 x8 拿到的结果缓冲与它重叠（AAPCS64 间接结果寄存器；那次调用的 sret 这时
                // 常还没绑上，只剩前面一句 `x8 = sp + N`），它一返回这块缓冲就换成了它的结果：之后的读不能再接成这一次的值
                // （g3 RayfireCluster：GetChildrenBound 的 Bounds 缓冲随即装 GetEnumerator 的枚举器，曾把枚举器的拷贝接成了 Bounds 的字段）。
                if (structureReturn is not null)
                {
                    if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local sretTarget, Value: var resultBuffer }
                        && targetAbi.DedicatedIndirectReturnRegister is { } indirectReg
                        && string.Equals(sretTarget.PreferredName, indirectReg, StringComparison.OrdinalIgnoreCase))
                    {
                        pendingResultBuffer = resultBuffer;
                    }
                    else if (ContainsCall(statements[index]))
                    {
                        // 没看到这次调用前的 `x8 =`（设在前一块里）却有「经被省略的 x8 往本方法栈帧写 sret」的降层记录：写到哪说不清，也停。
                        // 调用自己已经绑上了结果缓冲（`add x8, sp, #0x10` 并进了 StructureReturn）时按它比：最近那句 `x8 =` 可能是取 MethodInfo 的
                        // RGCTX 临时量（`adrp x8; ldr x8; ldr x1, [x8]`），不是结果缓冲（g3 RayfireCluster 的 GetEnumerator 又被接成了 Bounds）。
                        if ((pendingResultBuffer is { } buffer
                                ? OverlapsResultBuffer(buffer, structureReturn, returnType, assignments, abi, lookup)
                                : WritesFrameThroughResultRegister(statements[index]))
                            || SemanticExpressionWalk.All(statements[index]).Any(node => node is SemanticExpression.Call { StructureReturn: { } bound }
                                && !ReferenceEquals(bound, structureReturn)
                                && OverlapsResultBuffer(bound, structureReturn, returnType, assignments, abi, lookup)))
                        {
                            stop = true;
                            break;
                        }

                        pendingResultBuffer = null;
                    }
                }

                // 拿到结果之后又改了这块缓冲（<c>item = list[i]; item.uv = c; list[i] = item</c>）：再往后的实参装的是改过的值，不是这次返回。
                if (structureReturn is not null && WritesResultBuffer(statements[index], structureReturn, returnType, assignments, abi, lookup))
                {
                    stop = true;
                    break;
                }

                // 下一次 HFA 返回会覆盖 v0–vN。lane 改写不能越过，否则
                // offsetMax.y 会写成 offsetMin.y。整颗占位构造仍可接到更后面的
                // 同类型实参：`a(); b(); F(new T(v0,…), b)` 源码是 `F(a(), b())`。
                if (TryProducer(statements[index], abi) is { } next)
                {
                    // 下一次 sret 调用写的是同一块缓冲（`new T[] { a, b, c }` 的每个元素都经同一块 sret 临时）：
                    // 那之后从缓冲里读到的是那一次的返回值，不能再改写成这一次的局部。
                    if (OverwritesBuffer(next.Call, structureReturn, returnType, assignments, abi, lookup))
                    {
                        stop = true;
                        break;
                    }

                    // 下一次返回的实参仍在用上一次的 v1/v2：
                    // MakePositive(new Vector3(euler.x, live-in v1, live-in v2))。
                    // 先改实参，再停。这次调用自己的结果不能再算成上一次的 lane。
                    if (!crossedProducer)
                    {
                        var lanes = RewriteLanes(
                            statements[index],
                            returnType,
                            local,
                            abi,
                            capture,
                            lookup,
                            pointerSize);
                        if (!ReferenceEquals(lanes, statements[index]))
                        {
                            statements[index] = lanes;
                            replaced = true;
                        }
                    }

                    crossedProducer = true;
                    continue;
                }

                if (!crossedProducer)
                {
                    var lanes = RewriteLanes(
                        statements[index],
                        returnType,
                        local,
                        abi,
                        capture,
                        lookup,
                        pointerSize);
                    if (!ReferenceEquals(lanes, statements[index]))
                    {
                        statements[index] = lanes;
                        replaced = true;
                    }
                }

                if (TryRewriteStatement(
                    statements[index],
                    returnType,
                    local,
                    assignments,
                    lookup,
                    abi,
                    structureReturn,
                    crossedProducer,
                    out var rewritten,
                    out var sawCall))
                {
                    statements[index] = rewritten;
                    replaced = true;
                    if (sawCall)
                    {
                        stop = true;
                        break;
                    }
                }

                // AAPCS64 下任何调用（含未解析的 call.unknown / call.indirect）都会破坏全部 caller-saved 寄存器（v0–v7、x0–x18）：
                // 该调用自身的实参在调用前求值（已在上面 RewriteLanes），但调用之后的 v1–v3 / x1 属于新调用，绝不能继续归给本次返回。
                // 对于 HFA，整颗占位构造（y/z 已保存到 callee-saved 的情况）仍可由 TryRewriteStatement 接到后面，仅截断 caller-saved lane 改写；
                // x1 两寄存器返回仍在此停止扫描。
                if (ContainsCall(statements[index]))
                {
                    if (twoRegister)
                    {
                        index++;
                        stop = true;
                        break;
                    }

                    crossedProducer = true;
                }
            }

            if (stop
                || !TryUniqueSuccessor(block, blocks, predecessors, out var nextId))
            {
                break;
            }

            currentId = nextId;
            index = 0;
        }

        // 唯一后继走不到的分支臂：`if (useCeiling) … else …` 两侧各读一次
        // `v1.s[0]`/`v2.s[0]` 时，单路扫描在分支块就停了，`captured` 空 ⇒ 两条读都留成
        // 「未绑定的 live-in」。这些读的 SSA 版本号属于**这一次**返回（下一次调用会打出新版本），
        // 所以在「不越过下一次返回值类型返回」的前提下按分支展开再抓一遍是安全的。
        if (captured.Count == 0 && !replaced)
        {
            CaptureLanesAhead(
                blocks,
                builders,
                startBlock,
                startIndex,
                returnType,
                local,
                abi,
                capture,
                lookup);
            replaced = captured.Count != 0;
        }

        if (captured.Count != 0)
        {
            var sweep = new LaneRewriteState { OnlyReasons = captured, AssignedLocals = assignedLocals, ProducerCall = producerCall };
            foreach (var block in blocks.Values)
            {
                var statements = Builder(builders, block);
                for (var i = 0; i < statements.Count; i++)
                {
                    var lanes = RewriteLanes(
                        statements[i],
                        returnType,
                        local,
                        abi,
                        sweep,
                        lookup,
                        pointerSize);
                    if (ReferenceEquals(lanes, statements[i]))
                    {
                        continue;
                    }

                    statements[i] = lanes;
                    replaced = true;
                }
            }
        }

        return replaced;
    }

    /// <summary>
    /// 沿**所有**后继展开（不要求唯一后继）再抓一次 lane 写回理由：单路扫描遇到条件块就停，
    /// <c>if</c> 两臂里的 <c>v1.s[0]</c> / <c>v2.s[0]</c> 于是永远抓不到。
    ///
    /// 安全性来自理由串本身：live-in 的理由带 SSA 版本（<c>v1#24</c>），下一次调用会打出
    /// 新版本，所以「这一版 vN」一定是这次返回的 kill 产生的。做法上再补一道闸——
    /// 一条路径上出现**另一个值类型返回**之后就不再从该路径抓（那之后的 lane 属于新返回），
    /// 但那条语句自身的实参仍抓（`F(new T(x, live-in v1, live-in v2))` 用的还是上一次的 v1/v2）。
    /// </summary>
    private static void CaptureLanesAhead(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IDictionary<int, ImmutableArray<SemanticStatement>.Builder> builders,
        int startBlock,
        int startIndex,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IAbiLayoutClassifier abi,
        LaneRewriteState capture,
        IInstanceFieldLookup? lookup,
        int pointerSize = 8)
    {
        // 两寄存器（x1）lane 只活到**下一次调用**：x1 是任何调用都会破坏的实参寄存器。
        // 单路扫描里那条规则在这里也要守，否则 `Pick(); Touch(); store(x1)` 会把 x1 抓成
        // 上一次返回的第二个 lane（实测 HfaReturnUseFoldingTests.LiveInX1AfterAnotherCallIsNotTheHighLane）。
        var count = HfaValuePacking.HomogeneousCount(returnType, abi);
        var twoRegister = count <= 1 && IsTwoRegisterReturn(returnType, abi);
        var pending = new Stack<(int Block, int Index, bool Crossed)>();
        pending.Push((startBlock, startIndex, false));
        var visited = new HashSet<(int Block, bool Crossed)>();
        while (pending.Count > 0)
        {
            var (blockId, index, crossed) = pending.Pop();
            if (!visited.Add((blockId, crossed)) || !blocks.TryGetValue(blockId, out var block))
            {
                continue;
            }

            var statements = Builder(builders, block);
            for (var i = index; i < statements.Count; i++)
            {
                if (TryProducer(statements[i], abi) is not null)
                {
                    if (!crossed)
                    {
                        var lanes = RewriteLanes(
                            statements[i], returnType, local, abi, capture, lookup, pointerSize);
                        if (!ReferenceEquals(lanes, statements[i]))
                        {
                            statements[i] = lanes;
                        }
                    }

                    crossed = true;
                    continue;
                }

                if (crossed)
                {
                    continue;
                }

                var rewritten = RewriteLanes(
                    statements[i], returnType, local, abi, capture, lookup, pointerSize);
                if (!ReferenceEquals(rewritten, statements[i]))
                {
                    statements[i] = rewritten;
                }

                if (ContainsCall(statements[i]))
                {
                    crossed = true;
                }
            }

            if (crossed)
            {
                continue;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                pending.Push((successor, 0, false));
            }
        }
    }

    /// <summary>
    /// 紧跟在调用后面的一串 caller-saved clobber 赋值里，定义 v0 的那一句（只对 SIMD 寄存器返回的 HFA）。
    /// 只看这次调用自己留下的那串：中间夹着别的语句就不再是它的。
    /// </summary>
    private static bool TryLaneZeroClobber(
        ImmutableArray<SemanticStatement>.Builder statements,
        int start,
        TypeConstraint returnType,
        IAbiLayoutClassifier abi,
        out int index,
        out SemanticExpression.Local local)
    {
        index = -1;
        local = null!;
        if (!abi.Classify(returnType).IsHomogeneousFloatingAggregate)
        {
            return false;
        }

        for (var i = start; i < statements.Count; i++)
        {
            if (statements[i] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.Unknown unknown
                }
                || !unknown.Reason.StartsWith(ClobberPrefix, StringComparison.Ordinal))
            {
                return false;
            }

            if (TryVectorLane(unknown.Reason[ClobberPrefix.Length..].Trim(), out var lane) && lane == 0)
            {
                index = i;
                local = target;
                return true;
            }
        }

        return false;
    }

    private static bool ContainsCall(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement).Any(item =>
            item is SemanticExpression.Call
                or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] });

    private static ImmutableArray<SemanticStatement>.Builder Builder(
        IDictionary<int, ImmutableArray<SemanticStatement>.Builder> builders,
        SemanticBlock block)
    {
        if (!builders.TryGetValue(block.Id, out var statements))
        {
            statements = block.Statements.ToBuilder();
            builders[block.Id] = statements;
        }

        return statements;
    }

    internal static Dictionary<int, ImmutableArray<int>> Predecessors(SemanticMethod method)
    {
        var predecessors = method.Blocks.ToDictionary(
            block => block.Id,
            _ => ImmutableArray.CreateBuilder<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(block.Id);
                }
            }
        }

        return predecessors.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutable());
    }

    internal static bool TryUniqueSuccessor(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        out int nextId)
    {
        nextId = -1;
        int target;
        switch (block.Statements.LastOrDefault())
        {
            case SemanticStatement.Branch branch:
                target = branch.TargetBlock;
                break;
            // 调用与用结果的那句之间常夹着编译器插的越界 / 空检查：一条边是已证不返回的
            // 抛出助手。返回寄存器只沿着活下来的那条边继续流，扫描也跟着走。
            case SemanticStatement.ConditionalBranch conditional
                when IsDeadEnd(conditional.TrueBlock, blocks) != IsDeadEnd(conditional.FalseBlock, blocks):
                target = IsDeadEnd(conditional.TrueBlock, blocks)
                    ? conditional.FalseBlock
                    : conditional.TrueBlock;
                break;
            default:
                return false;
        }

        if (!blocks.ContainsKey(target)
            || !predecessors.TryGetValue(target, out var incoming)
            || incoming.Length != 1
            || incoming[0] != block.Id)
        {
            return false;
        }

        nextId = target;
        return true;
    }

    /// <summary>沿无条件跳转最多走几步就撞上合成 noreturn 终结符 / throw 的死胡同。</summary>
    private static bool IsDeadEnd(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = blockId;
        for (var hop = 0; hop < 4; hop++)
        {
            if (!blocks.TryGetValue(current, out var block) || block.Statements.IsDefaultOrEmpty)
            {
                return false;
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.Throw:
                    return true;
                case SemanticStatement.Branch branch:
                    current = branch.TargetBlock;
                    break;
                default:
                    return false;
            }
        }

        return false;
    }

    private const string LiveInPrefix = "未绑定的 SSA live-in ";
    private const string ClobberPrefix = "调用破坏了 caller-saved 寄存器";

    private static SemanticStatement RewriteLanes(
        SemanticStatement statement,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IAbiLayoutClassifier abi,
        LaneRewriteState? state = null,
        IInstanceFieldLookup? lookup = null,
        int pointerSize = 8)
    {
        var count = HfaValuePacking.HomogeneousCount(returnType, abi);
        var twoRegister = count <= 1 && IsTwoRegisterReturn(returnType, abi);
        if (count <= 1 && !twoRegister)
        {
            return statement;
        }

        if (twoRegister)
        {
            count = 2;
        }

        var element = twoRegister
            ? new TypeConstraint.Integer(64, Signedness.Unknown, local.Evidence)
            : HfaValuePacking.ElementType(returnType, abi, local.Evidence);
        var changed = false;
        SemanticExpression RewriteValue(SemanticExpression value) =>
            RewriteLaneExpression(
                value, local, count, element, floatContext: false, ref changed, state, returnType, lookup, pointerSize);

        var rewritten = statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteValue(assign.Value)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteValue(expression.Value)
            },
            SemanticStatement.Return { Value: { } returned } ret =>
                ret with { Value = RewriteValue(returned) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewriteValue(thrown.Value)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteValue(branch.Condition)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteLaneList(
                    store.Arguments,
                    local,
                    count,
                    element,
                    false,
                    ref changed,
                    state,
                    returnType,
                    lookup,
                    pointerSize)
            },
            _ => statement
        };
        return changed ? rewritten : statement;
    }

    /// <summary>
    /// 9–16 字节的非 HFA 值类型：AAPCS64 用 <c>x0</c>+<c>x1</c> 返回。lifting 的
    /// result-registers 只记 x0，x1 在 SSA 里是 kill，随后读到的是「未绑定的 live-in x1」。
    /// 那是返回值的第 1 个 8 字节 lane，不是垃圾。
    /// </summary>
    private static bool IsTwoRegisterReturn(TypeConstraint returnType, IAbiLayoutClassifier abi) =>
        returnType is TypeConstraint.ManagedValue managed
        && ValueTypeAbiLayout.IsTwoRegisterAggregate(abi.TryClassifyValueTypeReturn(managed));

    private static ImmutableArray<SemanticExpression> RewriteLaneList(
        ImmutableArray<SemanticExpression> expressions,
        SemanticExpression.Local local,
        int count,
        TypeConstraint element,
        bool floatContext,
        ref bool changed,
        LaneRewriteState? state,
        TypeConstraint returnType,
        IInstanceFieldLookup? lookup,
        int pointerSize = 8)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteLaneExpression(
                builder[index],
                local,
                count,
                element,
                floatContext,
                ref changed,
                state,
                returnType,
                lookup,
                pointerSize);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression RewriteLaneExpression(
        SemanticExpression expression,
        SemanticExpression.Local local,
        int count,
        TypeConstraint element,
        bool floatContext,
        ref bool changed,
        LaneRewriteState? state,
        TypeConstraint returnType,
        IInstanceFieldLookup? lookup,
        int pointerSize = 8)
    {
        // 降层记下了杀掉它的是哪次调用（LateHfaReturnElementFolding 的记号）时，只接给那一次：路径上扫到的未必是自己的那次调用。
        // 记号点名的整值局部在方法里没被赋过（调用的结果没人整颗用，降层只写了 `expr call`，这里才给它起了新局部）时编号无从比对，
        // 照路径接：sa MiniMap 的 `Camera.main.transform.eulerAngles.y` 被拒之后成了 `default(float)`。
        if (expression is SemanticExpression.Unknown unknown
            && (element is TypeConstraint.Integer
                ? TryGeneralLiveInLane(unknown, count, out var lane)
                : TryHfaLiveInLane(unknown, count, floatContext, out lane))
            && (state?.OnlyReasons is null || state.OnlyReasons.Contains(unknown.Reason))
            && (state?.ProducerCall is null || CallResultRegisterBinding.SameCall(unknown, state.ProducerCall))
            && (LateHfaReturnElementFolding.Producer(unknown.Reason) is not { } killer
                || killer == local.Id
                || state?.AssignedLocals is { } assigned && !assigned.Contains(killer)))
        {
            if (state is { OnlyReasons: null, Captured: { } captured }
                && lane > 0
                && unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal)
                && unknown.Reason.Contains('#'))
            {
                captured.Add(unknown.Reason);
            }

            changed = true;
            if (element is TypeConstraint.Integer)
            {
                // 一整颗 8 字节 lane 正好是一个字段（两个引用组成的 16 字节结构）时，
                // 源码是 `result.Value`。lane 里还有别的字段（三个 int 的高字）就保持 lane。
                if (TryExactRegisterField(returnType, local, lane, lookup, unknown.Evidence, pointerSize)
                    is { } field)
                {
                    return field;
                }

                return RegisterLanes.LoadLane(local, lane, unknown.Evidence);
            }

            return new SemanticExpression.RuntimeIntrinsic(
                "load.compound_part",
                [
                    local,
                    new SemanticExpression.Constant(
                        (long)lane,
                        new TypeConstraint.Integer(32, Signedness.Signed, unknown.Evidence),
                        unknown.Evidence)
                ],
                element,
                unknown.Evidence);
        }

        var nestedFloat = floatContext || IsFloatContext(expression);
        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteLaneExpression(
                    binary.Left, local, count, element, nestedFloat, ref changed, state, returnType, lookup, pointerSize),
                Right = RewriteLaneExpression(
                    binary.Right, local, count, element, nestedFloat, ref changed, state, returnType, lookup, pointerSize)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteLaneExpression(
                    unary.Operand, local, count, element, nestedFloat, ref changed, state, returnType, lookup, pointerSize)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteLaneExpression(
                        receiver, local, count, element, false, ref changed, state, returnType, lookup, pointerSize)
                    : null,
                Arguments = RewriteLaneList(
                    call.Arguments, local, count, element, false, ref changed, state, returnType, lookup, pointerSize)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteLaneList(
                    intrinsic.Arguments,
                    local,
                    count,
                    element,
                    nestedFloat || intrinsic.Name.StartsWith("ssa.select", StringComparison.Ordinal),
                    ref changed,
                    state,
                    returnType,
                    lookup,
                    pointerSize)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? RewriteLaneExpression(
                        receiver, local, count, element, false, ref changed, state, returnType, lookup, pointerSize)
                    : null
            },
            SemanticExpression.ArrayElement array => array with
            {
                Array = RewriteLaneExpression(
                    array.Array, local, count, element, false, ref changed, state, returnType, lookup, pointerSize),
                Index = RewriteLaneExpression(
                    array.Index, local, count, element, false, ref changed, state, returnType, lookup, pointerSize),
                Second = array.Second is { } trailing
                    ? RewriteLaneExpression(trailing, local, count, element, false, ref changed, state, returnType, lookup, pointerSize)
                    : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteLaneList(
                    created.Arguments, local, count, element, false, ref changed, state, returnType, lookup, pointerSize)
            },
            _ => expression
        };
    }

    /// <summary>
    /// lane k 覆盖字节 [8k, 8k+8)。字段正好从 8k 开始并且自己就是 8 字节时，
    /// 这次读就是那个字段。更窄的字段（高字里的一个 int）不占满 lane，不能收成它。
    /// </summary>
    private static SemanticExpression.Field? TryExactRegisterField(
        TypeConstraint returnType,
        SemanticExpression.Local local,
        int lane,
        IInstanceFieldLookup? lookup,
        EvidenceSet evidence,
        int pointerSize = 8)
    {
        if (lookup is null
            || returnType is not TypeConstraint.ManagedValue { Type: { } key }
            || lookup.FindInstanceField(key, lane * (long)pointerSize) is not { } field
            || FieldBytes(field.Type, lookup, pointerSize) != pointerSize)
        {
            return null;
        }

        return new SemanticExpression.Field(
            field.Key,
            local,
            false,
            field.Type,
            evidence);
    }

    private static int? FieldBytes(TypeConstraint type, IInstanceFieldLookup lookup, int pointerSize = 8) => type switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => pointerSize,
        TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
        TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
        TypeConstraint.Enum enumeration => enumeration.Underlying.Width / 8,
        TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key),
        _ => null
    };

    private static bool IsFloatContext(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float
        || expression is SemanticExpression.Binary
        {
            Operator: "+f" or "-f" or "*f" or "/f" or "compare.f"
        };

    private static bool TryHfaLiveInLane(
        SemanticExpression.Unknown unknown,
        int count,
        bool floatContext,
        out int lane)
    {
        lane = -1;
        string name;
        if (unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
        {
            name = unknown.Reason[LiveInPrefix.Length..];
        }
        else if (unknown.Reason.StartsWith(ClobberPrefix, StringComparison.Ordinal))
        {
            name = unknown.Reason[ClobberPrefix.Length..].TrimStart();
        }
        else
        {
            return false;
        }

        var hash = name.IndexOf('#');
        if (hash >= 0)
        {
            name = name[..hash];
        }

        name = name.Trim();
        if (!TryVectorLane(name, out lane)
            || lane < 0
            || lane >= count)
        {
            return false;
        }

        return lane > 0
            || floatContext
            || unknown.Type is TypeConstraint.Float;
    }

    /// <summary>
    /// 两寄存器聚合的第 1 个 lane 在 <c>x1</c>。只认 kill 之后的 live-in / clobber 读；
    /// lane 0 是 x0，那是调用结果本身，不会以 live-in 出现。
    /// </summary>
    private static bool TryGeneralLiveInLane(
        SemanticExpression.Unknown unknown,
        int count,
        out int lane)
    {
        lane = -1;
        string name;
        if (unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
        {
            name = unknown.Reason[LiveInPrefix.Length..];
        }
        else if (unknown.Reason.StartsWith(ClobberPrefix, StringComparison.Ordinal))
        {
            name = unknown.Reason[ClobberPrefix.Length..].TrimStart();
        }
        else
        {
            return false;
        }

        var hash = name.IndexOf('#');
        if (hash >= 0)
        {
            name = name[..hash];
        }

        name = name.Trim();
        if (name is not ("x1" or "w1"))
        {
            return false;
        }

        lane = 1;
        return lane < count;
    }

    /// <summary>
    /// AAPCS64 把 HFA 摊在连续 SIMD 寄存器上。lifting 的 SSA 名是
    /// <c>vN</c>（CanonicalName），标量指令文本仍可能是 <c>sN</c>/<c>dN</c>。
    /// 三分量就是 lane 0/1/2，不是另一颗无关的 live-in。
    /// </summary>
    private static bool TryVectorLane(string name, out int lane)
    {
        lane = -1;
        if (name.Length < 2)
        {
            return false;
        }

        if (name[0] is not ('v' or 's' or 'd' or 'q'))
        {
            return false;
        }

        var end = 1;
        while (end < name.Length && char.IsAsciiDigit(name[end]))
        {
            end++;
        }

        return end > 1 && int.TryParse(name.AsSpan(1, end - 1), out lane);
    }

    private static bool TryRewriteStatement(
        SemanticStatement statement,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier abi,
        SemanticExpression? structureReturn,
        bool lanesOverwritten,
        out SemanticStatement rewritten,
        out bool sawCall)
    {
        rewritten = statement;
        sawCall = false;
        var value = statement switch
        {
            SemanticStatement.Assign assign => assign.Value,
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Return { Value: { } returned } => returned,
            _ => null
        };
        if (value is null)
        {
            return false;
        }

        if (TryRewriteExpression(
            value,
            returnType,
            local,
            assignments,
            lookup,
            abi,
            structureReturn,
            lanesOverwritten,
            out var next,
            out sawCall))
        {
            rewritten = statement switch
            {
                SemanticStatement.Assign assign => assign with { Value = next },
                SemanticStatement.Expression expression => expression with { Value = next },
                SemanticStatement.Return returned => returned with { Value = next },
                _ => statement
            };
            return true;
        }

        return false;
    }

    private static bool TryRewriteExpression(
        SemanticExpression expression,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier abi,
        SemanticExpression? structureReturn,
        bool lanesOverwritten,
        out SemanticExpression rewritten,
        out bool sawCall)
    {
        rewritten = expression;
        sawCall = false;
        switch (expression)
        {
            case SemanticExpression.Call call:
                sawCall = true;
                if (TryReplaceArgument(
                    call,
                    returnType,
                    local,
                    assignments,
                    lookup,
                    abi,
                    structureReturn,
                    lanesOverwritten,
                    out var next))
                {
                    rewritten = next;
                    return true;
                }

                return false;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (TryRewriteSretLoad(
                    intrinsic,
                    returnType,
                    local,
                    structureReturn,
                    assignments,
                    abi,
                    lookup,
                    out var loaded))
                {
                    rewritten = loaded;
                    return true;
                }

                var arguments = intrinsic.Arguments.ToBuilder();
                for (var index = 0; index < arguments.Count; index++)
                {
                    if (!TryRewriteExpression(
                        arguments[index],
                        returnType,
                        local,
                        assignments,
                        lookup,
                        abi,
                        structureReturn,
                        lanesOverwritten,
                        out var argument,
                        out var nestedCall))
                    {
                        if (nestedCall)
                        {
                            sawCall = true;
                            return false;
                        }

                        continue;
                    }

                    arguments[index] = argument;
                    rewritten = intrinsic with { Arguments = arguments.ToImmutable() };
                    sawCall = true;
                    return true;
                }

                return false;
            default:
                return false;
        }
    }

    private static bool TryReplaceArgument(
        SemanticExpression.Call call,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier abi,
        SemanticExpression? structureReturn,
        bool lanesOverwritten,
        out SemanticExpression.Call rewritten)
    {
        rewritten = call;
        var declared = call.ParameterTypes.IsDefault
            ? ImmutableArray<TypeConstraint>.Empty
            : call.ParameterTypes;
        var arguments = call.Arguments.ToBuilder();
        var changed = false;

        if (TryReplaceFieldSequence(
                arguments,
                declared,
                returnType,
                local,
                assignments,
                lookup,
                abi,
                structureReturn))
        {
            changed = true;
        }

        // 早先那次 HFA 返回被绑到了更靠后的同类型槽，前面槽里是后一次返回的
        // live-in lane。对调之后源码顺序才是 F(a(), b())，而不是 F(b的残渣, a())。
        if (TryMoveReturnedValueToEarlierSlot(arguments, declared, returnType, local, assignments))
        {
            changed = true;
        }

        for (var argument = 0; argument < arguments.Count; argument++)
        {
            var parameter = argument < declared.Length ? declared[argument] : null;
            if (TryFieldUse(
                    arguments[argument],
                    parameter,
                    returnType,
                    local,
                    lookup,
                    out var field))
            {
                arguments[argument] = field;
                changed = true;
                continue;
            }

            // 有一格记着是别的调用返回值的元素（`new Color(c1.r, c2.g, c3.b, 0f)`）：不是这次返回值的占位，留给 LateHfaReturnElementFolding。
            if (arguments[argument] is SemanticExpression.NewObject mixedCalls
                && SameValueType(mixedCalls.Type, returnType)
                && mixedCalls.Arguments.Any(component => IsLaneOfAnotherCall(component, local, assignments)))
            {
                continue;
            }

            if (arguments[argument] is SemanticExpression.NewObject created
                && SameValueType(created.Type, returnType)
                && IsReconstructedReturnedHfa(created, returnType, local, assignments, abi))
            {
                arguments[argument] = local;
                changed = true;
                continue;
            }

            // live-in / clobber 局部不是源码里的分量。整颗占位构造应换成返回值，
            // 不能先按「用户改了这一 lane」插进去。其余分量要还在 v 寄存器里才谈得上插入：中间又有一次同样的返回，寄存器里已是那一次的值。
            if (!lanesOverwritten
                && arguments[argument] is SemanticExpression.NewObject insert
                && SameValueType(insert.Type, returnType)
                && insert.Arguments.Any(component => !IsPlaceholder(component, assignments))
                && HfaValuePacking.TryInsertScalarLanes(
                    local,
                    insert.Arguments,
                    returnType,
                    abi,
                    insert.Evidence) is { } mixed)
            {
                arguments[argument] = mixed;
                changed = true;
                continue;
            }

            if (arguments[argument] is SemanticExpression.NewObject kept
                && SameValueType(kept.Type, returnType)
                && kept.Arguments.Any(component => !IsPlaceholder(component, assignments)))
            {
                continue;
            }

            if (!IsEligibleReturnUse(
                    arguments[argument],
                    parameter,
                    returnType,
                    assignments,
                    structureReturn,
                    // ABI 明确说是寄存器返回（≤16 字节）才不是 sret；量不出时照旧按可能是 sret 处理，由 IsStaleSlot 挡住真实的读。
                    sret: structureReturn is not null
                        || abi.TryClassifyValueTypeReturn(returnType) is not { } returned
                        || returned is { Kind: Aapcs64TypeKind.Aggregate, Size: > 16 }))
            {
                continue;
            }

            if (SameLocalAlreadyUsed(arguments, argument, local, declared, returnType))
            {
                continue;
            }

            arguments[argument] = local;
            changed = true;
        }

        if (!changed)
        {
            return false;
        }

        rewritten = call with { Arguments = arguments.ToImmutable() };
        return true;
    }

    /// <summary>
    /// 源码 <c>T c = list[i]; F(c.a, c.b, c.c, c.d)</c>：随后那次调用的形参类型
    /// 按布局顺序对上 T 的实例字段，实参还是占位 / 从 sret 槽读出来的残值。
    /// 不钉方法名，也不钉某个脚本。
    /// </summary>
    private static bool TryReplaceFieldSequence(
        ImmutableArray<SemanticExpression>.Builder arguments,
        ImmutableArray<TypeConstraint> declared,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IInstanceFieldLookup? lookup,
        IAbiLayoutClassifier abi,
        SemanticExpression? structureReturn)
    {
        if (abi.Classify(returnType).IsHomogeneousFloatingAggregate
            || lookup is not IValueTypePartLookup parts
            || returnType is not TypeConstraint.ManagedValue { Type: { } owner }
            || !TryLayoutFields(owner, parts, out var fields)
            || fields.Length == 0
            || arguments.Count < fields.Length)
        {
            return false;
        }

        if (!declared.IsDefaultOrEmpty)
        {
            if (declared.Length < fields.Length)
            {
                return false;
            }

            for (var index = 0; index < fields.Length; index++)
            {
                if (!CompatibleFieldType(fields[index].Type, declared[index]))
                {
                    return false;
                }
            }
        }

        for (var index = 0; index < fields.Length; index++)
        {
            if (!IsFieldSequenceArgument(
                    arguments[index],
                    assignments,
                    structureReturn))
            {
                return false;
            }
        }

        for (var index = 0; index < fields.Length; index++)
        {
            var field = fields[index];
            arguments[index] = new SemanticExpression.Field(
                field.Key,
                local,
                false,
                field.Type,
                arguments[index].Evidence);
        }

        return true;
    }

    private static bool TryLayoutFields(
        TypeKey owner,
        IValueTypePartLookup parts,
        out ImmutableArray<InstanceFieldBinding> fields)
    {
        var builder = ImmutableArray.CreateBuilder<InstanceFieldBinding>();
        for (var index = 0; index < 24; index++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(owner, index) is not { } field)
            {
                break;
            }

            builder.Add(field);
        }

        fields = builder.ToImmutable();
        return fields.Length > 0;
    }

    private static bool IsFieldSequenceArgument(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        SemanticExpression? structureReturn)
    {
        if (argument is SemanticExpression.Field)
        {
            return false;
        }

        if (IsPlaceholder(argument, assignments)
            || IsDirectPlaceholder(argument)
            || argument is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part"
            })
        {
            return true;
        }

        return structureReturn is not null
            && argument is SemanticExpression.RuntimeIntrinsic intrinsic
            && intrinsic.Arguments.Length >= 1
            && SameAddressRoot(
                SemanticDefinitions.Deref(intrinsic.Arguments[0], assignments),
                SemanticDefinitions.Deref(structureReturn, assignments));
    }

    /// <summary>
    /// sret 写完之后，调用方按字段从槽里再读。<c>load.unknown(sp, slot+off)</c>
    /// 就是返回值的那个偏移，不是另一块栈。
    /// </summary>
    private static bool TryRewriteSretLoad(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        SemanticExpression? structureReturn,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi,
        IInstanceFieldLookup? lookup,
        out SemanticExpression rewritten)
    {
        rewritten = intrinsic;
        if (structureReturn is null
            || intrinsic.Name is not ("load.unknown" or "load.compound" or "load.compound_part")
            || intrinsic.Arguments.Length < 1
            || !TryFlattenAddress(structureReturn, assignments, out var slotRoot, out var slotOffset)
            || !TryReadLocation(intrinsic, assignments, out var loadRoot, out var loadOffset, out var readWidth)
            || !SameAddressRoot(slotRoot, loadRoot))
        {
            return false;
        }

        if (intrinsic.Name is "load.unknown" or "load.compound"
            && intrinsic.Arguments.Length >= 2
            && SemanticConstants.TryInt64(intrinsic.Arguments[1], out var displacement))
        {
            loadOffset += displacement;
        }

        var relative = loadOffset - slotOffset;
        if (relative < 0 || relative >= SlotSpan(returnType, abi, lookup))
        {
            return false;
        }

        if (intrinsic.Name == "load.compound_part")
        {
            var part = intrinsic.Arguments.Length >= 2
                ? intrinsic.Arguments[1]
                : new SemanticExpression.Constant(
                    0L,
                    new TypeConstraint.Integer(32, Signedness.Signed, intrinsic.Evidence),
                    intrinsic.Evidence);
            SemanticExpression aggregate = local;
            if (relative != 0)
            {
                aggregate = new SemanticExpression.RuntimeIntrinsic(
                    LoadUnknownTrace.Name("HfaReturnUseFolding"),
                    [
                        local,
                        new SemanticExpression.Constant(
                            relative,
                            new TypeConstraint.Integer(64, Signedness.Signed, intrinsic.Evidence),
                            intrinsic.Evidence)
                    ],
                    // 从返回值中间读出来的一段不是整颗返回值：类型照原来那颗读令牌的（定成返回值的类型，后面就按「宿主是这个值类型」从头数字段）。
                    intrinsic.Arguments[0].Type,
                    intrinsic.Evidence)
                {
                    // 这几条 lane 是从多宽的一次读里取的（`ldp d9, d1` 一共 16 字节）：重写的这次读照样带着。丢了宽度，后面就看不出第 1 路还在这次读里，
                    // 把它当成一颗标量的广播或者「紧挨着的下一个字段」（Cinemachine GetScreenSpaceGroupBoundingBox：矩阵第三行读成了第二行）。
                    AccessWidth = readWidth
                };
            }

            // with：lane 的指令宽度（AccessWidth）跟着走，后面按 lane 落字段要靠它。
            rewritten = intrinsic with { Arguments = [aggregate, part] };
            return true;
        }

        if (relative == 0
            && intrinsic.Name == "load.compound"
            && SameValueType(intrinsic.Type, returnType))
        {
            rewritten = local;
            return true;
        }

        // with：访存宽度跟着走（`ldr x8, [sret, #32]` 一次读 8 字节，可能并了相邻的几个窄字段），后面的宽拷贝按它拆。
        // 原地址上解出的访问语义不再适用（基址换成了返回值局部）。
        rewritten = intrinsic with
        {
            Arguments =
            [
                local,
                new SemanticExpression.Constant(
                    relative,
                    new TypeConstraint.Integer(64, Signedness.Signed, intrinsic.Evidence),
                    intrinsic.Evidence)
            ],
            Access = null
        };
        return true;
    }

    /// <summary>
    /// 这次读落在哪：<c>load.*</c> 的第一个实参是基址；<c>load.compound_part</c> 的第一个实参是整颗值，不是地址——
    /// 它从哪一格读出来（定义是一次 <c>load.unknown / load.compound</c>），就是那一格。
    /// </summary>
    /// <param name="width">取 lane 的那次读一共多宽（字节，指令记的）；不是从一次读里取的、或者没记为 0。</param>
    private static bool TryReadLocation(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression root,
        out long offset,
        out int width)
    {
        width = 0;
        if (intrinsic.Name != "load.compound_part")
        {
            return TryFlattenAddress(intrinsic.Arguments[0], assignments, out root, out offset);
        }

        var aggregate = intrinsic.Arguments[0];
        for (var depth = 0; depth < 8 && aggregate is SemanticExpression.Local local && assignments.TryGetValue(local.Id, out var defined); depth++)
        {
            aggregate = defined;
        }

        if (aggregate is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: >= 1 } load)
        {
            width = load.AccessWidth;
            var displacement = 0L;
            if (load.Arguments.Length >= 2 && !SemanticConstants.TryInt64(load.Arguments[1], out displacement)
                || !TryFlattenAddress(load.Arguments[0], assignments, out root, out offset))
            {
                root = load;
                offset = 0;
                return false;
            }

            offset += displacement;
            return true;
        }

        return TryFlattenAddress(intrinsic.Arguments[0], assignments, out root, out offset);
    }

    private static bool WritesFrameThroughResultRegister(SemanticStatement statement) =>
        SemanticExpressionWalk.All(statement).Any(expression =>
            expression is SemanticExpression.Call or SemanticExpression.RuntimeIntrinsic
            && expression.Evidence.Items.Any(note => note.RuleId == SemanticLoweringSession.StructureReturnIntoFrameRule));

    /// <summary>调用前给 x8 的结果缓冲与这一次的 sret 缓冲同根、起点落在这一块里（那次调用的返回体积这时常还量不出）。</summary>
    /// <summary>这条语句往结果缓冲里写：写的目的地址（memcpy 的 dest、store 的基址）落在缓冲的区间里。</summary>
    private static bool WritesResultBuffer(
        SemanticStatement statement,
        SemanticExpression structureReturn,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi,
        IInstanceFieldLookup? lookup)
    {
        var (address, displacement) = statement switch
        {
            SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: { Length: >= 3 } arguments } store
                when SemanticConstants.TryInt64(arguments[^1], out var offset) => (arguments[^2], offset),
            SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: { Length: >= 2 } arguments } => (arguments[^1], 0L),
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments: { Length: >= 3 } arguments } } => (arguments[0], 0L),
            _ => (null, 0L)
        };
        if (address is null
            || !FrameAddresses.TryFlatten(address, assignments, null, false, out var written, out var writtenOffset)
            || !FrameAddresses.TryFlatten(structureReturn, assignments, null, false, out var buffer, out var bufferOffset)
            || !FrameAddresses.SameRoot(written, buffer)
            || lookup is null
            || returnType is not TypeConstraint.ManagedValue { Type: var key }
            || lookup.UnboxedInstanceSize(key) is not { } size)
        {
            return false;
        }

        var at = writtenOffset + displacement;
        return at >= bufferOffset && at < bufferOffset + size;
    }

    private static bool OverlapsResultBuffer(
        SemanticExpression resultBuffer,
        SemanticExpression structureReturn,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi,
        IInstanceFieldLookup? lookup) =>
        TryFlattenAddress(structureReturn, assignments, out var root, out var start)
        && TryFlattenAddress(resultBuffer, assignments, out var otherRoot, out var otherStart)
        && SameAddressRoot(root, otherRoot)
        && otherStart < start + SlotSpan(returnType, abi, lookup)
        && start <= otherStart;

    /// <summary>
    /// 后一次调用的 sret 缓冲与这一块重叠（同一个帧根，区间相交）：它一返回，这块缓冲里就是它的结果了。
    /// </summary>
    private static bool OverwritesBuffer(
        SemanticExpression.Call next,
        SemanticExpression? structureReturn,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi,
        IInstanceFieldLookup? lookup)
    {
        if (structureReturn is null
            || next.StructureReturn is not { } other
            || !TryFlattenAddress(structureReturn, assignments, out var root, out var start)
            || !TryFlattenAddress(other, assignments, out var otherRoot, out var otherStart)
            || !SameAddressRoot(root, otherRoot))
        {
            return false;
        }

        return otherStart < start + SlotSpan(returnType, abi, lookup)
            && start < otherStart + SlotSpan(next.Type, abi, lookup);
    }

    /// <summary>
    /// sret 槽的体积：先用已验收的 ABI 布局，再用 metadata 的未装箱体积；两边都量不出
    /// 才退回 256 的宽松上限。紧挨着结果槽的下一块栈临时不是「结果 + 24」。
    /// </summary>
    private static long SlotSpan(TypeConstraint type, IAbiLayoutClassifier abi, IInstanceFieldLookup? lookup)
    {
        if (abi.TryClassifyValueTypeReturn(type) is { Kind: Aapcs64TypeKind.Aggregate, Size: > 16 } accepted)
        {
            return accepted.Size;
        }

        if (type is TypeConstraint.ManagedValue { Type: { } key }
            && lookup?.UnboxedInstanceSize(key) is { } measured and > 0)
        {
            return measured;
        }

        var layout = abi.Classify(type);
        return layout.Kind == Aapcs64TypeKind.Aggregate && layout.Size > 16
            ? layout.Size
            : 256;
    }

    /// <summary>
    /// sret 槽地址与随后的 load 基址要剥到同一个根。大帧序言里帧局部自己是
    /// <c>写回 - N</c>，两边剥的深度不同就对不上，交给 <see cref="FrameAddresses"/> 统一处理。
    /// </summary>
    private static bool TryFlattenAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression root,
        out long offset) =>
        FrameAddresses.TryFlatten(
            expression,
            assignments,
            blockDefinitions: null,
            chaseLoads: true,
            out root,
            out offset);

    private static bool SameAddressRoot(SemanticExpression left, SemanticExpression right) =>
        FrameAddresses.SameRoot(left, right);

    private static bool TryFieldUse(
        SemanticExpression argument,
        TypeConstraint? declared,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IInstanceFieldLookup? lookup,
        out SemanticExpression field)
    {
        field = null!;
        if (lookup is null
            || declared is null
            || returnType is not TypeConstraint.ManagedValue { Type: { } owner }
            || argument is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            || !SemanticConstants.TryInt64(load.Arguments[1], out var offset))
        {
            return false;
        }

        var binding = UniqueFieldOfType(owner, declared, lookup, offset);
        if (binding is null)
        {
            return false;
        }

        field = new SemanticExpression.Field(
            binding.Key,
            local,
            false,
            binding.Type,
            load.Evidence);
        return true;
    }

    private static InstanceFieldBinding? UniqueFieldOfType(
        TypeKey owner,
        TypeConstraint declared,
        IInstanceFieldLookup lookup,
        long offset)
    {
        if (lookup.FindInstanceField(owner, offset) is { } atOffset
            && CompatibleFieldType(atOffset.Type, declared))
        {
            return atOffset;
        }

        if (lookup is not IValueTypePartLookup parts)
        {
            return null;
        }

        InstanceFieldBinding? unique = null;
        for (var index = 0; index < 24; index++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(owner, index) is not { } candidate)
            {
                break;
            }

            if (!CompatibleFieldType(candidate.Type, declared))
            {
                continue;
            }

            if (unique is not null)
            {
                return null;
            }

            unique = candidate;
        }

        return unique;
    }

    private static bool CompatibleFieldType(TypeConstraint field, TypeConstraint declared) =>
        SameValueType(field, declared)
        || field is TypeConstraint.ManagedReference { Type: { } left }
            && declared is TypeConstraint.ManagedReference { Type: { } right }
            && TypeKey.SameDefinition(left, right);

    private static bool IsEligibleReturnUse(
        SemanticExpression argument,
        TypeConstraint? declared,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        SemanticExpression? structureReturn,
        bool sret)
    {
        if (declared is null)
        {
            return IsConstructedPlaceholder(argument, returnType, assignments)
                || (SameValueType(argument.Type, returnType)
                    && IsPlaceholder(argument, assignments));
        }

        if (!SameValueType(declared, returnType))
        {
            return false;
        }

        if (IsPlaceholder(argument, assignments) || IsConstructedPlaceholder(argument, returnType, assignments))
        {
            return true;
        }

        // sret：返回值在栈上，随后那个形参槽里经常还停着 this / 整数地址，定型对不上。只认这种残留：生产者真是 sret 调用，
        // 实参是形参 / 常量 / 不由内存读定义的局部，或者就是从这块 sret 缓冲读回来的。两寄存器 / HFA 返回的值在寄存器里，
        // 接不上时实参只会是占位（上面已判），不会是一次真实的读：FortuneManager 的
        // `InitRandom(rewards, op_Implicit(DataFortune.data.spin_total))` 曾被换成前面 `op_Implicit(5)` 的结果（x0/x1 返回的 ObscuredInt）。
        return sret
            && !AlreadyTypedAs(argument, returnType)
            && IsStaleSlot(argument, assignments, structureReturn);
    }

    /// <summary>sret 调用之后形参槽里的残留：形参、常量、不由内存读定义的局部，或从那块 sret 缓冲读回来的值。</summary>
    private static bool IsStaleSlot(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        SemanticExpression? structureReturn)
    {
        // 帧上某一格的地址（`add x0, sp, #0x50`：按引用交出去的那份拷贝）不是寄存器残留：正好是这次的 sret 缓冲才是这次的返回值，
        // 别的格里是别的值（DecalShadow：先存下的 Gizmos.matrix 在 sp+0xd0，TRS 的结果拷到 sp+0x50 再交给 set_matrix）。
        // 这次调用的 sret 缓冲没记下来（或解不成帧地址）时说不清，照旧按残留处理。
        if (IsFrameSlotAddress(argument, assignments, out var slot, out var slotOffset)
            && structureReturn is not null
            && TryFlattenAddress(structureReturn, assignments, out var buffer, out var bufferOffset)
            && IsFrameSlotAddress(structureReturn, assignments, out _, out _))
        {
            return SameAddressRoot(slot, buffer) && slotOffset == bufferOffset;
        }

        var value = argument is SemanticExpression.Local local && assignments.TryGetValue(local.Id, out var defined)
            ? defined
            : argument;
        return value switch
        {
            SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Unknown => true,
            SemanticExpression.Local => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var address, ..] } when name.StartsWith("load.", StringComparison.Ordinal) =>
                ReadsBuffer(address, assignments, structureReturn),
            SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call
                or SemanticExpression.RuntimeIntrinsic => false,
            _ => true
        };
    }

    /// <summary>实参是本帧某一格的地址（帧基址加常数位移）：给出帧基址和位移。已定成值 / 引用类型的不算。</summary>
    private static bool IsFrameSlotAddress(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression root,
        out long offset)
    {
        offset = 0;
        root = argument;
        if (argument.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference
            || !TryFlattenAddress(argument, assignments, out root, out offset))
        {
            return false;
        }

        return root is SemanticExpression.Local frame
            && (TargetAbiDescriptor.Aapcs64.IsStackPointerRegister(frame.PreferredName)
                || assignments.TryGetValue(frame.Id, out var allocation)
                    && FramePointerAddressFolding.IsLostStackAllocation(allocation));
    }

    private static bool ReadsBuffer(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        SemanticExpression? structureReturn)
    {
        if (structureReturn is null)
        {
            return false;
        }

        if (address is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: [var inner, ..] })
        {
            address = inner;
        }

        return TryFlattenAddress(address, assignments, out var root, out _)
            && TryFlattenAddress(structureReturn, assignments, out var buffer, out _)
            && SameAddressRoot(root, buffer);
    }

    /// <summary>
    /// AAPCS64 把 HFA 摊在 v0–vN。随后 <c>new T(clobber v0, ret.y, ret.z)</c>
    /// 仍是刚刚那次返回，不是源码里另写的构造。x 被 caller-saved 杀掉、
    /// y/z 从返回值字段读回来——整颗就是那个局部。
    /// </summary>
    private static bool IsReconstructedReturnedHfa(
        SemanticExpression.NewObject created,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IAbiLayoutClassifier abi)
    {
        var count = HfaValuePacking.HomogeneousCount(returnType, abi);
        if (count <= 1
            || created.Arguments.IsDefaultOrEmpty
            || created.Arguments.Length != count)
        {
            return false;
        }

        var sawOwnLane = false;
        for (var index = 0; index < count; index++)
        {
            var lane = created.Arguments[index];
            if (IsOwnReturnedLane(lane, local, index))
            {
                sawOwnLane = true;
                continue;
            }

            if (IsPlaceholder(lane, assignments) || IsHfaLaneClobber(lane, index))
            {
                continue;
            }

            return false;
        }

        return sawOwnLane;
    }

    private static bool IsLaneOfAnotherCall(
        SemanticExpression lane,
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        (lane is SemanticExpression.Local carried && assignments.TryGetValue(carried.Id, out var defined) ? defined : lane)
            is SemanticExpression.Unknown { Reason: var reason }
        && LateHfaReturnElementFolding.Producer(reason) is { } producer
        && producer != local.Id;

    private static bool IsOwnReturnedLane(
        SemanticExpression lane,
        SemanticExpression.Local local,
        int index)
    {
        if (lane is SemanticExpression.Field { Receiver: SemanticExpression.Local receiver }
            && receiver.Id == local.Id)
        {
            return true;
        }

        return lane is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            && part.Arguments[0] is SemanticExpression.Local source
            && source.Id == local.Id
            && SemanticConstants.TryInt64(part.Arguments[1], out var laneIndex)
            && laneIndex == index;
    }

    private static bool IsHfaLaneClobber(SemanticExpression lane, int index)
    {
        if (lane is not SemanticExpression.Unknown unknown
            || !TryHfaLiveInLane(unknown, index + 1, floatContext: true, out var laneIndex))
        {
            return false;
        }

        return laneIndex == index;
    }

    private static bool IsConstructedPlaceholder(
        SemanticExpression argument,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        argument is SemanticExpression.NewObject created
        && SameValueType(created.Type, returnType)
        && !created.Arguments.IsDefaultOrEmpty
        && created.Arguments.All(component => IsPlaceholder(component, assignments));

    private static bool AlreadyTypedAs(SemanticExpression argument, TypeConstraint returnType) =>
        SameValueType(argument.Type, returnType)
        && argument is not SemanticExpression.Unknown
        && argument is not SemanticExpression.Constant
        && argument is not SemanticExpression.NewObject;

    private static bool IsReturnedValueType(TypeConstraint type, IAbiLayoutClassifier abi)
    {
        if (type is not TypeConstraint.ManagedValue { Type.Namespace: not "System" })
        {
            return false;
        }

        var layout = abi.Classify(type);
        if (layout.IsHomogeneousFloatingAggregate)
        {
            return true;
        }

        // 非 HFA 的托管值类型在 Classify 里常落成 Pointer；>16 的聚合走 sret。
        // 这两种都是「调用把值写进内存/寄存器，随后按这个类型再读」的形状。
        return layout.Kind is Aapcs64TypeKind.Pointer
            || (layout.Kind == Aapcs64TypeKind.Aggregate && layout.Size > 16);
    }

    private static bool SameValueType(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.ManagedValue { Type: { } leftKey }
        && right is TypeConstraint.ManagedValue { Type: { } rightKey }
        && TypeKey.SameDefinition(leftKey, rightKey);

    /// <summary>
    /// 同类型的多个 HFA 实参：返回值已经出现在后面的槽，前面却是占位构造。
    /// 那是 lowering 把先算出来的值留在了后一个形参上，不是源码顺序。
    /// </summary>
    private static bool TryMoveReturnedValueToEarlierSlot(
        ImmutableArray<SemanticExpression>.Builder arguments,
        ImmutableArray<TypeConstraint> declared,
        TypeConstraint returnType,
        SemanticExpression.Local local,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var later = -1;
        for (var index = arguments.Count - 1; index >= 0; index--)
        {
            if (IsSameTypeSlot(arguments[index], SlotType(declared, index), returnType)
                && IsSameLocal(arguments[index], local))
            {
                later = index;
                break;
            }
        }

        if (later < 0)
        {
            return false;
        }

        for (var index = 0; index < later; index++)
        {
            if (!IsSameTypeSlot(arguments[index], SlotType(declared, index), returnType)
                || !IsPlaceholderUse(arguments[index], returnType, assignments))
            {
                continue;
            }

            (arguments[index], arguments[later]) = (local, arguments[index]);
            return true;
        }

        return false;
    }

    private static bool SameLocalAlreadyUsed(
        ImmutableArray<SemanticExpression>.Builder arguments,
        int current,
        SemanticExpression.Local local,
        ImmutableArray<TypeConstraint> declared,
        TypeConstraint returnType)
    {
        for (var index = 0; index < arguments.Count; index++)
        {
            if (index != current
                && IsSameTypeSlot(arguments[index], SlotType(declared, index), returnType)
                && IsSameLocal(arguments[index], local))
            {
                return true;
            }
        }

        return false;
    }

    private static TypeConstraint? SlotType(ImmutableArray<TypeConstraint> declared, int index) =>
        !declared.IsDefaultOrEmpty && index < declared.Length ? declared[index] : null;

    private static bool IsSameTypeSlot(
        SemanticExpression argument,
        TypeConstraint? declared,
        TypeConstraint returnType) =>
        SameValueType(argument.Type, returnType)
        || (declared is not null && SameValueType(declared, returnType));

    private static bool IsSameLocal(SemanticExpression expression, SemanticExpression.Local local) =>
        expression is SemanticExpression.Local other && other.Id == local.Id;

    private static bool IsPlaceholderUse(
        SemanticExpression argument,
        TypeConstraint returnType,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        IsPlaceholder(argument, assignments)
        || IsConstructedPlaceholder(argument, returnType, assignments);

    private static bool IsPlaceholder(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (IsDirectPlaceholder(expression))
        {
            return true;
        }

        if (expression is not SemanticExpression.Local local)
        {
            return false;
        }

        if (assignments.TryGetValue(local.Id, out var value))
        {
            return IsDirectPlaceholder(value);
        }

        // 没有定义的未知类型局部：SSA live-in / 被杀掉的 SIMD 寄存器，不是源码里的变量。
        return local.Type is TypeConstraint.Unknown;
    }

    /// <summary>
    /// 占位：被调用破坏 / 没绑定的寄存器（Unknown），或寄存器里残留的无类型 0。已经定成浮点的 0（<c>movi d0, #0</c>、
    /// 折出来的 <c>Vector3.zero</c> 分量）是真值：<c>Gizmos.DrawWireSphere(Vector3.zero, r)</c> 不能换成前面某次 get_position 的结果。
    /// </summary>
    private static bool IsDirectPlaceholder(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant { Type: TypeConstraint.Float } => false,
            SemanticExpression.NewObject created
                when !created.Arguments.IsDefaultOrEmpty
                    && created.Arguments.Any(component => component is SemanticExpression.Constant { Type: TypeConstraint.Float }) => false,
            SemanticExpression.Unknown => true,
            SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d } => true,
            SemanticExpression.Constant { Value: int value } => value == 0,
            SemanticExpression.Constant { Value: uint value } => value == 0,
            SemanticExpression.Constant { Value: long value } => value == 0,
            SemanticExpression.Constant { Value: ulong value } => value == 0,
            SemanticExpression.Constant { Value: float value } => value == 0,
            SemanticExpression.Constant { Value: double value } => value == 0,
            SemanticExpression.NewObject created
                when !created.Arguments.IsDefaultOrEmpty
                    && created.Arguments.All(HfaValuePacking.IsPlaceholderComponent) => true,
            _ => false
        };

    /// <summary>
    /// 方法里还有栈上的读从 sret 缓冲区 [缓冲区, 缓冲区 + 返回类型体积) 里开始：普通读，或经地址整块交出去的读
    /// （memcpy / memmove 的源、按地址交给调用的实参）。TerrainGLBExporter.BuildGlbEntries 的 `entries[i]` 结果前 0x68 字节是 memcpy 走的，
    /// 以前只数普通读，缓冲摘掉之后 memcpy 读到的是回边带来的上一圈的值（错码）。
    /// </summary>
    private static bool StillReadFromBuffer(
        IEnumerable<SemanticStatement> statements,
        SemanticExpression buffer,
        TypeConstraint returned,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup)
    {
        if (returned is not TypeConstraint.ManagedValue { Type: var type }
            || lookup?.UnboxedInstanceSize(type) is not (> 0 and var size)
            || !FramePointerAddressFolding.TryFrameOffset(buffer, definitions, out var from))
        {
            return false;
        }

        var walked = statements.SelectMany(SemanticExpressionWalk.All).ToList();
        foreach (var handed in walked)
        {
            var arguments = handed switch
            {
                SemanticExpression.AddressOf { Target: var target } => [target],
                SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments: [_, var source, ..] } => [source],
                SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic when name.StartsWith("call.", StringComparison.Ordinal) && name is not ("call.memset") => intrinsic.Arguments,
                SemanticExpression.Call call => call.Receiver is { } receiver ? call.Arguments.Insert(0, receiver) : call.Arguments,
                _ => []
            };
            foreach (var argument in arguments)
            {
                if (FramePointerAddressFolding.TryFrameOffset(argument, definitions, out var at) && at >= from && at < from + size)
                {
                    return true;
                }
            }
        }

        foreach (var load in walked.OfType<SemanticExpression.RuntimeIntrinsic>())
        {
            if (load.Name is not ("load.unknown" or "load.compound")
                || load.Arguments.Length is not (1 or 2)
                || !FramePointerAddressFolding.TryFrameOffset(load.Arguments[0], definitions, out var start))
            {
                continue;
            }

            if (load.Arguments.Length == 2)
            {
                if (!SemanticConstants.TryInt64(load.Arguments[1], out var displacement))
                {
                    continue;
                }

                start += displacement;
            }

            if (start >= from && start < from + size)
            {
                return true;
            }
        }

        return false;
    }

    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                values[local.Id] = assign.Value;
            }
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

    internal static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max + 1;
    }
}
