using System.Collections.Immutable;
using System.Diagnostics;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record DeadLocalEliminationResult(SemanticMethod Method, int Removed);

/// <summary>
/// 删掉"赋了值却从没被读过"的局部。
///
/// 反编译出来的方法里这类语句占很大比重：调用破坏 caller-saved 寄存器留下的占位、
/// 序言尾声里 callee-saved 寄存器的存取——它们是 ABI 的账，不是程序的语义。留着不但吵，
/// 而且那些占位在运行时会直接抛，反而让产物更不可运行。
///
/// 只删可证无副作用的：值里含调用或分配一律保留，宁可留噪声也不改变行为。
/// 迭代到不动点，因为删掉一个局部往往会让喂给它的那个也变成死的。
/// </summary>
public static partial class DeadLocalElimination
{
    public static DeadLocalEliminationResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var worklist = new JointSolver.IncrementalJointWorklist(method);
        var removed = JointSolver.JointDeadCodeSolver.SweepFinal(worklist);
        return new DeadLocalEliminationResult(worklist.Current, removed);
    }

    internal static SemanticMethod SweepCfgLivenessAndDefinitionsOnce(SemanticMethod method, out int removed)
    {
        removed = 0;
        var current = Sweep(method, out var sweepDropped);
        removed += sweepDropped;
        current = EliminateDeadWebs(current, out var webDropped);
        removed += webDropped;
        current = EliminateDeadDefinitions(current, out var defDropped);
        removed += defDropped;
        return removed == 0 ? method : current;
    }

    internal static SemanticMethod SweepLostFramesAndSpZeroStores(SemanticMethod method, out int removed)
    {
        removed = 0;
        var abi = TargetAbiDescriptor.For(method.Abi);
        var hasProgramStackUse = HasProgramStackPointerUse(method, abi);
        var unreadLostFrames = LostStackFramesUnusedExceptStores(method);
        if (hasProgramStackUse && unreadLostFrames.Count == 0)
        {
            return method;
        }

        var outgoingArguments = unreadLostFrames.Count > 0 ? OutgoingArguments.Of(method) : null;
        var framesOfKeptStores = FramesOfKeptStores(method, unreadLostFrames, outgoingArguments);
        var normallyRead = unreadLostFrames.Count > 0 ? NormallyReadLocals(method) : ImmutableHashSet<int>.Empty;

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                if (unreadLostFrames.Count > 0
                    && statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } frame
                    } frameAssign
                    && (unreadLostFrames.Contains(frame.Id)
                        || FramePointerAddressFolding.IsLostStackAllocation(frameAssign.Value)
                        || FramePointerAddressFolding.IsFrameAddress(frameAssign.Value))
                    && !normallyRead.Contains(frame.Id)
                    && !framesOfKeptStores.Contains(frame.Id)
                    && IsRemovable(frameAssign.Value))
                {
                    builder ??= CreatePrefixBuilder(block.Statements, i);
                    removed++;
                    continue;
                }

                if ((!hasProgramStackUse && IsUncapturedSpZeroStore(statement, abi))
                    || IsUnreadLostStackStore(statement, unreadLostFrames, outgoingArguments))
                {
                    builder ??= CreatePrefixBuilder(block.Statements, i);
                    removed++;
                    continue;
                }

                if (WithoutUnreadReturnBuffers(statement, unreadLostFrames) is { } withoutBuffers)
                {
                    builder ??= CreatePrefixBuilder(block.Statements, i);
                    removed++;
                    builder.Add(withoutBuffers);
                    continue;
                }

                builder?.Add(statement);
            }

            if (builder is not null)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.ToImmutable() };
            }
        }

        return removed == 0
            ? method
            : JointSolver.IncrementalJointWorklist.ReplaceBlocksPreservingMetadata(method, rewrittenBlocks);
    }

    private static ImmutableArray<SemanticStatement>.Builder CreatePrefixBuilder(
        ImmutableArray<SemanticStatement> statements,
        int firstSkippedIndex)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticStatement>(Math.Max(0, statements.Length - 1));
        for (var k = 0; k < firstSkippedIndex; k++)
        {
            builder.Add(statements[k]);
        }

        return builder;
    }

    internal static Dictionary<(string Name, int Arity), List<SemanticExpression.Call>> BuildLiveCallsByShape(
        SemanticMethod method,
        JointSolver.IncrementalJointWorklist worklist)
    {
        var map = new Dictionary<(string Name, int Arity), List<SemanticExpression.Call>>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Value: SemanticExpression.Call call } assign
                    && (assign.Target is SemanticExpression.Field
                        || (assign.Target is SemanticExpression.Local local && worklist.GetTotalReadCount(local.Id) > 0)))
                {
                    var key = (call.Method?.Name ?? call.DisplayName, call.Arguments.Length);
                    if (!map.TryGetValue(key, out var bucket))
                    {
                        bucket = [];
                        map[key] = bucket;
                    }

                    bucket.Add(call);
                }
            }
        }

        return map;
    }

    /// <summary>
    /// 死局部网的标记-清除。「需要」的局部有两类来源：被真正的使用读到（条件、调用、存储、返回、
    /// 带副作用的赋值值……），以及被某个需要的局部的纯赋值值读到。其余局部上的纯赋值全部删掉，
    /// 不论它们之间是否互相引用。这是变量级的流不敏感判定：一个局部只要在任何地方被需要，它的所有赋值都保留，
    /// 所以只会少删、不会错删。
    /// </summary>
    private static SemanticMethod EliminateDeadWebs(SemanticMethod method, out int removed)
    {
        var needed = new HashSet<int>();
        foreach (var symbol in method.Locals.Symbols.Values)
        {
            if (symbol.IsCaptured)
            {
                needed.Add(symbol.Id);
            }
        }

        var feeds = new Dictionary<int, HashSet<int>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef { Type: not null } } target } assign
                && IsRemovable(assign.Value))
            {
                if (!feeds.TryGetValue(target.Id, out var sources))
                {
                    sources = [];
                    feeds[target.Id] = sources;
                }

                foreach (var expression in Expressions(assign.Value))
                {
                    if (expression is SemanticExpression.Local read)
                    {
                        sources.Add(read.Id);
                    }
                }

                continue;
            }

            var reads = statement is SemanticStatement.Assign other
                ? Expressions(other.Value).Concat(ReceiverSide(other.Target))
                : Expressions(statement);
            foreach (var expression in reads)
            {
                if (expression is SemanticExpression.Local read)
                {
                    needed.Add(read.Id);
                }
            }
        }

        var pending = new Queue<int>(needed);
        while (pending.TryDequeue(out var id))
        {
            if (!feeds.TryGetValue(id, out var sources))
            {
                continue;
            }

            foreach (var source in sources)
            {
                if (needed.Add(source))
                {
                    pending.Enqueue(source);
                }
            }
        }

        var dropped = 0;
        var result = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>();
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef { Type: not null } } target } assign
                    && !needed.Contains(target.Id)
                    && IsRemovable(assign.Value))
                {
                    dropped++;
                    continue;
                }

                kept.Add(statement);
            }

            result.AddBlock(new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors));
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        removed = dropped;
        return dropped == 0 ? method : result;
    }

    private static SemanticMethod Sweep(SemanticMethod method, out int removed)
    {
        // 逐项计时（IL2CPP_TRACE_PHASES=1）：巨型方法上这十项各是全场扫描，超线性只有
        // 实测才认得出来——不能靠猜哪一项慢。
        var phaseClock = Stopwatch.StartNew();
        var phaseTrace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") == "1";
        void Mark(string name)
        {
            if (!phaseTrace)
            {
                return;
            }

            Console.Error.WriteLine($"[dce {name}] {phaseClock.ElapsedMilliseconds}ms");
            Console.Error.Flush();
            phaseClock.Restart();
        }

        var read = ReadLocals(method);
        Mark("read");
        var observedReads = ObservedReads(method);
        Mark("observed");
        var assigned = AssignedLocals(method);
        Mark("assigned");
        var abi = TargetAbiDescriptor.For(method.Abi);
        var ephemeral = EphemeralCompilerObjects(method);
        Mark("ephemeral");
        var hasProgramStackUse = HasProgramStackPointerUse(method, abi);
        Dictionary<SemanticStatement, SemanticStatement.StoreIntrinsic?>? directSaves = null;
        Mark("sp-use");
        var nonNullFlow = NeedsNonNullReceiverFlow(method)
            ? NonNullFlow.Compute(method, ImmutableHashSet<int>.Empty, dereferenced: true)
            : null;
        var normallyRead = NormallyReadLocals(method);
        Mark("normally-read");
        var liveCalls = LiveCallAssignments(method, read);
        Mark("live-calls");
        // 重物化判定原先是「拿这条调用逐个比全场活调用」——O(调用数 × 活调用数)，巨型方法上
        // 上万 × 上万 = 数亿次比较，几十秒全烧在这里。按【方法名 + 实参个数】分桶：
        // SameCallShape 本就要求这两项相等，桶外不可能命中，剪枝不改判定结果。
        var liveCallsByShape = new Dictionary<(string Name, int Arity), List<SemanticExpression.Call>>();
        foreach (var live in liveCalls)
        {
            var key = (live.Method?.Name ?? live.DisplayName, live.Arguments.Length);
            if (!liveCallsByShape.TryGetValue(key, out var bucket))
            {
                bucket = [];
                liveCallsByShape[key] = bucket;
            }

            bucket.Add(live);
        }
        var selfOnly = SelfOnlyLocals(method);
        Mark("self-only");
        var deadStores = DeadStores(method);
        Mark("dead-stores");
        var discardedCopies = DiscardedCallCopies.Find(method);
        Mark("discarded-copies");
        var unreadLostFrames = LostStackFramesUnusedExceptStores(method);
        var outgoingArguments = unreadLostFrames.Count > 0 ? OutgoingArguments.Of(method) : null;
        // 留下来的写（可能是出参、值有副作用）还引用的帧：它的分配不能删，否则那条写的地址就悬空成未定义局部
        // （Newtonsoft PopulateList：溢出格的读在 SSA 层转发掉之后，那条写落在低 64 字节、按出参保守地留下，帧基址却被删了）。
        var framesOfKeptStores = FramesOfKeptStores(method, unreadLostFrames, outgoingArguments);
        Mark("lost-frames");
        // 逐谓词累计耗时（IL2CPP_TRACE_PHASES=1）：主循环每语句跑十几个表达式级判定，
        // 谁是大头只能实测，不猜。
        var profTicks = new Dictionary<string, long>(StringComparer.Ordinal);
        T Prof<T>(string name, Func<T> body)
        {
            if (!phaseTrace)
            {
                return body();
            }

            var stopwatch = Stopwatch.StartNew();
            try
            {
                return body();
            }
            finally
            {
                profTicks[name] = profTicks.GetValueOrDefault(name) + stopwatch.ElapsedTicks;
            }
        }
        var result = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        var dropped = 0;
        var nonNullAssigned = nonNullFlow is not null ? new HashSet<int>() : null;
        IReadOnlyDictionary<int, SemanticExpression>? lookupDefinitions = null;
        HashSet<int>? valueOnlyLocals = null;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var nonNullState = nonNullFlow?.CloneEntry(block.Id);
            void StepNonNull(SemanticStatement stmt)
            {
                if (nonNullFlow is not null && nonNullState is not null && nonNullAssigned is not null)
                {
                    nonNullFlow.Step(stmt, nonNullState, nonNullAssigned);
                }
            }

            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var nonNull = nonNullState;
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } self
                    } induction
                    && selfOnly.Contains(self.Id)
                    && Prof("removable", () => IsRemovable(induction.Value, nonNull)))
                {
                    dropped++;
                    StepNonNull(statement);
                    continue;
                }

                // 帧分配本身（`sp - N`、`writeback(sp, -N) - M`）没人读就删：大帧序言是两级减法。
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } frame
                    } frameAssign
                    && (FramePointerAddressFolding.IsLostStackAllocation(frameAssign.Value)
                        || FramePointerAddressFolding.IsFrameAddress(frameAssign.Value))
                    && !normallyRead.Contains(frame.Id)
                    && !framesOfKeptStores.Contains(frame.Id)
                    && Prof("removable", () => IsRemovable(frameAssign.Value, nonNull)))
                {
                    dropped++;
                    StepNonNull(statement);
                    continue;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local
                    } assign
                    && deadStores.Contains((block.Id, index)))
                {
                    if (Prof("removable", () => IsRemovable(assign.Value, nonNull)))
                    {
                        dropped++;
                        StepNonNull(statement);
                        continue;
                    }

                    // 已经有一次同形状、同一调用点的调用写进了还活着的局部：这次没人读的
                    // 赋值是 lifting 把 HFA 返回拆成两次的残渣。再收成表达式语句
                    // 会留下 `_ = Random.insideUnitSphere`。
                    // 不同 PC 上的第二次 getter 是重物化：只保住了上一颗的部分 lane，
                    // 删掉就把剩下的分量接到别的返回上。
                    if (assign.Value is SemanticExpression.Call unused
                        && Prof("dup-call", () => IsDuplicateOfLiveCall(unused, liveCallsByShape)))
                    {
                        dropped++;
                        StepNonNull(statement);
                        continue;
                    }

                    // 泛型虚 / 接口调用的前奏 `GetGenericVirtualMethod(klass->vtable[M->slot].method, M)` 只是一次查找（运行时的缓存查表，
                    // 没有可观察的副作用）：那次 blr 折成具名调用之后结果没人读，整句删。留成表达式语句的话，后面的趟会把 `M->slot` 那次读
                    // 按 M 类型格里的泛型实参解成字段，查找的形状从此认不出来，还会被按隐藏的 MethodInfo 起成一次假的用户调用
                    // （MoreMountains 每个 `FindAutomatedTarget<T>()` 前面多一句 `((MMF_Feedback)…).FindAutomatedTarget<T>()`）。
                    if (assign.Value is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.GenericVirtualMethodLookup }
                        || assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "il2cpp.virtual" or "il2cpp.interface", Arguments.Length: >= 2 } lookup
                        && (lookup.Name is "il2cpp.virtual" or "il2cpp.interface"
                            || MethodInfoCallFolding.IsGenericVirtualLookup(lookup, lookupDefinitions ??= SemanticDefinitions.Collect(method))))
                    {
                        dropped++;
                        StepNonNull(statement);
                        continue;
                    }

                    // 返回值没人要的调用：把它写进一个没人读的变量，只是把 ABI 的返回寄存器
                    // 摊在纸面上。调用本身必须留（它有副作用），但可以就写成一条表达式语句，
                    // 源码里也正是这么调的。
                    if (assign.Value is SemanticExpression.Call
                        or SemanticExpression.RuntimeIntrinsic
                        {
                            Name: ['c', 'a', 'l', 'l', '.', ..]
                        })
                    {
                        dropped++;
                        statements.Add(new SemanticStatement.Expression(
                            assign.Value,
                            assign.Evidence));
                        StepNonNull(statement);
                        continue;
                    }
                }

                if (statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.GenericVirtualMethodLookup }
                    })
                {
                    dropped++;
                    StepNonNull(statement);
                    continue;
                }

                if (statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call unusedCall
                    }
                    && unusedCall.StructureReturn is null
                    && Prof("expr-call", () => IsPureOperator(unusedCall)
                        || IsUnusedPureLoad(unusedCall, nonNull)
                        || IsDuplicateOfLiveCall(unusedCall, liveCallsByShape)
                        || discardedCopies.Contains((block.Id, index))))
                {
                    dropped++;
                    StepNonNull(statement);
                    continue;
                }

                // 结果没人要的纯查询 helper（IsInst / class_is_assignable_from / object_unbox）：
                // 协变检查或拆箱读被收成类型转换之后，调用本身没有副作用。
                if (statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Operation: not null } pureQuery
                    }
                    && !EvaluationEffects.IsObservable(pureQuery)
                    && Prof("pure-query", () => !Expressions(pureQuery).Skip(1).Any(HasSideEffect)))
                {
                    dropped++;
                    StepNonNull(statement);
                    continue;
                }

                // sret 槽上 8 字节的 xy 对会被收成整颗字段；赋值目标对不上
                // float 局部就变成 `_ = ray.origin`。仅当接收者无副作用且为值类型/静态字段时字段读才无副作用。
                if (statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Field field
                    }
                    && IsNonThrowingFieldRead(field, method, ref valueOnlyLocals)
                    && !Expressions(field.Receiver).Any(HasSideEffect))
                {
                    dropped++;
                    StepNonNull(statement);
                    continue;
                }

                if (Prof("wo-store", () => IsWriteOnlyCompilerObjectStore(
                        statement,
                        observedReads,
                        assigned,
                        ephemeral))
                    || Prof("redundant", () => IsRedundantFieldStore(statements, statement)))
                {
                    dropped++;
                    StepNonNull(statement);
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic store && Arm64RegisterSave.IsCandidate(store, abi, directOnly: false)
                        && (directSaves ??= Arm64RegisterSave.Analyze(method, abi, directOnly: false)).TryGetValue(statement, out var keptSave))
                {
                    dropped++;
                    if (keptSave is not null)
                    {
                        statements.Add(keptSave);
                    }

                    StepNonNull(statement);
                    continue;
                }

                if ((!hasProgramStackUse && Prof("sp-zero", () => IsUncapturedSpZeroStore(statement, abi)))
                    || Prof("lost-store", () => IsUnreadLostStackStore(statement, unreadLostFrames, outgoingArguments))
                    || Prof("default-store", () => IsDefaultInstanceFieldStore(statement)))
                {
                    dropped++;
                    StepNonNull(statement);
                    continue;
                }

                if (WithoutUnreadReturnBuffers(statement, unreadLostFrames) is { } withoutBuffers)
                {
                    dropped++;
                    statements.Add(withoutBuffers);
                    StepNonNull(statement);
                    continue;
                }

                statements.Add(statement);
                StepNonNull(statement);
            }

            result.AddBlock(new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors));
        }

        if (phaseTrace && profTicks.Count > 0)
        {
            foreach (var (name, ticks) in profTicks.OrderByDescending(pair => pair.Value))
            {
                Console.Error.WriteLine(
                    $"[dce prof {name}] {ticks / TimeSpan.TicksPerMillisecond}ms");
            }

            Console.Error.Flush();
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        removed = dropped;
        return result;
    }

    /// <summary>
    /// 只在「自己 = 自己 ± C」这类更新里出现的局部。数组元素地址的字节游标
    /// （<c>p = arr.lane0 + 40; p += 12</c>）源码里没有，循环已经用 <c>arr[i]</c>。
    /// </summary>
    private static ImmutableHashSet<int> SelfOnlyLocals(SemanticMethod method)
    {
        var assigned = new HashSet<int>();
        var outside = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            int? self = statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local,
                Value: var rhs
            }
                && IsRemovable(rhs)
                ? local.Id
                : null;
            if (self is { } id)
            {
                assigned.Add(id);
            }

            var reads = statement is SemanticStatement.Assign assign
                ? Expressions(assign.Value).Concat(ReceiverSide(assign.Target))
                : Expressions(statement);
            foreach (var expression in reads)
            {
                if (expression is SemanticExpression.Local used
                    && used.Id != self)
                {
                    outside.Add(used.Id);
                }
            }
        }

        return assigned.Where(id => !outside.Contains(id)).ToImmutableHashSet();
    }

    /// <summary>被读到的局部。赋值目标本身不算读。</summary>
    private static ImmutableHashSet<int> ReadLocals(SemanticMethod method)
    {
        var read = ImmutableHashSet.CreateBuilder<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in statement is SemanticStatement.Assign assign
                         ? Expressions(assign.Value)
                             .Concat(ReceiverSide(assign.Target))
                         : Expressions(statement))
            {
                if (expression is SemanticExpression.Local local)
                {
                    read.Add(local.Id);
                }
            }
        }

        return read.ToImmutable();
    }

    /// <summary>
    /// 从入口沿普通分支能走到的块里被读到的局部。异常落地点里对丢失栈帧
    /// <c>sp - N</c> 的引用不是 C# 方法体的一部分——结构化本来就不会把那些块
    /// 写出来，却会把入口那句死赋值留下。
    /// </summary>
    private static ImmutableHashSet<int> NormallyReadLocals(SemanticMethod method)
    {
        if (method.Blocks.Any(block =>
                block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)))
        {
            return ReadLocals(method);
        }

        var reachable = NormallyReachableBlocks(method);
        var read = ImmutableHashSet.CreateBuilder<int>();
        foreach (var block in method.Blocks.Where(block => reachable.Contains(block.Id)))
        {
            foreach (var statement in block.Statements)
            {
                foreach (var expression in statement is SemanticStatement.Assign assign
                             ? Expressions(assign.Value)
                                 .Concat(ReceiverSide(assign.Target))
                             : Expressions(statement))
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        read.Add(local.Id);
                    }
                }
            }
        }

        return read.ToImmutable();
    }

    private static HashSet<int> NormallyReachableBlocks(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var reachable = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(method.EntryBlockId);
        while (pending.TryPop(out var current))
        {
            if (!reachable.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Branch branch:
                        pending.Push(branch.TargetBlock);
                        break;
                    case SemanticStatement.ConditionalBranch conditional:
                        pending.Push(conditional.TrueBlock);
                        pending.Push(conditional.FalseBlock);
                        break;
                }
            }

            // 真正的 C# catch / finally 块会被结构化发射，不能把其中仍在使用的帧分配（如 __active_exceptions 的 sp#298）
            // 误删成「未定义局部值」；只有纯 personality 展开落地点（不含用户代码）才忽略。
            foreach (var handler in block.ExceptionSuccessors)
            {
                if (!reachable.Contains(handler) && HandlerHasUserCode(handler, blocks))
                {
                    pending.Push(handler);
                }
            }
        }

        return reachable;
    }

    private static bool HandlerHasUserCode(int startBlockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var visited = new HashSet<int>();
        var work = new Stack<int>();
        work.Push(startBlockId);
        while (work.TryPop(out var id))
        {
            if (!visited.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Throw && !SyntheticNoreturn.IsTerminator(statement))
                {
                    return true;
                }

                // 仅赋值字段/数组/解引用/形参或返回非空值的 catch/finally 同样是用户代码，不可忽略。
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference or SemanticExpression.Parameter
                    }
                    or SemanticStatement.Return { Value: not null })
                {
                    return true;
                }

                foreach (var expression in Expressions(statement))
                {
                    switch (expression)
                    {
                        case SemanticExpression.NewObject:
                        case SemanticExpression.NewArray:
                        case SemanticExpression.Lambda:
                        case SemanticExpression.Await:
                            return true;
                        case SemanticExpression.Call:
                            return true;
                        case SemanticExpression.RuntimeIntrinsic { Name: Structuring.StructuredCxxPersonality.CaughtExceptionName }:
                            return true;
                    }
                }

                switch (statement)
                {
                    case SemanticStatement.Branch branch:
                        work.Push(branch.TargetBlock);
                        break;
                    case SemanticStatement.ConditionalBranch conditional:
                        work.Push(conditional.TrueBlock);
                        work.Push(conditional.FalseBlock);
                        break;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 这次赋值写下的值在到达下一次同局部赋值或块出口前没有读者。
    /// 方法级「曾经读过」会保住 GetPoint 已经收成向量运算之后、喂给它的
    /// insert / 标量 z 残渣——那些局部在别的块里还有别的赋值。
    ///
    /// 必须用工作表 + 位集。il2cpp 在每次解引用前插入空引用检查菱形，
    /// 2020–6000 都是这样；百来行源码会变成几百个基本块。混沌迭代按
    /// 「每轮扫完全部块、每块复制一份 HashSet」走，最坏是块数 × 局部数
    /// 轮，导出时会在语义层停住。
    /// </summary>
    internal static HashSet<(int Block, int Index)> DeadStores(SemanticMethod method)
    {
        // 间接分支（跳表）的目标在语义 IR 里没有记下（结构化阶段才解析）：按「可能跳到任何块」处理——它的出口活跃集
        // 取所有块入口活跃集的并，只会多留、不会误删。整方法退回「从没读过」的话，带 switch 的方法里同一局部在汇合处
        // 被重新定义、前驱里那些到不了任何读的赋值就都判不死。
        var everyBlock = method.Blocks.Select(block => block.Id).ToArray();

        // 位宽按【出现过的局部】编号：原始 id 稀疏（最大 id 可到数万），位集按原始 id
        // 直索引时每块几 KB，18964 块的活分析要读写近百 MB；映射后位宽只由不同 id 数
        // 决定，快一个数量级。判定语义不变：不在表里的 id 此前也因超 bitCount 被忽略。
        var localIds = DenseLocalIds(method);
        if (localIds.Count == 0 || method.Blocks.Count == 0)
        {
            return [];
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var cfg = SemanticCfg.Build(method);
        var normalSuccessors = new Dictionary<int, int[]>(blocks.Count);
        var allSuccessors = new Dictionary<int, int[]>(blocks.Count);
        var predecessors = new Dictionary<int, List<int>>(blocks.Count);
        foreach (var block in method.Blocks)
        {
            var normal = cfg.HasUnresolvedIndirectBranch && block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)
                ? everyBlock
                : cfg.SuccessorsOf(block.Id, includeExceptions: false).Where(blocks.ContainsKey).Distinct().ToArray();
            normalSuccessors[block.Id] = normal;
            var combined = block.ExceptionSuccessors.IsDefaultOrEmpty
                ? normal
                : normal.Concat(block.ExceptionSuccessors.Where(blocks.ContainsKey)).Distinct().ToArray();
            allSuccessors[block.Id] = combined;
            if (!predecessors.ContainsKey(block.Id))
            {
                predecessors[block.Id] = [];
            }

            foreach (var successor in combined)
            {
                if (!predecessors.TryGetValue(successor, out var incoming))
                {
                    incoming = [];
                    predecessors[successor] = incoming;
                }

                incoming.Add(block.Id);
            }
        }

        var liveIn = method.Blocks.ToDictionary(block => block.Id, _ => new LiveBits(localIds));
        var liveOut = method.Blocks.ToDictionary(block => block.Id, _ => new LiveBits(localIds));
        var scratch = new LiveBits(localIds);
        var worklist = new Queue<int>(blocks.Count);
        var queued = new HashSet<int>(blocks.Count);
        // 活跃性是倒着流的：按后序（后继先于前驱）入队，无环的部分第一遍就算完。按块号正序入队时一串菱形
        // （几千个内联的 List.Add）每轮只往前推一块，块访问次数是块数的平方，每次还要拷整张位集。
        foreach (var id in Postorder(method.EntryBlockId, allSuccessors, blocks.Keys))
        {
            worklist.Enqueue(id);
            queued.Add(id);
        }

        var ehScratch = new LiveBits(localIds);
        while (worklist.TryDequeue(out var id))
        {
            queued.Remove(id);
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            scratch.Clear();
            foreach (var successor in normalSuccessors[id])
            {
                if (liveIn.TryGetValue(successor, out var incoming))
                {
                    scratch.OrFrom(incoming);
                }
            }

            if (!scratch.SetEquals(liveOut[id]))
            {
                liveOut[id].CopyFrom(scratch);
            }

            LiveBits? ehLive = CollectEhLiveIn(block, liveIn, ehScratch);
            scratch.CopyFrom(liveOut[id]);
            TransferBlock(block, scratch, ehLive);
            if (scratch.SetEquals(liveIn[id]))
            {
                continue;
            }

            liveIn[id].CopyFrom(scratch);
            if (!predecessors.TryGetValue(id, out var preds))
            {
                continue;
            }

            foreach (var pred in preds)
            {
                if (queued.Add(pred))
                {
                    worklist.Enqueue(pred);
                }
            }
        }

        // lambda / 局部函数体里读到的局部是按引用捕获的；被取址（&x / ref x / out x）的局部可经别名指针被读取。
        // 它们的赋值都不能仅凭直接局部读删成死写。
        var captured = SemanticValueStability.CollectAddressTakenLocals(method);
        foreach (var symbol in method.Locals.Symbols.Values)
            if (symbol.IsCaptured) captured.Add(symbol.Id);
        foreach (var root in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.Roots))
        {
            foreach (var lambda in SemanticExpressionWalk.All(root).OfType<SemanticExpression.Lambda>())
            {
                captured.UnionWith(SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Select(local => local.Id));
            }
        }

        var dead = new HashSet<(int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            LiveBits? ehLive = CollectEhLiveIn(block, liveIn, ehScratch);
            scratch.CopyFrom(liveOut[block.Id]);
            for (var index = block.Statements.Length - 1; index >= 0; index--)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local
                    }
                    && !scratch.Contains(local.Id)
                    && !captured.Contains(local.Id))
                {
                    dead.Add((block.Id, index));
                }

                TransferStatement(statement, scratch);
                // 若本句可能抛出异常，抛出瞬间会沿 ExceptionSuccessors 跳入 catch/finally，
                // 因此在本句执行之前，所有异常处理器入口活跃的局部必须重新并回活跃集！
                if (ehLive is not null && MayThrowStatement(statement))
                {
                    scratch.OrFrom(ehLive);
                }
            }
        }

        return dead;
    }

    private static LiveBits? CollectEhLiveIn(
        SemanticBlock block,
        IReadOnlyDictionary<int, LiveBits> liveIn,
        LiveBits target)
    {
        if (block.ExceptionSuccessors.IsDefaultOrEmpty)
        {
            return null;
        }

        target.Clear();
        var any = false;
        foreach (var handler in block.ExceptionSuccessors)
        {
            if (liveIn.TryGetValue(handler, out var incoming))
            {
                target.OrFrom(incoming);
                any = true;
            }
        }

        return any ? target : null;
    }

    /// <summary>
    /// 异常边安全的抛出判定：除纯局部变量/参数/常量运算与无条件跳转外，
    /// 任何调用、分配、堆字段/数组/指针访存、除模运算、类型转换及 StoreIntrinsic 均可能抛出托管异常。
    /// </summary>
    internal static bool MayThrowStatement(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Throw or SemanticStatement.StoreIntrinsic or SemanticStatement.IndirectBranch)
        {
            return true;
        }

        if (statement is SemanticStatement.Branch)
        {
            return false;
        }

        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            switch (node)
            {
                case SemanticExpression.Call:
                case SemanticExpression.NewObject:
                case SemanticExpression.NewArray:
                case SemanticExpression.ArrayElement:
                case SemanticExpression.Dereference:
                case SemanticExpression.Await:
                case SemanticExpression.StackAlloc:
                    return true;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } recv }
                    when recv is not SemanticExpression.Parameter { Index: -1 }
                        && recv.Type is not TypeConstraint.ManagedValue:
                    return true;
                case SemanticExpression.Binary { Operator: "/" or "%" or "div" or "udiv" or "rem" or "urem" }:
                    return true;
                case SemanticExpression.Unary { Operator: "cast" or "unbox" or "checked_cast" }:
                    return true;
                case SemanticExpression.RuntimeIntrinsic { Name: var name }
                    when name.StartsWith("call.", StringComparison.Ordinal)
                        || name.StartsWith("load.", StringComparison.Ordinal)
                        || name.StartsWith("atomic.", StringComparison.Ordinal)
                        || name.StartsWith("il2cpp.", StringComparison.Ordinal):
                    return true;
            }
        }

        return false;
    }

    /// <summary>从入口出发的深度优先后序；入口到不了的块按原顺序接在后面（同样各自后序）。</summary>
    private static List<int> Postorder(int entry, Dictionary<int, int[]> successors, IEnumerable<int> blocks)
    {
        var order = new List<int>(successors.Count);
        var visited = new HashSet<int>();
        var stack = new Stack<(int Block, int Next)>();
        foreach (var root in blocks.Prepend(entry))
        {
            if (!successors.ContainsKey(root) || !visited.Add(root))
            {
                continue;
            }

            stack.Push((root, 0));
            while (stack.Count > 0)
            {
                var (block, next) = stack.Pop();
                var outgoing = successors[block];
                if (next < outgoing.Length)
                {
                    stack.Push((block, next + 1));
                    var successor = outgoing[next];
                    if (successors.ContainsKey(successor) && visited.Add(successor))
                    {
                        stack.Push((successor, 0));
                    }

                    continue;
                }

                order.Add(block);
            }
        }

        return order;
    }

    /// <summary>
    /// 原始局部 id → 密集位下标。与 MaxLocalId 用同一条遍历：TransferStatement 的
    /// Add/Remove 都取自这套 id，此前超出 bitCount 的调用本就被忽略，映射后不在表里
    /// 的 id 同样忽略——行为一致。
    /// </summary>
    private static Dictionary<int, int> DenseLocalIds(SemanticMethod method)
    {
        var map = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in Expressions(statement))
            {
                if (expression is SemanticExpression.Local local && !map.ContainsKey(local.Id))
                {
                    map[local.Id] = map.Count;
                }
            }
        }

        return map;
    }

    private static int MaxLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in Expressions(statement))
            {
                if (expression is SemanticExpression.Local local && local.Id > max)
                {
                    max = local.Id;
                }
            }
        }

        return max;
    }

    private sealed class LiveBits(Dictionary<int, int> index)
    {
        private readonly ulong[] _words = new ulong[Math.Max(1, (index.Count + 63) >> 6)];
        private readonly Dictionary<int, int> _index = index;

        // 不在密集映射里的 id 走溢出集合。旧实现按 maxId+1 开位宽，任何 ≤maxId 的 id
        // 都可寻址（即便没被建表遍历覆盖）；映射表若静默丢弃这类 id，活分析结果会变
        // （game_1 的 PostProcessingBehaviour 回归即此类）。溢出集合让语义与旧实现一致，
        // 密集路径仍覆盖绝大多数 id。
        private HashSet<int>? _spill;

        public bool Contains(int id) =>
            _index.TryGetValue(id, out var bit)
                ? (_words[bit >> 6] & (1UL << (bit & 63))) != 0
                : _spill?.Contains(id) == true;

        public void Add(int id)
        {
            if (_index.TryGetValue(id, out var bit))
            {
                _words[bit >> 6] |= 1UL << (bit & 63);
                return;
            }

            (_spill ??= []).Add(id);
        }

        public void Remove(int id)
        {
            if (_index.TryGetValue(id, out var bit))
            {
                _words[bit >> 6] &= ~(1UL << (bit & 63));
                return;
            }

            _spill?.Remove(id);
        }

        public void Clear()
        {
            Array.Clear(_words);
            _spill?.Clear();
        }

        public void CopyFrom(LiveBits other)
        {
            Array.Copy(other._words, _words, _words.Length);
            _spill = other._spill is null ? null : new HashSet<int>(other._spill);
        }

        public void OrFrom(LiveBits other)
        {
            for (var index = 0; index < _words.Length; index++)
            {
                _words[index] |= other._words[index];
            }

            if (other._spill is { Count: > 0 })
            {
                (_spill ??= []).UnionWith(other._spill);
            }
        }

        public bool SetEquals(LiveBits other)
        {
            for (var index = 0; index < _words.Length; index++)
            {
                if (_words[index] != other._words[index])
                {
                    return false;
                }
            }

            return (_spill?.Count ?? 0) == (other._spill?.Count ?? 0)
                && (_spill is null || other._spill is not null && _spill.SetEquals(other._spill));
        }
    }

    private static HashSet<(int Block, int Index)> NeverReadStores(SemanticMethod method)
    {
        var read = ReadLocals(method);
        var dead = new HashSet<(int Block, int Index)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local
                    }
                    && !read.Contains(local.Id))
                {
                    dead.Add((block.Id, index));
                }
            }
        }

        return dead;
    }

    private static void TransferBlock(SemanticBlock block, LiveBits live, LiveBits? ehLive = null)
    {
        for (var index = block.Statements.Length - 1; index >= 0; index--)
        {
            var statement = block.Statements[index];
            TransferStatement(statement, live);
            if (ehLive is not null && MayThrowStatement(statement))
            {
                live.OrFrom(ehLive);
            }
        }
    }

    private static void TransferStatement(SemanticStatement statement, LiveBits live)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            } assign)
        {
            // 对 ref 局部（ManagedByRef）的赋值写穿其指向的内存，不杀死该局部本身，反而读其承载的地址。
            if (local.Type is TypeConstraint.ManagedByRef)
            {
                live.Add(local.Id);
            }
            else
            {
                live.Remove(local.Id);
            }

            AddReads(assign.Value, live);
            foreach (var expression in ReceiverSide(assign.Target))
            {
                AddReads(expression, live);
            }

            return;
        }

        foreach (var expression in Expressions(statement))
        {
            AddReads(expression, live);
        }
    }

    private static void AddReads(SemanticExpression? expression, LiveBits live)
    {
        foreach (var node in Expressions(expression))
        {
            if (node is SemanticExpression.Local local)
            {
                live.Add(local.Id);
            }
        }
    }

    /// <summary>
    /// 返回值被读过的调用。HFA getter 拆成两次时，第一次写进局部还活着，
    /// 第二次只剩表达式语句或死赋值，按形状就是重复。
    /// </summary>
    private static List<SemanticExpression.Call> LiveCallAssignments(
        SemanticMethod method,
        ImmutableHashSet<int> read)
    {
        var calls = new List<SemanticExpression.Call>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Value: SemanticExpression.Call call
                } assign
                && (assign.Target is SemanticExpression.Field
                    || assign.Target is SemanticExpression.Local local
                    && read.Contains(local.Id)))
            {
                calls.Add(call);
            }
        }

        return calls;
    }

    internal static bool IsDuplicateOfLiveCall(
        SemanticExpression.Call call,
        Dictionary<(string Name, int Arity), List<SemanticExpression.Call>> liveCalls)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        if (!name.StartsWith("get_", StringComparison.Ordinal)
            && call.Type is not TypeConstraint.ManagedValue)
        {
            return false;
        }

        // 只有带返回值的调用才谈得上"重物化"。void 调用（Dispose）写进 x0 只是 ABI 残影，
        // 正常路与 finally 落地点里各有一次同形状的 Dispose，删掉任何一次都是丢副作用。
        if (call.Type is TypeConstraint.ManagedValue { Type.Name: "Void" })
        {
            return false;
        }

        if (!liveCalls.TryGetValue((name, call.Arguments.Length), out var candidates))
        {
            return false;
        }

        foreach (var live in candidates)
        {
            if (SameCallShape(call, live) && SameCallSite(call, live))
            {
                return true;
            }
        }

        return false;
    }

    private static bool SameCallShape(SemanticExpression.Call left, SemanticExpression.Call right)
    {
        var leftName = left.Method?.Name ?? left.DisplayName;
        var rightName = right.Method?.Name ?? right.DisplayName;
        if (!string.Equals(leftName, rightName, StringComparison.Ordinal)
            || left.Arguments.Length != right.Arguments.Length
            || !SameReceiverShape(left.Receiver, right.Receiver))
        {
            return false;
        }

        for (var i = 0; i < left.Arguments.Length; i++)
        {
            if (!SameValueShape(left.Arguments[i], right.Arguments[i]))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 同一次机器调用才会留下两份语义节点。证据里都没有指令地址时（单元测试）
    /// 仍按形状去重；地址不同就是另一次 <c>bl</c>，不能删。
    /// </summary>
    private static bool SameCallSite(SemanticExpression.Call left, SemanticExpression.Call right)
    {
        var a = InstructionAddress(left.Evidence);
        var b = InstructionAddress(right.Evidence);
        if (a is null && b is null)
        {
            return true;
        }

        return a is { } leftAddr && b is { } rightAddr && leftAddr == rightAddr;
    }

    private static ulong? InstructionAddress(EvidenceSet evidence)
    {
        foreach (var item in evidence.Items)
        {
            if (item.SourceKind == EvidenceSourceKind.Instruction
                && item.AddressStart is { } address)
            {
                return address;
            }
        }

        return null;
    }

    private static bool SameReceiverShape(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (null, _) or (_, null) => false,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) =>
                a.Index == b.Index,
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            _ => false
        };

    /// <summary>
    /// 同一字段连写两次相同的值。il2cpp 常把一次字段赋值降成两次 store；
    /// 源码里只有一次。只看相邻语句，中间夹了别的就不删。
    /// </summary>
    private static bool IsRedundantFieldStore(
        ImmutableArray<SemanticStatement>.Builder statements,
        SemanticStatement statement)
    {
        if (statements.Count == 0
            || statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field currentField
            } current
            || statements[^1] is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field previousField
            } previous)
        {
            return false;
        }

        if (HasVolatileOrOrderedEvidence(current.Evidence)
            || HasVolatileOrOrderedEvidence(previous.Evidence)
            || Expressions(current.Value).Any(HasSideEffect)
            || Expressions(currentField.Receiver).Any(HasSideEffect))
        {
            return false;
        }

        return SameInstanceField(currentField.Key, previousField.Key)
            && currentField.IsStatic == previousField.IsStatic
            && SameReceiverShape(currentField.Receiver, previousField.Receiver)
            && SameValueShape(current.Value, previous.Value);
    }

    internal static bool HasVolatileOrOrderedEvidence(EvidenceSet evidence) =>
        evidence.Items.Any(item => Ordered(item.RuleId) || Ordered(item.Note));

    private static bool Ordered(string text) =>
        text.Contains("volatile", StringComparison.OrdinalIgnoreCase)
        || text.Contains("release", StringComparison.OrdinalIgnoreCase)
        || text.Contains("atomic", StringComparison.OrdinalIgnoreCase)
        || text.Contains("exclusive", StringComparison.OrdinalIgnoreCase)
        || text.Contains("stlr", StringComparison.OrdinalIgnoreCase)
        || text.Contains("stllr", StringComparison.OrdinalIgnoreCase)
        || text.Contains("stlur", StringComparison.OrdinalIgnoreCase)
        || text.Contains("stlx", StringComparison.OrdinalIgnoreCase)
        || text.Contains("stxr", StringComparison.OrdinalIgnoreCase)
        || text.Contains("stxp", StringComparison.OrdinalIgnoreCase);

    private static bool SameInstanceField(FieldKey left, FieldKey right) =>
        left.Name == right.Name
        && TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType);

    private static bool SameValueShape(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
                Equals(a.Value, b.Value),
            _ => SameReceiverShape(left, right)
        };

    /// <summary>
    /// 除了当字段写的接收者之外，这个局部有没有被读过。
    /// <c>x.field = v</c> 本身不算读 x——否则只写不读的显示类永远删不掉。
    /// </summary>
    private static ImmutableHashSet<int> ObservedReads(SemanticMethod method)
    {
        var read = ImmutableHashSet.CreateBuilder<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var expressions = statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { Receiver: SemanticExpression.Local or null }
                } assign
                ? Expressions(assign.Value)
                : statement is SemanticStatement.Assign other
                    ? Expressions(other.Value).Concat(ReceiverSide(other.Target))
                    : Expressions(statement);
            foreach (var expression in expressions)
            {
                if (expression is SemanticExpression.Local local)
                {
                    read.Add(local.Id);
                }
            }
        }

        return read.ToImmutable();
    }

    private static ImmutableHashSet<int> AssignedLocals(SemanticMethod method)
    {
        var assigned = ImmutableHashSet.CreateBuilder<int>();
        void CollectStatements(IEnumerable<SemanticStatement> statements)
        {
            foreach (var statement in statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    })
                {
                    assigned.Add(local.Id);
                }

                foreach (var expr in Expressions(statement))
                {
                    switch (expr)
                    {
                        case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed }:
                            assigned.Add(addressed.Id);
                            break;
                        case SemanticExpression.Call { StructureReturn: SemanticExpression.Local sret }:
                            assigned.Add(sret.Id);
                            break;
                        case SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty:
                            for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                            {
                                if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                                    && call.Arguments[i] is SemanticExpression.Local byRefArg)
                                {
                                    assigned.Add(byRefArg.Id);
                                }
                            }

                            break;
                        case SemanticExpression.Lambda lambda:
                            CollectStatements(lambda.BodyStatements);
                            break;
                    }
                }
            }
        }

        CollectStatements(method.Blocks.SelectMany(block => block.Statements));
        return assigned.ToImmutable();
    }

    /// <summary>
    /// 只从 <c>new DisplayClass</c> / <c>new d__</c>、未绑定值或 null 赋过来的局部。
    /// 从字段、形参、调用抄出来的是别名，字段写必须留。
    /// </summary>
    private static ImmutableHashSet<int> EphemeralCompilerObjects(SemanticMethod method)
    {
        var assigned = new Dictionary<int, bool>();
        void CollectStatements(IEnumerable<SemanticStatement> statements)
        {
            foreach (var statement in statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
                {
                    var ephemeral = IsCompilerGeneratedAllocation(assign.Value, nonNull: null)
                        || assign.Value is SemanticExpression.Unknown
                        || assign.Value is SemanticExpression.Constant { Value: null };
                    assigned[local.Id] = assigned.GetValueOrDefault(local.Id, true) && ephemeral;
                }

                foreach (var expr in Expressions(statement))
                {
                    if (expr is SemanticExpression.Lambda lambda)
                    {
                        CollectStatements(lambda.BodyStatements);
                    }
                }
            }
        }

        CollectStatements(method.Blocks.SelectMany(block => block.Statements));
        return assigned
            .Where(entry => entry.Value)
            .Select(entry => entry.Key)
            .ToImmutableHashSet();
    }

    /// <summary>
    /// 显示类 / 状态机上只写不读的字段。对象没有逃逸，源码里也没有这颗闭包实例。
    /// </summary>
    private static bool IsWriteOnlyCompilerObjectStore(
        SemanticStatement statement,
        ImmutableHashSet<int> observedReads,
        ImmutableHashSet<int> assigned,
        ImmutableHashSet<int> ephemeral)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field
                {
                    Receiver: SemanticExpression.Local local,
                    Key.DeclaringType.Name: { } declaring
                },
                Value: var value
            })
        {
            return false;
        }

        if (observedReads.Contains(local.Id)
            || !IsCompilerGeneratedTypeName(declaring, local.Type))
        {
            return false;
        }

        var isolated = !assigned.Contains(local.Id) || ephemeral.Contains(local.Id);
        return isolated && IsRemovable(value);
    }

    internal static bool IsCompilerGeneratedTypeName(string declaring, TypeConstraint type) =>
        DisplayClassLambdaFolding.IsDisplayClassName(declaring)
        || DisplayClassLambdaFolding.IsStateMachineName(declaring)
        || type is TypeConstraint.ManagedReference { Type.Name: { } name }
            && (DisplayClassLambdaFolding.IsDisplayClassName(name)
                || DisplayClassLambdaFolding.IsStateMachineName(name));

    internal static bool IsEphemeralCompilerInitValue(SemanticExpression value) =>
        IsCompilerGeneratedAllocation(value, nonNull: null)
        || value is SemanticExpression.Unknown
        || value is SemanticExpression.Constant { Value: null };

    /// <summary>
    /// 写字段、写数组元素或经 ref 局部写穿（<c>ManagedByRef</c>）时，承载它的那个表达式仍然被读；只有直接写普通局部才不算读。
    /// </summary>
    private static IEnumerable<SemanticExpression> ReceiverSide(SemanticExpression target) =>
        target is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } ? [] : Expressions(target);

    /// <summary>
    /// 序言里保存 callee-saved 寄存器的那条存储。它的每一个操作数都是未绑定的入口 live-in
    /// （x30/x19/sp 的初值），这样的存储不可能承载程序数据，只能是 ABI 的寄存器溢出；
    /// 与之配对的恢复读已经作为死局部被删掉了。
    ///
    /// 只要有一个操作数是真实算出来的值，就说明它在写程序数据，必须保留。
    /// </summary>
    /// <summary>
    /// 丢失栈槽只被 <c>store.*</c> 当地址用、从来没有对应的 load / 按指针传参。
    /// il2cpp 把值类型交给隐式转换或 sret 时会 <c>stp</c> 进这个槽，真正的值
    /// 已经在寄存器局部里（<c>arr[i]</c>、<c>op_Implicit(local)</c>）。源码没有
    /// 这次拷贝。只认 <see cref="FramePointerAddressFolding.IsLostStackAllocation"/>，
    /// 不绑类型名。槽还被 load 或调用读到时整组留下。
    /// </summary>
    private static ImmutableHashSet<int> LostStackFramesUnusedExceptStores(SemanticMethod method)
    {
        var allAssigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                if (!allAssigns.TryGetValue(target.Id, out var list))
                {
                    allAssigns[target.Id] = list = [];
                }

                list.Add(rhs);
            }
        }

        var rootOf = new Dictionary<int, int>();
        foreach (var (localId, rhss) in allAssigns)
        {
            if (rhss.Count > 0 && rhss.All(rhs =>
                    FramePointerAddressFolding.IsLostStackAllocation(rhs)
                    || FramePointerAddressFolding.IsFrameAddress(rhs)))
            {
                rootOf[localId] = localId;
            }
        }

        if (rootOf.Count == 0)
        {
            return ImmutableHashSet<int>.Empty;
        }

        // 计算帧基址纯常量偏移别名的传递闭包（如 num2 = num + 88），统一纳入同一帧根的逃逸图
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (localId, rhss) in allAssigns)
            {
                if (rootOf.ContainsKey(localId) || rhss.Count == 0)
                {
                    continue;
                }

                int? commonRoot = null;
                var allPureFrameOffsets = true;
                foreach (var rhs in rhss)
                {
                    if (!TryGetFrameRootFromPureOffset(rhs, rootOf, out var r)
                        || (commonRoot is not null && commonRoot.Value != r))
                    {
                        allPureFrameOffsets = false;
                        break;
                    }

                    commonRoot = r;
                }

                if (allPureFrameOffsets && commonRoot is { } validRoot)
                {
                    rootOf[localId] = validRoot;
                    changed = true;
                }
            }
        }

        var usedRoots = new HashSet<int>();
        var storedIntoFrameEdges = new List<(int ValRoot, int TargetRoot)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                var valueCount = FrameByteIntervals.ValueOperandCount(store);
                var hasFrameTarget = valueCount < store.Arguments.Length
                    && TryGetFrameRootFromPureOffset(store.Arguments[valueCount], rootOf, out _)
                    && store.Arguments.Skip(valueCount + 1).All(arg => !Expressions(arg).OfType<SemanticExpression.Local>().Any(local => rootOf.ContainsKey(local.Id)));
                var resolvedTargetRoot = hasFrameTarget
                    && TryGetFrameRootFromPureOffset(store.Arguments[valueCount], rootOf, out var tr)
                    ? (int?)tr
                    : null;

                for (var i = 0; i < Math.Min(valueCount, store.Arguments.Length); i++)
                {
                    foreach (var local in Expressions(store.Arguments[i]).OfType<SemanticExpression.Local>())
                    {
                        if (!rootOf.TryGetValue(local.Id, out var valRoot))
                        {
                            continue;
                        }

                        if (resolvedTargetRoot is { } tgtRoot)
                        {
                            // 帧内指针自写（如 FinallyHelper / StackFrameInfo 把 `num + 120` 写入 `[num + 24]`）仅产生帧间指向依赖，不算外部堆逃逸
                            if (valRoot != tgtRoot)
                            {
                                storedIntoFrameEdges.Add((valRoot, tgtRoot));
                            }
                        }
                        else
                        {
                            usedRoots.Add(valRoot);
                        }
                    }
                }

                for (var i = valueCount + 1; i < store.Arguments.Length; i++)
                {
                    foreach (var local in Expressions(store.Arguments[i]).OfType<SemanticExpression.Local>())
                    {
                        if (rootOf.TryGetValue(local.Id, out var extraRoot))
                        {
                            usedRoots.Add(extraRoot);
                        }
                    }
                }

                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local frame }
                && rootOf.ContainsKey(frame.Id))
            {
                continue;
            }

            var asReturnBuffer = Expressions(statement)
                .OfType<SemanticExpression.Call>()
                .Where(call => call.StructureReturn is not null)
                .SelectMany(call => Expressions(call.StructureReturn))
                .OfType<SemanticExpression.Local>()
                .Where(local => rootOf.ContainsKey(local.Id))
                .GroupBy(local => local.Id)
                .ToDictionary(group => group.Key, group => group.Count());
            foreach (var group in Expressions(statement)
                .OfType<SemanticExpression.Local>()
                .Where(local => rootOf.ContainsKey(local.Id))
                .GroupBy(local => local.Id))
            {
                if (group.Count() > asReturnBuffer.GetValueOrDefault(group.Key))
                {
                    usedRoots.Add(rootOf[group.Key]);
                }
            }
        }

        // 若目标帧根发生逃逸或被读取，则存入目标帧的源帧指针也传递性逃逸
        var propagated = true;
        while (propagated)
        {
            propagated = false;
            foreach (var (valRoot, tgtRoot) in storedIntoFrameEdges)
            {
                if (usedRoots.Contains(tgtRoot) && usedRoots.Add(valRoot))
                {
                    propagated = true;
                }
            }
        }

        return rootOf
            .Where(pair => !usedRoots.Contains(pair.Value))
            .Select(pair => pair.Key)
            .ToImmutableHashSet();
    }

    private static bool TryGetFrameRootFromPureOffset(
        SemanticExpression expr,
        IReadOnlyDictionary<int, int> rootOf,
        out int root)
    {
        root = -1;
        var current = expr;
        for (var depth = 0; depth < 8; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local loc when rootOf.TryGetValue(loc.Id, out root):
                    return true;
                case SemanticExpression.Unary { Operator: "cast" or "copy" or "int_convert" or "uint_convert", Operand: var inner }:
                    current = inner;
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub", Left: var l, Right: var r }
                    when SemanticConstants.TryInt64(r, out _):
                    current = l;
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add", Left: var l2, Right: var r2 }
                    when SemanticConstants.TryInt64(l2, out _):
                    current = r2;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub", Arguments: [var b, var d] }
                    when SemanticConstants.TryInt64(d, out _):
                    current = b;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>
    /// 返回缓冲落在一块没人读的丢失帧里的调用（<see cref="LostStackFramesUnusedExceptStores"/>）：写进去的结果没人读，这次调用的结果就是没人要。
    /// 把缓冲那一格地址从调用上拿掉——留着它，帧基址那句 <c>sp - N</c> 就一直有人引用，产物里多一句 <c>long num = 0 - 64;</c>
    /// （完全共享体里经 invoker 调 <c>TrySetResult</c> 这类返回 bool 的方法，结果没人用时每个方法都留一句）。没有这样的调用时返回 null。
    /// </summary>
    private static SemanticStatement? WithoutUnreadReturnBuffers(SemanticStatement statement, ImmutableHashSet<int> unreadLostFrames)
    {
        if (unreadLostFrames.Count == 0 || statement is SemanticStatement.StoreIntrinsic)
        {
            return null;
        }

        var rewritten = SemanticExpressionRewrite.Statement(
            statement,
            expression => expression is SemanticExpression.Call { StructureReturn: { } buffer } call && MentionsLostFrame(buffer, unreadLostFrames)
                ? call with { StructureReturn = null }
                : expression);
        return ReferenceEquals(rewritten, statement) ? null : rewritten;
    }

    private static HashSet<int> FramesOfKeptStores(
        SemanticMethod method,
        ImmutableHashSet<int> unreadLostFrames,
        OutgoingArguments? outgoing)
    {
        var kept = new HashSet<int>();
        if (unreadLostFrames.Count == 0)
        {
            return kept;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && !IsUnreadLostStackStore(statement, unreadLostFrames, outgoing))
            {
                foreach (var local in store.Arguments.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    if (unreadLostFrames.Contains(local.Id))
                    {
                        kept.Add(local.Id);
                    }
                }
            }
        }

        return kept;
    }

    private static bool IsUnreadLostStackStore(
        SemanticStatement statement,
        ImmutableHashSet<int> unreadLostFrames,
        OutgoingArguments? outgoing)
    {
        if (unreadLostFrames.Count == 0
            || statement is not SemanticStatement.StoreIntrinsic
            {
                Name: ['s', 't', 'o', 'r', 'e', '.', ..],
                Arguments: { Length: > 0 } arguments
            } store
            || !arguments.All(IsRemovable)
            || outgoing?.Covers(store) is true)
        {
            return false;
        }

        // 仅当目标地址明确落在未读未逃逸的丢失栈帧上时才是死栈写；此时即便写入值也是同一未读丢失帧的内部偏移指针，整条存储同样无人可观察。
        var valueCount = FrameByteIntervals.ValueOperandCount(store);
        if (valueCount >= arguments.Length || !MentionsLostFrame(arguments[valueCount], unreadLostFrames))
        {
            return false;
        }

        return true;
    }

    /// <summary>
    /// 出参区：可能带栈传实参的调用经被调方自己的入口 sp 读调用时 sp 起的那几格（AAPCS64 NSAA），本方法里看不见这次读。
    /// 区间相对本方法的入口 sp（<see cref="StackArgumentBinding.OutgoingReads"/>：帧里的调用从方法体的 sp 起，尾调用从入口 sp 起；
    /// 还等着填的占位给出确切区间，目标未知的调用按最低 64 字节算）。区间里的写不算没人读。
    /// </summary>
    private sealed record OutgoingArguments(
        IReadOnlyDictionary<int, SemanticExpression> Definitions,
        IReadOnlyList<(long Start, long End)> Ranges)
    {
        public static OutgoingArguments? Of(SemanticMethod method)
        {
            var definitions = SemanticDefinitions.Collect(method);
            var ranges = StackArgumentBinding.OutgoingReads(method, definitions);
            return ranges.Count == 0 ? null : new OutgoingArguments(definitions, ranges);
        }

        /// <summary>这次写落在出参区（地址是入口 sp + 常数时按字节比；帧上的地址算不出常数时一律算）。</summary>
        public bool Covers(SemanticStatement.StoreIntrinsic store)
        {
            var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
            if (store.Arguments.Length <= addressCount)
            {
                return false;
            }

            var address = Analyst.AddressForm.Zero;
            foreach (var part in store.Arguments[^addressCount..])
            {
                address = address.Plus(Analyst.AddressForm.Of(part, Definitions));
            }

            if (!address.IsFrame)
            {
                return address.Terms.ContainsKey(Analyst.AddressForm.FrameAtom);
            }

            var start = address.Constant;
            var width = FrameByteIntervals.ConservativeStoreWidth(store);
            return Ranges.Any(range => start < range.End && range.Start < start + width);
        }
    }

    private static bool MentionsLostFrame(
        SemanticExpression expression,
        ImmutableHashSet<int> frames) =>
        Expressions(expression).Any(item =>
            item is SemanticExpression.Local local && frames.Contains(local.Id));

    /// <summary>
    /// <c>default(T).field = v</c> 写的是一颗没有身份的值类型临时量，随后也
    /// 不会被读。隐式转换拷贝常留下这种字段赋值。
    /// </summary>
    internal static bool IsDefaultInstanceFieldStore(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.RuntimeIntrinsic { Name: "Default", Type: TypeConstraint.ManagedValue, Arguments.Length: 0 }
            },
            Value: { } value
        }
        && IsRemovable(value);

    private const string LiveInPrefix = "未绑定的 SSA live-in ";

    /// <summary>
    /// 从未被 load 的栈槽零初始化：<c>store.unknown(0, writeback(sp), off)</c>。
    /// 小值类型的 sret 槽常被清零，真正结果却走返回寄存器；写回地址没被捕获成局部，
    /// 源码里没有这次赋值。字段写 <c>foo = default</c> 的地址不是入口 sp，不会走这里。
    ///
    /// 方法里只要还有别的 sp / writeback 访存（load、按指针传参、非零 store），
    /// 清零可能是给随后的读准备的，整组都留着。
    /// </summary>
    private static bool IsUncapturedSpZeroStore(SemanticStatement statement, TargetAbiDescriptor? abi = null) =>
        statement is SemanticStatement.StoreIntrinsic
        {
            Name: "store.unknown",
            Arguments.Length: >= 2
        } store
        && SemanticConstants.TryInt64(store.Arguments[0], out var bits)
        && bits == 0
        && IsNestedSpWriteback(store.Arguments[1], abi ?? TargetAbiDescriptor.Aapcs64);

    private static bool HasProgramStackPointerUse(SemanticMethod method, TargetAbiDescriptor? abi = null)
    {
        abi ??= TargetAbiDescriptor.For(method.Abi);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (IsUncapturedSpZeroStore(statement, abi))
            {
                continue;
            }

            if (Expressions(statement).Any(expr => TouchesStackPointer(expr, abi)))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TouchesStackPointer(SemanticExpression expression, TargetAbiDescriptor abi) =>
        IsStackPointerLiveIn(expression, abi) || IsNestedSpWriteback(expression, abi);

    private static bool IsNestedSpWriteback(SemanticExpression expression, TargetAbiDescriptor abi) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "arm64.store_writeback",
            Arguments.Length: >= 1
        } writeback
        && IsStackPointerLiveIn(writeback.Arguments[0], abi);

    private static bool IsStackPointerLiveIn(SemanticExpression expression, TargetAbiDescriptor abi)
    {
        if (expression is not SemanticExpression.Unknown unknown)
        {
            return false;
        }

        if (unknown.Kind == UnknownKind.UnboundLiveIn && !string.IsNullOrEmpty(unknown.Register))
        {
            return abi.IsStackPointerRegister(unknown.Register);
        }

        if (!unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        var rest = unknown.Reason.AsSpan(LiveInPrefix.Length);
        var hash = rest.IndexOf('#');
        var register = hash >= 0 ? rest[..hash] : rest;
        return abi.IsStackPointerRegister(register.ToString());
    }

    /// <summary>这次赋值的值能整句删掉：没有副作用（见 <see cref="IsRemovable"/>）。</summary>
    internal static bool IsRemovableValue(SemanticExpression value) => IsRemovable(value);

    private static bool IsRemovable(SemanticExpression value) => IsRemovable(value, nonNull: null);

    private static bool IsRemovable(SemanticExpression value, IReadOnlySet<int>? nonNull) =>
        IsPureValueTypeProjection(value, nonNull)
        || IsCompilerGeneratedAllocation(value, nonNull)
        || !Expressions(value).Any(item =>
            HasSideEffect(item, nonNull) && !IsNestedPropertyRead(item, value, nonNull));

    private static bool IsNestedPropertyRead(SemanticExpression item, SemanticExpression root, IReadOnlySet<int>? nonNull) =>
        !ReferenceEquals(item, root)
        && item is SemanticExpression.Call call
        && IsKnownPureGetterCall(call, nonNull);

    /// <summary>
    /// 编译器生成的显示类 / 状态机分配没有用户可见的构造副作用。局部没人读时可以删。
    /// </summary>
    private static bool IsCompilerGeneratedAllocation(SemanticExpression value, IReadOnlySet<int>? nonNull) =>
        value is SemanticExpression.NewObject created
        && (DisplayClassLambdaFolding.IsDisplayClassName(created.ObjectType.Name)
            || DisplayClassLambdaFolding.IsStateMachineName(created.ObjectType.Name))
        && created.Arguments.SelectMany(Expressions).All(argument => !HasSideEffect(argument, nonNull));

    /// <summary>
    /// <c>new T(args).Field</c> 且 T 是已知无副作用值类型、实参没有调用：这是把结构体拆开再丢掉的
    /// ABI 残渣（典型是 <c>ValueTuple</c> 的 Item1/Item2），不是源码里的分配。
    /// 引用类型及任意用户自定义结构体的 <c>new</c> 仍走 <see cref="HasSideEffect"/>，ctor 可能有副作用。
    /// </summary>
    private static bool IsPureValueTypeProjection(SemanticExpression value, IReadOnlySet<int>? nonNull) =>
        value is SemanticExpression.Field
        {
            Receiver: SemanticExpression.NewObject
            {
                Type: TypeConstraint.ManagedValue { Type: var valueType }
            } created
        }
        && IsKnownPureValueType(valueType)
        && created.Arguments.SelectMany(Expressions).All(argument => !HasSideEffect(argument, nonNull));

    /// <summary>
    /// <c>new Quaternion</c> / <c>new Vector3</c> 等已知纯值类型构造没有副作用。实参没有调用时，
    /// 没人读的那次构造是 NEON 换位的中间寄存器，可以删。任意用户结构体 ctor 可能有副作用（抛异常/改静态状态），必须保留。
    /// </summary>
    private static bool IsPureValueConstruction(SemanticExpression.NewObject created, IReadOnlySet<int>? nonNull) =>
        created.Type is TypeConstraint.ManagedValue { Type: var valueType }
        && IsKnownNonThrowingPureValueType(valueType)
        && created.Arguments.SelectMany(Expressions).All(argument => !HasSideEffect(argument, nonNull));

    /// <summary>构造函数绝不抛异常的纯值类型（排除 new DateTime/Guid/Decimal/Index/TimeSpan 等参数校验会抛异常的构造器）。</summary>
    private static bool IsKnownNonThrowingPureValueType(TypeKey type) =>
        type.Namespace switch
        {
            "UnityEngine" => type.Name is "Vector2" or "Vector3" or "Vector4" or "Vector2Int" or "Vector3Int"
                or "Quaternion" or "Color" or "Color32" or "Rect" or "RectInt" or "Bounds" or "BoundsInt"
                or "Ray" or "Ray2D" or "Plane" or "Matrix4x4" or "LayerMask" or "RangeInt",
            "Unity.Mathematics" => true,
            "System" => type.Name is "ValueTuple" or "Range"
                || type.Name.StartsWith("ValueTuple`", StringComparison.Ordinal)
                || type.Name.StartsWith("Nullable`", StringComparison.Ordinal),
            "System.Collections.Generic" => type.Name.StartsWith("KeyValuePair`", StringComparison.Ordinal),
            "System.Numerics" => type.Name is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Matrix4x4" or "Matrix3x2" or "Plane" or "Complex",
            _ => false
        };

    /// <summary>
    /// 仅当方法内确实存在接收者为非值类型局部变量的无参 <c>get_*</c> 属性调用时，才需要计算全图 <see cref="NonNullFlow"/>。
    /// 95%+ 的方法不含此类可删引用属性读，直接跳过昂贵的全图非空数据流迭代。
    /// </summary>
    private static bool NeedsNonNullReceiverFlow(SemanticMethod method)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var expr in Expressions(stmt))
                {
                    if (expr is SemanticExpression.Call
                        {
                            Receiver: SemanticExpression.Local { Type: not TypeConstraint.ManagedValue },
                            Arguments.IsEmpty: true
                        } call
                        && (call.Method?.Name ?? call.DisplayName).StartsWith("get_", StringComparison.Ordinal))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private static bool IsNonThrowingFieldRead(
        SemanticExpression.Field field,
        SemanticMethod method,
        ref HashSet<int>? valueOnlyLocals)
    {
        if (field.IsStatic || field.Receiver?.Type is TypeConstraint.ManagedValue)
        {
            return true;
        }

        if (field.Receiver is not SemanticExpression.Local local)
        {
            return false;
        }

        valueOnlyLocals ??= CollectValueOnlyAssignedLocals(method);
        return valueOnlyLocals.Contains(local.Id);
    }

    private static HashSet<int> CollectValueOnlyAssignedLocals(SemanticMethod method)
    {
        var state = new Dictionary<int, bool>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var rhs })
                {
                    var isValue = rhs.Type is TypeConstraint.ManagedValue;
                    state[id] = state.TryGetValue(id, out var prev) ? (prev && isValue) : isValue;
                }
            }
        }

        var result = new HashSet<int>();
        foreach (var (id, onlyValue) in state)
        {
            if (onlyValue)
            {
                result.Add(id);
            }
        }

        return result;
    }

    private static bool IsKnownPureValueType(TypeKey type) =>
        type.Namespace switch
        {
            "UnityEngine" => type.Name is "Vector2" or "Vector3" or "Vector4" or "Vector2Int" or "Vector3Int"
                or "Quaternion" or "Color" or "Color32" or "Rect" or "RectInt" or "Bounds" or "BoundsInt"
                or "Ray" or "Ray2D" or "Plane" or "Matrix4x4" or "LayerMask" or "RangeInt",
            "Unity.Mathematics" => true,
            "System" => type.Name is "ValueTuple" or "Range" or "Index" or "Guid" or "Decimal" or "TimeSpan" or "DateTime"
                || type.Name.StartsWith("ValueTuple`", StringComparison.Ordinal)
                || type.Name.StartsWith("Nullable`", StringComparison.Ordinal),
            "System.Collections.Generic" => type.Name.StartsWith("KeyValuePair`", StringComparison.Ordinal),
            "System.Numerics" => type.Name is "Vector2" or "Vector3" or "Vector4" or "Quaternion" or "Matrix4x4" or "Matrix3x2" or "Plane" or "Complex",
            _ => false
        };

    /// <summary>
    /// 没人读返回值不等于可以删：<c>call.unknown</c> 经常就是 <c>.ctor</c> 或其它
    /// 没解析到名字的调用。只认 <see cref="SemanticExpression.Call"/> 的话，
    /// <c>new List(items)</c> 的构造会被当成 ABI 残值扔掉，字段实参跟着消失。
    /// </summary>
    private static bool HasSideEffect(SemanticExpression item) => HasSideEffect(item, nonNull: null);

    private static bool HasSideEffect(SemanticExpression item, IReadOnlySet<int>? nonNull) =>
        item switch
        {
            SemanticExpression.Call call =>
                call.StructureReturn is not null
                || (!IsPureGetter(call, nonNull)
                    && !(InlinedAccessorPurity.IsPureLoad(call) && IsPureLoadReceiver(call, nonNull))
                    // 折回的静态读（没有接收者）与有接收者的同账：机器码里都只是一次字段读。
                    && !InlinedAccessorPurity.IsPureStaticLoad(call)
                    && !IsPureOperator(call)
                    && !IsPureArrayQuery(call)
                    && !IsPureTypeHandle(call)
                    && !IsPurePointerCast(call)),
            SemanticExpression.NewObject created => !IsPureValueConstruction(created, nonNull),
            SemanticExpression.NewArray => true,
            SemanticExpression.StackAlloc => true,
            SemanticExpression.Lambda => true,
            // 结果没人读的 `x = await t` 仍是一次挂起与异常传播：删掉就丢了这次 await。
            SemanticExpression.Await => true,
            // helper 绑定已认出的纯查询（IsInst / class_is_assignable_from / object_unbox）没有副作用；
            // 没人读结果就是残渣（数组写入前的协变检查、拆箱读收成 (T)obj 之后剩下的那次调用）。
            SemanticExpression.RuntimeIntrinsic { Operation: not null } bound when !EvaluationEffects.IsObservable(bound) => false,
            // Object::New(klass) 只分配：构造是另一次调用（内联了的已认回 new T(args)），类初始化也是显式的另一次 helper。
            // 结果没人读时这次分配不可观察——几处分配汇合到同一段构造、构造在汇合点收成 new 之后剩下的就是它们。
            SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew } => false,
            // 接口槽查询 GetInterfaceInvokeDataFromVTable(obj, itf, slot)（helper 绑定按调用协议认出、不是查完接着调方法的 invoker）：
            // 只交回 klass->vtable 里那一项的引用。它只为随后经 VirtualInvokeData 的那次调用而做；结果没人读，就是那次调用已经改成具名调用
            // （具名接口调用自己带着这次查找），留下的只是残渣。
            SemanticExpression.RuntimeIntrinsic intrinsic when IsInterfaceInvokeDataLookup(intrinsic) => false,
            SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } => true,
            SemanticExpression.RuntimeIntrinsic intrinsic
                when FrameByteIntervals.IsVolatileOrAcquireLoad(intrinsic)
                    || EvaluationEffects.WritesMemory(intrinsic) => true,
            _ => false
        };

    /// <summary>
    /// 接口派发慢路径的槽查询：降层只在 helper 身份是三实参的接口操作时发 <c>call.unknown</c>，其中查完接着尾跳到方法的 invoker
    /// 带 <see cref="SemanticExpression.RuntimeIntrinsic.CallsResolvedMethod"/>，其余就是把 invoke data 交回来的查询。
    /// </summary>
    internal static bool IsInterfaceInvokeDataLookup(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic is { Name: "call.unknown", Operation: RuntimeOperation.Interface, CallsResolvedMethod: false, Arguments.Length: 3 };

    /// <summary>
    /// 已知无副作用的只读属性（<c>List.Count</c>、<c>Array.Length</c>、<c>Vector3.magnitude</c> 等）。
    /// 不再对任意用户 <c>get_*</c> 放行，避免误删 <c>MeshFilter.mesh</c>/<c>Singleton.Instance</c>/<c>Random.value</c> 或有副作用的用户 getter。
    ///
    /// 值类型返回除外：AAPCS64 下 HFA 走 <c>v0-vN</c>，lifting 只把第一 lane 记成
    /// 调用结果。后几个 lane 以 live-in / clobber <c>v1</c> 的形式还活着，删掉这次
    /// getter，后面的分量折叠就找不到生产者。
    /// </summary>
    private static bool IsPureGetter(SemanticExpression.Call call, IReadOnlySet<int>? nonNull) =>
        call.Type is not TypeConstraint.ManagedValue
        && IsKnownPureGetterCall(call, nonNull);

    private static bool IsKnownPureGetterCall(SemanticExpression.Call call, IReadOnlySet<int>? nonNull)
    {
        if (InlinedAccessorPurity.IsPureStaticLoad(call))
        {
            return true;
        }

        if (InlinedAccessorPurity.IsPureLoad(call))
        {
            return IsPureLoadReceiver(call, nonNull);
        }

        if (!call.Arguments.IsDefaultOrEmpty && call.Arguments.Length != 0)
        {
            return false;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        if (!name.StartsWith("get_", StringComparison.Ordinal))
        {
            return false;
        }

        if (call.Method?.DeclaringType is not { } owner)
        {
            return false;
        }

        if (!HasNonNullNonDestroyedReceiver(call, nonNull))
        {
            return false;
        }

        if (IsKnownPureValueType(owner)
            || (owner.Namespace == "UnityEngine" && owner.Name is "Transform" or "RectTransform"))
        {
            return true;
        }

        if ((owner.Namespace == "System" || owner.Namespace.StartsWith("System.Collections", StringComparison.Ordinal))
            && name is "get_Count" or "get_Length" or "get_Capacity" or "get_IsReadOnly" or "get_HasValue" or "get_Key")
        {
            return true;
        }

        return false;
    }

    private static bool IsPureLoadReceiver(SemanticExpression.Call call, IReadOnlySet<int>? nonNull)
    {
        if (call.Receiver is not { } receiver)
        {
            return true;
        }

        if (call.Method?.DeclaringType is { } owner
            && owner.Namespace == "UnityEngine"
            && owner.Name is "Object" or "Component" or "Transform" or "RectTransform" or "GameObject" or "Behaviour" or "MonoBehaviour" or "ScriptableObject")
        {
            return false;
        }

        return receiver is SemanticExpression.Local or SemanticExpression.Parameter
            || HasNonNullNonDestroyedReceiver(call, nonNull);
    }

    private static bool HasNonNullNonDestroyedReceiver(SemanticExpression.Call call, IReadOnlySet<int>? nonNull)
    {
        if (call.Receiver is not { } receiver)
        {
            return true;
        }

        if (call.Method?.DeclaringType is { } owner
            && owner.Namespace == "UnityEngine"
            && owner.Name is "Object" or "Component" or "Transform" or "RectTransform" or "GameObject" or "Behaviour" or "MonoBehaviour" or "ScriptableObject")
        {
            return false;
        }

        return receiver.Type is TypeConstraint.ManagedValue
            || (call.Method?.DeclaringType is { } declaring && IsKnownPureValueType(declaring)
                && receiver is SemanticExpression.Local or SemanticExpression.Parameter)
            || receiver is SemanticExpression.Parameter { Index: < 0 }
            || receiver is SemanticExpression.NewObject
            || receiver is SemanticExpression.NewArray
            || receiver is SemanticExpression.Lambda
            || receiver is SemanticExpression.AddressOf
            || receiver is SemanticExpression.Constant { Value: not null }
            || (receiver is SemanticExpression.Local local && nonNull is not null && nonNull.Contains(local.Id));
    }

    /// <summary>
    /// 结果没人要的内联访问器读：机器码里只是一次字段读，和没人要的 <c>Field</c> 一样删。
    /// 接收者里还有调用时只删外层会丢掉那次调用，留着；接收者还必须有非空且未销毁的来源证明。
    /// </summary>
    private static bool IsUnusedPureLoad(SemanticExpression.Call call, IReadOnlySet<int>? nonNull) =>
        (InlinedAccessorPurity.IsPureLoad(call)
            && IsPureLoadReceiver(call, nonNull)
            && !Expressions(call.Receiver).Any(expr => HasSideEffect(expr, nonNull)))
        || InlinedAccessorPurity.IsPureStaticLoad(call);

    /// <summary>
    /// 已知标准数学/向量类型的纯运算符和三角函数没有副作用。没人读结果时，NEON 积 leftover 的
    /// <c>_ = a * b</c>、<c>MathF.Sin(x);</c> 都不是源码。
    /// 描出的大聚合乘法走 AAPCS64 sret（<c>x8</c>）：写的是调用方缓冲，不是纯寄存器结果。
    /// 排除任意用户自定义类型及可能抛出 <see cref="DivideByZeroException"/> 的整数除法。
    /// </summary>
    private static bool IsPureOperator(SemanticExpression.Call call)
    {
        if (call.StructureReturn is not null)
        {
            return false;
        }

        if (call.Method?.DeclaringType is not { } owner)
        {
            return false;
        }

        // System.Decimal 算术运算符会抛出 OverflowException / DivideByZeroException，绝非无副作用纯运算。
        if (owner is { Namespace: "System", Name: "Decimal" })
        {
            return false;
        }

        if (!IsKnownPureValueType(owner)
            && !(owner.Namespace == "System" && owner.Name is "Math" or "MathF")
            && !(owner.Namespace == "UnityEngine" && owner.Name is "Mathf"))
        {
            return false;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        if (name == "op_Division" && call.Type is TypeConstraint.Integer)
        {
            return false;
        }

        return name is "op_Multiply" or "op_Addition"
            or "op_Subtraction" or "op_Division"
            or "op_UnaryNegation" or "op_Equality" or "op_Inequality"
            or "Sin" or "Cos" or "Tan"
            or "Abs" or "Max" or "Min" or "Dot" or "Sqrt" or "Approximately";
    }

    /// <summary>
    /// <c>Array.GetLength(const)</c> 等在 IL2CPP 里只是读不可变数组头的维度表（<c>bounds[dim].length</c>），无副作用；
    /// 二维游标换元成 <c>arr[i, j]</c> 后，原行基址计算里的死赋值随之清空。
    /// </summary>
    private static bool IsPureArrayQuery(SemanticExpression.Call call) =>
        call.Receiver is { Type: var owner }
        && ManagedArrayType.IsArray(owner)
        && (call.Method?.Name ?? call.DisplayName) is "GetLength" or "GetLowerBound" or "GetUpperBound"
        && call.Arguments is [SemanticExpression.Constant];

    /// <summary>
    /// <c>typeof(T)</c> 是 <c>ldtoken</c> + <c>GetTypeFromHandle</c>，没有副作用。
    /// 没人读的那份拷贝会在 Awake 里变成多余的 <c>Type type = typeof(T)</c>。
    /// </summary>
    private static bool IsPureTypeHandle(SemanticExpression.Call call) =>
        (call.Method?.Name ?? call.DisplayName) is "GetTypeFromHandle";

    /// <summary>
    /// <c>ToPointer</c> / <c>FromPointer</c> 只是把托管引用和整数地址互转，
    /// 没有可见副作用。数组元素存取折成 <c>arr[i].x =</c> 之后，剩下的
    /// <c>addr = ToPointer(arr) + i*stride</c> 没人读，是 ABI 残渣。
    /// 仍被读到的 <c>FromPointer&lt;T&gt;((long)float)</c> 不会走这里。
    /// </summary>
    private static bool IsPurePointerCast(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        if (name is "ToPointer" or "to.pointer"
            or "FromPointer" or "from.pointer"
            or "Il2CppIntrinsics.ToPointer" or "Il2CppIntrinsics.FromPointer")
        {
            return true;
        }

        if (call.Method?.DeclaringType is { Namespace: "System.Runtime.CompilerServices", Name: "Unsafe" }
            && name is "As" or "AsRef" or "Add" or "AddByteOffset" or "ByteOffset" or "SizeOf" or "AsPointer")
        {
            return true;
        }

        return call.Method?.DeclaringType is { Namespace: "System", Name: "BitConverter" }
            && name is "SingleToInt32Bits" or "SingleToUInt32Bits" or "Int32BitsToSingle" or "UInt32BitsToSingle"
                or "DoubleToInt64Bits" or "DoubleToUInt64Bits" or "Int64BitsToDouble" or "UInt64BitsToDouble";
    }

    private static IEnumerable<SemanticExpression> Expressions(SemanticStatement statement)
    {
        var stack = new Stack<SemanticExpression>(16);
        PushStatementRoots(statement, stack);
        return DrainExpressions(stack);
    }

    private static IEnumerable<SemanticExpression> Expressions(SemanticExpression? expression)
    {
        if (expression is null)
        {
            return [];
        }

        var stack = new Stack<SemanticExpression>(16);
        stack.Push(expression);
        return DrainExpressions(stack);
    }

    private static void PushStatementRoots(SemanticStatement statement, Stack<SemanticExpression> stack)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                stack.Push(assign.Value);
                stack.Push(assign.Target);
                break;
            case SemanticStatement.Expression expression:
                stack.Push(expression.Value);
                break;
            case SemanticStatement.Return { Value: { } value }:
                stack.Push(value);
                break;
            case SemanticStatement.Throw { IsRethrow: false, Value: { } thrown }:
                stack.Push(thrown);
                break;
            case SemanticStatement.StoreIntrinsic store:
                for (var i = store.Arguments.Length - 1; i >= 0; i--)
                {
                    stack.Push(store.Arguments[i]);
                }

                break;
            case SemanticStatement.ConditionalBranch branch:
                stack.Push(branch.Condition);
                break;
            case SemanticStatement.IndirectBranch indirect:
                stack.Push(indirect.Target);
                break;
        }
    }

    private static IEnumerable<SemanticExpression> DrainExpressions(Stack<SemanticExpression> stack)
    {
        while (stack.Count > 0)
        {
            var current = stack.Pop();
            yield return current;
            switch (current)
            {
                case SemanticExpression.Field { Receiver: { } recv }:
                    stack.Push(recv);
                    break;
                case SemanticExpression.Binary binary:
                    stack.Push(binary.Right);
                    stack.Push(binary.Left);
                    break;
                case SemanticExpression.Unary unary:
                    stack.Push(unary.Operand);
                    break;
                case SemanticExpression.Call call:
                    for (var i = call.Arguments.Length - 1; i >= 0; i--)
                    {
                        stack.Push(call.Arguments[i]);
                    }

                    if (call.HiddenMethodInfo is { } hidden)
                    {
                        stack.Push(hidden);
                    }

                    if (call.StructureReturn is { } sret)
                    {
                        stack.Push(sret);
                    }

                    if (call.Receiver is { } callRecv)
                    {
                        stack.Push(callRecv);
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    if (!intrinsic.FloatRegisters.IsDefaultOrEmpty)
                    {
                        for (var i = intrinsic.FloatRegisters.Length - 1; i >= 0; i--)
                        {
                            stack.Push(intrinsic.FloatRegisters[i]);
                        }
                    }

                    for (var i = intrinsic.Arguments.Length - 1; i >= 0; i--)
                    {
                        stack.Push(intrinsic.Arguments[i]);
                    }

                    if (intrinsic.StructureReturn is { } intSret)
                    {
                        stack.Push(intSret);
                    }

                    break;
                case SemanticExpression.NewObject allocation:
                    for (var i = allocation.Arguments.Length - 1; i >= 0; i--)
                    {
                        stack.Push(allocation.Arguments[i]);
                    }

                    break;
                case SemanticExpression.NewArray allocation:
                    if (!allocation.Elements.IsDefaultOrEmpty)
                    {
                        for (var i = allocation.Elements.Length - 1; i >= 0; i--)
                        {
                            stack.Push(allocation.Elements[i]);
                        }
                    }

                    if (!allocation.ExtraLengths.IsDefaultOrEmpty)
                    {
                        for (var i = allocation.ExtraLengths.Length - 1; i >= 0; i--)
                        {
                            stack.Push(allocation.ExtraLengths[i]);
                        }
                    }

                    stack.Push(allocation.Length);
                    break;
                case SemanticExpression.Lambda lambda:
                    if (lambda.StructuredBody is { } structured)
                    {
                        foreach (var expr in Structuring.StructuredExpressionWalk.All(structured))
                        {
                            yield return expr;
                        }
                    }

                    foreach (var bodyStmt in lambda.BodyStatements)
                    {
                        PushStatementRoots(bodyStmt, stack);
                    }

                    break;
                case SemanticExpression.Await awaitExpression:
                    stack.Push(awaitExpression.Expression);
                    break;
                case SemanticExpression.ArrayElement element:
                    if (!element.ExtraIndices.IsDefaultOrEmpty)
                    {
                        for (var i = element.ExtraIndices.Length - 1; i >= 0; i--)
                        {
                            stack.Push(element.ExtraIndices[i]);
                        }
                    }

                    if (element.Second is { } second)
                    {
                        stack.Push(second);
                    }

                    stack.Push(element.Index);
                    stack.Push(element.Array);
                    break;
                case SemanticExpression.Dereference deref:
                    stack.Push(deref.Pointer);
                    break;
                case SemanticExpression.AddressOf addressOf:
                    stack.Push(addressOf.Target);
                    break;
                case SemanticExpression.StackAlloc { Count: { } count }:
                    stack.Push(count);
                    break;
            }
        }
    }

    /// <summary>
    /// 纯 load 没有副作用。拆箱 / klass / bounds 读留下的 <c>x = load.*(...)</c>
    /// 在值已经折掉之后无人读，源码里没有这次访存。
    /// </summary>
    /// <param name="outerRead">按片段折叠时片段之外被读过的局部（结构化之后 StructuredUnknownLoadPass 带进来）。</param>
    internal static SemanticMethod DropUnusedPureLoads(SemanticMethod method, IReadOnlySet<int>? outerRead = null)
    {
        var uses = outerRead is null ? new HashSet<int>() : new HashSet<int>(outerRead);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var walk = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(statement);
            foreach (var expression in walk)
            {
                if (expression is SemanticExpression.Local local)
                {
                    uses.Add(local.Id);
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } local,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: var name } load
                    }
                    && !uses.Contains(local.Id)
                    && name.StartsWith("load.", StringComparison.Ordinal)
                    && !FrameByteIntervals.IsVolatileOrAcquireLoad(load))
                {
                    changed = true;
                    continue;
                }

                kept.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    kept.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }
}
