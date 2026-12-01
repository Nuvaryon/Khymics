using System.Collections.Immutable;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 经内存返回的结果缓冲提升成一颗有类型的局部（docs/ORIGIN_ENGINE.md §8，帧对象的第一类）。
///
/// 事实全来自帧模型：一段帧 <c>[入口 sp + o, + n)</c> 上的每一次定义都是「x8 指着它、返回类型经内存返回、大小正好 n」的调用写的结果
/// （几次调用——几条臂各调一次——只要返回类型相同就是同一颗变量）；没有别的写；它的地址除了给这些调用当 x8 之外没有交给任何人；
/// 落在这段里的每一次读，读之前到达的定义全是这些调用的结果。那么这段帧就是一颗类型为返回类型的变量 V：
/// 调用写成 <c>V = f(…)</c>，读写成 V 上那个位移的字段（对不上字段的留成 <c>load(V, 位移)</c>，交给后面的字段折叠按布局解）。
///
/// 与旧的帧变量恢复（FrameVariableRecovery）用同一种产物写法（<c>slot = f(…)</c>、<c>load(slot, o − start)</c>、带栈格变量记号的局部），
/// 差别在依据：那边从语义层的写法收集证据（调用上记着的 sret 地址、整颗读写），一条成对读同时读了缓冲的末 8 字节和紧挨着的保存寄存器
/// （<c>ldp x8, x30, [sp, #0x18]</c>）就认不成整颗的读；调用的目标在它跑的时候还没解出也不行。这里按字节、按路径问，哪条指令几个字节各算各的，
/// 调用的返回类型取当前语义层已经解出来的（接口 / 虚分派在机器层解不出目标）。排在帧变量恢复之前：它只见剩下的。
/// </summary>
public static class OriginResultBufferPromotion
{
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

    public static (SemanticMethod Method, int Promoted) Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null || OriginScope.Current is not { } facts || OriginScope.CurrentTypes is not { } types)
        {
            return (method, 0);
        }

        // 语义层的调用语句（`f(…);`、`t = f(…);`）按调用指令索引；返回类型取语义层现在知道的（闭合实例优先）。
        var sites = new Dictionary<SsaOperation, List<(int Block, int Index, SemanticExpression.Call Call)>>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var call = block.Statements[index] switch
                {
                    SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Call value } => value,
                    SemanticStatement.Expression { Value: SemanticExpression.Call value } => value,
                    _ => null
                };
                if (call is not null)
                {
                    // 接口派发 / 快慢路径合并后的单条语义调用在证据中携带多条互斥的机器调用指令（快路径 blr + 慢路径 blr），
                    // 它们共享同一个 x8 结果缓冲与同一个返回类型，必须全部登记到 sites 中。
                    foreach (var operation in facts.CallsIn(call.Evidence))
                    {
                        (sites.TryGetValue(operation, out var list) ? list : sites[operation] = []).Add((block.Id, index, call));
                    }
                }
            }
        }

        var returns = new Dictionary<SsaOperation, TypeConstraint.ManagedValue>(ReferenceEqualityComparer.Instance);
        foreach (var (operation, list) in sites)
        {
            var type = Returned(list[0].Call);
            if (type is null)
            {
                continue;
            }

            var agreed = type;
            var ok = true;
            for (var index = 1; index < list.Count; index++)
            {
                if (Returned(list[index].Call) is not { } other || !TryMergeReturnType(agreed, other, out agreed))
                {
                    ok = false;
                    break;
                }
            }

            if (ok)
            {
                returns[operation] = agreed;
            }
        }

        // 拆尾拷贝（TailUnmerging）把同一个物理 blr 抄成原指令 + (序号 << 48 | 原地址) 多份；
        // 接口 / 虚派发折叠把快慢路径合并成一条语义调用后，被折叠掉的那份拷贝仍在机器 SSA（facts）里对着同一 x8 缓冲写结果，
        // 若不并入 returns，IsOnlyAResultBuffer 会把那份已折叠的同源拷贝当成组外写入而整段放弃。
        var byOriginalAddress = new Dictionary<ulong, TypeConstraint.ManagedValue?>();
        foreach (var (operation, type) in returns)
        {
            if (OriginFacts.CallAddress(operation) is not { } address)
            {
                continue;
            }

            var physical = Disassembly.TailUnmerging.OriginalAddress(address);
            if (!byOriginalAddress.TryGetValue(physical, out var seen))
            {
                byOriginalAddress[physical] = type;
            }
            else if (seen is not null && TryMergeReturnType(seen, type, out var merged))
            {
                byOriginalAddress[physical] = merged;
            }
            else
            {
                byOriginalAddress[physical] = null;
            }
        }

        foreach (var block in facts.Method.Blocks.Values)
        {
            foreach (var operation in block.Operations)
            {
                if (operation.Opcode is not MachineOpcode.Call
                    || returns.ContainsKey(operation)
                    || sites.ContainsKey(operation)
                    || OriginFacts.CallAddress(operation) is not { } address)
                {
                    continue;
                }

                var physical = Disassembly.TailUnmerging.OriginalAddress(address);
                if (byOriginalAddress.TryGetValue(physical, out var agreed) && agreed is not null)
                {
                    returns[operation] = agreed;
                }
            }
        }

        // 候选对象：x8 里正好是帧地址、返回类型经内存返回的调用，按（位移, 大小）归组；同一段上类型不一的不要。
        var objects = new Dictionary<(long Start, int Size), (TypeConstraint.ManagedValue Type, List<SsaOperation> Calls)?>();
        foreach (var (operation, type) in returns)
        {
            if (types.IndirectReturnSize(type) is not { } size
                || CallSlots.Registers(operation) is not { } slots
                || Array.IndexOf(slots, "x8") is not (>= 0 and var result)
                || result >= operation.Inputs.Length
                || FrameOffset(facts, operation.Inputs[result]) is not { } start)
            {
                continue;
            }

            if (!objects.TryGetValue((start, size), out var known))
            {
                objects[(start, size)] = (type, [operation]);
            }
            else if (known is var (seen, calls) && TryMergeReturnType(seen, type, out var merged))
            {
                calls.Add(operation);
                if (!ReferenceEquals(merged, seen))
                {
                    objects[(start, size)] = (merged, calls);
                }
            }
            else
            {
                objects[(start, size)] = null;
            }
        }

        var candidates = objects
            .Where(pair => pair.Value is not null)
            .Select(pair => (pair.Key.Start, End: pair.Key.Start + pair.Key.Size, pair.Value!.Value.Type, pair.Value.Value.Calls))
            .Where(candidate => !objects.Keys.Any(other => (other.Start, other.Start + other.Size) != (candidate.Start, candidate.End)
                && other.Start < candidate.End
                && candidate.Start < other.Start + other.Size))
            .ToList();
        if (candidates.Count == 0)
        {
            return (method, 0);
        }

        var frame = OriginSemanticFrame.For(facts, types, method);
        if (!frame.IsUsable)
        {
            return (method, 0);
        }

        var nodes = new OriginFrameNodes(facts, method, frame);
        var promoted = 0;
        var rewritten = 0;
        var result0 = method;
        var next = HfaReturnUseFolding.NextLocalId(method);
        foreach (var candidate in candidates.OrderBy(candidate => candidate.Start))
        {
            var group = candidate.Calls.ToHashSet<SsaOperation>(ReferenceEqualityComparer.Instance);
            if (!IsOnlyAResultBuffer(facts, types, frame, candidate.Start, candidate.End, group))
            {
                continue;
            }

            // 分网：一次读看得到其中几次调用的结果，那几次调用写的就是同一颗变量；彼此没有读连着的各是各的变量
            //（同一段缓冲先后装过几颗不相干的值——每次 `list[i]` 各调一次、各用各的）。
            var webs = new Webs(candidate.Calls);
            foreach (var site in facts.Sites)
            {
                if (site.IsStore || frame.AccessOf(site.Operation) is not { } lanes)
                {
                    continue;
                }

                foreach (var (start, end) in lanes)
                {
                    if (start < candidate.End && end > candidate.Start)
                    {
                        webs.Join(Writers(frame, site.Operation, Math.Max(start, candidate.Start), Math.Min(end, candidate.End), group));
                    }
                }
            }

            // 先看一遍：每次调用的语句有没有接结果的局部、局部各被赋值几次、每处读归得到哪张网。
            // 有一处读对不回读指令（旧趟挪过位置、证据只剩写指令的），它看到的是哪一次调用就说不出：这一段就不分网，整段一颗变量。
            var assigned = new Dictionary<int, int>();
            var carriers = new Dictionary<SsaOperation, SemanticExpression.Local?>(ReferenceEqualityComparer.Instance);
            foreach (var statement in result0.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    assigned[target.Id] = assigned.GetValueOrDefault(target.Id) + 1;
                }

                if (Defining(statement) is { } call)
                {
                    var matchingWriters = facts.CallsIn(call.Evidence).Where(group.Contains).ToList();
                    if (matchingWriters.Count > 0)
                    {
                        webs.Join(matchingWriters);
                        var carrier = statement is SemanticStatement.Assign { Target: SemanticExpression.Local localCarrier } ? localCarrier : null;
                        foreach (var writer in matchingWriters)
                        {
                            carriers[writer] = carriers.ContainsKey(writer) ? null : carrier;
                        }
                    }
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" } load
                        && Locate(facts, nodes, load) is var (start, end, position)
                        && start >= candidate.Start
                        && end <= candidate.End
                        && (position is null || webs.Of(Writers(frame, position, start, end, group)) is null))
                    {
                        webs.JoinAll();
                    }
                }
            }

            var variables = new Dictionary<int, SemanticExpression.Local>();
            var reused = new HashSet<int>();
            SemanticExpression.Local VariableOf(int web)
            {
                if (variables.TryGetValue(web, out var known))
                {
                    return known;
                }

                // 网里的调用（跳过已被派发折叠消掉的拆尾同源拷贝）全部对应同一条「局部 = 调用」语义语句、
                // 那颗局部只在这里赋值、类型就是返回类型：那颗局部就是这颗变量，语句不用动。
                var semanticMembers = webs.Members(web).Where(carriers.ContainsKey).ToList();
                if (semanticMembers.Count > 0
                    && carriers.GetValueOrDefault(semanticMembers[0]) is { Type: TypeConstraint.ManagedValue held } carrier
                    && semanticMembers.All(member => carriers.GetValueOrDefault(member) is { } other && other.Id == carrier.Id)
                    && assigned.GetValueOrDefault(carrier.Id) == 1
                    && TryMergeReturnType(held, candidate.Type, out _))
                {
                    reused.Add(web);
                    return variables[web] = carrier;
                }

                return variables[web] = new SemanticExpression.Local(
                    next++,
                    null,
                    candidate.Type,
                    candidate.Type.Evidence.Add(new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, FrameVariableRecovery.FrameVariableRule, "栈格变量")));
            }

            SemanticExpression.Local? VariableAt(SsaOperation? position, long start, long end) =>
                webs.Single is { } whole
                    ? VariableOf(whole)
                    : position is not null && webs.Of(Writers(frame, position, start, end, group)) is { } web ? VariableOf(web) : null;

            AccessPathResolver? resolver = null;
            var blocks = new List<SemanticBlock>(result0.Blocks.Count);
            var reads = 0;
            // 交给按值形参的那份拷贝（调用指令 → 拷贝所在的帧段）：实参换成变量之后，只为它写的那几条存储就没人读了。
            var copies = new List<(SsaOperation Consumer, long Start, long End)>();
            foreach (var block in result0.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    // 这一句是写这段缓冲的那次调用：结果交给变量（原来接结果的局部照旧拿到值）。
                    if (Defining(statement) is { } defining
                        && facts.CallsIn(defining.Evidence).Where(group.Contains).ToList() is { Count: > 0 } definingWriters)
                    {
                        var web = webs.Of(definingWriters)!.Value;
                        var variable = VariableOf(web);
                        if (reused.Contains(web))
                        {
                            statements.Add(statement);
                            continue;
                        }

                        statements.Add(new SemanticStatement.Assign(variable, defining with { StructureReturn = null }, statement.Evidence));
                        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local carrier })
                        {
                            statements.Add(new SemanticStatement.Assign(carrier, variable, statement.Evidence));
                        }

                        continue;
                    }

                    // 落在这段里的读：换成变量上那个位移的访问。读看到的是哪张网的结果，就是哪颗变量（结点对回的读指令那一刻到达的定义）；
                    // 那张网的每一次写都已经是对变量的赋值，变量与那段帧在这次读的时候同值——只看结点自己读的是哪几个字节
                    //（地址线性形 + 宽度；成对读的一路按那条指令的第几个输出）。按写法记替换（改写自底向上重建结点）。
                    Dictionary<string, SemanticExpression>? replacements = null;
                    HashSet<SemanticExpression>? covered = null;
                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (covered?.Contains(expression) == true
                            || expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" } load
                            || Locate(facts, nodes, load) is not var (start, end, position)
                            || start < candidate.Start
                            || end > candidate.End
                            || VariableAt(position, start, end) is not { } variable)
                        {
                            continue;
                        }

                        resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType);
                        (replacements ??= new Dictionary<string, SemanticExpression>(StringComparer.Ordinal))[SemanticDump.Expression(load)] =
                            Access(variable, candidate.Type, start - candidate.Start, (int)(end - start), candidate.End - candidate.Start, load, resolver);
                        (covered ??= new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance)).UnionWith(SemanticExpressionWalk.All(load));
                        reads++;
                    }

                    if (replacements is not null)
                    {
                        var table = replacements;
                        statement = SemanticExpressionMap.Map(statement, expression =>
                            expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" or "load.compound_part" }
                            && table.TryGetValue(SemanticDump.Expression(expression), out var replacement)
                                ? replacement
                                : expression);
                    }

                    // `x8 = 令牌`：成对读的第 0 路。
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source } copy
                        && nodes.FirstLane(target, source) is var (laneAt, low, high)
                        && low >= candidate.Start
                        && high <= candidate.End
                        && VariableAt(laneAt, low, high) is { } laneOf)
                    {
                        resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType);
                        statement = copy with
                        {
                            Value = Access(laneOf, candidate.Type, low - candidate.Start, (int)(high - low), candidate.End - candidate.Start, null, resolver)
                        };
                        reads++;
                    }

                    // 把这颗值的一份帧上拷贝的地址交给按指针取值的调用（字段写 helper：`this.f = *src`，语义层写成「值类型目标 = 帧地址」）：
                    // 调用那一刻那段帧是变量的逐字节拷贝（每一路唯一到达的存储存的正是从结果缓冲同一位移读出来的值，读之后到调用之前
                    // 结果缓冲没被再写过）→ 取到的就是变量。
                    if (statement is SemanticStatement.Assign { Target: { Type: TypeConstraint.ManagedValue copied } destination, Value: var pointer } taken
                        && destination is not SemanticExpression.Local
                        && TryMergeReturnType(copied, candidate.Type, out _)
                        && OriginScope.FormOf(pointer) is { } pointed
                        && facts.Classify(pointed) is { Kind: AddressKind.Frame, Offset: var copyAt }
                        && facts.CallsIn(statement.Evidence.Union(pointer.Evidence)) is [var consumer]
                        && consumer.Inputs.Any(input => FrameOffset(facts, input) == copyAt)
                        && CopyOf(facts, frame, consumer, copyAt, candidate.Start, candidate.End - candidate.Start, candidate.Start, candidate.End, group) is { } origin
                        && VariableAt(origin, candidate.Start, candidate.End) is { } whole)
                    {
                        statement = taken with { Value = whole };
                        reads++;
                    }
                    else if (s_trace
                        && statement is SemanticStatement.Assign { Target: { Type: TypeConstraint.ManagedValue } missedTarget, Value: var missed }
                        && missedTarget is not SemanticExpression.Local
                        && OriginScope.FormOf(missed) is { } missedForm
                        && facts.Classify(missedForm) is { Kind: AddressKind.Frame, Offset: var missedAt })
                    {
                        var consumers = facts.CallsIn(statement.Evidence.Union(missed.Evidence));
                        foreach (var machine in facts.Method.Blocks.Values.SelectMany(item => item.Operations))
                        {
                            if (machine.Opcode is MachineOpcode.Call && frame.Explain(machine) is { } why && (why.Contains("流出") || why.Contains("整段")))
                            {
                                Console.Error.WriteLine($"[origin-result-buffer?]   调用@0x{OriginFacts.CallAddress(machine) ?? 0:X}{(frame.IsRetainedBefore(machine) ? " 已流出" : string.Empty)} {why}");
                            }
                        }

                        Console.Error.WriteLine(
                            $"[origin-result-buffer?] 按指针取值没认成变量：{SemanticDump.Statement(statement)} 地址=帧{missedAt:+#;-#;+0} 调用指令={consumers.Count}"
                            + (consumers is [var only]
                                ? $" 传了这个地址={only.Inputs.Any(input => FrameOffset(facts, input) == missedAt)} 逐跳={Hops(facts, frame, only, missedAt)}"
                                : string.Empty));
                    }

                    // 按值传的大结构体（AAPCS64：调用方在帧上放一份拷贝、把拷贝的地址交给被调方，被调方只读）：调用那一刻那份拷贝是变量
                    //（或它里面一颗同样大小的值类型字段）的逐字节拷贝，形参的类型就是那颗值的类型 → 实参就是那颗值。
                    statement = SemanticExpressionMap.Map(statement, expression =>
                    {
                        if (expression is not SemanticExpression.Call { Arguments.IsDefaultOrEmpty: false } call
                            || call.ParameterTypes.IsDefault
                            || call.ParameterTypes.Length != call.Arguments.Length
                            || facts.CallsIn(call.Evidence) is not [var consumer])
                        {
                            return expression;
                        }

                        var arguments = call.Arguments;
                        for (var position = 0; position < arguments.Length; position++)
                        {
                            if (OriginScope.FormOf(arguments[position]) is not { } form
                                || facts.Classify(form) is not { Kind: AddressKind.Frame, Offset: var copyAt }
                                || copyAt < candidate.End && copyAt >= candidate.Start)
                            {
                                continue;
                            }

                            if (call.ParameterTypes[position] is not TypeConstraint.ManagedValue parameter
                                || frame.EffectAt(consumer, copyAt) is not (FrameCallEffect.Reads, var bytes)
                                || Origin(facts, frame, consumer, copyAt, candidate.Start, candidate.End, group, 0) is not var (_, from, _)
                                || CopyOf(facts, frame, consumer, copyAt, from, bytes, candidate.Start, candidate.End, group) is not { } origin
                                || VariableAt(origin, from, from + bytes) is not { } variable)
                            {
                                if (s_trace && call.ParameterTypes[position] is TypeConstraint.ManagedValue)
                                {
                                    Console.Error.WriteLine(
                                        $"[origin-result-buffer?] 按值实参没认成变量：{call.DisplayName} 第 {position} 个实参=帧{copyAt:+#;-#;+0} 形参={SemanticDump.Type(call.ParameterTypes[position])}"
                                        + $" 效果={(frame.EffectAt(consumer, copyAt) is { } effect ? $"{effect.Effect}/{effect.Size}" : frame.Explain(consumer) ?? "?")} 逐跳={Hops(facts, frame, consumer, copyAt)}");
                                }

                                continue;
                            }

                            resolver ??= new AccessPathResolver(lookup, method.Method.DeclaringType);
                            if (ValueAt(variable, candidate.Type, from - candidate.Start, bytes, candidate.End - candidate.Start, parameter, arguments[position].Evidence, resolver, lookup, method.Method.DeclaringType) is not { } value)
                            {
                                continue;
                            }

                            arguments = arguments.SetItem(position, value);
                            copies.Add((consumer, copyAt, copyAt + bytes));
                            reads++;
                        }

                        return arguments == call.Arguments ? expression : call with { Arguments = arguments };
                    });

                    statements.Add(statement);
                }

                blocks.Add(block with { Statements = statements.ToImmutable() });
            }

            if (copies.Count > 0)
            {
                // 只为那份拷贝写的存储：它写的字节全落在拷贝里，能读到它的只有已经改成拿变量的那几次调用。
                blocks = [.. blocks.Select(block => block with
                {
                    Statements = [.. block.Statements.Where(statement =>
                        !(OriginFrameNodes.StoreOperation(facts, statement) is { } store
                            && frame.AccessOf(store) is { Count: > 0 } lanes
                            && frame.ReadersOf(store) is { Count: > 0 } readers
                            && readers.All(reader => copies.Any(copy => ReferenceEquals(copy.Consumer, reader)
                                && lanes.All(lane => lane.Start >= copy.Start && lane.End <= copy.End)))))]
                })];
            }

            result0 = AccessPathFolding.WithBlocks(result0, blocks);
            promoted++;
            rewritten += reads;
        }

        if (promoted > 0 && s_trace)
        {
            Console.Error.WriteLine($"[origin-result-buffer] {method.Method} objects={promoted} reads={rewritten}");
        }

        return (promoted > 0 ? result0 : method, promoted);
    }

    /// <summary>语句级的调用：<c>f(…);</c>、<c>t = f(…);</c>。</summary>
    private static SemanticExpression.Call? Defining(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Call value } => value,
            SemanticStatement.Expression { Value: SemanticExpression.Call value } => value,
            _ => null
        };

    /// <summary><paramref name="position"/> 执行之前，这段字节上到达的结果是这组调用里的哪几次写的（别的定义不算）。</summary>
    private static List<SsaOperation> Writers(FrameContents frame, SsaOperation position, long start, long end, HashSet<SsaOperation> group) =>
        [.. frame.ReachingAt(position, start, end)
            .Where(definition => definition.Kind == FrameDefinitionKind.CallResult && definition.Operation is { } writer && group.Contains(writer))
            .Select(definition => definition.Operation!)];

    /// <summary>这组调用按「有读同时看得到」并成的网（并查集）。</summary>
    private sealed class Webs
    {
        private readonly List<SsaOperation> _calls;
        private readonly int[] _parent;

        public Webs(List<SsaOperation> calls)
        {
            _calls = calls;
            _parent = [.. Enumerable.Range(0, calls.Count)];
        }

        /// <summary>只有一张网时它的编号。</summary>
        public int? Single
        {
            get
            {
                var root = Find(0);
                for (var index = 1; index < _parent.Length; index++)
                {
                    if (Find(index) != root)
                    {
                        return null;
                    }
                }

                return root;
            }
        }

        public void Join(List<SsaOperation> calls)
        {
            for (var index = 1; index < calls.Count; index++)
            {
                _parent[Find(Index(calls[index]))] = Find(Index(calls[0]));
            }
        }

        public void JoinAll()
        {
            for (var index = 1; index < _parent.Length; index++)
            {
                _parent[Find(index)] = Find(0);
            }
        }

        /// <summary>这几次调用所在的网（都在同一张里）；空、或分在几张里为空。</summary>
        public int? Of(List<SsaOperation> calls)
        {
            int? web = null;
            foreach (var call in calls)
            {
                var root = Find(Index(call));
                if (web is { } other && other != root)
                {
                    return null;
                }

                web = root;
            }

            return web;
        }

        public List<SsaOperation> Members(int web) => [.. _calls.Where((_, index) => Find(index) == web)];

        private int Index(SsaOperation call) => _calls.FindIndex(item => ReferenceEquals(item, call));

        private int Find(int index)
        {
            while (_parent[index] != index)
            {
                index = _parent[index] = _parent[_parent[index]];
            }

            return index;
        }
    }

    /// <summary>
    /// 读结点读的帧字节，和它对回的那条读指令（位置）：成对读的一路按那条指令的第几个输出；别的按结点自己的地址线性形与宽度
    ///（没记宽度的退回按证据对读指令）。对不回读指令的位置为空。
    /// </summary>
    private static (long Start, long End, SsaOperation? Position)? Locate(OriginFacts facts, OriginFrameNodes nodes, SemanticExpression.RuntimeIntrinsic load)
    {
        var read = nodes.Read(load);
        if (load.Name != "load.compound_part"
            && load.AccessWidth > 0
            && nodes.Address(load) is { } address
            && facts.Classify(address) is { Kind: AddressKind.Frame, Offset: var start })
        {
            return (start, start + load.AccessWidth, read?.Position);
        }

        return read is var (position, low, high) ? (low, high, position) : null;
    }

    /// <summary>
    /// 变量上 <c>[offset, offset + bytes)</c> 这颗类型为 <paramref name="wanted"/> 的值：整颗就是变量本身（类型相同）；
    /// 否则得正好是一颗同样大小、同样类型的值类型字段。对不上为空。
    /// </summary>
    private static SemanticExpression? ValueAt(
        SemanticExpression.Local variable,
        TypeConstraint.ManagedValue type,
        long offset,
        int bytes,
        long size,
        TypeConstraint.ManagedValue wanted,
        EvidenceSet evidence,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        Model.TypeKey context)
    {
        if (offset == 0 && bytes == size)
        {
            return TryMergeReturnType(wanted, type, out _) ? variable : null;
        }

        var storage = variable with { Type = new TypeConstraint.ManagedByRef(type.Type, evidence) };
        resolver.AccessBytes = bytes;
        try
        {
            return resolver.Resolve(new LinearAddress(storage, [], offset), wanted, evidence, out _) is SemanticExpression.Field { Type: TypeConstraint.ManagedValue held } field
                && TryMergeReturnType(held, wanted, out _)
                && lookup.UnboxedInstanceSize(held.Type, context) == bytes
                    ? field with { Receiver = Rebase(field.Receiver, storage, variable) }
                    : null;
        }
        finally
        {
            resolver.AccessBytes = 0;
        }
    }

    /// <summary>
    /// 同一段 sret 缓冲上的两条返回臂在引用共享泛型代码里，可能一边已按宿主泛型视图写成 <c>UniTask&lt;T&gt;</c>
    /// （如 <c>runnerPromise.Task</c>），另一边在 <see cref="SharedGenericUseFolding"/> 之前仍是闭合占位
    /// <c>UniTask&lt;object&gt;</c>（如 <c>UniTask.FromResult&lt;object&gt;</c>）。
    /// 二者在 IL2CPP 引用共享 ABI 下布局与语义完全一致：按定义逐参数统一，并保留未擦除的类型形参 <c>T</c>。
    /// </summary>
    private static bool TryMergeReturnType(
        TypeConstraint.ManagedValue left,
        TypeConstraint.ManagedValue right,
        out TypeConstraint.ManagedValue merged)
    {
        if (TypeConstraintShape.Same(left, right))
        {
            merged = left;
            return true;
        }

        if (TryMergeSharedGenericKey(left.Type, right.Type, out var unified))
        {
            merged = new TypeConstraint.ManagedValue(unified, left.Evidence.Union(right.Evidence));
            return true;
        }

        merged = left;
        return false;
    }

    private static bool TryMergeSharedGenericKey(Model.TypeKey left, Model.TypeKey right, out Model.TypeKey merged)
    {
        if (Equals(left, right))
        {
            merged = left;
            return true;
        }

        if (IsSystemObject(left) && IsReferenceSharedTypeParameter(right))
        {
            merged = right;
            return true;
        }

        if (IsSystemObject(right) && IsReferenceSharedTypeParameter(left))
        {
            merged = left;
            return true;
        }

        if (!left.Arguments.IsDefaultOrEmpty
            && !right.Arguments.IsDefaultOrEmpty
            && left.Arguments.Length == right.Arguments.Length
            && Model.TypeKey.SameDefinition(left, right))
        {
            var builder = ImmutableArray.CreateBuilder<Model.TypeKey>(left.Arguments.Length);
            for (var index = 0; index < left.Arguments.Length; index++)
            {
                if (!TryMergeSharedGenericKey(left.Arguments[index], right.Arguments[index], out var arg))
                {
                    merged = left;
                    return false;
                }

                builder.Add(arg);
            }

            merged = left with { GenericArguments = builder.MoveToImmutable() };
            return true;
        }

        merged = left;
        return false;
    }

    private static bool IsSystemObject(Model.TypeKey type) =>
        type is { Namespace: "System", Name: "Object", Arguments.IsDefaultOrEmpty: true };

    private static bool IsReferenceSharedTypeParameter(Model.TypeKey type) =>
        FactDbSemanticAdapters.IsBareTypeParameter(type)
        && !FullySharedGenericAbi.IsFullySharedGenericType(type);

    /// <summary>调用返回的值类型（闭合实例优先）；不是值类型为空。</summary>
    private static TypeConstraint.ManagedValue? Returned(SemanticExpression.Call call) =>
        call.InstanceValueReturn is { } instance
            ? new TypeConstraint.ManagedValue(instance, call.Evidence)
            : call.Type as TypeConstraint.ManagedValue;

    private static long? FrameOffset(OriginFacts facts, SsaValueId value) =>
        facts.Method.Values.TryGetValue(value, out var described)
        && described.Width == 64
        && described.Constant is null
        && facts.Classify(facts.FormOf(value)) is { Kind: AddressKind.Frame, Offset: var offset }
            ? offset
            : null;

    /// <summary>这段字节在这个位置上到达的定义全是这组调用写的整颗结果。</summary>
    private static bool IsResultOf(FrameContents frame, SsaOperation position, long start, long end, long low, long high, HashSet<SsaOperation> group)
    {
        var reaching = frame.ReachingAt(position, start, end);
        return reaching.Count > 0
            && reaching.All(definition => definition.Kind == FrameDefinitionKind.CallResult
                && definition.Operation is { } writer
                && group.Contains(writer)
                && definition.Start == low
                && definition.End == high);
    }

    /// <summary>
    /// <paramref name="position"/> 执行之前，帧上从 <paramref name="source"/> 起的一段是结果缓冲 <c>[low, high)</c> 此刻内容的逐字节拷贝：
    /// 每一段唯一到达的定义是一条存储，存的值是从帧上读出来的——直接从结果缓冲同一位移、同样宽度读的，或从另一段同样成立的拷贝读的（一路抄过来，几跳都行）；
    /// 最源头那次读看到的全是这组调用的结果，并且从它到 <paramref name="position"/> 的任何路径上都没有再执行这组调用（结果缓冲没被再写，变量也没被再赋值）。
    /// 每一跳的存储支配下一跳的读、读支配下一条存储，所以源头的读之后各跳必然依次重做，拷贝里是它最后一次读到的内容。
    /// </summary>
    /// <remarks>
    /// 拷贝的可以是整颗结果，也可以是它里面的一段（<paramref name="from"/> 起 <paramref name="length"/> 字节——一颗值类型字段）。
    /// 成立时返回最源头的那次读（它看到的结果是哪几次调用写的，决定这是哪颗变量）；不成立为空。
    /// </remarks>
    private static SsaOperation? CopyOf(
        OriginFacts facts,
        FrameContents frame,
        SsaOperation position,
        long source,
        long from,
        long length,
        long low,
        long high,
        HashSet<SsaOperation> group)
    {
        SsaOperation? first = null;
        for (var at = 0L; at < length;)
        {
            if (Origin(facts, frame, position, source + at, low, high, group, 0) is not var (load, read, width)
                || read != from + at
                || at + width > length
                || !NothingRewritesBetween(facts, load, position, group))
            {
                return null;
            }

            first ??= load;
            at += width;
        }

        return first;
    }

    /// <summary>诊断：从这一段起沿拷贝一跳一跳往回追，每一跳看到什么。</summary>
    private static string Hops(OriginFacts facts, FrameContents frame, SsaOperation position, long start)
    {
        var parts = new List<string>();
        for (var depth = 0; depth < 6; depth++)
        {
            var reaching = frame.ReachingAt(position, start, start + 1);
            parts.Add($"[{start}]@0x{OriginFacts.CallAddress(position) ?? 0:X}←{string.Join("|", reaching.Select(definition => $"{definition.Kind}@0x{(definition.Operation is { } writer ? OriginFacts.CallAddress(writer) ?? 0 : 0):X}[{definition.Start},{definition.End})" + (definition.Value is { } stored ? "=" + facts.Describe(facts.FormOf(stored)) : string.Empty)))}");
            if (reaching is not [{ Kind: FrameDefinitionKind.Store, Value: { } value }]
                || !facts.FormOf(value).TrySingleRoot(out var root, out _)
                || root.Kind != OriginRootKind.Memory
                || facts.LoadOf(root.Value) is not { } site
                || facts.Classify(site.Address) is not { Kind: AddressKind.Frame, Offset: var loaded })
            {
                break;
            }

            position = site.Operation;
            start = loaded + site.Values.IndexOf(root.Value) * (site.Size / site.Values.Length);
        }

        return string.Join(" ", parts);
    }

    /// <summary>
    /// 帧上从 <paramref name="start"/> 起的一段在 <paramref name="position"/> 处的内容沿拷贝追到结果缓冲：最源头那次读、它读的位移、这一段的宽度。
    /// 中间任何一跳不是「唯一到达的、范围正好的存储，存的是一次等宽的帧上的读」就追不到。
    /// </summary>
    private static (SsaOperation Load, long From, long Width)? Origin(
        OriginFacts facts,
        FrameContents frame,
        SsaOperation position,
        long start,
        long low,
        long high,
        HashSet<SsaOperation> group,
        int depth)
    {
        if (depth > 8
            || frame.ReachingAt(position, start, start + 1) is not [{ Kind: FrameDefinitionKind.Store, Value: { } value } stored]
            || stored.Start != start
            // 存进去的值就是一次读读出来的那颗（经寄存器抄来抄去、被提升成变量的溢出格转手都一样：线性形正好是那颗读出来的值）。
            || !facts.FormOf(value).TrySingleRoot(out var root, out var displacement)
            || displacement != 0
            || root.Kind != OriginRootKind.Memory
            || facts.LoadOf(root.Value) is not { IsStore: false, Size: > 0, Values.Length: > 0 } site
            || site.Size % site.Values.Length != 0
            || facts.Classify(site.Address) is not { Kind: AddressKind.Frame, Offset: var loaded }
            || site.Values.IndexOf(root.Value) is not (>= 0 and var lane))
        {
            return null;
        }

        var load = site.Operation;
        var width = site.Size / site.Values.Length;
        var from = loaded + (long)lane * width;
        if (width != stored.End - stored.Start)
        {
            return null;
        }

        if (from >= low && from + width <= high)
        {
            return IsResultOf(frame, load, from, from + width, low, high, group) ? (load, from, width) : null;
        }

        // 读的是另一段帧：它得是同样成立的拷贝（同宽）。
        return Origin(facts, frame, load, from, low, high, group, depth + 1) is var (origin, at, same) && same == width ? (origin, at, width) : null;
    }

    /// <summary>
    /// 从 <paramref name="from"/>（不含）走到 <paramref name="to"/> 的任何路径上都不经过 <paramref name="writers"/> 里的指令
    /// （再次走到 <paramref name="from"/> 的路径到此为止：拷贝会重做）。
    /// </summary>
    private static bool NothingRewritesBetween(OriginFacts facts, SsaOperation from, SsaOperation to, HashSet<SsaOperation> writers)
    {
        if (!facts.BlockOf(from, out var start))
        {
            return false;
        }

        var method = facts.Method;
        var pending = new Queue<(BlockId Block, int Index)>();
        var visited = new HashSet<BlockId>();
        var first = method.Blocks[start].Operations;
        pending.Enqueue((start, first.IndexOf(from) + 1));
        while (pending.TryDequeue(out var item))
        {
            var operations = method.Blocks[item.Block].Operations;
            var open = true;
            for (var index = item.Index; index < operations.Length; index++)
            {
                var operation = operations[index];
                if (ReferenceEquals(operation, to) || ReferenceEquals(operation, from))
                {
                    open = false;
                    break;
                }

                if (writers.Contains(operation))
                {
                    return false;
                }
            }

            if (!open)
            {
                continue;
            }

            var block = method.Blocks[item.Block];
            foreach (var successor in block.Successors.Concat(block.Edges.Where(edge => edge.Target is not null).Select(edge => edge.Target!.Value)))
            {
                if (method.Blocks.ContainsKey(successor) && visited.Add(successor))
                {
                    pending.Enqueue((successor, 0));
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 这段帧只当过结果缓冲：没有落在它上面的存储指令；机器码里每一次读，落在它里面的那几路到达的全是这组调用的结果（横跨边界的一路不行）；
    /// 指着它里面的地址只有两种用处——帧上读的地址、这组调用的 x8（被调方不读的寄存器里留着的不算交出去）。
    /// </summary>
    private static bool IsOnlyAResultBuffer(OriginFacts facts, OriginTypes types, FrameContents frame, long low, long high, HashSet<SsaOperation> group)
    {
        foreach (var site in facts.Sites)
        {
            if (facts.Classify(site.Address) is not { Kind: AddressKind.Frame, Offset: var offset })
            {
                continue;
            }

            if (site.Size <= 0 || site.Values.Length == 0 || site.Size % site.Values.Length != 0)
            {
                // 宽度说不清的帧访问：从它的地址往上都可能碰到。
                if (offset < high)
                {
                    return false;
                }

                continue;
            }

            var width = site.Size / site.Values.Length;
            for (var lane = 0; lane < site.Values.Length; lane++)
            {
                var start = offset + (long)lane * width;
                var end = start + width;
                if (end <= low || start >= high)
                {
                    continue;
                }

                if (site.IsStore || start < low || end > high || !IsResultOf(frame, site.Operation, start, end, low, high, group))
                {
                    return false;
                }
            }
        }

        foreach (var block in facts.Method.Blocks.Values)
        {
            foreach (var operation in block.Operations)
            {
                var slots = operation.Opcode is MachineOpcode.Call or MachineOpcode.TailCall ? CallSlots.Registers(operation) : null;
                for (var index = 0; index < operation.Inputs.Length; index++)
                {
                    if (FrameOffset(facts, operation.Inputs[index]) is not { } address || address < low || address >= high)
                    {
                        continue;
                    }

                    switch (operation.Opcode)
                    {
                        case MachineOpcode.Call or MachineOpcode.TailCall:
                            if (types.IsNotPassed(operation, index)
                                || group.Contains(operation) && slots is not null && index < slots.Length && slots[index] == "x8" && address == low)
                            {
                                continue;
                            }

                            return false;
                        case MachineOpcode.Load when facts.SiteOfOperation(operation) is { } read && facts.Classify(read.Address).Kind == AddressKind.Frame:
                            continue;
                        case MachineOpcode.Store when facts.SiteOfOperation(operation) is { } written
                            && index >= written.Values.Length
                            && facts.Classify(written.Address).Kind == AddressKind.Frame:
                            continue;
                        case MachineOpcode.Load or MachineOpcode.Store:
                            return false;
                        default:
                            // 加减常数、拷贝出来的还是帧地址（看它自己被怎么用）；别的运算把地址变成了说不清的值。
                            if (operation.Outputs.Length == 0 || operation.Outputs.Any(output => FrameOffset(facts, output) is null))
                            {
                                return false;
                            }

                            continue;
                    }
                }

                if (operation.PhiInputs.Any(input => FrameOffset(facts, input.Value) is { } joined && joined >= low && joined < high))
                {
                    return false;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 变量上 <c>[offset, offset + width)</c> 的读：整颗就是变量本身；正好是一个同宽的字段就是那个字段（往里走到叶子）；
    /// 否则留成 <c>load(变量, 位移)</c>（值类型局部在地址位置上指它自己的存储），由后面的字段折叠按布局与使用处的宽度解。
    /// </summary>
    private static SemanticExpression Access(
        SemanticExpression.Local variable,
        TypeConstraint.ManagedValue type,
        long offset,
        int width,
        long size,
        SemanticExpression.RuntimeIntrinsic? original,
        AccessPathResolver resolver)
    {
        var evidence = original?.Evidence ?? variable.Evidence;
        if (offset == 0 && width == size)
        {
            return variable;
        }

        var storage = variable with { Type = new TypeConstraint.ManagedByRef(type.Type, evidence) };
        resolver.AccessBytes = width;
        try
        {
            if (resolver.Resolve(new LinearAddress(storage, [], offset), new TypeConstraint.Unknown(evidence), evidence, out _) is SemanticExpression.Field field
                && Bytes(field.Type) == width)
            {
                return field with { Receiver = Rebase(field.Receiver, storage, variable) };
            }
        }
        finally
        {
            resolver.AccessBytes = 0;
        }

        return new SemanticExpression.RuntimeIntrinsic(
            width > 8 ? "load.compound" : "load.unknown",
            [variable, new SemanticExpression.Constant(offset, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)],
            original?.Type ?? new TypeConstraint.Unknown(evidence),
            evidence)
        {
            AccessWidth = width
        };
    }

    /// <summary>解析时借来当地址用的那颗（按引用定型的）变量换回值类型的变量本身：字段的接收者是值，不是它的地址。</summary>
    private static SemanticExpression? Rebase(SemanticExpression? receiver, SemanticExpression.Local storage, SemanticExpression.Local variable) =>
        receiver switch
        {
            SemanticExpression.Local local when local.Id == storage.Id => variable,
            SemanticExpression.Field field => field with { Receiver = Rebase(field.Receiver, storage, variable) },
            _ => receiver
        };

    private static int Bytes(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
            TypeConstraint.Integer { Width: >= 8 and var bits } => bits / 8,
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Float { Width: var bits } => bits / 8,
            TypeConstraint.Enum { Underlying.Width: >= 8 and var bits } => bits / 8,
            _ => 0
        };
}
