using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record CallResultRegisterBindingResult(SemanticMethod Method, int Bound)
{
    public int Folded => Bound;
}

/// <summary>
/// 调用结果寄存器按身份绑定（docs/ORIGIN_ENGINE.md M3 的第一块：调用结果是根，身份 =（哪条调用指令，哪颗寄存器））。
///
/// 事实（AAPCS64）：调用之后 caller-saved 寄存器里除了返回值没有别的可读的东西。调用之后、重新定义之前被读到的寄存器只能是结果寄存器，
/// 装的是返回值的哪一部分由返回类型定（<see cref="CallResultRoles"/>：标量 / 引用整颗在 x0，float 在 v0，HFA 的第 k 个元素在 v<sub>k</sub>，
/// 9–16 字节聚合的两个 8 字节在 x0、x1）。
///
/// 降层时调用的目标常常还没解出（委托 / 虚 / 接口分派、共享泛型），这些寄存器先降成占位值：
/// 「调用破坏了 caller-saved 寄存器 R」（带调用指令的地址）、「未绑定的 SSA live-in R#版本」（SSA 里是被那次调用破坏的版本）。
/// 以前靠原因字符串后面附的提示（「可能是调用 #N 的第 k 个元素」）和按位置往下扫来接，占位被抄进表达式里（没了提示、或提示指向的局部被改写）就接不上，
/// 发射层再把接不上的占位悄悄写成 <c>default</c>——DOTween Vector4Plugin.EvaluateAndApply 的 <c>setter(new Vector4(default(float), y, v.z, v.w))</c>（应为 <c>v.x</c>）。
///
/// 这里只按身份：占位值 → 来源引擎查出（调用指令，寄存器）→ 语义层证据里恰好带着这条调用指令、并且支配这次读的那一句调用 →
/// 按它已解出的返回类型定角色 → 写成那次调用结果的整颗 / 元素 / 第几格。调用的返回类型还没解出、角色是「不承载」、找不到唯一支配的调用语句时不动
/// （与什么时候跑无关：只在事实齐了才落地，落地的结果不随次序变）。
/// </summary>
public static partial class CallResultRegisterBinding
{
    private const string LiveInPrefix = "未绑定的 SSA live-in ";

    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

    public static CallResultRegisterBindingResult Apply(SemanticMethod method, IAbiLayoutClassifier? abi, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (abi is null || OriginScope.Current is not { } facts)
        {
            return OriginScope.Current is null
                ? ApplyStandalone(method, declaredOnly: false)
                : new CallResultRegisterBindingResult(method, 0);
        }

        var descriptor = abi.AbiDescriptor ?? TargetAbiDescriptor.For(method.Abi);

        // 占位值的每一处出现：在哪一句里、是哪次调用的哪颗寄存器。
        var reads = new List<(int Block, int Index, SemanticExpression.Unknown Placeholder, SsaOperation Call, string Register)>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                foreach (var expression in SemanticExpressionWalk.All(block.Statements[index]))
                {
                    if (expression is SemanticExpression.Unknown unknown && ResultRegister(facts, unknown) is var (call, register))
                    {
                        reads.Add((block.Id, index, unknown, call, register));
                    }
                }
            }
        }

        if (reads.Count == 0)
        {
            return new CallResultRegisterBindingResult(method, 0);
        }

        // 语义层的调用语句：证据里恰好一条调用指令的顶层调用（`L = f(…)`、`f(…);`、`x.f = f(…)`）。尾巴复制会让同一条指令有几句。
        var wanted = reads.Select(read => read.Call).ToHashSet(ReferenceEqualityComparer.Instance);
        var sites = new Dictionary<SsaOperation, List<(int Block, int Index, SemanticExpression.Call Call)>>(ReferenceEqualityComparer.Instance);
        var assignments = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned })
                {
                    assignments[assigned.Id] = assignments.GetValueOrDefault(assigned.Id) + 1;
                }

                var call = statement switch
                {
                    SemanticStatement.Assign { Value: SemanticExpression.Call value } => value,
                    SemanticStatement.Expression { Value: SemanticExpression.Call value } => value,
                    SemanticStatement.Return { Value: SemanticExpression.Call value } => value,
                    _ => FindSingleNestedCall(statement)
                };
                if (call is not null && facts.CallsIn(call.Evidence) is [var operation] && wanted.Contains(operation))
                {
                    if (!sites.TryGetValue(operation, out var list))
                    {
                        sites[operation] = list = [];
                    }

                    list.Add((block.Id, index, call));
                }
            }
        }

        SemanticDominators? dominators = null;
        ReachingDefinitions? reaching = null;
        var nextLocal = HfaReturnUseFolding.NextLocalId(method);
        // 调用语句 → 承载整颗返回值的局部（现成的只赋值一次的结果局部，或新起的）。
        var carriers = new Dictionary<(int Block, int Index), (SemanticExpression.Local Local, bool Fresh)>();
        // 按出现的位置记替换：同一个占位结点对象可能出现在几句里（降层按 SSA 值缓存），各处支配它的调用语句不一定是同一句。
        var replacements = new Dictionary<(int Block, int Index), Dictionary<SemanticExpression.Unknown, SemanticExpression>>();
        // 调用之后确定没有值的寄存器（按出现的位置）：不是那次调用的结果寄存器。
        var undefined = new Dictionary<(int Block, int Index), HashSet<SemanticExpression.Unknown>>();
        HashSet<SemanticExpression.Unknown> Undefined(int block, int index) =>
            undefined.TryGetValue((block, index), out var set)
                ? set
                : undefined[(block, index)] = new HashSet<SemanticExpression.Unknown>(ReferenceEqualityComparer.Instance);
        var blocksById = method.Blocks.ToDictionary(block => block.Id);
        var wholeValueLocals = new Dictionary<int, Model.TypeKey>();
        foreach (var blk in method.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var targetId, Type: TypeConstraint.ManagedValue { Type: var targetValKey } } })
                {
                    wholeValueLocals.TryAdd(targetId, targetValKey);
                }

                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Id: var recvId, Type: TypeConstraint.ManagedValue { Type: var recvValKey } } })
                    {
                        wholeValueLocals.TryAdd(recvId, recvValKey);
                    }
                }
            }
        }

        var retyped = new Dictionary<int, TypeConstraint>();
        var bound = 0;
        foreach (var read in reads)
        {
            // 非返回寄存器对任何返回类型都不是结果寄存器：不用知道调的是谁。
            if (CallResultRoles.Of(null, read.Register, abi, descriptor).Kind == ResultRoleKind.None)
            {
                Undefined(read.Block, read.Index).Add(read.Placeholder);
                continue;
            }

            if (replacements.TryGetValue((read.Block, read.Index), out var done) && done.ContainsKey(read.Placeholder)
                || !sites.TryGetValue(read.Call, out var candidates))
            {
                continue;
            }

            var dominating = candidates
                .Where(site => site.Block == read.Block
                    ? site.Index < read.Index
                    : (dominators ??= SemanticDominators.Compute(method)).Dominates(site.Block, read.Block))
                .Take(2)
                .ToList();
            if (dominating is not [var chosen]
                || chosen.Call.Type is TypeConstraint.Unknown or TypeConstraint.Conflict
                || CallResultRoles.Of(chosen.Call.Type, read.Register, abi, descriptor) is not { Carries: true } role)
            {
                // 这次调用的返回值确定不占这颗寄存器（返回 void、标量不占 x1……）：调用之后它里面没有值，见下面的死实参。
                if (dominating is [var known]
                    && known.Call.Type is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
                    && CallResultRoles.Of(known.Call.Type, read.Register, abi, descriptor).Kind == ResultRoleKind.None)
                {
                    Undefined(read.Block, read.Index).Add(read.Placeholder);
                }

                continue;
            }

            var key = (chosen.Block, chosen.Index);
            var statement = blocksById[chosen.Block].Statements[chosen.Index];
            if (role.Kind == ResultRoleKind.Word && statement is SemanticStatement.Assign { Target: SemanticExpression.Local result }
                && !ReferenceEquals((reaching ??= new ReachingDefinitions(method)).AssignmentAt(result.Id, (read.Block, read.Index)), statement))
            {
                continue;
            }

            if (!carriers.TryGetValue(key, out var carrier))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Call })
                {
                    // 现成的结果局部当承载：只赋值一次（就是这次调用），并且没被按寄存器宽度定成别的型——
                    // `v0:f32 = 返回 Vector4 的调用` 这种写法里局部读起来是第 0 条 lane，整颗认定归 HFA 那一层，这里不抢。
                    // 结果直接进了汇合局部的（别处还有别的值）也不动。两种都留成可见的未知值，不猜。
                    if (assignments.GetValueOrDefault(target.Id) != 1
                        || !(target.Type is TypeConstraint.Unknown
                            || TypeConstraintShape.Same(target.Type, chosen.Call.Type)
                            || role.Kind == ResultRoleKind.Whole))
                    {
                        continue;
                    }

                    carrier = (target, false);
                }
                else
                {
                    carrier = (new SemanticExpression.Local(nextLocal++, null, chosen.Call.Type, chosen.Call.Evidence), true);
                }

                carriers[key] = carrier;
            }

            var whole = carrier.Local with { Type = chosen.Call.Type };
            var evidence = read.Placeholder.Evidence;
            var bindWholeToMergedValueLocal =
                role.Kind == ResultRoleKind.Element
                && role.Index == 0
                && chosen.Call.Type is TypeConstraint.ManagedValue { Type: var chosenValueKey }
                && blocksById.TryGetValue(read.Block, out var readBlock)
                && readBlock.Statements[read.Index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local mergedTarget,
                    Value: var assignedRhs
                }
                && ReferenceEquals(assignedRhs, read.Placeholder)
                && wholeValueLocals.TryGetValue(mergedTarget.Id, out var expectedValueKey)
                && Model.TypeKey.SameDefinition(expectedValueKey, chosenValueKey);

            SemanticExpression? value = bindWholeToMergedValueLocal
                ? whole
                : role.Kind switch
                {
                    ResultRoleKind.Whole => whole,
                    ResultRoleKind.Element => Element(whole, role, lookup, evidence),
                    ResultRoleKind.Word => Word(whole, role, evidence),
                    _ => null
                };
            if (value is null)
            {
                continue;
            }

            if (!replacements.TryGetValue((read.Block, read.Index), out var here))
            {
                replacements[(read.Block, read.Index)] = here = new Dictionary<SemanticExpression.Unknown, SemanticExpression>(ReferenceEqualityComparer.Instance);
            }

            here[read.Placeholder] = value;
            bound++;
            if (bindWholeToMergedValueLocal
                && blocksById[read.Block].Statements[read.Index] is SemanticStatement.Assign { Target: SemanticExpression.Local retypedMerged })
            {
                retyped[retypedMerged.Id] = chosen.Call.Type;
            }
            // 结果局部降层时没定型（目标没解出）的，各处出现一并按返回类型定；已按寄存器宽度定了型的（v0 的 f32）留给 HFA 整颗认定那一层。
            if (!carrier.Fresh && carrier.Local.Type is TypeConstraint.Unknown)
            {
                retyped[carrier.Local.Id] = chosen.Call.Type;
            }
        }

        if (bound == 0 && undefined.Count == 0)
        {
            return new CallResultRegisterBindingResult(method, 0);
        }

        var dead = 0;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                replacements.TryGetValue((block.Id, index), out var here);
                undefined.TryGetValue((block.Id, index), out var garbage);
                var statement = here is null && garbage is null && retyped.Count == 0
                    ? block.Statements[index]
                    : SemanticExpressionMap.Map(
                        block.Statements[index],
                        expression => expression switch
                        {
                            SemanticExpression.Unknown unknown when here is not null && here.TryGetValue(unknown, out var value) => value,
                            SemanticExpression.Local local when retyped.TryGetValue(local.Id, out var type) && local.Type is TypeConstraint.Unknown =>
                                local with { Type = type },
                            SemanticExpression.Call call when garbage is not null && DeadArguments(call.Arguments, call.ParameterTypes, garbage, ref dead) is { } arguments =>
                                call with { Arguments = arguments },
                            SemanticExpression.NewObject created when garbage is not null && DeadArguments(created.Arguments, created.ParameterTypes, garbage, ref dead) is { } arguments =>
                                created with { Arguments = arguments },
                            _ => expression
                        });
                if (carriers.TryGetValue((block.Id, index), out var carrier) && carrier.Fresh)
                {
                    switch (statement)
                    {
                        case SemanticStatement.Expression { Value: SemanticExpression.Call call }:
                            statements.Add(new SemanticStatement.Assign(carrier.Local, call, statement.Evidence));
                            continue;
                        case SemanticStatement.Assign { Value: SemanticExpression.Call call } assign:
                            statements.Add(new SemanticStatement.Assign(carrier.Local, call, statement.Evidence));
                            statements.Add(assign with { Value = carrier.Local });
                            continue;
                        case SemanticStatement.Return { Value: SemanticExpression.Call call } returned:
                            statements.Add(new SemanticStatement.Assign(carrier.Local, call, statement.Evidence));
                            statements.Add(returned with { Value = carrier.Local });
                            continue;
                        default:
                            if (FindSingleNestedCall(statement) is { } nestedCall)
                            {
                                statements.Add(new SemanticStatement.Assign(carrier.Local, nestedCall, statement.Evidence));
                                statements.Add(SemanticExpressionMap.Map(
                                    statement,
                                    expression => ReferenceEquals(expression, nestedCall) ? carrier.Local : expression));
                                continue;
                            }

                            break;
                    }
                }

                statements.Add(statement);
            }

            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        if (bound == 0 && dead == 0)
        {
            return new CallResultRegisterBindingResult(method, 0);
        }

        if (s_trace)
        {
            Console.Error.WriteLine($"[origin-call-result] {method.Method} bound={bound} dead-arguments={dead} of {reads.Count}");
        }

        return new CallResultRegisterBindingResult(SemanticReachability.WithBlocks(method, blocks), bound + dead);
    }

    /// <summary>
    /// 实参位置上是「调用之后确定没有值的寄存器」：这个实参在机器码里不存在。编译器只在被调方不用这个形参时才不给它准备值
    /// （链接时的死实参消除把实参换成 undef）——传什么都不改变行为，写成形参类型的默认值。这是调用方一侧的证明，只靠 AAPCS64：
    /// 不依赖被调方入口分析（那边遇到嵌套调用就保守地当「可能读」），也不依赖谁的签名模型。
    /// 只换直接摆在实参位置上的；拿去运算、写进内存的没有值的寄存器照旧留成看得见的未知值。
    /// </summary>
    private static ImmutableArray<SemanticExpression>? DeadArguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters,
        HashSet<SemanticExpression.Unknown> garbage,
        ref int dead)
    {
        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length; index++)
        {
            if (arguments[index] is not SemanticExpression.Unknown unknown || !garbage.Contains(unknown))
            {
                continue;
            }

            var type = !parameters.IsDefaultOrEmpty && index < parameters.Length && parameters[index] is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
                ? parameters[index]
                : unknown.Type;
            builder ??= arguments.ToBuilder();
            builder[index] = new SemanticExpression.RuntimeIntrinsic("Default", [], type, unknown.Evidence);
            dead++;
        }

        return builder?.ToImmutable();
    }

    /// <summary>
    /// 结果寄存器在调用之后被读到的那些调用（按身份：占位值 → 调用指令）。「这次调用的结果有没有人读」不能只看调用语句有没有结果局部——
    /// 目标没解出的调用，结果寄存器是以占位值的形式被读的。
    /// </summary>
    internal static HashSet<SsaOperation> CallsWithReadResults(SemanticMethod method)
    {
        var calls = new HashSet<SsaOperation>(ReferenceEqualityComparer.Instance);
        if (OriginScope.Current is not { } facts)
        {
            return calls;
        }

        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Unknown unknown && ResultRegister(facts, unknown) is var (call, _))
            {
                calls.Add(call);
            }
        }

        return calls;
    }

    /// <summary>每次调用之后被占位值读取的结果寄存器集合（按来源引擎身份）。</summary>
    internal static Dictionary<SsaOperation, HashSet<string>> ReadResultRegisters(SemanticMethod method)
    {
        var map = new Dictionary<SsaOperation, HashSet<string>>(ReferenceEqualityComparer.Instance);
        if (OriginScope.Current is not { } facts)
        {
            return map;
        }

        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Unknown unknown && ResultRegister(facts, unknown) is var (call, register))
            {
                if (!map.TryGetValue(call, out var regs))
                {
                    map[call] = regs = new HashSet<string>(StringComparer.Ordinal);
                }

                regs.Add(register);
            }
        }

        return map;
    }

    /// <summary>
    /// 内联没有签名的纯浮点原生函数后，把调用点之后按来源身份读到该函数结果寄存器（<c>v0..v3</c>）的占位值直接绑定到对应的内联结果局部。
    /// </summary>
    internal static SemanticMethod BindNativeResultRegisters(
        SemanticMethod method,
        SsaOperation call,
        IReadOnlyDictionary<string, SemanticExpression.Local> registerLocals)
    {
        if (registerLocals.Count == 0 || OriginScope.Current is not { } facts)
        {
            return method;
        }

        var changed = false;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            foreach (var statement in block.Statements)
            {
                var next = SemanticExpressionMap.Map(
                    statement,
                    expression => expression is SemanticExpression.Unknown unknown
                        && ResultRegister(facts, unknown) is var (owner, reg)
                        && ReferenceEquals(owner, call)
                        && registerLocals.TryGetValue(reg, out var local)
                            ? local
                            : expression);
                blockChanged |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            changed |= blockChanged;
            blocks.Add(blockChanged ? block with { Statements = statements.ToImmutable() } : block);
        }

        return changed ? SemanticReachability.WithBlocks(method, blocks) : method;
    }

    /// <summary>
    /// 身份核对，给还按「降层记下的结果局部号」接占位的旧趟用：占位值在 SSA 里是被哪条调用指令破坏出来的，<paramref name="producer"/> 就得是那条指令的调用。
    /// 记号记的是局部号——共享尾巴按臂换号之后，同一个号可能只剩别的臂上的那次调用（DOTween Vector4Plugin：Z 分支的 y、w 接到了 W 分支那次 getter() 上）。
    /// 引擎说不出占位是哪次调用的（别的方法体里搬进来的）照旧放行。
    /// </summary>
    internal static bool SameCall(SemanticExpression.Unknown placeholder, SemanticExpression.Call producer) =>
        OriginScope.Current is not { } facts
        || ResultRegister(facts, placeholder) is not var (killer, _)
        || facts.CallsIn(producer.Evidence).Contains(killer);

    /// <summary>占位值是哪次调用之后的哪颗寄存器；不是调用结果寄存器（入口就没人写过的活入值、别的指令破坏的）为空。</summary>
    internal static (SsaOperation Call, string Register)? ResultRegister(OriginFacts facts, SemanticExpression.Unknown unknown)
    {
        if (unknown.Address is not { } address)
        {
            return null;
        }

        if (!SemanticAbi.TryGetRegister(unknown, out var register) || string.IsNullOrWhiteSpace(register))
        {
            return null;
        }

        if (SemanticAbi.IsCallerSaved(unknown))
        {
            return !register.Contains(' ') && facts.CallAt(address) is { } call
                ? (call, register)
                : null;
        }

        if (!SemanticAbi.IsUnboundLiveIn(unknown))
        {
            return null;
        }

        // 「R#版本」：SSA 里这颗值若是被一次调用破坏出来的版本，就是那次调用之后的 R。占位自己记的地址得正是那条调用指令——
        // 别的方法体里搬进来的占位（反内联、被调方体）版本号对不上本方法的 SSA，按地址排除。
        if (unknown.LiveInVersion is not int version)
        {
            if (unknown.Kind != UnknownKind.Unspecified || !unknown.Reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
            {
                return null;
            }
            var name = unknown.Reason.AsSpan(LiveInPrefix.Length);
            var end = name.IndexOf(' ');
            if (end >= 0) name = name[..end];
            var hash = name.IndexOf('#');
            if (hash <= 0 || !int.TryParse(name[(hash + 1)..], NumberStyles.None, CultureInfo.InvariantCulture, out version))
            {
                return null;
            }
        }
        return facts.ValueNamed(register, version) is { } value
            && facts.CallOf(value) is var (killer, variable)
            && OriginFacts.CallAddress(killer) == address
                ? (killer, variable)
                : null;
    }

    /// <summary>HFA 的第 k 个元素：布局上那个位移的同宽浮点字段，找不到写成第 k 条 lane。</summary>
    private static SemanticExpression Element(SemanticExpression.Local whole, ResultRole role, IInstanceFieldLookup? lookup, Evidence.EvidenceSet evidence)
    {
        if (lookup is not null
            && whole.Type is TypeConstraint.ManagedValue { Type: var owner }
            && InstanceOffsetFields.Resolve(owner, role.Index * (role.Width / 8), whole, lookup, null, evidence)
                is { Type: TypeConstraint.Float { Width: var found } } field
            && found == role.Width)
        {
            return field;
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "load.compound_part",
            [whole, new SemanticExpression.Constant((long)role.Index, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
            new TypeConstraint.Float(role.Width, evidence),
            evidence);
    }

    /// <summary>
    /// 两寄存器聚合的第 k 个 8 字节：写成值的第 k 格（<see cref="RegisterLanes.LoadLane"/>），和别处的两寄存器值同一种写法。
    /// 不在这里投成字段：两格都还是「格」的时候，把它们原样交出去的地方才认得出是整颗值（<see cref="RegisterValueConstructionFolding"/>），
    /// 格 → 字段由统一的那一趟按宽度投。
    /// </summary>
    private static SemanticExpression.Call? FindSingleNestedCall(SemanticStatement statement)
    {
        SemanticExpression.Call? single = null;
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Call call)
            {
                if (single is not null)
                {
                    return null;
                }

                single = call;
            }
            else if (expression is SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.Lambda)
            {
                return null;
            }
            else if (expression is SemanticExpression.RuntimeIntrinsic intrinsic && !intrinsic.Name.StartsWith("load.", StringComparison.Ordinal))
            {
                return null;
            }
        }

        return single;
    }

    private static SemanticExpression Word(SemanticExpression.Local whole, ResultRole role, Evidence.EvidenceSet evidence) =>
        RegisterLanes.LoadLane(whole, role.Index, evidence);
}
