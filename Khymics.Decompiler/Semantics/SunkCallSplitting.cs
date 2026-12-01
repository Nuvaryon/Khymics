using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record SunkCallSplittingResult(SemanticMethod Method, int Split);

/// <summary>
/// clang 把 <c>if (c) a.F(); else a.G();</c> 两个虚调用沉到汇合块（SimplifyCFG 的 sink common code）：
/// 各臂只取各自的 vtable 槽（methodPtr / MethodInfo），汇合后用 φ 出来的目标 blr 一次。目标是 φ，
/// 虚分派认不出是哪个槽，这次调用只能留成 <c>call.indirect</c>。
///
/// 反过来做：汇合块第一句就是这次间接调用、目标是多次赋值的局部（φ），汇合块的每个前驱都只跳到汇合块并在里面给目标赋值时，
/// 把调用挪到每个前驱的末尾，实参里在该前驱赋过值的局部换成那次赋值（赋值之后到块尾不写内存）。
/// 调用原本就在这些语句之后执行，挪过去先后不变。之后虚分派在每条臂上各自认槽。
/// 尾调用（汇合块只有 <c>return call.indirect(…)</c>）同样：挪过去的返回替掉各臂末尾的跳转。
/// </summary>
public static class SunkCallSplitting
{
    /// <param name="signatures">给拆回各臂的实例按 metadata 代换形参 / 返回类型（多个方法实参的实例，见 <see cref="WithUsageInstance"/>）；没有时只挂实例。</param>
    public static SunkCallSplittingResult Apply(SemanticMethod method, IMethodReturnTypeLookup? signatures = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var instances = SplitGenericInstances(method, signatures, out var splitInstances);
        var rest = ApplyCore(instances, out var duplications);
        // 臂的直线段里有写内存 / 调用、段顶又有几个前驱：整段按前驱各抄一份再拆（见 DuplicateChains），至多几轮。
        var total = rest.Split;
        for (var round = 0; round < 3 && duplications.Count > 0; round++)
        {
            if (DuplicateChains(rest.Method, duplications) is not { } duplicated)
            {
                break;
            }

            var again = ApplyCore(duplicated, out duplications);
            if (again.Split == 0 && duplications.Count == 0)
            {
                // 抄了也拆不开：不留下多抄出来的块。
                break;
            }

            rest = again;
            total += again.Split;
        }

        return rest with { Split = total + splitInstances };
    }

    /// <summary>
    /// 一条臂的直线段里有写内存或调用（装箱之前把值写进帧格：Newtonsoft ConvertUtils.TryConvertInternal 几个 case 各把
    /// DateTimeOffset / Guid / BigInteger 写进同一格再汇进一次 <c>box(φ 类, φ 地址)</c>），调用挪不到段前面，也不能按纯步骤往上展开；
    /// 段顶又有几个前驱时，把整段按前驱各抄一份（每份接在一个前驱后面、末尾仍跳回原来的汇合块）。这是 clang 尾合并的逆：
    /// 每条路径上执行的语句和次序都不变，只是每份里的局部只剩一个到达定义，下一轮就能按臂拆。语句深拷贝（按对象身份数出现次数的趟不受影响）。
    /// </summary>
    private static SemanticMethod? DuplicateChains(SemanticMethod method, List<(List<int> Chain, List<int> Uppers)> requests)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var claimed = new HashSet<int>();
        var nextBlock = method.Blocks.Max(block => block.Id) + 1;
        var changed = false;
        foreach (var (chain, uppers) in requests)
        {
            if (chain.Any(id => !blocks.ContainsKey(id) || !claimed.Add(id))
                || uppers.Any(id => !blocks.ContainsKey(id) || chain.Contains(id))
                || blocks.Count + chain.Count * uppers.Count > 4096)
            {
                continue;
            }

            foreach (var upper in uppers)
            {
                var map = chain.ToDictionary(id => id, _ => nextBlock++);
                foreach (var id in chain)
                {
                    var original = blocks[id];
                    blocks[map[id]] = new SemanticBlock(
                        map[id],
                        [.. original.Statements.Select(statement => Retarget(Clone(statement), map))],
                        original.ExceptionSuccessors);
                }

                var top = blocks[upper];
                blocks[upper] = top with
                {
                    Statements = top.Statements.SetItem(top.Statements.Length - 1, Retarget(top.Statements[^1], new Dictionary<int, int> { [chain[0]] = map[chain[0]] }))
                };
            }

            changed = true;
        }

        return changed
            ? SemanticReachability.KeepReachable(AccessPathFolding.WithBlocks(method, blocks.Values.OrderBy(block => block.Id)), new Dictionary<int, SemanticBlock>())
            : null;

        static SemanticStatement Clone(SemanticStatement statement) =>
            SemanticExpressionRewrite.Statement(statement, node => node with { }) is var cloned && ReferenceEquals(cloned, statement)
                ? statement with { }
                : cloned;
    }

    private static SemanticStatement Retarget(SemanticStatement statement, IReadOnlyDictionary<int, int> map) =>
        statement switch
        {
            SemanticStatement.Branch branch => branch with { TargetBlock = map.GetValueOrDefault(branch.TargetBlock, branch.TargetBlock) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                TrueBlock = map.GetValueOrDefault(branch.TrueBlock, branch.TrueBlock),
                FalseBlock = map.GetValueOrDefault(branch.FalseBlock, branch.FalseBlock)
            },
            _ => statement
        };

    /// <summary>
    /// 同一类下沉的泛型调用：<c>if (c) F&lt;A&gt;(); else F&lt;B&gt;();</c> 共用一份共享实现，各臂只装各自实例的 <c>MethodInfo*</c>，汇合后调一次。
    /// 拆回各臂，每臂的实例就是它装的那个 usage 槽说的（类型实参丢了的话 <c>F()</c> 推断不出来，CS0411）。
    /// 可以合好几层：某条臂本身又是几路 φ 的汇合，那它拿着记号继续往上拆。拆不开的把记号去掉，那几句就是死的了。
    /// </summary>
    private static SemanticMethod SplitGenericInstances(SemanticMethod method, IMethodReturnTypeLookup? signatures, out int split)
    {
        split = 0;
        var work = new Queue<int>(method.Blocks.Where(block => block.Statements.Any(IsMarked)).Select(block => block.Id));
        if (work.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        for (var budget = 64; budget > 0 && work.TryDequeue(out var id); budget--)
        {
            if (SplitInstance(blocks[id], blocks, predecessors, signatures) is { } moved)
            {
                foreach (var (armId, arm) in moved)
                {
                    blocks[armId] = arm;
                    if (armId != id && arm.Statements.Any(IsMarked))
                    {
                        work.Enqueue(armId);
                    }
                }

                split++;
            }
        }

        // 记号只活到这一趟。
        var cleared = blocks.Values.ToDictionary(
            block => block.Id,
            block => block with
            {
                Statements = [.. block.Statements.Select(statement => SemanticExpressionRewrite.Statement(statement, node =>
                    node is SemanticExpression.Call { HiddenMethodInfo: not null } marked ? marked with { HiddenMethodInfo = null, RuntimeMethodStackOffset = null } : node))]
            });
        return SemanticReachability.KeepReachable(method, cleared);
    }

    private static bool IsMarked(SemanticStatement statement) => MarkedCall(statement) is not null;

    // 经栈传的那一枚（RuntimeMethodStackOffset）只有一个来路，不是几条臂汇合来的：不归这里拆。
    private static SemanticExpression.Call? MarkedCall(SemanticStatement statement) =>
        (statement is SemanticStatement.Return { Value: SemanticExpression.Call returned } ? returned : DirectCall(statement)) is { HiddenMethodInfo: not null, RuntimeMethodStackOffset: null } call
            ? call
            : null;

    private static Dictionary<int, SemanticBlock>? SplitInstance(
        SemanticBlock join,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IMethodReturnTypeLookup? signatures)
    {
        var at = join.Statements.ToList().FindIndex(IsMarked);
        if (at < 0
            || MarkedCall(join.Statements[at]) is not { HiddenMethodInfo: SemanticExpression.Local hidden } call
            || !predecessors.TryGetValue(join.Id, out var arms)
            || arms.Count == 0
            || arms.Distinct().Count() != arms.Count
            || arms.Contains(join.Id))
        {
            if (Tracing)
            {
                Console.Error.WriteLine($"[sunkcall] B{join.Id} 泛型实例：汇合块不合要求");
            }

            return null;
        }

        // 隐藏实参在汇合块里、调用之前就赋好了（前面的拆分已经把这一路单独拆出来）：实例就是那一句说的，原地定，不用再拆。
        var name = SharedGenericUseFolding.MethodDefinitionName(call.Method?.Name ?? string.Empty);
        var before = join.Statements.Take(at).ToList();
        if (LastAssignment(before, hidden.Id) is { } own
            && ((SemanticStatement.Assign)before[own]).Value is var ownValue
            && (InstanceInArm(before, hidden.Id, name) is { } single
                    ? MethodInfoCallFolding.WithMethodTypeArgument(call with { HiddenMethodInfo = null }, single)
                    : UsageInArm(before, hidden.Id, name) is { } usageHere
                        ? WithUsageInstance(call with { HiddenMethodInfo = null }, usageHere, signatures)
                        : SlotHolder(ownValue) is { } holder && LastAssignment(before, holder.Id) is not null
                            ? InstanceInArm(before, holder.Id, name) is { } singleSlot
                                ? MethodInfoCallFolding.WithMethodTypeArgument(call with { HiddenMethodInfo = null }, singleSlot)
                                : UsageInArm(before, holder.Id, name) is { } usageSlot
                                    ? WithUsageInstance(call with { HiddenMethodInfo = null }, usageSlot, signatures)
                                    : null
                            : null) is { } closedHere)
        {
            return new Dictionary<int, SemanticBlock>
            {
                [join.Id] = join with { Statements = join.Statements.SetItem(at, Replace(join.Statements[at], closedHere)) }
            };
        }

        // 调用要用的那几句（实参的计算，可以读内存）随调用搬进各臂、仍在调用之前，并从汇合块删掉——汇合块只从这几条臂进来，先后不变。
        // 剩下的只能是寄存器之间的运算和取那枚 MethodInfo：调用提到它们前面先后不变。
        var earlier = join.Statements.Take(at).ToArray();
        var setup = ArgumentSetup(call, earlier);
        var chooser = hidden;
        foreach (var statement in earlier)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && target.Id == hidden.Id
                && SlotHolder(value) is { } slot)
            {
                chooser = slot;
            }
            else if (setup.Contains(statement))
            {
                continue;
            }
            else if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var moved } || !IsRegisterValue(moved))
            {
                if (Tracing)
                {
                    Console.Error.WriteLine($"[sunkcall] B{join.Id} 泛型实例：调用前有不能越过的语句 {SemanticDump.Statement(statement)}");
                }

                return null;
            }
        }

        // 每条臂装的都是同一个实例：是两份一样的槽读被合了，调用本来就是一次（实参不同才是 φ）。
        var stated = arms
            .Select(armId => blocks.TryGetValue(armId, out var arm) ? InstanceInArm(StraightLine(arm, join.Id, blocks, predecessors), chooser.Id, name) : null)
            .ToArray();
        if (stated.All(instance => instance is not null) && stated.Distinct().Count() == 1)
        {
            var closed = MethodInfoCallFolding.WithMethodTypeArgument(call with { HiddenMethodInfo = null }, stated[0]!.Value);
            return new Dictionary<int, SemanticBlock>
            {
                [join.Id] = join with
                {
                    Statements = join.Statements.SetItem(at, join.Statements[at] switch
                    {
                        SemanticStatement.Assign assign => assign with { Value = closed },
                        SemanticStatement.Expression expression => expression with { Value = closed },
                        SemanticStatement.Return returned => returned with { Value = closed },
                        var other => other
                    })
                }
            };
        }

        var result = new Dictionary<int, SemanticBlock>();
        foreach (var armId in arms)
        {
            if (!blocks.TryGetValue(armId, out var arm)
                || arm.Statements is not [.., SemanticStatement.Branch { TargetBlock: var next }]
                || next != join.Id
                || !Handlers(arm).SequenceEqual(Handlers(join)))
            {
                return null;
            }

            var line = StraightLine(arm, join.Id, blocks, predecessors);
            SemanticExpression.Call moved;
            if (InstanceInArm(line, chooser.Id, name) is { } instance)
            {
                moved = MethodInfoCallFolding.WithMethodTypeArgument(call with { HiddenMethodInfo = null }, instance);
            }
            else if (UsageInArm(line, chooser.Id, name) is { } usage)
            {
                moved = WithUsageInstance(call with { HiddenMethodInfo = null }, usage, signatures);
            }
            else if (LastAssignment(line, chooser.Id) is { } assigned
                ? SlotHolder(((SemanticStatement.Assign)line[assigned]).Value) is not null
                : predecessors.ContainsKey(armId))
            {
                // 这条臂自己又是汇合，选的那个值在更上面定：记号留着，轮到它时接着拆。
                moved = call with { HiddenMethodInfo = chooser };
            }
            else
            {
                if (Tracing)
                {
                    Console.Error.WriteLine($"[sunkcall] B{join.Id} 泛型实例：臂 B{armId} 说不出实例");
                }

                return null;
            }

            var statements = arm.Statements.ToBuilder();
            statements.RemoveAt(statements.Count - 1);
            statements.AddRange(setup);
            switch (join.Statements[at])
            {
                case SemanticStatement.Assign assign:
                    statements.Add(assign with { Value = moved });
                    statements.Add(arm.Statements[^1]);
                    break;
                case SemanticStatement.Expression expression:
                    statements.Add(expression with { Value = moved });
                    statements.Add(arm.Statements[^1]);
                    break;
                case SemanticStatement.Return returned:
                    statements.Add(returned with { Value = moved });
                    break;
                default:
                    return null;
            }

            result[armId] = arm with { Statements = statements.ToImmutable() };
        }

        if (join.Statements[at] is not SemanticStatement.Return)
        {
            var kept = join.Statements.RemoveAt(at);
            result[join.Id] = join with { Statements = [.. kept.Where(statement => !setup.Contains(statement))] };
        }

        return result;
    }

    /// <summary>取 MethodInfo 那一句读的局部：解引用 usage 槽（usage 的折叠可能已经把这次读折成拷贝）。</summary>
    private static SemanticExpression.Local? SlotHolder(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Local local => local,
            SemanticExpression.RuntimeIntrinsic { Arguments: [SemanticExpression.Local slot] } read
                when read.Name.StartsWith("load.", StringComparison.Ordinal) => slot,
            _ => null
        };

    /// <summary>只在寄存器上算、不读写内存的值（指针加减也是）：调用挪到它前面先后不变。</summary>
    private static bool IsRegisterValue(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
            or SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" });

    /// <summary>调用的实参用到的、在汇合块里调用之前才算出来的那几句（常是 φ 拷贝没能代入的立即数）。</summary>
    private static List<SemanticStatement> ArgumentSetup(SemanticExpression.Call call, SemanticStatement[] earlier)
    {
        var wanted = call.Arguments.Concat(call.Receiver is { } receiver ? [receiver] : [])
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var setup = new List<SemanticStatement>();
        for (var index = earlier.Length - 1; index >= 0; index--)
        {
            if (earlier[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && wanted.Remove(target.Id))
            {
                setup.Insert(0, earlier[index]);
                wanted.UnionWith(SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(local => local.Id));
            }
        }

        return setup;
    }

    /// <summary>
    /// 这条臂装的 usage 槽说的整个实例（方法实参不止一个的：<c>Image.SetProperty&lt;Texture, Sprite, VectorImage&gt;</c>），且得是同一个方法。
    /// 只有一个方法实参的走 <see cref="InstanceInArm"/>。
    /// </summary>
    private static MethodKey? UsageInArm(List<SemanticStatement> line, int chooser, string name) =>
        LastAssignment(line, chooser) is { } assigned
        && ((SemanticStatement.Assign)line[assigned]).Value is SemanticExpression.RuntimeIntrinsic { UsageMethod: { IsConstructed: true } instance } usage
        && usage.Name.StartsWith("metadata.method:", StringComparison.Ordinal)
        && SharedGenericUseFolding.MethodDefinitionName(instance.Name) == name
            ? instance
            : null;

    /// <summary>
    /// 调用写成 usage 说的那个实例：方法实参照抄，泛型类上的方法连声明类型的实参一起。形参 / 返回类型里还开着的（类型形参、共享占位）
    /// 按 metadata 给这个实例代换出来的闭合类型换掉——实参寄存器按共享签名早已排好，换的只是 C# 层的类型。
    /// </summary>
    private static SemanticExpression.Call WithUsageInstance(SemanticExpression.Call call, MethodKey instance, IMethodReturnTypeLookup? signatures)
    {
        if (call.Method is not { } method)
        {
            return call;
        }

        var closed = method with
        {
            Name = SharedGenericUseFolding.StripSharedSuffix(method.Name),
            GenericArguments = instance.GenericArguments,
            DeclaringType = instance.DeclaringType.IsConstructed ? instance.DeclaringType : method.DeclaringType
        };
        var parameters = call.ParameterTypes;
        if (signatures?.MethodParameterTypes(closed) is { } exact
            && !parameters.IsDefaultOrEmpty
            && exact.Length == parameters.Length)
        {
            parameters = [.. parameters.Select((declared, index) =>
                SharedGenericUseFolding.MayHoldSharedArgument(declared) && !SharedGenericUseFolding.MayHoldSharedArgument(exact[index]) ? exact[index] : declared)];
        }

        var type = SharedGenericUseFolding.IsOpenType(call.Type) && signatures?.MethodReturnType(closed) is { } returned && !SharedGenericUseFolding.IsOpenType(returned)
            ? returned
            : call.Type;
        return call with
        {
            Method = closed,
            DisplayName = SharedGenericUseFolding.StripSharedSuffix(call.DisplayName),
            ParameterTypes = parameters,
            Type = type
        };
    }

    private static SemanticStatement Replace(SemanticStatement statement, SemanticExpression.Call call) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with { Value = call },
            SemanticStatement.Expression expression => expression with { Value = call },
            SemanticStatement.Return returned => returned with { Value = call },
            var other => other
        };

    /// <summary>这条臂装的 usage 槽说的实例（usage 的那一个方法实参，见 <see cref="SharedGenericUseFolding.UsageInstantiationArgument"/>），且得是同一个方法。</summary>
    private static TypeKey? InstanceInArm(List<SemanticStatement> line, int chooser, string name) =>
        LastAssignment(line, chooser) is { } assigned
        && ((SemanticStatement.Assign)line[assigned]).Value is SemanticExpression.RuntimeIntrinsic usage
        && usage.Name.StartsWith("metadata.method:", StringComparison.Ordinal)
        && usage.Name.Contains("::" + name + "`", StringComparison.Ordinal)
            ? SharedGenericUseFolding.UsageInstantiationArgument(usage)
            : null;

    private static SunkCallSplittingResult ApplyCore(SemanticMethod method, out List<(List<int> Chain, List<int> Uppers)> duplications)
    {
        duplications = [];
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var assignmentCounts = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.Count());
        // 各次赋值都是同一个常量 / 元数据常量的局部（每条臂都 `x0 = typeof(int)`）：汇合处读到的就是它，不是要按臂分开的 φ。
        var uniform = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => group.Count() >= 2
                && group.First().Value is var value
                && (value is SemanticExpression.Constant || IsMetadataConstant(value))
                && group.All(assign => SemanticDefinitions.StructurallyEqual(assign.Value, value)))
            .Select(group => group.Key)
            .ToHashSet();
        var definitions = SemanticDefinitions.Collect(method);
        var reaching = new ReachingValues(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var split = 0;
        foreach (var join in method.Blocks)
        {
            // 只有一个前驱也试：那个前驱常是几条臂汇过来的空跳板（`B100: goto B101`），下面按纯拷贝段往上展开到各臂。
            if (join.Statements.IsDefaultOrEmpty
                || !predecessors.TryGetValue(join.Id, out var arms)
                || arms.Count == 0
                || arms.Distinct().Count() != arms.Count
                || arms.Any(arm => arm == join.Id || rewritten.ContainsKey(arm)))
            {
                if (Tracing && !join.Statements.IsDefaultOrEmpty && IndirectCall(join.Statements[0]) is not null)
                {
                    Trace(join.Id, $"前驱 [{string.Join(",", predecessors.GetValueOrDefault(join.Id) ?? [])}] 不成几条互不相同的臂");
                }

                continue;
            }

            var first = join.Statements[0];
            // 第二个实参：这条臂的直线段从哪一块开始（臂里没赋值的局部按那一块入口上的到达定义看）。
            // 实参：臂的直线段连同往上展开时代进来的下游语句、其中属于臂自己的前几句（调用放在它们之后、下游之前）、段首块。
            Func<List<SemanticStatement>, int, int, SemanticStatement?> armCall;
            if (IndirectCall(first) is { Arguments: [.., SemanticExpression.Local target] } call
                && assignmentCounts.GetValueOrDefault(target.Id) >= 2)
            {
                armCall = (line, own, _) => ArmCall(first, call, line, own);
            }
            else if (first is SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: ".ctor", Receiver: SemanticExpression.Local constructed } constructor }
                && assignmentCounts.GetValueOrDefault(constructed.Id) >= 2)
            {
                armCall = (line, _, _) => ArmConstructorCall(first, constructor, line, definitions);
            }
            else if (DirectCall(first) is { } direct
                && AddressOperands(direct, assignmentCounts) is { Count: > 0 } addresses)
            {
                armCall = (line, _, _) => ArmDirectCall(first, direct, addresses, line, definitions);
            }
            else if (BoxCall(first) is { } box
                && BoxPhiOperands(box, assignmentCounts, uniform, definitions) is { Count: > 0 } boxed)
            {
                armCall = (line, _, head) => ArmBoxCall(first, box, boxed, uniform, line, definitions, reaching, head);
            }
            else
            {
                if (IndirectCall(first) is not null)
                {
                    Trace(join.Id, "目标不是多次赋值的局部");
                }

                continue;
            }

            var copies = new Dictionary<int, SemanticBlock>();
            var pending = new Queue<(int Arm, int Next, List<SemanticStatement> Downstream, int Depth)>(arms.Select(arm => (arm, join.Id, new List<SemanticStatement>(), 0)));
            var failed = false;
            while (pending.TryDequeue(out var item))
            {
                if (!blocks.TryGetValue(item.Arm, out var arm)
                    || arm.Statements.IsDefaultOrEmpty
                    || arm.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var next }
                    || next != item.Next
                    || copies.ContainsKey(item.Arm)
                    || rewritten.ContainsKey(item.Arm)
                    // 调用可能抛异常：挪进臂里之后落到的处理块得和原来一样。
                    || !Handlers(arm).SequenceEqual(Handlers(join)))
                {
                    Trace(join.Id, $"臂 B{item.Arm} 不是只跳到 B{item.Next} 的块，或已拆过 / 处理器不同");
                    failed = true;
                    break;
                }

                var chain = StraightChain(arm, join.Id, blocks, predecessors);
                var line = chain.SelectMany(block => block.Statements.Take(block.Statements.Length - 1)).ToList();
                if (armCall(line.Concat(item.Downstream).ToList(), line.Count, chain[0].Id) is { } moved
                    && EvaluableBefore(moved, item.Downstream))
                {
                    // 尾调用（`return call.indirect(…)`，`br x2`）挪过去就是这条臂的返回，替掉臂末的跳转；汇合块随之没人跳到。
                    copies[item.Arm] = new SemanticBlock(
                        arm.Id,
                        moved is SemanticStatement.Return
                            ? arm.Statements.SetItem(arm.Statements.Length - 1, moved)
                            : arm.Statements.Insert(arm.Statements.Length - 1, moved),
                        arm.ExceptionSuccessors);
                    continue;
                }

                // 这条臂往上一路只有寄存器拷贝（φ 落边的 `x1 = x0`）、不碰内存的寄存器运算（实参的地址 `x1 = sp + 16`）和跳转，
                // 给目标赋值的在更上面：clang 分几层合并了尾巴（JsonWriter.WriteTokenAsync 的十来个 case 先汇进 φ 拷贝块、再经一串空跳板到同一次 `br`）。
                // 展开到那块的各个前驱，路上的这几句作为下游语句代进实参；调用放在前驱末尾，比它们早执行，副作用的先后不变。
                var top = chain[0];
                if (item.Depth >= 4
                    || !line.All(IsPureStep)
                    || !predecessors.TryGetValue(top.Id, out var above)
                    || above.Count < 2
                    || above.Distinct().Count() != above.Count
                    || above.Contains(join.Id)
                    || copies.Count + pending.Count + above.Count > 48)
                {
                    Trace(join.Id, $"臂 B{item.Arm}（段首 B{top.Id}，深 {item.Depth}）这里认不出调用、也不能再往上展开");
                    // 段里有写内存 / 调用挡着往上展开，段顶有几个互不相同、都只无条件或按条件跳进来的前驱：请求按前驱抄这一段（下一轮再拆）。
                    if (item.Depth < 4
                        && !line.All(IsPureStep)
                        && predecessors.TryGetValue(top.Id, out var uppers)
                        && uppers.Count >= 2
                        && uppers.Distinct().Count() == uppers.Count
                        && !uppers.Contains(join.Id)
                        && uppers.All(upper => upper != top.Id && blocks.TryGetValue(upper, out var upperBlock)
                            && upperBlock.Statements is [.., SemanticStatement.Branch or SemanticStatement.ConditionalBranch]
                            && Handlers(upperBlock).SequenceEqual(Handlers(top)))
                        && uppers.Count * chain.Count <= 16)
                    {
                        duplications.Add(([.. chain.Select(block => block.Id)], [.. uppers]));
                    }

                    failed = true;
                    break;
                }

                foreach (var upper in above)
                {
                    pending.Enqueue((upper, top.Id, [.. line, .. item.Downstream], item.Depth + 1));
                }
            }

            if (failed || copies.Count == 0)
            {
                continue;
            }

            foreach (var (armId, copy) in copies)
            {
                rewritten[armId] = copy;
            }

            if (first is not SemanticStatement.Return)
            {
                rewritten[join.Id] = new SemanticBlock(join.Id, join.Statements.RemoveAt(0), join.ExceptionSuccessors);
            }

            split++;
        }

        return split == 0
            ? new SunkCallSplittingResult(method, 0)
            : new SunkCallSplittingResult(SemanticReachability.KeepReachable(method, rewritten), split);
    }

    /// <summary>
    /// 走到这条臂的直线段：从直接前驱往上，只要上一块唯一、无条件跳过来（φ 拷贝的边块常是空的 goto）就接上，
    /// 返回整段的语句（不含各块的跳转）。
    /// </summary>
    private static List<SemanticStatement> StraightLine(
        SemanticBlock arm,
        int join,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors) =>
        StraightChain(arm, join, blocks, predecessors).SelectMany(block => block.Statements.Take(block.Statements.Length - 1)).ToList();

    /// <summary>纯寄存器拷贝：局部 = 局部 / 形参 / 常量（含元数据常量：<c>typeof(T)</c> 的 usage 读）。挪到它前面求值不改变任何副作用。</summary>
    private static bool IsPureCopy(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local,
            Value: SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
        }
        || statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } && IsMetadataConstant(value);

    /// <summary>纯拷贝，或只在寄存器之间算的一句（加减、移位、转换，不读写内存、不调用）。</summary>
    private static bool IsPureStep(SemanticStatement statement) =>
        IsPureCopy(statement)
        || statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } && PhiAddressLoadSplitting.Pure(value);

    /// <summary>
    /// 一颗局部在各块入口上的到达定义：可能走到这里的那些赋值各自赋的值；null 是「有一条路上还没赋过」。
    /// 按可能到达算（间接分支当成哪儿都到得了），所以「到达的全是同一个常量」是可以信的。
    /// </summary>
    private sealed class ReachingValues(SemanticMethod method)
    {
        private readonly Dictionary<int, int[]> _successors = SemanticReachability.LivenessSuccessors(method.Blocks);
        private readonly Dictionary<int, Dictionary<int, HashSet<SemanticExpression?>>> _solved = [];

        public IReadOnlyCollection<SemanticExpression?> AtEntry(int local, int block)
        {
            if (!_solved.TryGetValue(local, out var entries))
            {
                entries = Solve(local);
                _solved[local] = entries;
            }

            return entries.TryGetValue(block, out var reaching) ? reaching : [];
        }

        private Dictionary<int, HashSet<SemanticExpression?>> Solve(int local)
        {
            var last = new Dictionary<int, SemanticExpression>();
            foreach (var block in method.Blocks)
            {
                for (var index = block.Statements.Length - 1; index >= 0; index--)
                {
                    if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var value }
                        && assigned == local)
                    {
                        last[block.Id] = value;
                        break;
                    }
                }
            }

            var entries = method.Blocks.ToDictionary(block => block.Id, _ => new HashSet<SemanticExpression?>(ReferenceEqualityComparer.Instance));
            if (entries.TryGetValue(method.EntryBlockId, out var start))
            {
                start.Add(null);
            }

            var pending = new Queue<int>(entries.Keys);
            var queued = new HashSet<int>(entries.Keys);
            while (pending.TryDequeue(out var id))
            {
                queued.Remove(id);
                SemanticExpression?[] leaving = last.TryGetValue(id, out var written) ? [written] : [.. entries[id]];
                foreach (var successor in _successors.GetValueOrDefault(id) ?? [])
                {
                    if (!entries.TryGetValue(successor, out var into))
                    {
                        continue;
                    }

                    var grew = false;
                    foreach (var value in leaving)
                    {
                        grew |= into.Add(value);
                    }

                    if (grew && queued.Add(successor))
                    {
                        pending.Enqueue(successor);
                    }
                }
            }

            return entries;
        }
    }

    /// <summary>元数据常量：<c>metadata.type:T(…)</c> 这类 usage 读，实参只是 usage 槽的地址（常量 / 装着它的寄存器）。</summary>
    private static bool IsMetadataConstant(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: var name } metadata
        && name.StartsWith("metadata.", StringComparison.Ordinal)
        && metadata.Arguments.All(argument => argument is SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter
            || IsMetadataConstant(argument));

    /// <summary>
    /// 挪过去的调用放在臂末，比下游路上那些拷贝早执行：它读到的局部不能在下游被改写（代进来的就是那次拷贝的源，
    /// 下游先改写了源再拷贝就不是同一个值）。
    /// </summary>
    private static bool EvaluableBefore(SemanticStatement moved, List<SemanticStatement> downstream)
    {
        if (downstream.Count == 0)
        {
            return true;
        }

        var read = SemanticExpressionWalk.Roots(moved).SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        return !downstream.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } }
            && read.Contains(written));
    }

    private static List<SemanticBlock> StraightChain(
        SemanticBlock arm,
        int join,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var chain = new List<SemanticBlock> { arm };
        while (chain.Count < 4
            && predecessors.TryGetValue(chain[0].Id, out var above)
            && above.Count == 1
            && above[0] != join
            && chain.All(block => block.Id != above[0])
            && blocks.TryGetValue(above[0], out var upper)
            && upper.Statements is [.., SemanticStatement.Branch { TargetBlock: var target }]
            && target == chain[0].Id)
        {
            chain.Insert(0, upper);
        }

        return chain;
    }

    private static readonly bool Tracing = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SUNKCALL") == "1";

    private static void Trace(int join, string message)
    {
        if (Tracing)
        {
            Console.Error.WriteLine($"[sunkcall] B{join}: {message}");
        }
    }

    private static SemanticExpression.RuntimeIntrinsic? IndirectCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } call } => call,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } call } => call,
            // 尾调用：两臂各取 vtable 槽、汇合后 `br` 一次（I2Utils.GetCaptureMatch 的 `return group.ToString()` / `return match.ToString()`）。
            SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" } call } => call,
            _ => null
        };

    private static SemanticExpression.Call? DirectCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call call } => call,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Call call } => call,
            _ => null
        };

    private static ImmutableArray<int> Handlers(SemanticBlock block) =>
        block.ExceptionSuccessors.IsDefault ? [] : block.ExceptionSuccessors;

    /// <summary>
    /// 同一类下沉的直接调用：<c>if (c) { V_0 = a + 1; s = V_0.ToString(); } else s = b.f.ToString();</c> 两次
    /// <c>Int32_ToString(&amp;x)</c> 沉成一次，this 是 φ(<c>&amp;V_0</c>, <c>&amp;b.f</c>)。C# 写不出按地址的 φ，
    /// 拆回各臂各传各的地址，栈上那格才收得成局部、字段那格才收得成字段。这里记下按地址传的操作数里是 φ 的那些：
    /// 值类型实例方法的 this，以及声明为 ref / out 的实参。
    /// </summary>
    private static List<int> AddressOperands(SemanticExpression.Call call, IReadOnlyDictionary<int, int> assignmentCounts)
    {
        var result = new List<int>();
        if (call.Receiver is SemanticExpression.Local receiver && assignmentCounts.GetValueOrDefault(receiver.Id) >= 2)
        {
            result.Add(receiver.Id);
        }

        for (var index = 0; !call.ParameterTypes.IsDefault && index < Math.Min(call.Arguments.Length, call.ParameterTypes.Length); index++)
        {
            if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef
                && call.Arguments[index] is SemanticExpression.Local argument
                && assignmentCounts.GetValueOrDefault(argument.Id) >= 2)
            {
                result.Add(argument.Id);
            }
        }

        return result;
    }

    /// <summary>
    /// 这条臂上的那次直接调用：按地址传的 φ 局部换成臂内最后一次赋给它的地址。地址是不读内存的算式
    /// （对象 / 栈上的「基址 + 常量」、数组元素），之后到块尾的写改不了它（栈上那格往往正是在这之后写进去的）；
    /// 算式里读的局部之后不能再赋值。每个都得在这条臂里赋过值、赋的都得是地址，否则整次不拆。
    /// </summary>
    private static SemanticStatement? ArmDirectCall(
        SemanticStatement original,
        SemanticExpression.Call call,
        List<int> addresses,
        List<SemanticStatement> arm,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var id in addresses.Distinct())
        {
            if (LastAssignment(arm, id) is not { } at)
            {
                return null;
            }

            var value = ((SemanticStatement.Assign)arm[at]).Value;
            var read = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(item => item.Id).ToHashSet();
            if (!IsAddress(value, definitions)
                || arm.Skip(at + 1).Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var reassigned } }
                    && read.Contains(reassigned)))
            {
                return null;
            }

            values[id] = value;
        }

        SemanticExpression Swap(SemanticExpression operand) =>
            operand is SemanticExpression.Local local && values.TryGetValue(local.Id, out var value) ? value : operand;
        var moved = call with
        {
            Receiver = call.Receiver is null ? null : Swap(call.Receiver),
            Arguments = [.. call.Arguments.Select((argument, index) =>
                !call.ParameterTypes.IsDefault && index < call.ParameterTypes.Length && call.ParameterTypes[index] is TypeConstraint.ManagedByRef
                    ? Swap(argument)
                    : argument)]
        };
        return original switch
        {
            SemanticStatement.Assign assign => assign with { Value = moved },
            SemanticStatement.Expression expression => expression with { Value = moved },
            _ => null
        };
    }

    /// <summary>
    /// 下沉的构造调用：各臂各自分配（<c>x = object_new(T)</c>），汇合后对 φ 出来的对象调一次构造——clang 把两个 case 的
    /// <c>new SchemaScope(JTokenType.Object, list)</c> / <c>new SchemaScope(JTokenType.Array, list)</c> 合成一次调用，类型实参是 φ 出来的常量。
    /// 挪回各臂，每臂就是「分配 + 构造」，分配折叠才认得出 <c>new T(args)</c>。这条臂里接收者（顺着 φ 拷贝）最后一次赋的得是分配；
    /// 臂末到汇合之间的 φ 拷贝 / 常量（还没执行）代进操作数。
    /// </summary>
    private static SemanticStatement? ArmConstructorCall(
        SemanticStatement original,
        SemanticExpression.Call call,
        List<SemanticStatement> line,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var local in SemanticExpressionWalk.All(call).OfType<SemanticExpression.Local>().Select(item => item.Id).Distinct())
        {
            if (LastAssignment(line, local) is not { } at)
            {
                continue;
            }

            var value = ((SemanticStatement.Assign)line[at]).Value;
            if (value is not (SemanticExpression.Constant or SemanticExpression.Local))
            {
                // 各臂各自算出来的值（`ToList(objectSchemas)` / `ToList(arraySchemas)`、读出来的字段 `Global.Def.SmallBoxCost`）留在臂里。
                // 各臂各有一次分配就是源码里各写了一次 new（只构造一次的话分配在汇合之后）：臂里的实参是原样读的变量也照拆，
                // 不拆的话两处分配合成一句 `new T(φ, φ)`，分配之后那次判空（clang 把它的落点并到了别的块上）也跟着留下来。
                continue;
            }

            // 拷贝的来源在拷贝之后又被赋值的，代进去读到的就不是那一颗了。
            if (value is SemanticExpression.Local source && line.Skip(at + 1).Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var reassigned } } && reassigned == source.Id))
            {
                return null;
            }

            values[local] = value;
        }

        SemanticExpression Swap(SemanticExpression operand) =>
            SemanticExpressionMap.Map(operand, node => node is SemanticExpression.Local local && values.TryGetValue(local.Id, out var value) ? value : node);
        if (Tracing)
        {
            var swapped = Swap(call.Receiver!);
            Console.Error.WriteLine($"[sunkcall]   构造：接收者 {SemanticDump.Expression(call.Receiver!)} → {SemanticDump.Expression(swapped)}，臂里 [{string.Join(" ; ", line.Select(SemanticDump.Statement))}]");
        }

        if (Swap(call.Receiver!) is not SemanticExpression.Local receiver
            || LastAssignment(line, receiver.Id) is not { } allocatedAt
            || ((SemanticStatement.Assign)line[allocatedAt]).Value is not SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "object_new", Operation: RuntimeOperation.ObjectNew })
        {
            return null;
        }

        return original is SemanticStatement.Expression expression
            ? expression with { Value = call with { Receiver = receiver, Arguments = [.. call.Arguments.Select(Swap)] } }
            : null;
    }

    /// <summary>
    /// 不读内存的地址：对象（引用 / byref / 指针类型的局部、形参）上带非零位移的内部地址、栈指针上的槽地址，或数组元素；
    /// 也可以是只赋值一次、赋的就是这种地址的局部（地址在分支之前算好，臂里只抄过来）。
    /// 对象本身（位移 0 是 klass）不算：那是引用类型接收者的 φ，不是按地址传。
    /// </summary>
    private static bool IsAddress(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions, int depth = 0)
    {
        // 栈指针本身：位移 0 的那一格（`mov x1, sp`）。
        if (value is SemanticExpression.Local { PreferredName: "sp" })
        {
            return true;
        }

        if (value is SemanticExpression.Local local)
        {
            return depth < 3
                && definitions.TryGetValue(local.Id, out var defined)
                && IsAddress(defined, definitions, depth + 1);
        }

        if (!PhiAddressLoadSplitting.Pure(value))
        {
            return false;
        }

        var (left, right) = value switch
        {
            SemanticExpression.Binary { Operator: "+" } binary => (binary.Left, binary.Right),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } => (first, second),
            _ => (null, null)
        };
        if (left is not null && right is not null
            && (right is SemanticExpression.Constant ? (left, right) : (right, left)) is (var basis, SemanticExpression.Constant offset)
            && basis is SemanticExpression.Local or SemanticExpression.Parameter)
        {
            return basis is SemanticExpression.Local { PreferredName: "sp" or "x29" }
                || basis.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer
                    && SemanticConstants.TryInt64(offset, out var displacement)
                    && displacement != 0;
        }

        return ArrayAddressing.TrySlot(value, 0, definitions, null, null, out _, out _, out _, out _);
    }

    /// <summary>
    /// 这条臂上的那次调用：实参里在臂内赋过值的局部换成臂内最后一次赋值——只换不读写内存、没有副作用的值（局部、常量、算术、地址运算、
    /// metadata 句柄），换过去读到的还是同一个值。读内存的式子抄过去就多读一次（同一块 VirtualInvokeData 里的 MethodInfo 读两遍，
    /// invoker 协议按「方法格就是取 invoker 的那颗局部」认不出），赋值之后臂里又写了内存或改了式子读的局部时也换不得：这几种留局部本身——
    /// 调用放在臂自己那几句（<paramref name="own"/>）之后，臂里赋的就是这次调用读到的；之后拆网每条臂各得一颗。
    /// 赋值在往上展开时代进来的下游语句里（调用排在它们前面）而又换不得时放弃。
    /// 目标必须在这条臂里赋过值——否则说不清这条臂调的是谁。
    /// </summary>
    private static SemanticStatement? ArmCall(
        SemanticStatement original,
        SemanticExpression.RuntimeIntrinsic call,
        List<SemanticStatement> arm,
        int own)
    {
        var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(call.Arguments.Length);
        for (var index = 0; index < call.Arguments.Length; index++)
        {
            var argument = call.Arguments[index];
            if (argument is SemanticExpression.Local local
                && LastAssignment(arm, local.Id) is { } at)
            {
                // 那次赋值本身有副作用（是一次调用）：那句还留在臂里，代进去就调了两遍——Newtonsoft DictionaryWrapper.Keys 的尾调用
                // `ToList(x0)` 挪进臂里时 x0 被换成了算出它的那次 `Cast(…)` 调用。局部在臂里已经赋好，一路直达挪过来的调用，读它就是那个值。
                if (WritesMemory(arm[at]))
                {
                    arguments.Add(argument);
                    continue;
                }

                var after = arm.Skip(at + 1).ToList();
                var value = ((SemanticStatement.Assign)arm[at]).Value;
                var read = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(item => item.Id).ToHashSet();
                // 赋值之后臂里还写了内存（FGS invoker 的 args 数组写在取方法指针之后、按值传的大结构体先抄进出参区）或改了式子读的局部：
                // 把式子代到臂末，读到的可能不是赋值那一刻的值。局部本身在臂里已经赋好、一路直达挪过来的调用，读它就是那个值——留局部。
                if (!Duplicable(value)
                    || after.Any(WritesMemory)
                    || after.Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var reassigned } }
                        && read.Contains(reassigned)))
                {
                    if (at >= own)
                    {
                        return null;
                    }

                    arguments.Add(argument);
                    continue;
                }

                arguments.Add(value);
                continue;
            }

            if (index == call.Arguments.Length - 1)
            {
                return null;
            }

            arguments.Add(argument);
        }

        var moved = call with { Arguments = arguments.MoveToImmutable() };
        return original switch
        {
            SemanticStatement.Assign assign => assign with { Value = moved },
            SemanticStatement.Expression expression => expression with { Value = moved },
            SemanticStatement.Return ret => ret with { Value = moved },
            _ => null
        };
    }

    /// <summary>
    /// 可以照抄到调用处的值：不读写内存、没有副作用（局部、形参、常量、算术、地址运算、metadata 句柄），以及已经在寄存器里的值的投影——
    /// 两寄存器 / q 寄存器值的某一格（<c>load.compound_part</c>、<c>load.register_lane</c>，名字带 load 但不访存，读的是那颗值）、
    /// 值类型局部的字段（局部是值，不是内存；对象的字段才是读内存）。JValue.WriteToAsync 的 decimal 两格要照抄成同一颗值的两格，
    /// 留成两颗局部的话按寄存器绑定认不出「两格是同一颗值的第 0、1 格」。
    /// </summary>
    private static bool Duplicable(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Unary unary => Duplicable(unary.Operand),
            SemanticExpression.Binary binary => Duplicable(binary.Left) && Duplicable(binary.Right),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.sub" or "ptr.subtract" or "arm64.add" } intrinsic => intrinsic.Arguments.All(Duplicable),
            SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane", Arguments: [var whole, ..] } lane =>
                whole is SemanticExpression.Local or SemanticExpression.Parameter && lane.Arguments.All(Duplicable),
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => Duplicable(receiver),
            _ => IsMetadataConstant(value)
        };

    private static SemanticExpression.RuntimeIntrinsic? BoxCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments.Length: >= 2 } call } => call,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments.Length: >= 2 } call } => call,
            _ => null
        };

    /// <summary>
    /// 同一类下沉的装箱：几条臂各把值写进自己的栈格（或同一格写不同类型的值），clang 把各臂的 <c>il2cpp_codegen_box(klass, &amp;v)</c>
    /// 沉成一次，类和值的地址成了 φ（Newtonsoft JValueDynamicProxy.TryBinaryOperation 六个 case 的 <c>result = cmp op 0</c>；
    /// TinyJson ParseValue 的 <c>return result</c>（decimal）与 catch 里的 <c>return 0</c> 共用一格、一次装箱）。
    /// 按地址的 φ 认不出是哪一格，装箱折不成值；类是 φ 时连装的是什么都说不清。这里记下类（实参 0）和值的地址（实参 1）里是 φ 的那些。
    /// </summary>
    /// <summary>
    /// 装箱的类 / 地址实参里各条臂给的值真不一样的那几个（多次赋值的局部）。各臂赋的都是同一个常量的不算：拆开换不来什么，
    /// 反而让每条臂各读一次复用过的栈格，那一格按别处的用法定了型（trench Yodo1U3dNativeAdView：`c ? 0 : n` 的 0 成了
    /// `(int)default(Yodo1U3dNativeAdPosition)`）。
    /// </summary>
    private static List<int> BoxPhiOperands(
        SemanticExpression.RuntimeIntrinsic box,
        IReadOnlyDictionary<int, int> assignmentCounts,
        IReadOnlySet<int> uniform,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        [.. new[] { 0, 1 }.Where(index => box.Arguments[index] is SemanticExpression.Local
            && CopiedFrom(box.Arguments[index], definitions) is SemanticExpression.Local local
            && assignmentCounts.GetValueOrDefault(local.Id) >= 2
            && !uniform.Contains(local.Id))];

    /// <summary>只赋值一次、赋的是另一颗局部的拷贝链往上走到头（`mov x0, x8` 的 x8 才是那个 φ）。</summary>
    private static SemanticExpression CopiedFrom(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var depth = 0; depth < 4 && value is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined) && defined is SemanticExpression.Local; depth++)
        {
            value = defined;
        }

        return value;
    }

    /// <summary>
    /// 这条臂上的那次装箱：φ 的类换成臂内最后一次赋给它的元数据常量，φ 的地址换成臂内最后一次赋给它的地址（同 <see cref="ArmDirectCall"/>）。
    /// 每个 φ 实参都得在这条臂里赋过值、赋的是这两种不读内存的值，否则整次不拆。
    /// </summary>
    /// <param name="uniform">
    /// 各次赋值都是同一个常量的局部。它们不带头拆（见 <see cref="BoxPhiOperands"/>），但赋值落在这条臂的直线段上时同样代成那个常量：
    /// 装箱挪到臂末，可能比那次赋值早——几条臂先汇进一块 <c>x0 = typeof(bool)</c> 再到装箱（Newtonsoft JValueDynamicProxy.TryBinaryOperation），
    /// 留着局部就读到了还没赋的值，这条臂拆不开。
    /// </param>
    private static SemanticStatement? ArmBoxCall(
        SemanticStatement original,
        SemanticExpression.RuntimeIntrinsic box,
        List<int> operands,
        IReadOnlySet<int> uniform,
        List<SemanticStatement> arm,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ReachingValues reaching,
        int head)
    {
        var arguments = box.Arguments.ToBuilder();
        foreach (var index in new[] { 0, 1 }.Where(index => !operands.Contains(index)))
        {
            if (box.Arguments[index] is SemanticExpression.Local { Id: var id } && uniform.Contains(id) && LastAssignment(arm, id) is { } assigned)
            {
                arguments[index] = ((SemanticStatement.Assign)arm[assigned]).Value;
            }
        }

        foreach (var index in operands)
        {
            var local = (SemanticExpression.Local)box.Arguments[index];
            if (index == 0)
            {
                if (ClassInArm(local, arm, arm.Count, reaching, head, 0) is not { } klass)
                {
                    return null;
                }

                arguments[index] = klass;
                continue;
            }

            if (LastAssignment(arm, local.Id) is not { } at)
            {
                return null;
            }

            var value = ((SemanticStatement.Assign)arm[at]).Value;
            var read = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(item => item.Id).ToHashSet();
            if (!IsAddress(value, definitions)
                || arm.Skip(at + 1).Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var reassigned } }
                    && read.Contains(reassigned)))
            {
                return null;
            }

            arguments[index] = value;
        }

        var moved = box with { Arguments = arguments.ToImmutable() };
        return original switch
        {
            SemanticStatement.Assign assign => assign with { Value = moved },
            SemanticStatement.Expression expression => expression with { Value = moved },
            _ => null
        };
    }

    /// <summary>
    /// 这条臂上装的是哪个类：臂里最后一次赋给它的元数据常量；赋的是另一颗局部的拷贝（<c>mov x0, x8</c>）就接着找那一颗；
    /// 臂里没赋过的，看臂的入口上到达的各个定义——全是同一个类的元数据常量时就是它（上面几条臂各自 <c>ldr x8, [TypeInfo 槽]</c> 再汇进来，
    /// 汇过来的几条装的是同一个类）。说不清为 null。
    /// </summary>
    private static SemanticExpression? ClassInArm(
        SemanticExpression.Local local,
        List<SemanticStatement> arm,
        int before,
        ReachingValues reaching,
        int head,
        int depth)
    {
        if (depth > 6)
        {
            return null;
        }

        for (var index = before - 1; index >= 0; index--)
        {
            if (arm[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var value }
                || assigned != local.Id)
            {
                continue;
            }

            if (value is SemanticExpression.Local copied)
            {
                return ClassInArm(copied, arm, index, reaching, head, depth + 1);
            }

            if (!IsMetadataConstant(value))
            {
                return null;
            }

            // usage 槽的地址只是这次读的来历；装着它的寄存器后来改写过的话不带着它（类由名字说）。
            var read = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(item => item.Id).ToHashSet();
            return arm.Skip(index + 1).Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var reassigned } } && read.Contains(reassigned))
                ? Detached(value)
                : value;
        }

        SemanticExpression.RuntimeIntrinsic? agreed = null;
        foreach (var definition in reaching.AtEntry(local.Id, head))
        {
            if (definition is not SemanticExpression.RuntimeIntrinsic constant
                || !IsMetadataConstant(constant)
                || agreed is not null && agreed.Name != constant.Name)
            {
                return null;
            }

            agreed ??= constant;
        }

        return agreed is null ? null : Detached(agreed);
    }

    /// <summary>元数据常量不带 usage 槽的地址：名字已经说了是哪个类型 / 方法，各条来路上装地址的寄存器不是同一个。</summary>
    private static SemanticExpression Detached(SemanticExpression constant) =>
        constant is SemanticExpression.RuntimeIntrinsic metadata ? metadata with { Arguments = [] } : constant;

    private static int? LastAssignment(List<SemanticStatement> statements, int local)
    {
        for (var index = statements.Count - 1; index >= 0; index--)
        {
            if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } }
                && assigned == local)
            {
                return index;
            }
        }

        return null;
    }

    private static bool WritesMemory(SemanticStatement statement) =>
        statement is SemanticStatement.StoreIntrinsic or SemanticStatement.Throw
        || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local }
        || SemanticExpressionWalk.All(statement).Any(item =>
            item is SemanticExpression.Call or SemanticExpression.NewObject
            || item is SemanticExpression.RuntimeIntrinsic { Name: var name }
                && (name.StartsWith("call.", StringComparison.Ordinal)
                    || name.StartsWith("store.", StringComparison.Ordinal)
                    || name.StartsWith("il2cpp.", StringComparison.Ordinal)));
}
