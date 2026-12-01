using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 引擎一的运行时区域：metadata usage <b>槽地址</b>上的零偏移读就是槽里的值。
///
/// clang 把 <c>&amp;TypeInfo_var</c> 提到循环外放进 callee-saved 寄存器后，每次用都是 <c>ldr xN, [x24]</c>。
/// 降层对 <c>adrp+add</c>（槽地址）和 <c>adrp+ldr</c>（槽值）发的是同名 intrinsic，
/// 只有 <see cref="SemanticExpression.RuntimeIntrinsic.IsSlotAddress"/> 区分。这里把
/// <c>load(槽地址, 0)</c> 收成值形，之后 <c>load(load(klass, static_fields), off)</c> 那条
/// 静态字段链就和直接 <c>adrp+ldr</c> 的写法完全一样，与 Unity 版本、寄存器分配都无关。
/// 槽地址本身（传给 <c>il2cpp_codegen_initialize_runtime_metadata</c> 的那个）不动。
///
/// 两个槽地址先选一个再读（InstCombine 把 <c>select(c, load a, load b)</c> 收成 <c>load(select(c, a, b))</c>）：
/// colordots DotDef.MoveBack 的 <c>CheckEnd = destinationReached ? (() =&gt; …) : (() =&gt; …)</c> 编成
/// <c>new Func(dc, load(select(c, &amp;usage[b__1], &amp;usage[b__0])))</c>，方法实参成了一次认不出的访存。
/// usage 槽是映像里的数据，读它不会抛、也不受别处写的影响，读分配进两臂各成值形不改语义。
/// </summary>
public static class MetadataSlotDerefFolding
{
    public static AccessPathFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var slots = CollectSlotLocals(method, out var rejected);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ACCESS") == "1")
        {
            var direct = method.Blocks.SelectMany(block => block.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .Count(item => item is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: true });
            Console.Error.WriteLine(
                $"[slot] {method.Method}\tslotExprs={direct}\tslotLocals={slots.Count}\trejected={rejected}");
        }

        var choices = CollectSlotChoices(method, slots);
        var merged = CollectMergedSlotLocals(method, slots);
        var folded = 0;
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement =>
            {
                // 各条来路给同一个局部赋不同的槽地址、汇合后只零偏移读它：赋值改成槽值，读就是这个局部。
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.RuntimeIntrinsic { IsSlotAddress: true } address
                    } assign
                    && merged.Contains(target.Id))
                {
                    folded++;
                    return assign with { Value = address with { IsSlotAddress = false } };
                }

                return SemanticExpressionRewrite.Statement(
                    statement,
                    expression => expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                        && IsZeroOffsetRead(load)
                        && load.Arguments[0] is SemanticExpression.Local read
                        && merged.Contains(read.Id)
                            ? read
                            : Deref(expression, slots, choices, ref folded));
            })]
        }).ToList();
        return folded == 0
            ? new AccessPathFoldingResult(method, 0)
            : new AccessPathFoldingResult(AccessPathFolding.WithBlocks(method, blocks), folded);
    }

    /// <summary>
    /// 槽地址局部：每一次赋值要么是同一个槽地址 intrinsic，要么是另一个同槽的槽地址局部
    /// （降层刚结束时循环里的 φ 拷贝都是局部抄局部）。乐观不动点：先把只由这两种值写的局部都当候选，
    /// 再反复剔除抄了非候选、或两路槽不一致的，直到稳定。纯环（从没见过槽）不算。
    /// </summary>
    private static Dictionary<int, SemanticExpression.RuntimeIntrinsic> CollectSlotLocals(
        SemanticMethod method,
        out int rejected)
    {
        var values = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                if (!values.TryGetValue(local.Id, out var list))
                {
                    values[local.Id] = list = [];
                }

                list.Add(assign.Value);
            }
        }

        var candidates = values
            .Where(entry => entry.Value.All(value =>
                value is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: true } or SemanticExpression.Local))
            .Select(entry => entry.Key)
            .ToHashSet();
        rejected = values.Count - candidates.Count;
        var slotOf = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var id in candidates.ToList())
            {
                SemanticExpression.RuntimeIntrinsic? slot = null;
                var consistent = true;
                foreach (var value in values[id])
                {
                    SemanticExpression.RuntimeIntrinsic? source = value switch
                    {
                        SemanticExpression.RuntimeIntrinsic direct => direct,
                        SemanticExpression.Local copied when candidates.Contains(copied.Id) =>
                            slotOf.GetValueOrDefault(copied.Id),
                        _ => null
                    };
                    if (value is SemanticExpression.Local other && !candidates.Contains(other.Id))
                    {
                        consistent = false;
                        break;
                    }

                    if (source is null)
                    {
                        continue;
                    }

                    if (slot is null)
                    {
                        slot = source;
                    }
                    else if (!SameSlot(slot, source))
                    {
                        consistent = false;
                        break;
                    }
                }

                if (!consistent)
                {
                    candidates.Remove(id);
                    slotOf.Remove(id);
                    rejected++;
                    changed = true;
                }
                else if (slot is not null && !slotOf.ContainsKey(id))
                {
                    slotOf[id] = slot;
                    changed = true;
                }
            }
        }

        return slotOf;
    }

    /// <summary>
    /// 每次赋值都是一个槽地址、但各次的槽不同（各条来路各选一个方法：sa JoinGameWindow.OnWindowGUIAfterContent 三个分支给同一寄存器装
    /// <c>&amp;usage[Disconnect]</c> / <c>&amp;usage[b__18_2]</c> / …，汇合后 <c>ldr x2, [x8]</c> 再构造委托），而所有使用都是零偏移读的局部。
    /// usage 槽是映像里的数据，读它不会抛、也不受别处写影响：把每次赋值换成那个槽的值、读换成局部本身，语义不变；
    /// 之后结构化把汇合尾巴复制回各分支时，委托实参就是方法本身，而不是一次认不出的访存。
    /// </summary>
    private static HashSet<int> CollectMergedSlotLocals(
        SemanticMethod method,
        Dictionary<int, SemanticExpression.RuntimeIntrinsic> slots)
    {
        var assignedSlots = new Dictionary<int, bool>();
        var occurrences = new Dictionary<int, int>();
        var reads = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            SemanticExpression.Local? written = null;
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                written = target;
                assignedSlots[target.Id] = assignedSlots.GetValueOrDefault(target.Id, true)
                    && assign.Value is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: true };
            }

            foreach (var expression in SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All))
            {
                if (expression is SemanticExpression.Local local && !ReferenceEquals(local, written))
                {
                    occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
                }

                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                    && IsZeroOffsetRead(load)
                    && load.Arguments[0] is SemanticExpression.Local address)
                {
                    reads[address.Id] = reads.GetValueOrDefault(address.Id) + 1;
                }
            }
        }

        return assignedSlots
            .Where(entry => entry.Value
                && !slots.ContainsKey(entry.Key)
                && reads.GetValueOrDefault(entry.Key) > 0
                && reads[entry.Key] == occurrences.GetValueOrDefault(entry.Key))
            .Select(entry => entry.Key)
            .ToHashSet();
    }

    private static bool IsZeroOffsetRead(SemanticExpression.RuntimeIntrinsic load) =>
        load.Arguments.Length == 1
        || load.Arguments.Length == 2 && AccessPathFacts.TryInteger(load.Arguments[1], out var offset) && offset == 0;

    /// <summary>同一个 usage 槽：名字（含落地的类型 / 方法名）与静态类型都相同。</summary>
    private static bool SameSlot(SemanticExpression.RuntimeIntrinsic left, SemanticExpression.RuntimeIntrinsic right) =>
        left.Name == right.Name
        // TypeConstraint 是 record，相等会连 Evidence 一起比；每条指令的证据不同，只比类型键。
        && AccessPathFacts.SameType(TypeKeyOf(left.Type), TypeKeyOf(right.Type))
        && left.Arguments.Length == right.Arguments.Length
        && left.Arguments.Zip(right.Arguments).All(pair =>
            AccessPathFacts.TryInteger(pair.First, out var a)
            && AccessPathFacts.TryInteger(pair.Second, out var b)
            && a == b);

    private static Model.TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference reference => reference.Type,
        TypeConstraint.ManagedValue value => value.Type,
        _ => null
    };

    /// <summary>
    /// 只赋过一次、值是两个槽地址之间的选择 <c>ssa.select(c, a, b)</c> 的局部（a、b 是槽地址 intrinsic 或槽地址局部）。
    /// SSA 局部的条件在定义处与之后都是同一个值，读处照抄这次选择即可。
    /// </summary>
    private static Dictionary<int, SemanticExpression.RuntimeIntrinsic> CollectSlotChoices(
        SemanticMethod method,
        Dictionary<int, SemanticExpression.RuntimeIntrinsic> slots)
    {
        var assigned = new Dictionary<int, int>();
        var choices = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                assigned[local.Id] = assigned.GetValueOrDefault(local.Id) + 1;
                if (assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var first, var second] } choice
                    && Slot(first, slots) is not null
                    && Slot(second, slots) is not null)
                {
                    choices[local.Id] = choice;
                }
            }
        }

        foreach (var id in choices.Keys.Where(id => assigned[id] != 1).ToList())
        {
            choices.Remove(id);
        }

        return choices;
    }

    private static SemanticExpression.RuntimeIntrinsic? Slot(
        SemanticExpression address,
        Dictionary<int, SemanticExpression.RuntimeIntrinsic> slots) =>
        address switch
        {
            SemanticExpression.RuntimeIntrinsic { IsSlotAddress: true } direct => direct,
            SemanticExpression.Local local when slots.TryGetValue(local.Id, out var bound) => bound,
            _ => null
        };

    private static SemanticExpression Deref(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression.RuntimeIntrinsic> slots,
        Dictionary<int, SemanticExpression.RuntimeIntrinsic> choices,
        ref int folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
            || load.Arguments.Length is < 1 or > 2
            || (load.Arguments.Length == 2
                && !(AccessPathFacts.TryInteger(load.Arguments[1], out var offset) && offset == 0)))
        {
            return expression;
        }

        if (Slot(load.Arguments[0], slots) is { } slot)
        {
            folded++;
            return Value(slot, load);
        }

        if (load.Arguments[0] is SemanticExpression.Local chosen
            && choices.TryGetValue(chosen.Id, out var choice)
            && choice.Arguments is [var condition, var first, var second])
        {
            folded++;
            return choice with
            {
                Arguments = [condition, Value(Slot(first, slots)!, load), Value(Slot(second, slots)!, load)],
                Type = load.Type,
                Evidence = choice.Evidence.Union(load.Evidence)
            };
        }

        return expression;
    }

    /// <summary>槽地址与槽值共用 adrp 页 + 位移两个输入；保留它们，和直接 adrp+ldr 降出来的值形一模一样。</summary>
    private static SemanticExpression.RuntimeIntrinsic Value(SemanticExpression.RuntimeIntrinsic slot, SemanticExpression.RuntimeIntrinsic load) =>
        slot with
        {
            IsSlotAddress = false,
            Evidence = slot.Evidence.Union(load.Evidence)
        };
}
