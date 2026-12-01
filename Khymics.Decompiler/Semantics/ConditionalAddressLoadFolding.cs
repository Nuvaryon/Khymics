using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

public sealed record ConditionalAddressLoadFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// <c>ldr x0, [csel(c, &amp;a.f, &amp;b.g)]</c>：clang 把 <c>c ? a.f : b.g</c> 的两次读并成一次，先选地址再读。地址选出来以后既不是
/// 某个对象的字段也不是另一个，读法解不出。读搬进两臂：<c>load(c ? A : B)</c> → <c>c ? load(A) : load(B)</c>（C# 三元只求值
/// 选中的那一臂，与先选地址再读等价）。只在至少一臂是对象内部地址（基址是托管引用、偏移是非零常量）或栈帧地址时做；
/// 地址先算进一个局部（单次赋值）再读的也认，偏移位上的选择（<c>ldr x0, [x8, csel(#84, #80)]</c>）同样拆。
/// 帧地址进了 select 会被帧逐字节引擎当成「交出去」而整方法不动（<c>a ?? b</c> 的 Nullable 先抄到栈上再选地址读），
/// 所以这一趟也在那个引擎之前跑；拆完没人再用的选择赋值一并删掉。
/// </summary>
public static class ConditionalAddressLoadFolding
{
    /// <param name="frameOnly">
    /// 只拆至少一臂是栈帧地址的选择（帧逐字节引擎之前那一次）。对象内部地址 / 偏移位上的选择留给后面：
    /// 虚调用的 <c>if (c) A(); else B();</c> 会被编成「按条件选 vtable 槽地址再调一次」，派发折叠要看原形。
    /// </param>
    public static ConditionalAddressLoadFoldingResult Apply(SemanticMethod method, bool frameOnly = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = CollectUnifiedDefinitions(method);
        var folded = 0;
        var splitLocals = new HashSet<int>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var count = 0;
                var next = SemanticExpressionRewrite.Statement(statement, expression => Split(expression, definitions, splitLocals, frameOnly, ref count));
                folded += count;
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        var result = folded == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        result = SplitConditionalAddressUses(result, definitions, splitLocals, frameOnly, ref folded);

        if (folded == 0)
        {
            return new ConditionalAddressLoadFoldingResult(method, 0);
        }

        return new ConditionalAddressLoadFoldingResult(DropUnusedSelections(result, splitLocals), folded);
    }

    /// <summary>
    /// <c>str x0, [csel(c, &amp;a.f, &amp;b.g)]</c> 或 <c>csel(c, &amp;slotA, &amp;slotB)..ctor(v)</c>：
    /// clang 把 <c>if (c) a.f = v; else b.g = v;</c> 或 <c>if (c) slotA = new T(v); else slotB = new T(v);</c>
    /// 合并成先用 <c>csel</c> 选地址再执行一次存储或按址调用。地址选出来之后访问路径与栈构造折叠都解不出，
    /// 还会把帧槽地址标记为逃逸；在该句处把基本块拆成 <c>if (c) stmt(A); else stmt(B);</c> 菱形，两臂各自落回具体字段或栈槽。
    /// 若同一句里的其它实参不是纯值（如调用 / 构造），先提升到分支前的临时局部，保证仍只求值一次。
    /// </summary>
    private static SemanticMethod SplitConditionalAddressUses(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> splitLocals,
        bool frameOnly,
        ref int folded)
    {
        var blocks = method.Blocks.ToList();
        var nextBlockId = blocks.Select(block => block.Id).DefaultIfEmpty(0).Max() + 1;
        var nextLocalId = -1;
        var changed = false;

        int AllocateLocal()
        {
            if (nextLocalId < 0)
            {
                nextLocalId = blocks
                    .SelectMany(b => b.Statements)
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .DefaultIfEmpty(0)
                    .Max() + 1;
            }

            return nextLocalId++;
        }

        for (var blockIndex = 0; blockIndex < blocks.Count; blockIndex++)
        {
            var block = blocks[blockIndex];
            if (block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
            {
                continue;
            }

            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                var statement = block.Statements[stmtIndex];
                if (!TrySplitAddressUse(statement, definitions, frameOnly, AllocateLocal, out var hoisted, out var condition, out var stmtTrue, out var stmtFalse, out var addressLocal))
                {
                    continue;
                }

                if (addressLocal is { } used)
                {
                    splitLocals.Add(used);
                }

                var trueId = nextBlockId++;
                var falseId = nextBlockId++;
                var contId = nextBlockId++;

                var prefix = ImmutableArray.CreateBuilder<SemanticStatement>(stmtIndex + hoisted.Count + 1);
                for (var i = 0; i < stmtIndex; i++)
                {
                    prefix.Add(block.Statements[i]);
                }

                foreach (var pre in hoisted)
                {
                    prefix.Add(pre);
                }

                prefix.Add(new SemanticStatement.ConditionalBranch(condition, trueId, falseId, statement.Evidence));

                var suffix = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length - stmtIndex - 1);
                for (var i = stmtIndex + 1; i < block.Statements.Length; i++)
                {
                    suffix.Add(block.Statements[i]);
                }

                var trueBlock = new SemanticBlock(
                    trueId,
                    [stmtTrue, new SemanticStatement.Branch(contId, statement.Evidence)],
                    block.ExceptionSuccessors);
                var falseBlock = new SemanticBlock(
                    falseId,
                    [stmtFalse, new SemanticStatement.Branch(contId, statement.Evidence)],
                    block.ExceptionSuccessors);
                var contBlock = new SemanticBlock(contId, suffix.ToImmutable(), block.ExceptionSuccessors);

                blocks[blockIndex] = block with { Statements = prefix.ToImmutable() };
                blocks.Add(trueBlock);
                blocks.Add(falseBlock);
                blocks.Add(contBlock);
                folded++;
                changed = true;
                break;
            }
        }

        return changed ? AccessPathFolding.WithBlocks(method, blocks) : method;
    }

    private static bool TrySplitAddressUse(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool frameOnly,
        Func<int> allocateLocal,
        out List<SemanticStatement> hoisted,
        out SemanticExpression condition,
        out SemanticStatement stmtTrue,
        out SemanticStatement stmtFalse,
        out int? addressLocal)
    {
        hoisted = [];
        condition = null!;
        stmtTrue = null!;
        stmtFalse = null!;
        addressLocal = null;

        if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
            && TrySplitStore(store, definitions, frameOnly, out condition, out var storeTrue, out var storeFalse, out addressLocal))
        {
            stmtTrue = storeTrue;
            stmtFalse = storeFalse;
            return true;
        }

        var (callExpression, wrap) = statement switch
        {
            SemanticStatement.Expression { Value: var value } expr =>
                (value, (Func<SemanticExpression, SemanticStatement>)(updated => expr with { Value = updated })),
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } assign =>
                (value, (Func<SemanticExpression, SemanticStatement>)(updated => assign with { Value = updated })),
            _ => (null, null)
        };
        if (callExpression is null || wrap is null)
        {
            return false;
        }

        if (callExpression is SemanticExpression.Call call)
        {
            if (call.Receiver is { } receiver
                && MatchesConditionalAddress(receiver, definitions, frameOnly, out condition, out var trueRec, out var falseRec, out addressLocal))
            {
                var pureArgs = HoistImpureArguments(call.Arguments, -1, allocateLocal, hoisted, statement.Evidence);
                stmtTrue = wrap(call with { Receiver = trueRec, Arguments = pureArgs });
                stmtFalse = wrap(call with { Receiver = falseRec, Arguments = pureArgs });
                return true;
            }

            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (MatchesConditionalAddress(call.Arguments[index], definitions, frameOnly, out condition, out var trueArg, out var falseArg, out addressLocal))
                {
                    var pureReceiver = call.Receiver is { } r ? HoistIfImpure(r, allocateLocal, hoisted, statement.Evidence) : null;
                    var pureArgs = HoistImpureArguments(call.Arguments, index, allocateLocal, hoisted, statement.Evidence);
                    stmtTrue = wrap(call with { Receiver = pureReceiver, Arguments = pureArgs.SetItem(index, trueArg) });
                    stmtFalse = wrap(call with { Receiver = pureReceiver, Arguments = pureArgs.SetItem(index, falseArg) });
                    return true;
                }
            }
        }
        else if (callExpression is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" } runtimeCall)
        {
            for (var index = 0; index < runtimeCall.Arguments.Length; index++)
            {
                if (MatchesConditionalAddress(runtimeCall.Arguments[index], definitions, frameOnly, out condition, out var trueArg, out var falseArg, out addressLocal))
                {
                    var pureArgs = HoistImpureArguments(runtimeCall.Arguments, index, allocateLocal, hoisted, statement.Evidence);
                    stmtTrue = wrap(runtimeCall with { Arguments = pureArgs.SetItem(index, trueArg) });
                    stmtFalse = wrap(runtimeCall with { Arguments = pureArgs.SetItem(index, falseArg) });
                    return true;
                }
            }
        }

        return false;
    }

    private static bool MatchesConditionalAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool frameOnly,
        out SemanticExpression condition,
        out SemanticExpression whenTrue,
        out SemanticExpression whenFalse,
        out int? addressLocal) =>
        MatchesConditionalAddress(address, definitions, frameOnly, hasExplicitOffset: false, out condition, out whenTrue, out whenFalse, out addressLocal);

    private static bool MatchesConditionalAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool frameOnly,
        bool hasExplicitOffset,
        out SemanticExpression condition,
        out SemanticExpression whenTrue,
        out SemanticExpression whenFalse,
        out int? addressLocal)
    {
        condition = null!;
        whenTrue = null!;
        whenFalse = null!;
        addressLocal = null;

        if (Selection(address, definitions, out addressLocal) is not { Arguments: [var cond, var rawTrue, var rawFalse] })
        {
            return false;
        }

        var peeledTrue = Peel(rawTrue);
        var peeledFalse = Peel(rawFalse);
        var ok = frameOnly
            ? IsFrameAddress(peeledTrue, definitions) || IsFrameAddress(peeledFalse, definitions)
            : IsAddress(peeledTrue, definitions)
                || IsAddress(peeledFalse, definitions)
                || DifferByAConstant(peeledTrue, peeledFalse)
                || hasExplicitOffset && (IsAddressableStorage(peeledTrue) || IsAddressableStorage(peeledFalse));
        if (!ok)
        {
            return false;
        }

        condition = cond;
        whenTrue = peeledTrue;
        whenFalse = peeledFalse;
        return true;
    }

    private static bool IsAddressableStorage(SemanticExpression expression) =>
        expression is SemanticExpression.Local or SemanticExpression.Parameter
        && expression.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.ManagedReference;

    private static ImmutableArray<SemanticExpression> HoistImpureArguments(
        ImmutableArray<SemanticExpression> arguments,
        int skipIndex,
        Func<int> allocateLocal,
        List<SemanticStatement> hoisted,
        Evidence.EvidenceSet evidence)
    {
        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var i = 0; i < arguments.Length; i++)
        {
            if (i == skipIndex)
            {
                continue;
            }

            var updated = HoistIfImpure(arguments[i], allocateLocal, hoisted, evidence);
            if (!ReferenceEquals(updated, arguments[i]))
            {
                builder ??= arguments.ToBuilder();
                builder[i] = updated;
            }
        }

        return builder?.ToImmutable() ?? arguments;
    }

    private static SemanticExpression HoistIfImpure(
        SemanticExpression expression,
        Func<int> allocateLocal,
        List<SemanticStatement> hoisted,
        Evidence.EvidenceSet evidence)
    {
        if (expression is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant)
        {
            return expression;
        }

        var temp = new SemanticExpression.Local(allocateLocal(), null, expression.Type, expression.Evidence);
        hoisted.Add(new SemanticStatement.Assign(temp, expression, evidence));
        return temp;
    }

    private static bool TrySplitStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool frameOnly,
        out SemanticExpression condition,
        out SemanticStatement.StoreIntrinsic storeTrue,
        out SemanticStatement.StoreIntrinsic storeFalse,
        out int? addressLocal)
    {
        condition = null!;
        storeTrue = null!;
        storeFalse = null!;
        addressLocal = null;

        int addressSlot;
        if (store.Name == "store.unknown" && store.Arguments.Length is 2 or 3)
        {
            addressSlot = 1;
        }
        else if (store.Name == "store.compound" && store.Arguments.Length >= 2)
        {
            addressSlot = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _)
                ? store.Arguments.Length - 2
                : store.Arguments.Length - 1;
        }
        else
        {
            return false;
        }

        var address = store.Arguments[addressSlot];
        var hasOffset = store.Arguments.Length == addressSlot + 2 && SemanticConstants.TryInt64(store.Arguments[addressSlot + 1], out _);
        if (!MatchesConditionalAddress(address, definitions, frameOnly, hasOffset, out condition, out var trueAddr, out var falseAddr, out addressLocal))
        {
            return false;
        }

        storeTrue = store with { Arguments = store.Arguments.SetItem(addressSlot, trueAddr) };
        storeFalse = store with { Arguments = store.Arguments.SetItem(addressSlot, falseAddr) };
        return true;
    }

    private static SemanticExpression Split(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> splitLocals,
        bool frameOnly,
        ref int folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var address, .. var rest] } load
            || !name.StartsWith("load.", StringComparison.Ordinal))
        {
            return expression;
        }

        // 偏移位上的选择（含嵌套条件偏移树，如 `c1 ? (c2 ? 128 : 136) : 120`）：
        // 递归按条件分配到叶子偏移，使每个叶子 `load.unknown(base, constK)` 都能落到具体字段。
        if (!frameOnly
            && name == "load.unknown"
            && rest is [var offset]
            && Selection(offset, definitions, out var offsetLocal) is { Arguments: [var offsetCondition, var firstOffset, var secondOffset] } offsetSelect
            && IsConstantOffsetTree(firstOffset, definitions)
            && IsConstantOffsetTree(secondOffset, definitions))
        {
            folded++;
            if (offsetLocal is { } usedOffset)
            {
                splitLocals.Add(usedOffset);
            }

            var trueLoad = Split(load with { Arguments = [address, firstOffset] }, definitions, splitLocals, frameOnly, ref folded);
            var falseLoad = Split(load with { Arguments = [address, secondOffset] }, definitions, splitLocals, frameOnly, ref folded);
            return new SemanticExpression.RuntimeIntrinsic(
                offsetSelect.Name,
                [offsetCondition, trueLoad, falseLoad],
                load.Type,
                offsetSelect.Evidence);
        }

        // 内联在读里的选择照旧；先算进局部再读的只认 load.unknown（成对读的令牌另有 compound_part 消费者）。
        // 帧逐字节引擎之前那一次：帧地址照拆；对象内部地址只在读出来的明摆着是数据（浮点、窄整数、值类型、
        // 有类型的托管引用）时拆——派发要看的 vtable 槽读出来的是无类型的指针宽值，不会是这种。
        // 留到后面再拆的话，地址臂 `obj + k` 会先被字段折叠当成 `obj.f` 的读收掉，再也认不出是地址。
        var inline = Peel(address) is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select" };
        if (!inline && name != "load.unknown"
            || Selection(address, definitions, out var addressLocal) is not { Arguments: [var condition, var whenTrue, var whenFalse] } select
            || !(frameOnly
                ? IsFrameAddress(Peel(whenTrue), definitions) || IsFrameAddress(Peel(whenFalse), definitions)
                    || IsDataLoad(load) && (IsAddress(Peel(whenTrue), definitions) || IsAddress(Peel(whenFalse), definitions))
                : IsAddress(Peel(whenTrue), definitions) || IsAddress(Peel(whenFalse), definitions) || DifferByAConstant(Peel(whenTrue), Peel(whenFalse))))
        {
            return expression;
        }

        folded++;
        if (addressLocal is { } usedAddress)
        {
            splitLocals.Add(usedAddress);
        }

        return new SemanticExpression.RuntimeIntrinsic(
            select.Name,
            [
                condition,
                load with { Arguments = [Peel(whenTrue), .. rest] },
                load with { Arguments = [Peel(whenFalse), .. rest] }
            ],
            load.Type,
            select.Evidence);
    }

    /// <summary>
    /// 收集单赋值定义，并补上「多处赋值、但各处展开局部拷贝后都是同一颗条件地址选择」的局部
    /// （如 <c>if (...) x = s; else { t = select(...); x = t; }</c> 两路都持同一个 <c>csel</c> 地址）。
    /// </summary>
    private static Dictionary<int, SemanticExpression> CollectUnifiedDefinitions(SemanticMethod method)
    {
        var single = SemanticDefinitions.Collect(method);
        var byLocal = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!byLocal.TryGetValue(target.Id, out var list))
                {
                    list = [];
                    byLocal[target.Id] = list;
                }

                list.Add(value);
            }
        }

        foreach (var (id, values) in byLocal)
        {
            if (single.ContainsKey(id) || values.Count < 2)
            {
                continue;
            }

            var resolved = values.Select(value => ResolveSelectCopy(value, single)).ToList();
            if (resolved[0] is { } first
                && resolved.All(item => item is not null && SemanticDefinitions.StructurallyEqual(item, first)))
            {
                single[id] = first;
            }
        }

        return single;

        static SemanticExpression? ResolveSelectCopy(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            var current = Peel(expression);
            for (var depth = 0; depth < 6 && current is SemanticExpression.Local { Id: var id } && defs.TryGetValue(id, out var next); depth++)
            {
                current = Peel(next);
            }

            return current is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments.Length: 3 }
                ? current
                : null;
        }
    }

    /// <summary>选择本身，或单次赋值成选择的局部（<paramref name="local"/> 是那个局部）。</summary>
    private static SemanticExpression.RuntimeIntrinsic? Selection(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int? local)
    {
        local = null;
        var peeled = Peel(expression);
        if (peeled is SemanticExpression.Local { Id: var id } && definitions.TryGetValue(id, out var defined))
        {
            local = id;
            peeled = Peel(defined);
        }

        return peeled is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments.Length: 3 } select ? select : null;
    }

    private static bool IsConstantOffsetTree(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth = 0)
    {
        if (SemanticConstants.TryInt64(expression, out _))
        {
            return true;
        }

        if (depth >= 4)
        {
            return false;
        }

        return Selection(expression, definitions, out _) is { Arguments: [_, var whenTrue, var whenFalse] }
            && IsConstantOffsetTree(whenTrue, definitions, depth + 1)
            && IsConstantOffsetTree(whenFalse, definitions, depth + 1);
    }

    /// <summary>
    /// 两臂是同一个基址，差一个常数（<c>c ? p : p + 8</c>，p 是还没定型的静态存储基址）：选的是同一块存储里相邻的两格，
    /// 只可能是地址。
    /// </summary>
    private static bool DifferByAConstant(SemanticExpression first, SemanticExpression second) =>
        OffsetFrom(first, second) || OffsetFrom(second, first);

    private static bool OffsetFrom(SemanticExpression plain, SemanticExpression displaced) =>
        plain is SemanticExpression.Local { Id: var id }
        && displaced is SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }
        && (left is SemanticExpression.Local { Id: var leftId } && leftId == id && SemanticConstants.TryInt64(right, out _)
            || right is SemanticExpression.Local { Id: var rightId } && rightId == id && SemanticConstants.TryInt64(left, out _));

    /// <summary>对象内部地址或栈帧地址（顺着单次赋值的局部看它的定义）。</summary>
    private static bool IsAddress(SemanticExpression arm, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (IsInteriorPointer(arm)
            || arm is SemanticExpression.Local { Id: var id } && definitions.TryGetValue(id, out var defined) && IsInteriorPointer(Peel(defined)))
        {
            return true;
        }

        return AddressForm.Of(arm, definitions).IsFrame;
    }

    private static bool IsFrameAddress(SemanticExpression arm, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        AddressForm.Of(arm, definitions).IsFrame;

    /// <summary>读出来的值按类型或指令宽度就是数据，不会是方法指针 / MethodInfo*（AArch64 上指针恒为 8 字节）。</summary>
    private static bool IsDataLoad(SemanticExpression.RuntimeIntrinsic load) =>
        load.AccessWidth is 1 or 2 or 4
        || load.Type switch
        {
            TypeConstraint.Float or TypeConstraint.ManagedValue or TypeConstraint.Enum => true,
            TypeConstraint.Integer { Width: > 0 and < 64 } => true,
            TypeConstraint.ManagedReference { Type: not null } => true,
            _ => false
        };

    /// <summary>读都拆进两臂之后，没人再用的选择赋值（纯运算）删掉：留着的帧地址会被当成交出去。</summary>
    private static SemanticMethod DropUnusedSelections(SemanticMethod method, HashSet<int> splitLocals)
    {
        if (splitLocals.Count == 0)
        {
            return method;
        }

        var used = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? [assign.Value]
                : SemanticExpressionWalk.Roots(statement);
            foreach (var node in roots.SelectMany(SemanticExpressionWalk.All))
            {
                if (node is SemanticExpression.Local local)
                {
                    used.Add(local.Id);
                }
            }
        }

        var dead = splitLocals.Where(id => !used.Contains(id)).ToHashSet();
        if (dead.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Any(IsDeadSelection))
            {
                rewritten[block.Id] = block with { Statements = [.. block.Statements.Where(statement => !IsDeadSelection(statement))] };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);

        bool IsDeadSelection(SemanticStatement statement) =>
            statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local { Id: var id },
                Value: var value
            }
            && dead.Contains(id)
            && Peel(value) is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select" };
    }

    /// <summary>寄存器宽度的整数转换（<c>(long)ToPointer(x)</c> 一类）不改变地址本身。</summary>
    private static SemanticExpression Peel(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" or "int_convert" or "zero_extend" or "sign_extend" or "to_pointer" } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static bool IsInteriorPointer(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: var parts } =>
                parts.Any(part => SemanticConstants.TryInt64(part, out var offset) && offset != 0)
                && parts.Any(part => Peel(part).Type is TypeConstraint.ManagedReference),
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback", Arguments: [var wbBase, var wbOff] } =>
                Peel(wbBase).Type is TypeConstraint.ManagedReference
                && SemanticConstants.TryInt64(wbOff, out var offset)
                && offset != 0,
            SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } =>
                Peel(left).Type is TypeConstraint.ManagedReference
                    && SemanticConstants.TryInt64(right, out var offset)
                    && offset != 0
                || Peel(right).Type is TypeConstraint.ManagedReference
                    && SemanticConstants.TryInt64(left, out var other)
                    && other != 0,
            _ => false
        };
}
