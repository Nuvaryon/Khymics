using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ConstantPoolFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 rodata 上的字面量读折回 C# 常量。
///
/// il2cpp 不会把 <c>0.15f</c> / <c>1000.0</c> 嵌进指令，而是 <c>adrp + ldr s/d</c>。语义层看到
/// <c>load.unknown(页基址, 位移)</c>。地址能算、镜像能读、位型像「好看的」浮点时才折——
/// 先试 4 字节 float，再试 8 字节 double。指针和整数常量不碰。
/// 赋给 HFA 字段时按 ABI 元素数一次读整颗聚合：<c>new Color(0,0,0,1)</c> 不能先被
/// 首 lane 收成标量。
/// </summary>
public static class ConstantPoolFolding
{
    /// <summary>
    /// 降层按用法先定下的常量池字面量（只读段上的字节被标量浮点指令当操作数）记在常量证据上的规则号：
    /// 它们不经过这一趟，可方法照样读过常量池（见 <see cref="Apply"/> 的 accountLoweredLiterals）。
    /// </summary>
    public const string LoweredLiteralRule = "rodata.scalar-float-operand";

    /// <param name="accountLoweredLiterals">
    /// 这一趟的改写只在方法读过常量池时保留（见方法末尾的说明）。为真时，降层已经定下的字面量（<see cref="LoweredLiteralRule"/>）也算读过：
    /// 降层之后的第一次调用传真，与「这些字面量由这一趟来折」时同一个判定；后面几次调用不传，那时它们本来就早折完了。
    /// </param>
    public static ConstantPoolFoldingResult Apply(
        SemanticMethod method,
        IConstantMemoryReader? memory,
        IAbiLayoutClassifier? abi = null,
        IInstanceFieldLookup? fields = null,
        bool accountLoweredLiterals = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = ForwardReadOnlySpills(method, memory);
        method = TypeReadOnlyPhis(method, memory, fields, out var useTyped);
        method = ConstantAddressLoads(method, memory, SemanticDefinitions.Collect(method));
        var definitions = SemanticDefinitions.Collect(method);
        var stability = new SemanticValueStability(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var foldContext = new FoldContext(
            definitions,
            LoopBoundaries.For(method),
            CollectWideLaneLocals(method),
            CollectWideValueLocals(method, fields),
            useTyped);
        FoldBlocks(method, memory, abi, fields, definitions, stability, foldContext, rewritten, ref folded);

        // 改写里不只有常量：顺着单赋值定义把拷贝的右侧展开也在这一趟（见 FoldAssigned，后面的守卫折叠、分量配对都建立在它上面）。
        // 这份改写历来只在方法读过常量池时保留，后面各趟是在这个前提下调出来的：对没有常量的方法也一律保留（按理应当如此）会让
        // 它们的输出大面积改变（试过：全量测试头 12 条失败里 9 条由它引起，变量分工和求值次序都不一样了），所以门留着，要拆得连同
        // 下游一起改。门的含义是「方法读过常量池」，不是「常量恰好由这一趟折出来」：降层按用法先定下的字面量不经过这里，照样算——
        // 否则只读浮点常量的方法从「展开」掉到「不展开」（Vector2 归一化的两路分量不再合回一颗值）。
        var readsPool = folded > 0
            || accountLoweredLiterals && !s_ignoreLoweredLiterals && HasLoweredLiteral(method);
        return rewritten.Count == 0 || !readsPool
            ? new ConstantPoolFoldingResult(method, 0)
            : new ConstantPoolFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>IL2CPP_NO_LOWERED_LITERAL_ACCOUNT=1：降层定下的字面量不算「方法读过常量池」（对照用）。</summary>
    private static readonly bool s_ignoreLoweredLiterals = Environment.GetEnvironmentVariable("IL2CPP_NO_LOWERED_LITERAL_ACCOUNT") == "1";

    private static bool HasLoweredLiteral(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(expression => expression is SemanticExpression.Constant { Evidence.Items: var items }
                && items.Any(item => item.RuleId == LoweredLiteralRule));

    /// <summary>
    /// 只读段上的读，地址的页在一颗局部里（循环外 <c>adrp x29, page</c> 一次、几条路各装一次同一页：出 SSA 后同一颗常量赋了几次，
    /// juice-fresh-match3 LevelManager.SetOutline 的 <c>Vector3.down.z * 0.79f</c> 只剩 <c>load.unknown(x29, 96)</c>）：
    /// 定义表里它就是那颗常量（几次赋值同形也算），按它读。常量在哪里都不变，不涉及读挪位置；只换落在只读段上的那几处读。
    /// </summary>
    private static SemanticMethod ConstantAddressLoads(
        SemanticMethod method,
        IConstantMemoryReader? memory,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (memory is null)
        {
            return method;
        }

        SemanticExpression Resolve(SemanticExpression expression)
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: { } name, Arguments: { Length: >= 1 } arguments } load
                || !IsRodataLoad(name, allowCompound: true)
                || !arguments.Any(argument => argument is SemanticExpression.Local))
            {
                return expression;
            }

            var resolved = arguments
                .Select(argument => argument is SemanticExpression.Local ? SemanticDefinitions.Deref(argument, definitions) : argument)
                .ToImmutableArray();
            return resolved.All(argument => argument is SemanticExpression.Constant)
                && TryAddress(resolved) is { } address
                && memory.IsReadOnly(address, load.AccessWidth > 0 ? load.AccessWidth : 4)
                    ? load with { Arguments = resolved }
                    : expression;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var next = SemanticExpressionRewrite.Statement(statement, Resolve);
                if (!ReferenceEquals(next, statement))
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = next;
                }
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten.Count == 0
            ? method
            : AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
    }

    /// <summary>
    /// 寄存器在几条路上各装一颗只读段上的整颗常量、汇合后整颗赋给一个值类型的目标（CombatTextController：各臂 <c>ldr q0, [常量池]</c>，
    /// 汇合处 <c>this.textColor = v0</c>）：定义有几处，单定义表看不穿，赋值处又没有期望类型，几颗常量都留成裸读。
    /// 每处定义都是这样一次读、每处使用都是整颗赋给同一个值类型 T 时，这颗局部就是 T：先定成 T，下面各处按 T 解字面量。
    /// </summary>
    private static SemanticMethod TypeReadOnlyPhis(SemanticMethod method, IConstantMemoryReader? memory, IInstanceFieldLookup? fields, out HashSet<int> typedLocals)
    {
        typedLocals = [];
        if (memory is null || fields is null)
        {
            return method;
        }

        var candidates = new HashSet<int>();
        var rejected = new HashSet<int>();
        var occurrences = new Dictionary<int, int>();
        var accounted = new Dictionary<int, int>();
        var useTypes = new Dictionary<int, TypeKey?>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
            }

            if (statement is not SemanticStatement.Assign { Target: var target, Value: var value })
            {
                continue;
            }

            if (target is SemanticExpression.Local { Type: TypeConstraint.Unknown } defined)
            {
                accounted[defined.Id] = accounted.GetValueOrDefault(defined.Id) + 1;
                if (PeelConversions(value) is SemanticExpression.RuntimeIntrinsic { Name: { } name, Arguments: { Length: >= 1 } arguments } read
                    && IsRodataLoad(name, allowCompound: true)
                    && TryAddress(arguments) is { } address
                    && memory.IsReadOnly(address, read.AccessWidth > 0 ? read.AccessWidth : 16))
                {
                    candidates.Add(defined.Id);
                }
                else
                {
                    rejected.Add(defined.Id);
                }
            }

            if (PeelConversions(value) is SemanticExpression.Local used
                && target.Type is TypeConstraint.ManagedValue { Type: var wanted }
                && !(target is SemanticExpression.Local { Id: var self } && self == used.Id))
            {
                accounted[used.Id] = accounted.GetValueOrDefault(used.Id) + 1;
                useTypes[used.Id] = useTypes.TryGetValue(used.Id, out var known) && known is { } seen && !seen.Equals(wanted) ? null : wanted;
            }
        }

        var typed = new Dictionary<int, TypeKey>();
        foreach (var id in candidates)
        {
            if (!rejected.Contains(id)
                && useTypes.TryGetValue(id, out var wanted)
                && wanted is { } valueType
                && occurrences.GetValueOrDefault(id) == accounted.GetValueOrDefault(id)
                && fields.IsValueType(valueType, method.Method.DeclaringType) == true)
            {
                typed[id] = valueType;
                typedLocals.Add(id);
            }
        }

        return typed.Count == 0
            ? method
            : SemanticExpressionMap.Map(method, expression =>
                expression is SemanticExpression.Local local && typed.TryGetValue(local.Id, out var type)
                    ? local with { Type = new TypeConstraint.ManagedValue(type, local.Evidence) }
                    : expression);
    }

    /// <summary>
    /// <c>ldr q0, [常量池]; str q0, [sp, #k]</c> …调用… <c>ldr q0, [sp, #k]; str q0, [obj, #16]</c>：寄存器跨调用保不住，常量先溢出到帧上，读回来才写字段
    /// （闭包的几个 int 字段一次初始化成 <c>{0, 0, 0, int.MaxValue}</c>）。这一格整个方法只写过这一次、读的都是整颗 16 字节时，读回来的就是那次只读段读。
    /// 寄存器本身可能在循环里写多次（φ），所以看写之前同块里最近的那次定义。
    /// </summary>
    private static SemanticMethod ForwardReadOnlySpills(SemanticMethod method, IConstantMemoryReader? memory)
    {
        if (memory is null)
        {
            return method;
        }

        Dictionary<int, SemanticExpression>? single = null;
        var spills = new Dictionary<long, (int BlockId, int StatementIndex, SemanticExpression.RuntimeIntrinsic Constant)?>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.StoreIntrinsic { AccessWidth: 16 } store)
                {
                    continue;
                }

                single ??= method.Blocks
                    .SelectMany(item => item.Statements)
                    .OfType<SemanticStatement.Assign>()
                    .Where(assign => assign.Target is SemanticExpression.Local)
                    .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
                    .Where(group => group.Count() == 1)
                    .ToDictionary(group => group.Key, group => group.First().Value);
                if (StoreSlot(store, single) is not var (stored, at))
                {
                    continue;
                }

                if (spills.ContainsKey(at))
                {
                    spills[at] = null;
                }
                else
                {
                    spills[at] = ReadOnlyDefinition(block, index, stored, memory) is { } readOnly
                        ? (block.Id, index, readOnly)
                        : null;
                }
            }
        }

        if (spills.Values.All(spill => spill is null))
        {
            return method;
        }

        // 任何与 [at, at + 16) 字节区间重叠的其它写、窄读、或帧地址逃逸（取址/传参给调用），都会使该溢出格失效。
        static bool RangesOverlap(long startA, long widthA, long startB, long widthB) =>
            startA < startB + widthB && startB < startA + widthA;

        void InvalidateOverlapping(long start, long width, int? skipBlock = null, int? skipIndex = null)
        {
            List<long>? toRemove = null;
            foreach (var (slotAt, info) in spills)
            {
                if (info is not { } valid)
                {
                    continue;
                }

                if (skipBlock is { } sb && skipIndex is { } si
                    && valid.BlockId == sb && valid.StatementIndex == si
                    && slotAt == start && width == 16)
                {
                    continue;
                }

                if (RangesOverlap(slotAt, 16, start, width))
                {
                    (toRemove ??= []).Add(slotAt);
                }
            }

            if (toRemove is not null)
            {
                foreach (var key in toRemove)
                {
                    spills.Remove(key);
                }
            }
        }

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.StoreIntrinsic anyStore && StoreSlot(anyStore, single!) is var (_, written))
                {
                    var width = anyStore.AccessWidth > 0 ? anyStore.AccessWidth : 16;
                    InvalidateOverlapping(written, width, block.Id, index);
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    switch (node)
                    {
                        case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } read
                            when read.AccessWidth != 16 && LoadSlot(read, single!) is { } narrowed:
                            InvalidateOverlapping(narrowed, read.AccessWidth > 0 ? read.AccessWidth : 8);
                            break;
                        case SemanticExpression.AddressOf addressOf
                            when FrameAddressSlotFolding.FrameOffset(addressOf.Target, single!, 0) is { } addrAt:
                            InvalidateOverlapping(addrAt, 1);
                            break;
                        case SemanticExpression.Call call:
                            foreach (var arg in call.Arguments)
                            {
                                if (FrameAddressSlotFolding.FrameOffset(arg, single!, 0) is { } escaped)
                                {
                                    InvalidateOverlapping(escaped, 1);
                                }
                            }

                            if (call.StructureReturn is { } sret
                                && FrameAddressSlotFolding.FrameOffset(sret, single!, 0) is { } sretAt)
                            {
                                InvalidateOverlapping(sretAt, 1);
                            }

                            break;
                        case SemanticExpression.RuntimeIntrinsic intrinsic
                            when intrinsic.Name is not ("load.unknown" or "load.compound" or "ptr.add" or "ptr.sub"):
                            foreach (var arg in intrinsic.Arguments)
                            {
                                if (FrameAddressSlotFolding.FrameOffset(arg, single!, 0) is { } escaped)
                                {
                                    InvalidateOverlapping(escaped, 1);
                                }
                            }

                            if (intrinsic.StructureReturn is { } iSret
                                && FrameAddressSlotFolding.FrameOffset(iSret, single!, 0) is { } iSretAt)
                            {
                                InvalidateOverlapping(iSretAt, 1);
                            }

                            break;
                    }
                }
            }
        }

        if (spills.Values.All(spill => spill is null))
        {
            return method;
        }

        var dominators = SemanticDominators.Compute(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var currentIndex = index;
                var next = SemanticExpressionRewrite.Statement(statements[index], expression =>
                    expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: 16 } read
                    && LoadSlot(read, single!) is { } slot
                    && spills.TryGetValue(slot, out var info)
                    && info is { } spill
                    && (block.Id == spill.BlockId
                        ? currentIndex > spill.StatementIndex
                        : dominators.Dominates(spill.BlockId, block.Id))
                        ? spill.Constant
                        : expression);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);

        static (SemanticExpression Value, long At)? StoreSlot(SemanticStatement.StoreIntrinsic store, Dictionary<int, SemanticExpression> definitions)
        {
            if (store.Name is not ("store.unknown" or "store.compound"))
            {
                return null;
            }

            var offset = 0L;
            return store.Arguments switch
            {
                [var value, var address] when FrameAddressSlotFolding.FrameOffset(address, definitions, 0) is { } at => (value, at),
                [var value, var address, var displacement] when SemanticConstants.TryInt64(displacement, out offset)
                    && FrameAddressSlotFolding.FrameOffset(address, definitions, 0) is { } at => (value, at + offset),
                _ => null
            };
        }

        static long? LoadSlot(SemanticExpression.RuntimeIntrinsic load, Dictionary<int, SemanticExpression> definitions)
        {
            var offset = 0L;
            return load.Arguments switch
            {
                [var address] => FrameAddressSlotFolding.FrameOffset(address, definitions, 0),
                [var address, var displacement] when SemanticConstants.TryInt64(displacement, out offset) =>
                    FrameAddressSlotFolding.FrameOffset(address, definitions, 0) + offset,
                _ => null
            };
        }

        static SemanticExpression.RuntimeIntrinsic? ReadOnlyDefinition(SemanticBlock block, int index, SemanticExpression value, IConstantMemoryReader memory)
        {
            if (value is not SemanticExpression.Local local)
            {
                return null;
            }

            for (var earlier = index - 1; earlier >= 0; earlier--)
            {
                if (block.Statements[earlier] is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var defined } || target.Id != local.Id)
                {
                    continue;
                }

                return defined is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: { Length: 2 } arguments } read
                    && TryAddress(arguments) is { } address
                    && memory.IsReadOnly(address, 16)
                        ? read with { AccessWidth = 16 }
                        : null;
            }

            return null;
        }
    }

    private sealed record FoldContext(
        IReadOnlyDictionary<int, SemanticExpression> Definitions,
        LoopBoundaries LoopBoundaries,
        HashSet<int> WideLaneLocals,
        HashSet<int> WideValueLocals,
        HashSet<int> UseTypedLocals);

    /// <summary>
    /// 定成值类型、却被比它体积宽的一路写整颗写进内存的局部（<c>stur q1, [arr, #0x4c]</c> 一次写 16 字节，局部因为同一个寄存器在别处装 Vector3 被定成了 12 字节的 Vector3）：
    /// 寄存器里装的不只是这颗值，多出来的那几个字节也写了出去。
    /// </summary>
    private static HashSet<int> CollectWideValueLocals(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        var locals = new HashSet<int>();
        if (fields is null)
        {
            return locals;
        }

        var context = method.Method.DeclaringType;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic
                {
                    Name: "store.compound" or "store.unknown",
                    Arguments: [SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var valueType } } stored, _, ..] arguments
                } store
                && (arguments.Length == 2 || arguments.Length == 3 && SemanticConstants.TryInt64(arguments[2], out _))
                && (store.AccessWidth > 0 ? store.AccessWidth : store.Name == "store.compound" ? 16 : 0) is > 0 and var width
                && fields.UnboxedInstanceSize(valueType, context) is { } size
                && width > size)
            {
                locals.Add(stored.Id);
            }
        }

        return locals;
    }

    /// <summary>
    /// 定成 f32、却有用到第一条 lane 之外的用法的局部：单路写的宽度超过 4 字节（<c>stur d0, [p, #-0x20]</c> 写 .x 和 .y），
    /// 或读它的第 k ≥ 1 片。SSA 值按别处的 <c>s0</c> 用法定成了标量，寄存器里却是 <c>ldr d0</c> 读进来的两个 float。
    /// </summary>
    private static HashSet<int> CollectWideLaneLocals(SemanticMethod method)
    {
        var locals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic
                {
                    AccessWidth: > 4,
                    Arguments: [SemanticExpression.Local { Type: TypeConstraint.Float { Width: 32 } } stored, _, ..] arguments
                }
                && (arguments.Length == 2 || arguments.Length == 3 && SemanticConstants.TryInt64(arguments[2], out _)))
            {
                locals.Add(stored.Id);
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local source, var lane]
                    }
                    && SemanticConstants.TryInt64(lane, out var index)
                    && index >= 1)
                {
                    locals.Add(source.Id);
                }
            }
        }

        return locals;
    }

    /// <summary>
    /// 8 字节的只读段读进了定成 f32 的局部，而这个局部被当整颗 d 寄存器用：按 f32 折成前 4 字节的标量会丢掉第二个 float
    /// （ProFlareBatch 的 <c>ldr d0, [常量池]</c> 是 (1f, -1f)，<c>stur d0</c> 写一颗 Vector3 的 x、y）。先不折，等写拆成两片之后
    /// 各片按地址读（<see cref="TryReadOnlyLane"/>），剩下的标量用法到那时也只剩第一片。
    /// </summary>
    private static bool IsWideRegisterLoad(SemanticExpression.Local target, SemanticExpression value, FoldContext? foldContext) =>
        target.Type is TypeConstraint.Float { Width: 32 }
        && foldContext?.WideLaneLocals.Contains(target.Id) == true
        && value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: 8 };

    private static void FoldBlocks(
        SemanticMethod method,
        IConstantMemoryReader? memory,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SemanticValueStability stability,
        FoldContext foldContext,
        Dictionary<int, SemanticBlock> rewritten,
        ref int folded)
    {
        var upperBounds = memory is not null ? CollectBlockUpperBounds(method) : null;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var expansions = new Dictionary<int, ImmutableArray<SemanticStatement>>();
            var changed = false;
            var blockBounds = upperBounds is not null && upperBounds.TryGetValue(block.Id, out var bounds) ? bounds : null;
            for (var index = 0; index < statements.Count; index++)
            {
                var site = index;
                if (statements[index] is SemanticStatement.StoreIntrinsic store
                    && TryRodataImageStore(store, memory, definitions, fields, method.Method.DeclaringType, value => SemanticDefinitions.Reaching(value, method, block, site)) is { } expanded)
                {
                    expansions[index] = expanded;
                    folded++;
                    changed = true;
                    continue;
                }

                if (memory is not null
                    && blockBounds is { Count: > 0 }
                    && TryFoldBoundedRodataTableStatement(statements[index], blockBounds, memory, definitions, ref folded) is { } tableFolded)
                {
                    statements[index] = tableFolded;
                    changed = true;
                    continue;
                }

                var next = Rewrite(
                    statements[index],
                    memory,
                    abi,
                    definitions,
                    new UseSite(stability, block.Id, index),
                    method.ReturnType,
                    method.Method.DeclaringType,
                    fields,
                    foldContext,
                    ref folded);
                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    expansions.Count == 0
                        ? statements.ToImmutable()
                        : [.. statements.SelectMany((statement, index) =>
                            expansions.TryGetValue(index, out var replaced) ? replaced : [statement])],
                    block.ExceptionSuccessors);
            }
        }
    }

    private readonly record struct IndexUpperBound(SemanticExpression Index, int MaxValue);

    /// <summary>
    /// 收集由无符号范围检查守卫的单前驱基本块索引上界（如 <c>if ((uint)i &gt; 2) goto B_default else B_table</c> 证明 B_table 内 <c>0 &lt;= i &lt;= 2</c>）：
    /// Clang 把小型常量 switch 降成只读段查表（<c>load.unknown(rodata, i &lt;&lt; shift)</c>），结合支配上界可把查表精确还原为条件选择链。
    /// </summary>
    private static Dictionary<int, List<IndexUpperBound>> CollectBlockUpperBounds(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var succ in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(succ, out var list))
                {
                    predecessors[succ] = list = [];
                }

                list.Add(block.Id);
            }
        }

        var direct = new Dictionary<int, List<IndexUpperBound>>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            if (ExtractUnsignedUpperBound(branch.Condition, onTrueEdge: true) is { } trueBound
                && predecessors.TryGetValue(branch.TrueBlock, out var tPreds) && tPreds.Count == 1)
            {
                (direct.TryGetValue(branch.TrueBlock, out var list) ? list : direct[branch.TrueBlock] = []).Add(trueBound);
            }

            if (ExtractUnsignedUpperBound(branch.Condition, onTrueEdge: false) is { } falseBound
                && predecessors.TryGetValue(branch.FalseBlock, out var fPreds) && fPreds.Count == 1)
            {
                (direct.TryGetValue(branch.FalseBlock, out var list) ? list : direct[branch.FalseBlock] = []).Add(falseBound);
            }
        }

        return direct;

        static IndexUpperBound? ExtractUnsignedUpperBound(SemanticExpression condition, bool onTrueEdge)
        {
            if (condition is SemanticExpression.Unary { Operator: "!", Operand: var inner })
            {
                return ExtractUnsignedUpperBound(inner, !onTrueEdge);
            }

            if (condition is not SemanticExpression.Binary { Operator: var op, Left: var left, Right: var right })
            {
                return null;
            }

            var effectiveOp = onTrueEdge ? op : op switch
            {
                ">" => "<=",
                ">u" => "<=u",
                ">=" => "<",
                ">=u" => "<u",
                "<" => ">=",
                "<u" => ">=u",
                "<=" => ">",
                "<=u" => ">u",
                _ => null
            };
            if (effectiveOp is null)
            {
                return null;
            }

            SemanticExpression idx;
            long limit;
            bool inclusive;
            bool unsignedOp;
            if (SemanticConstants.TryInt64(right, out limit))
            {
                idx = left;
                unsignedOp = effectiveOp is "<u" or "<=u" || IsUnsignedExpression(left) || IsUnsignedExpression(right);
                if (effectiveOp is "<" or "<u")
                {
                    inclusive = false;
                }
                else if (effectiveOp is "<=" or "<=u")
                {
                    inclusive = true;
                }
                else
                {
                    return null;
                }
            }
            else if (SemanticConstants.TryInt64(left, out limit))
            {
                idx = right;
                unsignedOp = effectiveOp is ">u" or ">=u" || IsUnsignedExpression(right) || IsUnsignedExpression(left);
                if (effectiveOp is ">" or ">u")
                {
                    inclusive = false;
                }
                else if (effectiveOp is ">=" or ">=u")
                {
                    inclusive = true;
                }
                else
                {
                    return null;
                }
            }
            else
            {
                return null;
            }

            if (!unsignedOp)
            {
                return null;
            }

            var maxVal = inclusive ? limit : limit - 1;
            return maxVal is >= 1 and <= 15
                ? new IndexUpperBound(PeelConversions(idx), (int)maxVal)
                : null;
        }

        static bool IsUnsignedExpression(SemanticExpression expr) =>
            expr.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
    }

    private static SemanticStatement? TryFoldBoundedRodataTableStatement(
        SemanticStatement statement,
        List<IndexUpperBound> bounds,
        IConstantMemoryReader memory,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (statement is SemanticStatement.Assign { Target: var target, Value: var value } assign
            && PeelConversions(value) is SemanticExpression.RuntimeIntrinsic { Name: var name } load
            && IsRodataLoad(name, allowCompound: false)
            && TryFoldBoundedRodataLoad(load, target, bounds, memory, definitions) is { } tableExpr)
        {
            folded++;
            return assign with { Value = tableExpr };
        }

        return null;
    }

    private static SemanticExpression? TryFoldBoundedRodataLoad(
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression? target,
        List<IndexUpperBound> bounds,
        IConstantMemoryReader memory,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TryBaseAndScaledIndex(load.Arguments, definitions, out var baseAddress, out var indexExpr, out var stride))
        {
            return null;
        }

        IndexUpperBound? matched = null;
        var resolvedIndex = SemanticDefinitions.Deref(PeelConversions(indexExpr), definitions);
        foreach (var bound in bounds)
        {
            var resolvedBound = SemanticDefinitions.Deref(bound.Index, definitions);
            if (SameIndexExpression(resolvedIndex, resolvedBound))
            {
                matched = bound;
                break;
            }
        }

        if (matched is not { MaxValue: var maxVal })
        {
            return null;
        }

        var count = maxVal + 1;
        var totalBytes = count * stride;
        if (!memory.IsReadOnly(baseAddress, totalBytes)
            || !memory.TryRead(baseAddress, totalBytes, out var bytes)
            || bytes.Length < totalBytes)
        {
            return null;
        }

        var targetIsFpReg = target is SemanticExpression.Local { PreferredName: [var bank, >= '0' and <= '9', ..] }
            && bank is 'v' or 's' or 'd';
        var preferFloat = IsFloatTyped(load)
            || target?.Type is TypeConstraint.Float
            || targetIsFpReg;

        var entries = new SemanticExpression[count];
        TypeConstraint elemType;
        if (stride == 4 && preferFloat && TryDecodeAllFloat32(bytes, count, load.Evidence, entries))
        {
            elemType = new TypeConstraint.Float(32, load.Evidence);
        }
        else if (stride == 8 && preferFloat && TryDecodeAllFloat64(bytes, count, load.Evidence, entries))
        {
            elemType = new TypeConstraint.Float(64, load.Evidence);
        }
        else if (stride is 1 or 2 or 4 or 8)
        {
            var signedness = stride == 1 ? Signedness.Unsigned : Signedness.Signed;
            elemType = new TypeConstraint.Integer(stride * 8, signedness, load.Evidence);
            for (var i = 0; i < count; i++)
            {
                var slice = bytes.AsSpan(i * stride, stride);
                long val = stride switch
                {
                    1 => slice[0],
                    2 => System.Buffers.Binary.BinaryPrimitives.ReadInt16LittleEndian(slice),
                    4 => System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(slice),
                    _ => System.Buffers.Binary.BinaryPrimitives.ReadInt64LittleEndian(slice)
                };
                entries[i] = new SemanticExpression.Constant(val, elemType, load.Evidence);
            }
        }
        else
        {
            return null;
        }

        if (count >= 3)
        {
            var args = ImmutableArray.CreateBuilder<SemanticExpression>(count + 1);
            args.Add(indexExpr);
            for (var i = 0; i < count; i++)
            {
                args.Add(entries[i]);
            }

            return new SemanticExpression.RuntimeIntrinsic("const.lookup", args.ToImmutable(), elemType, load.Evidence);
        }

        var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, load.Evidence);
        var idxType = indexExpr.Type is TypeConstraint.Integer ? indexExpr.Type : new TypeConstraint.Integer(32, Signedness.Signed, load.Evidence);
        var result = entries[count - 1];
        for (var i = count - 2; i >= 0; i--)
        {
            var cond = new SemanticExpression.Binary(
                "==",
                indexExpr,
                new SemanticExpression.Constant(i, idxType, load.Evidence),
                boolType,
                load.Evidence);
            result = new SemanticExpression.RuntimeIntrinsic("ssa.select", [cond, entries[i], result], elemType, load.Evidence);
        }

        return result;

        static bool TryDecodeAllFloat32(byte[] raw, int n, EvidenceSet ev, SemanticExpression[] output)
        {
            var f32Type = new TypeConstraint.Float(32, ev);
            for (var i = 0; i < n; i++)
            {
                if (TryTypedFloat(raw.AsSpan(i * 4, 4)) is not { } f)
                {
                    return false;
                }

                output[i] = new SemanticExpression.Constant(f, f32Type, ev);
            }

            return true;
        }

        static bool TryDecodeAllFloat64(byte[] raw, int n, EvidenceSet ev, SemanticExpression[] output)
        {
            var f64Type = new TypeConstraint.Float(64, ev);
            for (var i = 0; i < n; i++)
            {
                if (TryNiceDouble(raw.AsSpan(i * 8, 8)) is not { } d)
                {
                    return false;
                }

                output[i] = new SemanticExpression.Constant(d, f64Type, ev);
            }

            return true;
        }

        static bool TryBaseAndScaledIndex(
            ImmutableArray<SemanticExpression> args,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            out ulong baseAddr,
            out SemanticExpression idx,
            out int elementStride)
        {
            baseAddr = 0;
            idx = null!;
            elementStride = 0;
            SemanticExpression scaled;
            if (args.Length == 2 && TryConstant(SemanticDefinitions.Deref(args[0], defs)) is { } b2)
            {
                baseAddr = b2;
                scaled = SemanticDefinitions.Deref(args[1], defs);
            }
            else if (args.Length == 1
                && SemanticDefinitions.Deref(args[0], defs) is SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r })
            {
                if (TryConstant(SemanticDefinitions.Deref(l, defs)) is { } bl)
                {
                    baseAddr = bl;
                    scaled = SemanticDefinitions.Deref(r, defs);
                }
                else if (TryConstant(SemanticDefinitions.Deref(r, defs)) is { } br)
                {
                    baseAddr = br;
                    scaled = SemanticDefinitions.Deref(l, defs);
                }
                else
                {
                    return false;
                }
            }
            else
            {
                return false;
            }

            scaled = PeelConversions(scaled);
            if (scaled is SemanticExpression.Binary { Operator: "<<", Left: var sLeft, Right: var sRight }
                && SemanticConstants.TryInt64(sRight, out var shift)
                && shift is >= 0 and <= 3)
            {
                idx = PeelConversions(sLeft);
                elementStride = 1 << (int)shift;
                return true;
            }

            if (scaled is SemanticExpression.Binary { Operator: "*" or "*i", Left: var mLeft, Right: var mRight })
            {
                if (SemanticConstants.TryInt64(mRight, out var mr) && mr is 1 or 2 or 4 or 8)
                {
                    idx = PeelConversions(mLeft);
                    elementStride = (int)mr;
                    return true;
                }

                if (SemanticConstants.TryInt64(mLeft, out var ml) && ml is 1 or 2 or 4 or 8)
                {
                    idx = PeelConversions(mRight);
                    elementStride = (int)ml;
                    return true;
                }
            }

            return false;
        }

        static bool SameIndexExpression(SemanticExpression a, SemanticExpression b)
        {
            if (SemanticDefinitions.StructurallyEqual(a, b))
            {
                return true;
            }

            return (a, b) switch
            {
                (SemanticExpression.Local la, SemanticExpression.Local lb) => la.Id == lb.Id,
                (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
                (SemanticExpression.Field fa, SemanticExpression.Field fb) =>
                    fa.IsStatic == fb.IsStatic
                    && fa.Key == fb.Key
                    && (fa.Receiver is null && fb.Receiver is null
                        || fa.Receiver is not null && fb.Receiver is not null && SameIndexExpression(fa.Receiver, fb.Receiver)),
                _ => false
            };
        }
    }

    /// <summary>
    /// 只读段上的一次 q / d 读（<c>ldr q0, [page, #0x440]</c>）原样写进值类型的一段：<c>str q0, [x8]</c> 写 sret 缓冲的前 16 字节、
    /// <c>stur q0, [x0, #0x14]</c> 写对象里那颗 Settings 字段。只读段的字节就是源码里的字面量，按目标布局解成这一段里各字段的值
    /// （<see cref="ValueImageDecoding.Window"/>），逐个写成字段赋值。段两端得落在字段边界上、填充得是 0，否则保持原样。
    /// 类的静态存储（<c>klass-&gt;static_fields</c>）也是这样一段：静态构造函数把相邻几个静态字段的初值并成一次 q 写
    /// （LeanTween 的 <c>tweenMaxSearch = -1; maxTweens = 400; maxSequences = 400; frameRendered = -1</c>）。
    /// </summary>
    /// <param name="reaching">写这一处的到达定义：写进去的值常是复用的 v 寄存器（几条路各装一颗常量、方法里多处赋值），单定义表看不穿它。
    /// 只读段的读在哪儿求值都是同一个值，按到达定义看穿不改语义（AnyRPG CombatTextController 的 <c>textColor = Color.yellow</c>）。</param>
    private static ImmutableArray<SemanticStatement>? TryRodataImageStore(
        SemanticStatement.StoreIntrinsic store,
        IConstantMemoryReader? memory,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? fields,
        TypeKey context,
        Func<SemanticExpression, SemanticExpression> reaching)
    {
        if (memory is null
            || fields is null
            || store.Name is not ("store.compound" or "store.unknown"))
        {
            return null;
        }

        // 成对写（`stp q0, q1, [x8]`）的每一路各是一次同宽的只读段读时，几路字节依次拼起来就是这一段的字面量
        // （sa WeaponId 的静态构造把十六个 int 静态字段的初值并成两条 `stp q`，每一路各从常量池读 16 字节）。
        var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
        if (store.Arguments.Length <= addressCount)
        {
            return null;
        }

        var values = store.Arguments[..^addressCount];
        var destination = store.Arguments[^addressCount];
        var offset = addressCount == 2 && SemanticConstants.TryInt64(store.Arguments[^1], out var at) ? at : 0L;
        // 写基址是对象里的一处内部地址（GamepadPanel..ctor：`x8 = this + 0x138; str q0, [x8]`）：按约定它定成 ref T，却不是对象本身，
        // 位移并回对象上，才落得到那颗值类型字段。
        if (UnknownStoreFolding.TryAddress(SemanticDefinitions.Deref(reaching(destination), definitions), out var root, out var displacement)
            && root.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue)
        {
            destination = root;
            offset += displacement;
        }

        var laneWidth = values.Length > 1 && store.AccessWidth > 0 ? store.AccessWidth / values.Length : 0;
        if (offset is < 0 or > int.MaxValue
            || values.Length > 1 && (store.AccessWidth <= 0 || store.AccessWidth % values.Length != 0))
        {
            return null;
        }

        var image = new List<byte>();
        SemanticExpression.RuntimeIntrinsic? load = null;
        foreach (var value in values)
        {
            if (PeelConversions(SemanticDefinitions.Deref(reaching(value), definitions)) is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.unknown",
                    Arguments: { Length: 2 } loadArguments
                } read)
            {
                return null;
            }

            // 读宽来自指令（ldr d 8、ldr q 16）；没记下时只有 compound 说得清是一颗 q 寄存器。
            var readWidth = read.AccessWidth > 0 ? read.AccessWidth : read.Name == "load.compound" ? 16 : 0;
            if (readWidth is not (8 or 16)
                || values.Length > 1 && readWidth != laneWidth
                || values.Length == 1 && store.AccessWidth > 0 && store.AccessWidth != readWidth
                || TryAddress(loadArguments) is not { } address
                || !memory.IsReadOnly(address, readWidth)
                || !memory.TryRead(address, readWidth, out var readBytes)
                || readBytes.Length < readWidth)
            {
                return null;
            }

            image.AddRange(readBytes.AsSpan(0, readWidth).ToArray());
            load ??= read;
        }

        var bytes = image.ToArray();
        var width = bytes.Length;
        if (load is null)
        {
            return null;
        }

        // 静态存储：按完整的静态字段表开窗，写成静态字段赋值。
        if (fields is IStaticFieldLookup statics
            && RuntimeStructureQueries.TryStaticStorageOwner(destination, definitions, statics, context) is { } staticOwner
            && statics.CompleteStaticFields(staticOwner) is { } staticLayout)
        {
            return ValueImageDecoding.Window(staticLayout, (int)offset, bytes.AsSpan(0, width), fields, null, load.Evidence.Union(store.Evidence))
                is { Length: > 0 } staticLeaves
                ? [
                    .. staticLeaves.Select(leaf => (SemanticStatement)new SemanticStatement.Assign(
                        leaf.Path.Skip(1).Aggregate(
                            (SemanticExpression)new SemanticExpression.Field(leaf.Path[0].Key, null, true, leaf.Path[0].Type, store.Evidence),
                            (receiver, nested) => new SemanticExpression.Field(nested.Key, receiver, false, nested.Type, store.Evidence)),
                        leaf.Value,
                        store.Evidence))
                ]
                : null;
        }

        // 目标是值本身（值局部 / 值类型字段）就在它里面开窗；是对象就先落到这一位移上的那个值类型字段。
        SemanticExpression owner;
        TypeKey ownerType;
        var start = (int)offset;
        switch (destination.Type)
        {
            case TypeConstraint.ManagedValue { Type: { } valueType }:
                owner = destination;
                ownerType = valueType;
                break;
            // 值类型元素的一维数组（`new Vector3[] { … }` 逐元素写字面量：`ldr x8, =(x, y); str x8, [arr, #92]`）：按元素体积算出是第几颗、
            // 在元素里的起点，就在那颗元素里开窗。以前落不到对象字段上就放弃，后面的 store 折叠把 8 字节写收成首字段
            // （trench GeneralAdvancedTechniques 的 `circleSm[5].x = 4.638379f`），y 静默丢了。跨过元素边界的写不收。
            case TypeConstraint.ManagedReference
                when ManagedArrayType.IsSingleDimensional(destination.Type)
                    && ManagedArrayType.TryElement(destination.Type, out var element)
                    && ArrayAddressing.ElementKey(element) is { } elementKey
                    && fields.IsValueType(elementKey, context) == true
                    && fields.UnboxedInstanceSize(elementKey, context) is int elementSize and > 0
                    && offset >= ManagedArrayType.VectorOffset
                    && (offset - ManagedArrayType.VectorOffset) % elementSize + width <= elementSize:
                owner = new SemanticExpression.ArrayElement(
                    destination,
                    new SemanticExpression.Constant(
                        (offset - ManagedArrayType.VectorOffset) / elementSize,
                        new TypeConstraint.Integer(32, Signedness.Signed, store.Evidence),
                        store.Evidence),
                    new TypeConstraint.ManagedValue(elementKey, store.Evidence),
                    store.Evidence);
                ownerType = elementKey;
                start = (int)((offset - ManagedArrayType.VectorOffset) % elementSize);
                break;
            case TypeConstraint.ManagedReference { Type: { } objectType }
                when fields.IsValueType(objectType, context) == false
                    && fields.FindInstanceField(objectType, offset, context) is { Type: TypeConstraint.ManagedValue { Type: { } fieldType } } field:
                owner = new SemanticExpression.Field(field.Key, destination, false, field.Type, store.Evidence);
                ownerType = fieldType;
                start = 0;
                break;
            default:
                return null;
        }

        if (ValueImageDecoding.Window(ownerType, start, bytes.AsSpan(0, width), fields, context, load.Evidence.Union(store.Evidence)) is not { Length: > 0 } leaves)
        {
            return null;
        }

        return [
            .. leaves.Select(leaf => (SemanticStatement)new SemanticStatement.Assign(
                leaf.Path.Aggregate(
                    owner,
                    (receiver, part) => new SemanticExpression.Field(part.Key, receiver, false, part.Type, store.Evidence)),
                leaf.Value,
                store.Evidence))
        ];
    }

    /// <summary>正在改写的语句位置：定义式只在这里重新求值仍得同一个值时才展开。</summary>
    private readonly record struct UseSite(SemanticValueStability Stability, int Block, int Index);

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IConstantMemoryReader? memory,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        UseSite? site,
        TypeConstraint returnType,
        TypeKey context,
        IInstanceFieldLookup? fields,
        FoldContext? foldContext,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local wide, Value: var loaded } kept
                when IsWideRegisterLoad(wide, loaded, foldContext) => kept,
            SemanticStatement.Assign assign => assign with
            {
                Value = FoldAssigned(
                    assign.Value,
                    assign.Target.Type,
                    memory,
                    abi,
                    definitions,
                    site,
                    foldContext,
                    ref folded,
                    // 按使用处整颗赋给的字段 / 数组元素定的型（见 TypeReadOnlyPhis）和那个目标一样是 metadata 定的。
                    assign.Target is SemanticExpression.Field or SemanticExpression.ArrayElement
                        || assign.Target is SemanticExpression.Local { Id: var useTyped } && foldContext?.UseTypedLocals.Contains(useTyped) == true,
                    fields,
                    context,
                    assign.Target)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, memory, foldContext, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = FoldAssigned(
                        value,
                        returnType,
                        memory,
                        abi,
                        definitions,
                        site,
                        foldContext,
                        ref folded,
                        preferFloat: false,
                        fields,
                        context)
                },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, memory, foldContext, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, memory, foldContext, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteStore(store, memory, foldContext, ref folded)
            },
            _ => statement
        };

    /// <summary>
    /// 赋值 / 返回的目标已经是 HFA 时，先按整颗聚合读 rodata。
    /// 否则 <c>new Color(1,1,1,1)</c> 的首 lane 会被 4 字节路径收成 <c>1f</c>。
    /// 0f 在标量启发式里会当成整数哨兵丢掉，但 Color / Vector 分量里它是合法字面量。
    /// </summary>
    private static SemanticExpression FoldAssigned(
        SemanticExpression expression,
        TypeConstraint expected,
        IConstantMemoryReader? memory,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        UseSite? site,
        FoldContext? foldContext,
        ref int folded,
        bool preferFloat,
        IInstanceFieldLookup? fields = null,
        TypeKey? context = null,
        SemanticExpression? target = null)
    {
        // 读得比类型宽（16 字节的 ldr q 进了一颗 12 字节的 Vector3 局部），而这颗局部又被整颗按更宽的写写进内存
        // （actor-controller IcoSphere.CreateVertices：stur q1 一次写 elem3.z 和整颗 elem4）：按类型收成构造就丢了多出来的那几路。
        // 先不收，留给写按字节切（只读段上的字节按目标叶子逐个取）。
        if (target is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var wideType } } wideTarget
            && foldContext?.WideValueLocals.Contains(wideTarget.Id) == true
            && PeelConversions(SemanticDefinitions.Deref(expression, definitions)) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" } wideLoad
            && (wideLoad.AccessWidth > 0 ? wideLoad.AccessWidth : wideLoad.Name == "load.compound" ? 16 : 0) is var loadWidth
            && fields?.UnboxedInstanceSize(wideType, context) is { } wideSize
            && loadWidth > wideSize)
        {
            return expression;
        }

        if (TryFoldRodataHfa(expression, expected, memory, abi, definitions, fields, context, target, ref folded, typed: preferFloat)
            is { } packed)
        {
            return packed;
        }

        // bool + float 这种非 HFA 值类型同样整颗躺在 rodata 上（ldr q / ldr d）。
        // 按实例字段的偏移把每一格读成字面量，收成 new T(...)。
        if (TryFoldRodataStruct(expression, expected, memory, definitions, fields, context, target, ref folded)
            is { } structured)
        {
            return structured;
        }

        // 比值类型窄的一次只读段访存（12 字节 Vector3 的 x/y 用一个 ldr d 搬）只写了前几格；上面没收成的话照原样留着，
        // 不能按访存寄存器自己的位型落成一个标量（0xC1800000_00000000 读成 double -33554432，再被当成三路广播）。
        if (IsNarrowRodataLoad(expression, expected, definitions, abi, fields, context))
        {
            return expression;
        }

        // 只读段上一次 4 字节的读进了浮点寄存器（`ldr s1, [x8, #0xb54]`），类型却因为别处的证据成了 Conflict：
        // 那是源码里的 float 字面量（内联进来的 Vector3.Angle 的 kEpsilonNormalSqrt = 1e-15f，好看启发式的量级窗口挡掉了它）。
        // 判据与只读段上 ldr d 那一路相同：最短十进制写法的有效数字不多。
        if (target is SemanticExpression.Local { Type: not (TypeConstraint.Float or TypeConstraint.Integer), PreferredName: [var bank, >= '0' and <= '9', ..] }
            && bank is 'v' or 's'
            && expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: 4, Arguments: { Length: >= 1 } singleArguments } single
            && memory is not null
            && TryAddress(singleArguments) is { } singleAddress
            && memory.IsReadOnly(singleAddress, 4)
            && memory.TryRead(singleAddress, 4, out var singleBytes)
            && ShortFloatLane(System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(singleBytes), single.Evidence) is { } shortSingle)
        {
            folded++;
            return shortSingle;
        }

        // 目标是元数据定型的字段 / 数组元素 / 方法返回值且类型为 float / double 时（排除仅因 d 寄存器宽标成 f64 的普通局部），
        // 只读段上对应宽度的读就是精确的 IEEE-754 浮点常量，不受「短小数位数」启发式限制。
        if (target is null or SemanticExpression.Field or SemanticExpression.ArrayElement
            && ProvenRodataFloat(PeelConversions(SemanticDefinitions.Deref(expression, definitions)), expected, memory) is { } provenFloat)
        {
            folded++;
            return provenFloat;
        }

        // 标量 float 目标（不承接高 lane，不在 WideLaneLocals 内）直接消费只读段 16 字节 load.compound 的第 0 条 lane
        // （例如 clang 用 `ldr q0, [rodata]` 加载常量向量但标量槽只用 s0：`float timer = (float)load.compound(page, off)`）。
        if (expected is TypeConstraint.Float { Width: 32 }
            && (target is not SemanticExpression.Local scalarFloatLocal
                || foldContext?.WideLaneLocals.Contains(scalarFloatLocal.Id) != true)
            && PeelConversions(SemanticDefinitions.Deref(expression, definitions)) is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound",
                Arguments: { Length: >= 1 } compoundFloatArgs
            } compoundFloatLoad
            && memory is not null
            && TryAddress(compoundFloatArgs) is { } compoundFloatAddress
            && memory.IsReadOnly(compoundFloatAddress, 4)
            && memory.TryRead(compoundFloatAddress, 4, out var compoundLane0Bytes))
        {
            var lane0Float = BitConverter.ToSingle(compoundLane0Bytes, 0);
            if (float.IsFinite(lane0Float))
            {
                folded++;
                return new SemanticExpression.Constant(
                    lane0Float,
                    new TypeConstraint.Float(32, compoundFloatLoad.Evidence),
                    compoundFloatLoad.Evidence);
            }
        }

        // 整数字段的初值同样在 rodata：`adrp + ldr d` 一次搬两个 int。
        // 目标已经是 8/16/32 位整数时按字段宽度读，不把 10 当成非规约 float。
        // 64 位不读：那一格经常是指针。
        if (TryRodataInteger(expression, expected, memory) is { } integerLiteral)
        {
            folded++;
            return integerLiteral;
        }

        // 顺着单赋值定义把 `x1 = x0` 的右侧展开：页地址常量、字段读、load 都因此在
        // 使用点可见，后面的空检查折叠、类初始化守卫折叠都建立在这份展开之上。
        // 但调用 / 分配绝不能抄到这里——`x0#N = Foo(); … x1 = x0#N` 展开后 Foo 会执行两次
        // （void 调用的 x0 φ 拷贝尤其常见）。这类拷贝交给紧随其后的 IdentityCopyFolding
        // 整方法改名，效果与展开一致而不复制副作用。
        // 定义式读字段 / 元素 / 局部时，只有从定义点到这里中间没人写过它们才能抄过来：
        // `v = o.f * 10; o.f = v; this.old = v` 里第二次写之后再读 o.f 就是另一个值了。
        var rewritten = Rewrite(expression, memory, foldContext, ref folded);
        var peeked = DerefStable(rewritten, definitions, site, foldContext);
        var floated = FloatIfNeeded(peeked, expected, ref folded, preferFloat);
        if (!ReferenceEquals(floated, peeked))
        {
            return floated;
        }

        // 未折成常量的 load.compound_part / load.register_lane 仍是内存/向量读的某一条 lane：
        // 若原式已经是承载该 lane 的局部（如循环回边上的 `v3 = v12`），保留该局部而非把 lane 读复制到另一基本块，
        // 避免下游字段折叠在循环体与回边上各建一份独立读。
        if (rewritten is SemanticExpression.Local
            && peeked is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.register_lane" })
        {
            return rewritten;
        }

        return ReferenceEquals(peeked, rewritten) || !HasSideEffects(peeked) ? peeked : rewritten;
    }

    private static SemanticExpression DerefStable(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        UseSite? site,
        FoldContext? foldContext)
    {
        var visited = new HashSet<int>();
        while (expression is SemanticExpression.Local local
            && visited.Add(local.Id)
            && definitions.TryGetValue(local.Id, out var definition))
        {
            if (site is { } use
                && (!use.Stability.IsStableAt(local.Id, definition, use.Block, use.Index)
                    || foldContext?.LoopBoundaries?.CrossesChangedOperands(local.Id, use.Block, use.Index, definition) == true && !IsInvariant(definition)))
            {
                break;
            }

            expression = definition;
        }

        return expression;
    }

    /// <summary>定义式不读局部 / 形参（常量、metadata、页地址、静态字段）：抄到哪里都是同一个求值。</summary>
    private static bool IsInvariant(SemanticExpression definition) =>
        !SemanticExpressionWalk.All(definition).Any(node => node is SemanticExpression.Local or SemanticExpression.Parameter);

    /// <summary>
    /// 单赋值局部定义在哪些自然循环的体里。拷贝点在其中某个循环之外时，定义式读的是最后一轮的局部（φ 前的旧值、
    /// 那一轮的比较掩码、读出的分量）：抄过去就把这些每轮一份的临时量拖到循环外，结构化之后它们成了循环外还活着的变量，
    /// 循环里同一个运算也分成「出口前算一次给循环外用」「回边上再算一次」两份。ImageSliceWithUV.ModifyMesh：调用前后的
    /// 栈上溢出 / 重读（向量化的 min / max）在调用只拿走 &amp;vertex 时按帧前递之后，第二个循环读的 min 成了
    /// <c>t = t635</c>，展开成 <c>bit(minX, position.x, minX &gt; position.x)</c>，输出成 <c>flag2 ? position.x : minX</c>。
    /// 不展开时这句拷贝交给 <see cref="IdentityCopyFolding"/> 整方法改名，用的就是那颗局部。
    /// </summary>
    private sealed class LoopBoundaries
    {
        private readonly Dictionary<int, int> _definedIn;
        private readonly List<HashSet<int>> _bodies;
        private readonly SemanticMethod _method;
        private Dictionary<int, List<int>>? _successors;
        private Dictionary<int, List<int>>? _predecessors;
        private Dictionary<int, HashSet<int>>? _assignedIn;

        private LoopBoundaries(Dictionary<int, int> definedIn, List<HashSet<int>> bodies, SemanticMethod method)
        {
            _definedIn = definedIn;
            _bodies = bodies;
            _method = method;
        }

        public static LoopBoundaries? For(SemanticMethod method)
        {
            var blocks = method.Blocks.ToDictionary(block => block.Id);
            var bodies = InductionPointerFolding.NaturalLoops(blocks, SemanticDominators.Compute(method))
                .Select(loop => loop.Body)
                .ToList();
            if (bodies.Count == 0)
            {
                return null;
            }

            var definedIn = new Dictionary<int, int>();
            var repeated = new HashSet<int>();
            foreach (var block in method.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local }
                        && !definedIn.TryAdd(local.Id, block.Id))
                    {
                        repeated.Add(local.Id);
                    }
                }
            }

            definedIn.Keys.Where(repeated.Contains).ToList().ForEach(id => definedIn.Remove(id));
            return new LoopBoundaries(definedIn, bodies, method);
        }

        public bool Leaves(int local, int useBlock) =>
            _definedIn.TryGetValue(local, out var block)
            && _bodies.Any(body => body.Contains(block) && !body.Contains(useBlock));

        /// <summary>
        /// 循环体里的定义式只抄给紧挨在出口边上的整值拷贝 <c>y = t</c>（用处块的前驱在这个循环里），而且那条路上定义式读的局部没被改写：
        /// 从定义所在块出发、不再经过它（再经过就是下一轮重新定义）到用处所在块的每条路径上，没有一块给它们赋值（定义块里排在定义之后的语句也算）。
        /// g3 ObjectBreak 底部测试的循环 `x2 = x + item.x` 之后出口边上 `y = x2` 满足，照常抄——不抄的话累加变量被拆成两个。
        /// 更远的用处（ImageSliceWithUV.ModifyMesh 第二个循环里读第一个循环的 min）不抄：抄过去是 `flag2 ? position.x : minX` 这种重算，
        /// 打乱出 SSA 的变量合并；回边改写过操作数的（以前的静默错码）同样挡住。
        /// </summary>
        public bool CrossesChangedOperands(int local, int useBlock, int useIndex, SemanticExpression definition)
        {
            if (!Leaves(local, useBlock) || !_definedIn.TryGetValue(local, out var definingBlock))
            {
                return false;
            }

            Prepare();
            if (!IsExitEdgeCopy(local, useBlock, useIndex, definingBlock))
            {
                return true;
            }

            var operands = SemanticExpressionWalk.All(definition).OfType<SemanticExpression.Local>().Select(item => item.Id).ToHashSet();
            if (SemanticExpressionWalk.All(definition).OfType<SemanticExpression.Parameter>().Any())
            {
                return true;
            }

            if (operands.Count == 0)
            {
                return false;
            }

            var blocks = _method.Blocks.ToDictionary(block => block.Id);
            var definingStatements = blocks[definingBlock].Statements;
            var at = definingStatements.ToList().FindIndex(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } && id == local);
            if (at < 0
                || definingStatements.Skip(at + 1).Any(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } && operands.Contains(assigned)))
            {
                return true;
            }

            var forward = Reach(definingBlock, _successors!, definingBlock);
            var backward = Reach(useBlock, _predecessors!, definingBlock);
            backward.Add(useBlock);
            forward.IntersectWith(backward);
            return forward.Any(block => operands.Any(operand => _assignedIn!.TryGetValue(operand, out var sites) && sites.Contains(block)));
        }

        /// <summary>用处那句是整值拷贝 <c>y = t</c>，所在块有前驱在定义所在的（某个不含用处块的）循环里。</summary>
        private bool IsExitEdgeCopy(int local, int useBlock, int useIndex, int definingBlock)
        {
            var block = _method.Blocks.FirstOrDefault(candidate => candidate.Id == useBlock);
            return block is not null
                && useIndex >= 0
                && useIndex < block.Statements.Length
                && block.Statements[useIndex] is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Local { Id: var copied } }
                && copied == local
                && _bodies.Any(body => body.Contains(definingBlock)
                    && !body.Contains(useBlock)
                    && (_predecessors!.GetValueOrDefault(useBlock) ?? []).Any(body.Contains));
        }

        private void Prepare()
        {
            if (_successors is not null)
            {
                return;
            }

            _successors = _method.Blocks.ToDictionary(block => block.Id, block => SemanticReachability.Successors(block).Concat(block.ExceptionSuccessors.IsDefault ? [] : block.ExceptionSuccessors).Distinct().ToList());
            _predecessors = _method.Blocks.ToDictionary(block => block.Id, _ => new List<int>());
            foreach (var (from, targets) in _successors)
            {
                foreach (var to in targets)
                {
                    if (_predecessors.TryGetValue(to, out var list))
                    {
                        list.Add(from);
                    }
                }
            }

            _assignedIn = [];
            foreach (var block in _method.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                    {
                        if (!_assignedIn.TryGetValue(target.Id, out var sites))
                        {
                            _assignedIn[target.Id] = sites = [];
                        }

                        sites.Add(block.Id);
                    }
                }
            }
        }

        /// <summary>从 <paramref name="start"/> 的邻居起沿边走到的块，不经过 <paramref name="barrier"/>。</summary>
        private static HashSet<int> Reach(int start, Dictionary<int, List<int>> edges, int barrier)
        {
            var seen = new HashSet<int>();
            var pending = new Stack<int>(edges.GetValueOrDefault(start) ?? []);
            while (pending.TryPop(out var next))
            {
                if (next == barrier || !seen.Add(next))
                {
                    continue;
                }

                foreach (var neighbour in edges.GetValueOrDefault(next) ?? [])
                {
                    pending.Push(neighbour);
                }
            }

            return seen;
        }
    }

    private static bool HasSideEffects(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(item => item switch
        {
            SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Lambda
                or SemanticExpression.Await => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.StartsWith("call.", StringComparison.Ordinal)
                || name.StartsWith("yield.", StringComparison.Ordinal)
                || name.StartsWith("alloc", StringComparison.Ordinal)
                || name.StartsWith("object_new", StringComparison.Ordinal),
            _ => false
        });

    /// <summary>
    /// 非 HFA 的小结构体（<c>bool</c> 后面跟 float）也是一次 <c>ldr q</c> / <c>ldr d</c>。
    /// 字段偏移来自 metadata，位型按字段类型读。对不上就保持原样。
    /// </summary>
    private static SemanticExpression? TryFoldRodataStruct(
        SemanticExpression expression,
        TypeConstraint expected,
        IConstantMemoryReader? memory,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? fields,
        TypeKey? context,
        SemanticExpression? target,
        ref int folded)
    {
        if (fields is null
            || memory is null
            || expected is not TypeConstraint.ManagedValue { Type: { } structType }
            || fields.IsValueType(structType, context) != true
            || fields.UnboxedInstanceSize(structType, context) is not int size
            || size is not (8 or 12 or 16))
        {
            return null;
        }

        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: { } name,
                Arguments: { Length: >= 1 } arguments
            } load
            || !IsRodataLoad(name, allowCompound: true)
            || TryAddress(arguments) is not { } address)
        {
            return null;
        }

        // 只读访存指令的宽度之内（ldr d 只搬 8 字节）；之外的字段这次没写，是目标原来的值。
        var width = load.AccessWidth > 0 ? Math.Min(size, load.AccessWidth) : size;
        if (!memory.TryRead(address, width, out var bytes)
            || bytes.Length < width
            || DecodeStructLiterals(structType, bytes.AsSpan(0, width), size, fields, context, load.Evidence, Untouched(target, load.Evidence)) is not { } lanes)
        {
            return null;
        }

        if (HfaValuePacking.Create(expected, lanes, load.Evidence) is not { } created)
        {
            return null;
        }

        folded++;
        return created;
    }

    /// <param name="size">值类型的体积；<paramref name="bytes"/> 比它短时，之后的字段由 <paramref name="untouched"/> 给出（读不到就不收）。</param>
    private static List<SemanticExpression>? DecodeStructLiterals(
        TypeKey structType,
        ReadOnlySpan<byte> bytes,
        int size,
        IInstanceFieldLookup fields,
        TypeKey? context,
        EvidenceSet evidence,
        Func<InstanceFieldBinding, SemanticExpression?>? untouched)
    {
        var lanes = new List<SemanticExpression>();
        var cursor = 0;
        while (cursor < size)
        {
            if (fields.FindInstanceField(structType, cursor, context) is not { } binding)
            {
                if (cursor < bytes.Length && bytes[cursor] != 0)
                {
                    return null;
                }

                cursor++;
                continue;
            }

            if (FieldPayload(binding.Type, fields, context) is not { } payload)
            {
                return null;
            }

            if (cursor >= bytes.Length)
            {
                if (untouched?.Invoke(binding) is not { } kept)
                {
                    return null;
                }

                lanes.Add(kept);
            }
            else if (cursor + payload.Width > bytes.Length
                || DecodeScalar(bytes.Slice(cursor, payload.Width), payload, evidence) is not { } literal)
            {
                return null;
            }
            else
            {
                lanes.Add(literal);
            }

            cursor += payload.Width;
        }

        return lanes.Count >= 2 ? lanes : null;
    }

    /// <summary>
    /// 这次没写到的字段写成目标自己的那个字段（<c>T = new Vector3(0f, -16f, T.z)</c>，与只写 x/y 等价）。
    /// 目标要能无副作用地再求值一次：局部、静态字段、局部 / 形参上的字段链、下标是局部 / 形参 / 常量的数组元素。
    /// </summary>
    private static Func<InstanceFieldBinding, SemanticExpression?>? Untouched(SemanticExpression? target, EvidenceSet evidence) =>
        target is not null && IsPureTarget(target)
            ? binding => new SemanticExpression.Field(binding.Key, target, false, binding.Type, evidence)
            : null;

    private static bool IsPureTarget(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => receiver is SemanticExpression.Parameter || IsPureTarget(receiver),
            SemanticExpression.ArrayElement { Second: null, Array: var array, Index: var index } =>
                IsPureTarget(array) && index is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant,
            _ => false
        };

    /// <summary>值类型目标的一次只读段访存比它窄（访存宽度已知）。</summary>
    private static bool IsNarrowRodataLoad(
        SemanticExpression expression,
        TypeConstraint expected,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IAbiLayoutClassifier? abi,
        IInstanceFieldLookup? fields,
        TypeKey? context)
    {
        if (expected is not TypeConstraint.ManagedValue { Type: { } structType }
            || PeelConversions(SemanticDefinitions.Deref(expression, definitions)) is not SemanticExpression.RuntimeIntrinsic { Name: { } name, AccessWidth: > 0 and var width }
            || !IsRodataLoad(name, allowCompound: true))
        {
            return false;
        }

        var size = fields?.IsValueType(structType, context) == true && fields.UnboxedInstanceSize(structType, context) is int unboxed
            ? unboxed
            : HfaValuePacking.HomogeneousCount(expected, abi) is > 1 and var count
                ? count * (HfaValuePacking.ElementType(expected, abi, EvidenceSet.Empty) is TypeConstraint.Float { Width: 64 } ? 8 : 4)
                : 0;
        return width < size;
    }

    private readonly record struct ScalarPayload(TypeConstraint Type, int Width, bool Floating, bool Boolean);

    private static ScalarPayload? FieldPayload(
        TypeConstraint type,
        IInstanceFieldLookup fields,
        TypeKey? context)
    {
        switch (type)
        {
            case TypeConstraint.Integer { Width: 1 }:
                return new ScalarPayload(type, 1, false, true);
            case TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer:
                return new ScalarPayload(type, integer.Width / 8, false, false);
            case TypeConstraint.Float { Width: 32 or 64 } floating:
                return new ScalarPayload(type, floating.Width / 8, true, false);
            case TypeConstraint.Enum enumeration:
                var enumWidth = enumeration.Underlying is TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } underlying
                    ? underlying.Width / 8
                    : 4;
                return new ScalarPayload(type, enumWidth, false, false);
            case TypeConstraint.ManagedValue { Type: { } key }
                when fields.UnboxedInstanceSize(key, context) is int size && size is 1 or 2 or 4 or 8
                    && fields is IValueTypePartLookup parts
                    && parts.FindInstanceFieldByLayoutIndex(key, 0, context) is { } inner
                    && parts.FindInstanceFieldByLayoutIndex(key, 1, context) is null:
                if (string.Equals(key.Name, "Boolean", StringComparison.Ordinal) || size == 1)
                {
                    return new ScalarPayload(type, 1, false, true);
                }

                if (inner.Type is TypeConstraint.Float)
                {
                    return new ScalarPayload(inner.Type, size, true, false);
                }

                if (string.Equals(inner.Key.Name, "value__", StringComparison.Ordinal)
                    || inner.Type is TypeConstraint.Integer or TypeConstraint.Enum)
                {
                    return new ScalarPayload(type, size, false, false);
                }

                return null;
            default:
                return null;
        }
    }

    private static SemanticExpression? DecodeScalar(
        ReadOnlySpan<byte> bytes,
        ScalarPayload payload,
        EvidenceSet evidence)
    {
        if (payload.Boolean)
        {
            if (bytes.Length < 1 || bytes[0] > 1)
            {
                return null;
            }

            return new SemanticExpression.Constant(
                bytes[0] != 0,
                new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                evidence);
        }

        if (payload.Floating && payload.Width == 4)
        {
            var bits = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes);
            if (bits == 0)
            {
                return new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence);
            }

            return TryNiceFloat(bits) is { } literal
                ? new SemanticExpression.Constant(literal, new TypeConstraint.Float(32, evidence), evidence)
                : null;
        }

        if (payload.Floating && payload.Width == 8)
        {
            var bits = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes);
            if (bits == 0)
            {
                return new SemanticExpression.Constant(0d, new TypeConstraint.Float(64, evidence), evidence);
            }

            return TryNiceDouble(bits) is { } literal
                ? new SemanticExpression.Constant(literal, new TypeConstraint.Float(64, evidence), evidence)
                : null;
        }

        if (payload.Width is not (1 or 2 or 4))
        {
            return null;
        }

        long signed = payload.Width switch
        {
            1 => (sbyte)bytes[0],
            2 => System.Buffers.Binary.BinaryPrimitives.ReadInt16LittleEndian(bytes),
            _ => System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(bytes)
        };
        if (signed is < -1_000_000 or > 1_000_000)
        {
            return null;
        }

        return new SemanticExpression.Constant(signed, payload.Type, evidence);
    }

    private static SemanticExpression? TryFoldRodataHfa(
        SemanticExpression expression,
        TypeConstraint expected,
        IConstantMemoryReader? memory,
        IAbiLayoutClassifier? abi,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? fields,
        TypeKey? context,
        SemanticExpression? target,
        ref int folded,
        bool typed = false)
    {
        var count = HfaValuePacking.HomogeneousCount(expected, abi);
        if (count <= 1 || memory is null)
        {
            return null;
        }

        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: { } name,
                Arguments: { Length: >= 1 } arguments
            } load
            || !IsRodataLoad(name, allowCompound: true)
            || TryAddress(arguments) is not { } address)
        {
            return null;
        }

        var element = HfaValuePacking.ElementType(expected, abi, load.Evidence);
        var wide = element is TypeConstraint.Float { Width: 64 };
        var stride = wide ? 8 : 4;
        // 只读访存指令搬了几路（12 字节 Vector3 的 x/y 是一个 ldr d）；之后的几路这次没写，是目标原来的分量。
        var loaded = load.AccessWidth > 0 ? Math.Min(count, load.AccessWidth / stride) : count;
        if (loaded == 0
            || !memory.TryRead(address, loaded * stride, out var bytes)
            || bytes.Length < loaded * stride)
        {
            return null;
        }

        var lanes = new SemanticExpression[count];
        if (loaded < count)
        {
            if (Untouched(target, load.Evidence) is not { } untouched
                || expected is not TypeConstraint.ManagedValue { Type: { } structType }
                || fields is null)
            {
                return null;
            }

            for (var index = loaded; index < count; index++)
            {
                if (fields.FindInstanceField(structType, index * stride, context) is not { } binding
                    || untouched(binding) is not { } kept)
                {
                    return null;
                }

                lanes[index] = kept;
            }
        }

        for (var index = 0; index < loaded; index++)
        {
            var slice = bytes.AsSpan(index * stride, stride);
            if (wide)
            {
                double? d64;
                if (typed)
                {
                    var raw = BitConverter.ToDouble(slice);
                    d64 = double.IsFinite(raw) ? raw : null;
                }
                else
                {
                    d64 = TryHfaDouble(slice);
                }

                if (d64 is not { } value)
                {
                    return null;
                }

                lanes[index] = new SemanticExpression.Constant(value, element, load.Evidence);
            }
            else if ((typed ? TryTypedFloat(slice) : TryHfaFloat32(slice)) is { } f32)
            {
                lanes[index] = new SemanticExpression.Constant(f32, element, load.Evidence);
            }
            else
            {
                return null;
            }
        }

        if (HfaValuePacking.Create(expected, lanes, load.Evidence) is not { } created)
        {
            return null;
        }

        folded++;
        return created;
    }

    private static float? TryHfaFloat32(ReadOnlySpan<byte> bytes)
    {
        if (bytes.Length < 4)
        {
            return null;
        }

        var bits = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes);
        return bits == 0 ? 0f : TryNiceFloat(bits);
    }

    private static double? TryHfaDouble(ReadOnlySpan<byte> bytes)
    {
        if (bytes.Length < 8)
        {
            return null;
        }

        var bits = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        return bits == 0 ? 0d : TryNiceDouble(bits);
    }

    private static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            if (expression is not SemanticExpression.Unary unary
                || unary.Operator is "!" or "~" or "as")
            {
                return expression;
            }

            expression = unary.Operand;
        }

        return expression;
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IConstantMemoryReader? memory,
        FoldContext? foldContext,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], memory, foldContext, ref folded);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticExpression> RewriteStore(
        SemanticStatement.StoreIntrinsic store,
        IConstantMemoryReader? memory,
        FoldContext? foldContext,
        ref int folded)
    {
        var rewritten = Rewrite(store.Arguments, memory, foldContext, ref folded);
        if (rewritten.IsDefaultOrEmpty)
        {
            return rewritten;
        }

        // 16 字节 q 写的值不能先收成首 lane，否则后面相邻字段的字面量就没了。
        if (store.Name == "store.compound"
            && store.Arguments.Length == 3
            && store.Arguments[1] is not SemanticExpression.Constant)
        {
            return rewritten;
        }

        var value = FloatIfNeeded(rewritten[0], rewritten[0].Type, ref folded, preferFloat: true);
        if (ReferenceEquals(value, rewritten[0]))
        {
            return rewritten;
        }

        var builder = rewritten.ToBuilder();
        builder[0] = value;
        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IConstantMemoryReader? memory,
        FoldContext? foldContext,
        ref int folded)
    {
        if (expression is SemanticExpression.Constant { Value: double raw }
            && TryRecoverFloat32(raw) is { } literal)
        {
            folded++;
            return new SemanticExpression.Constant(
                literal,
                new TypeConstraint.Float(32, expression.Evidence),
                expression.Evidence);
        }

        if (TrySplatLane(expression) is { } splat)
        {
            folded++;
            return splat;
        }

        if (memory is not null && TryReadOnlyLane(expression, memory, foldContext) is { } laneConstant)
        {
            folded++;
            return laneConstant;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: { } name,
                Arguments: { Length: >= 1 } arguments
            } load
            && IsRodataLoad(name, allowCompound: false)
            && memory is not null)
        {
            if (TryConditionalRodata(load, memory, foldContext?.Definitions) is { } selected)
            {
                folded++;
                return selected;
            }

            // `ldr d` 标成 float64：8 字节里是两个字段字面量，或一颗 double。
            // 先按 double，再按两格；不能只留前 4 字节。指令本身只读 4 字节（`ldr s1`，类型推断却定成 f64）时不是这一路。
            if (load.Type is TypeConstraint.Float { Width: 64 }
                && load.AccessWidth != 4
                && TryAddress(arguments) is { } pairAddress
                && memory.IsReadOnly(pairAddress, 8)
                && memory.TryRead(pairAddress, 8, out var pairBytes))
            {
                // 若 8 字节同时匹配“两个极短 float32 字面量（如 packed Vector2(0f, 1f)）”与“很小的 double 分数（1/128 = 0.0078125）”，
                // 优先看哪种十进制有效数字显著更短，避免把打包 Vector2 劫持成单个 double。
                var pair = TryLiteralPair(pairBytes, load.Evidence);
                if (TryNiceDouble(pairBytes) is { } pairedDouble
                    && (pair is null
                        || SignificantDigits(pairedDouble.ToString("R", System.Globalization.CultureInfo.InvariantCulture)) <= PairDigits(pair)))
                {
                    folded++;
                    return new SemanticExpression.Constant(
                        pairedDouble,
                        new TypeConstraint.Float(64, load.Evidence),
                        load.Evidence);
                }

                // 量级窗口外的 double（Clipper 的 HORIZONTAL = -3.4E+38）与两格读法比最短十进制写法的位数：
                if (ShortDoubleDigits(pairBytes) is var (shortDouble, doubleDigits)
                    && (pair is null || doubleDigits < PairDigits(pair)))
                {
                    folded++;
                    return new SemanticExpression.Constant(
                        shortDouble,
                        new TypeConstraint.Float(64, load.Evidence),
                        load.Evidence);
                }

                if (pair is not null)
                {
                    folded++;
                    return pair;
                }
            }
            else if ((IsFloatTyped(load) || load.AccessWidth is 0 or 4)
                && load.Type is not (TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference or TypeConstraint.NativePointer)
                && TryAddress(arguments) is { } address
                && memory.IsReadOnly(address, 4)
                && memory.TryRead(address, 4, out var floatBytes)
                && (IsFloatTyped(load) || IsReadOnlySingle(load, address, memory)
                    ? TryTypedFloat(floatBytes)
                    : TryNiceFloat(floatBytes)) is { } floatValue)
            {
                folded++;
                return new SemanticExpression.Constant(
                    floatValue,
                    new TypeConstraint.Float(32, load.Evidence),
                    load.Evidence);
            }

            // 先试 4 字节：0.15f 这类不能按 8 字节误收成非规约 double。
            // 严格遵守 AccessWidth 与类型约束：4 字节读（如 ldr s 读 NaN/Inf）绝不能越界读 8 字节，整数/指针读绝不能被劫持成 double。
            if (load.AccessWidth is 0 or 8
                && load.Type is not (TypeConstraint.Float { Width: 32 } or TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.ManagedReference or TypeConstraint.NativePointer)
                && TryAddress(arguments) is { } wideAddress
                && memory.IsReadOnly(wideAddress, 8)
                && memory.TryRead(wideAddress, 8, out var doubleBytes)
                && TryNiceDouble(doubleBytes) is { } doubleValue)
            {
                folded++;
                return new SemanticExpression.Constant(
                    doubleValue,
                    new TypeConstraint.Float(64, load.Evidence),
                    load.Evidence);
            }

            // 不可写段上 8 字节的浮点读（ldr d；寄存器当向量用时定成 f128）是编译期常量，好看启发式的量级窗口却挡掉了
            // 4e-12、1e18、1e-10f 这类源码里照样写的数。是一颗 double 还是两个 float，看哪种读法的最短十进制写法位数少：
            // 源码字面量只有几位，别的位型要十几位。
            if ((load.AccessWidth == 8 ? load.Type is TypeConstraint.Float : load.Type is TypeConstraint.Float { Width: 64 })
                && TryAddress(arguments) is { } literalAddress
                && memory.IsReadOnly(literalAddress, 8)
                && memory.TryRead(literalAddress, 8, out var literalBytes)
                && TryShortLiteral(literalBytes, load.Evidence) is { } shortLiteral)
            {
                folded++;
                return shortLiteral;
            }
        }

        // fcmp 只有标量形式：d 寄存器读进来比较的只读 8 字节就是一颗 double，不用看长得好不好看（17.0 / 9.0 的 1.888…）。
        if (expression is SemanticExpression.Binary { Operator: "compare.f" } compared
            && (ComparedDouble(compared.Left, memory) is not null || ComparedDouble(compared.Right, memory) is not null))
        {
            folded++;
            return Rewrite(
                compared with
                {
                    Left = ComparedDouble(compared.Left, memory) ?? compared.Left,
                    Right = ComparedDouble(compared.Right, memory) ?? compared.Right
                },
                memory,
                foldContext,
                ref folded);
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Rewrite(nested, memory, foldContext, ref folded)
                    : null,
                Arguments = RewriteCallArguments(call, memory, foldContext, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? Rewrite(nested, memory, foldContext, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => FloatBinary(
                binary with
                {
                    Left = ProvenRodataFloat(binary.Left, binary.Type, memory) is { } leftFloat
                        ? Count(leftFloat, ref folded)
                        : Rewrite(binary.Left, memory, foldContext, ref folded),
                    Right = ProvenRodataFloat(binary.Right, binary.Type, memory) is { } rightFloat
                        ? Count(rightFloat, ref folded)
                        : Rewrite(binary.Right, memory, foldContext, ref folded)
                },
                ref folded),
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, memory, foldContext, ref folded) },
            SemanticExpression.NewObject created =>
                created with { Arguments = RewriteConstructorArguments(created, memory, foldContext, ref folded) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, memory, foldContext, ref folded) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, memory, foldContext, ref folded),
                Index = Rewrite(element.Index, memory, foldContext, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, memory, foldContext, ref folded) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambda(lambda.Body, memory, foldContext, ref folded)
            },
            _ => expression
        };
    }

    /// <summary>
    /// 构造的形参是 float（Color / Vector 的分量）时，只读段上读进 W 寄存器再 <c>fmov</c> 的 4 字节（<c>ldr w9, [page, #0x628]</c>，读本身定成 int）
    /// 就是 float 字面量：按形参定的型，235/255 这类有效数字多的也照收（QuestGiverComponent 的 Color.yellow.g）。
    /// 形参表没记下时，别的实参全是 float 也算。
    /// </summary>
    private static ImmutableArray<SemanticExpression> RewriteConstructorArguments(
        SemanticExpression.NewObject created,
        IConstantMemoryReader? memory,
        FoldContext? foldContext,
        ref int folded)
    {
        var arguments = Rewrite(created.Arguments, memory, foldContext, ref folded);
        if (memory is null || arguments.Length < 2)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            var floatSlot = !created.ParameterTypes.IsDefaultOrEmpty && created.ParameterTypes.Length == builder.Count
                ? created.ParameterTypes[index] is TypeConstraint.Float { Width: 32 }
                : Enumerable.Range(0, builder.Count).Where(other => other != index).All(other => builder[other].Type is TypeConstraint.Float { Width: 32 });
            if (floatSlot
                && builder[index] is SemanticExpression.RuntimeIntrinsic { Name: { } name, Arguments: { Length: >= 1 } loadArguments, AccessWidth: 0 or 4 } load
                && IsRodataLoad(name, allowCompound: false)
                && TryAddress(loadArguments) is { } address
                && memory.IsReadOnly(address, 4)
                && memory.TryRead(address, 4, out var bytes)
                && TryTypedFloat(bytes) is { } value)
            {
                builder[index] = new SemanticExpression.Constant(value, new TypeConstraint.Float(32, load.Evidence), load.Evidence);
                folded++;
            }
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Count(SemanticExpression expression, ref int folded)
    {
        folded++;
        return expression;
    }

    /// <summary>
    /// 用处已证明是 <c>float</c> / <c>double</c>（形参、赋值目标、返回类型或浮点二元运算）时，
    /// 只读段上宽度相符的读直接按 IEEE-754 位型解码为浮点字面量，不走小数位数启发式。
    /// </summary>
    private static SemanticExpression? ProvenRodataFloat(
        SemanticExpression operand,
        TypeConstraint expected,
        IConstantMemoryReader? memory)
    {
        if (memory is null
            || expected is not TypeConstraint.Float { Width: var bits }
            || bits is not (32 or 64)
            || operand is not SemanticExpression.RuntimeIntrinsic { Name: { } name, Arguments: { Length: >= 1 } arguments } load
            || !IsRodataLoad(name, allowCompound: false)
            || TryAddress(arguments) is not { } address)
        {
            return null;
        }

        var byteWidth = bits / 8;
        if (load.AccessWidth > 0 && load.AccessWidth != byteWidth)
        {
            return null;
        }

        if (!memory.IsReadOnly(address, byteWidth) || !memory.TryRead(address, byteWidth, out var bytes))
        {
            return null;
        }

        if (bits == 64)
        {
            var value = BitConverter.ToDouble(bytes, 0);
            return double.IsFinite(value)
                ? new SemanticExpression.Constant(value, new TypeConstraint.Float(64, load.Evidence), load.Evidence)
                : null;
        }

        var single = BitConverter.ToSingle(bytes, 0);
        return float.IsFinite(single)
            ? new SemanticExpression.Constant(single, new TypeConstraint.Float(32, load.Evidence), load.Evidence)
            : null;
    }

    private static ImmutableArray<SemanticExpression> RewriteCallArguments(
        SemanticExpression.Call call,
        IConstantMemoryReader? memory,
        FoldContext? foldContext,
        ref int folded)
    {
        var arguments = Rewrite(call.Arguments, memory, foldContext, ref folded);
        if (memory is null || call.ParameterTypes.IsDefaultOrEmpty)
        {
            return arguments;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        var count = Math.Min(arguments.Length, call.ParameterTypes.Length);
        for (var index = 0; index < count; index++)
        {
            if (ProvenRodataFloat(arguments[index], call.ParameterTypes[index], memory) is { } literal)
            {
                (builder ??= arguments.ToBuilder())[index] = literal;
                folded++;
            }
        }

        return builder is null ? arguments : builder.ToImmutable();
    }

    private static SemanticExpression? ComparedDouble(SemanticExpression operand, IConstantMemoryReader? memory)
    {
        if (memory is null
            || operand is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Type: TypeConstraint.Float { Width: 64 } type, AccessWidth: 8, Arguments: var arguments } load
            || TryAddress(arguments) is not { } address
            || !memory.IsReadOnly(address, 8)
            || !memory.TryRead(address, 8, out var bytes))
        {
            return null;
        }

        var value = BitConverter.ToDouble(bytes, 0);
        return double.IsFinite(value) ? new SemanticExpression.Constant(value, type, load.Evidence) : null;
    }

    private static ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        IConstantMemoryReader? memory,
        FoldContext? foldContext,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        var definitions = new Dictionary<int, SemanticExpression>();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                memory,
                abi: null,
                definitions,
                site: null,
                new TypeConstraint.Unknown(EvidenceSet.Empty),
                default,
                null,
                foldContext,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression FloatBinary(
        SemanticExpression.Binary binary,
        ref int folded)
    {
        var floatOp = binary.Operator is "+f" or "-f" or "*f" or "/f" or "compare.f";
        var relational = binary.Operator is "<" or "<=" or ">" or ">=";
        if (!floatOp && !relational)
        {
            return binary;
        }

        // compare.f 的结果类型是标志位，不是 float。操作数一侧却经常是
        // `mov xn, #位型` + `fmov dn, xn` 搬进来的 double 编码。
        // 条件码折成 `<` 之后也一样：另一侧已经是 float 才收。
        var prefer = floatOp
            || IsFloatish(binary.Left)
            || IsFloatish(binary.Right);
        if (!prefer)
        {
            return binary;
        }

        return binary with
        {
            Left = FloatIfNeeded(binary.Left, OperandFloatType(binary.Right), ref folded, true),
            Right = FloatIfNeeded(binary.Right, OperandFloatType(binary.Left), ref folded, true)
        };
    }

    private static bool IsFloatish(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float
        || expression is SemanticExpression.Constant { Value: float or double }
        || expression is SemanticExpression.Binary
        {
            Operator: "+f" or "-f" or "*f" or "/f"
        };

    private static TypeConstraint? OperandFloatType(SemanticExpression sibling) =>
        sibling.Type as TypeConstraint.Float;

    private static SemanticExpression FloatIfNeeded(
        SemanticExpression expression,
        TypeConstraint? type,
        ref int folded,
        bool preferFloat = false)
    {
        if (type is not TypeConstraint.Float && !preferFloat)
        {
            return expression;
        }

        var candidate = PeelSimdDup(expression);
        if (candidate is not SemanticExpression.Constant { Value: { } value })
        {
            return expression;
        }

        if (TryIntegerBits(value) is { } bits32 && TryNiceFloat(bits32) is { } decoded32)
        {
            folded++;
            return new SemanticExpression.Constant(
                decoded32,
                type is TypeConstraint.Float { Width: 32 }
                    ? type
                    : new TypeConstraint.Float(32, expression.Evidence),
                expression.Evidence);
        }

        if (TryIntegerBits64(value) is { } bits64
            && bits64 > uint.MaxValue
            && TryNiceDouble(bits64) is { } decoded64)
        {
            folded++;
            return new SemanticExpression.Constant(
                decoded64,
                type is TypeConstraint.Float { Width: 64 }
                    ? type
                    : new TypeConstraint.Float(64, expression.Evidence),
                expression.Evidence);
        }

        return expression;
    }

    /// <summary>
    /// SIMD <c>dup</c> 之后取 lane：<c>load.compound_part(1f, i)</c> 源码就是那个标量。
    /// 只收已经是「好看的」浮点立即数；寄存器里的真向量仍留给 HFA 按字段名收。
    /// </summary>
    private static SemanticExpression? TrySplatLane(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var source, ..]
            })
        {
            return null;
        }

        if (source is not SemanticExpression.Constant { Value: { } value } constant)
        {
            return null;
        }

        if (value is float f32 && TryNiceFloat(BitConverter.SingleToUInt32Bits(f32)) is { } nice32)
        {
            return new SemanticExpression.Constant(
                nice32,
                new TypeConstraint.Float(32, expression.Evidence),
                expression.Evidence.Union(constant.Evidence));
        }

        if (value is double f64
            && (float)f64 == f64
            && TryNiceFloat(BitConverter.SingleToUInt32Bits((float)f64)) is { } nice64)
        {
            return new SemanticExpression.Constant(
                nice64,
                new TypeConstraint.Float(32, expression.Evidence),
                expression.Evidence.Union(constant.Evidence));
        }

        return null;
    }

    /// <summary>
    /// SIMD <c>dup</c> 把同一个立即数填进向量。赋给 float 字段时，源码写的是
    /// <c>50f</c>，不是 <c>arm64.dup(0x42480000)</c>。
    /// </summary>
    private static SemanticExpression PeelSimdDup(SemanticExpression expression)
    {
        while (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.dup",
                Arguments: [var inner]
            })
        {
            expression = inner;
        }

        return expression;
    }

    private static ulong? TryIntegerBits64(object value) => value switch
    {
        ulong number => number,
        long number => unchecked((ulong)number),
        uint number => number,
        int number => unchecked((uint)number),
        nuint number => number,
        nint number => unchecked((ulong)(long)number),
        _ => null
    };

    /// <summary>
    /// ARM64 把 float 放进 64 位寄存器时高 32 位清零。解码器若按 double 去解，
    /// <c>0.5f</c>（<c>0x3F000000</c>）会变成 <c>3.1E-322</c> 这种非规约数。
    /// 只认这个 ABI 形状：高 32 位为 0、低 32 位又是「好看的」float32。
    /// 整数字面量仍走按目标类型收浮点的路径，避免把偏移/计数收成浮点。
    /// </summary>
    public static float? TryRecoverFloat32(object? value)
    {
        if (value is not double number)
        {
            return null;
        }

        var bits = unchecked((ulong)BitConverter.DoubleToInt64Bits(number));
        return bits >> 32 == 0
            ? TryNiceFloat(unchecked((uint)bits))
            : null;
    }

    internal static uint? TryIntegerBitsForEmit(object? value) =>
        value is null ? null : TryIntegerBits(value);

    private static uint? TryIntegerBits(object value) => value switch
    {
        int number => unchecked((uint)number),
        uint number => number,
        long number when number is >= int.MinValue and <= uint.MaxValue =>
            unchecked((uint)number),
        ulong number when number <= uint.MaxValue => (uint)number,
        nint number when number is >= int.MinValue and <= int.MaxValue =>
            unchecked((uint)(int)number),
        nuint number when number <= uint.MaxValue => (uint)number,
        _ => null
    };

    /// <summary>
    /// 只读段上一次 16 字节读（<c>ldr q</c> 装两个 double / 四个 float 字面量）之后按 lane 取：那条 lane 的字节就在
    /// 读的地址加 lane 位移上，宽度取自 lane 本身（<c>AccessWidth</c> 或 lane 类型）。只认只读段——可写的数据段运行期会变。
    /// 8 字节的 <c>ldr d</c> 一样（一次装两个 float 再 <c>stur d0</c> 写进 Vector3 的 y、z）：这次读按 double 看是乱码，
    /// 按 lane 看才是字面量。lane 得整条落在这次读的宽度里（指令宽度，没记下时按读出来的类型）。
    /// </summary>
    private static SemanticExpression? TryReadOnlyLane(SemanticExpression expression, IConstantMemoryReader memory, FoldContext? foldContext)
    {
        // 只读段上的读与位置无关：只写一次的局部就是那次 q / d 读。
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [SemanticExpression.Local source, var laneOfSource]
            } viaLocal
            && foldContext?.Definitions is { } definitions
            && definitions.TryGetValue(source.Id, out var defined)
            && defined is SemanticExpression.RuntimeIntrinsic { Name: var definedName }
            && IsRodataLoad(definedName, allowCompound: true))
        {
            expression = viaLocal with { Arguments = [defined, laneOfSource] };
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [SemanticExpression.RuntimeIntrinsic { Name: var loadName, Arguments: var loadArguments } load, var laneIndex]
            } part
            || !IsRodataLoad(loadName, allowCompound: true)
            || !SemanticConstants.TryInt64(laneIndex, out var position)
            || position < 0
            || (part.AccessWidth > 0 ? part.AccessWidth : Analyst.ProposalVerifier.WidthOf(part.Type)) is var width && width is not (4 or 8)
            || (load.AccessWidth > 0 ? load.AccessWidth : loadName == "load.compound" ? 16 : Analyst.ProposalVerifier.WidthOf(load.Type)) is var loaded
                && (loaded is not (8 or 16) || (position + 1) * width > loaded)
            || TryAddress(loadArguments) is not { } address
            || !memory.IsReadOnly(address, loaded)
            || !memory.TryRead(address + (ulong)(position * width), width, out var bytes)
            || bytes.Length < width)
        {
            return null;
        }

        object? value = (part.Type, width) switch
        {
            (TypeConstraint.Float { Width: 64 }, 8) => BitConverter.ToDouble(bytes),
            (TypeConstraint.Float { Width: 32 }, 4) => BitConverter.ToSingle(bytes),
            (TypeConstraint.Integer { Width: 64 }, 8) => BitConverter.ToInt64(bytes),
            (TypeConstraint.Integer { Width: 32 }, 4) => (long)BitConverter.ToInt32(bytes),
            _ => null
        };
        return value is null ? null : new SemanticExpression.Constant(value, part.Type, part.Evidence);
    }

    private static bool IsRodataLoad(string name, bool allowCompound) =>
        name == "load.unknown"
        || allowCompound && name == "load.compound";

    /// <summary>
    /// 赋给整数 / 布尔字段的 rodata 读就是源码字面量。<c>MaxErrorCount = 10</c>
    /// 的位型按 float 看是非规约数，按字段宽度看才是 10。
    /// </summary>
    private static SemanticExpression? TryRodataInteger(
        SemanticExpression expression,
        TypeConstraint expected,
        IConstantMemoryReader? memory)
    {
        var integer = expected as TypeConstraint.Integer
            ?? expression.Type as TypeConstraint.Integer;
        if (expected is TypeConstraint.Enum)
        {
            integer = new TypeConstraint.Integer(32, Signedness.Signed, expression.Evidence);
        }

        if (memory is null
            || integer is not { Width: var bits, Signedness: var signedness }
            || bits is not (1 or 8 or 16 or 32)
            || expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments: var arguments
            } load
            || !IsRodataLoad(name, allowCompound: false)
            || TryAddress(arguments) is not { } address)
        {
            return null;
        }

        var size = bits == 1 ? 1 : bits / 8;
        if (!memory.TryRead(address, size, out var bytes) || bytes.Length < size)
        {
            return null;
        }

        object value = bits switch
        {
            1 => bytes[0] != 0,
            8 => signedness == Signedness.Signed ? (object)(sbyte)bytes[0] : (object)bytes[0],
            16 => signedness == Signedness.Signed
                ? System.Buffers.Binary.BinaryPrimitives.ReadInt16LittleEndian(bytes)
                : (object)System.Buffers.Binary.BinaryPrimitives.ReadUInt16LittleEndian(bytes),
            _ => signedness == Signedness.Signed
                ? System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(bytes)
                : (object)System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes)
        };
        return new SemanticExpression.Constant(
            value,
            new TypeConstraint.Integer(bits, signedness, load.Evidence),
            load.Evidence);
    }

    private static ulong? TryAddress(ImmutableArray<SemanticExpression> arguments)
    {
        if (TryConstant(arguments[0]) is not { } page)
        {
            return null;
        }

        if (arguments.Length == 1)
        {
            return page;
        }

        return TryConstant(arguments[1]) is { } offset
            ? page + offset
            : null;
    }

    /// <summary>
    /// <c>load.unknown(页, (cond ? 1 : 0) &lt;&lt; 2)</c> 或 <c>load.unknown((cond ? offT : offF) + 页)</c>
    /// 是相邻两颗只读段浮点的二选一：clang 用 <c>cset</c>+<c>lsl #2</c> 或 <c>csel</c> 在 rodata 上二选一，源码就是
    /// <c>cond ? b : a</c>。位移 3 / 宽度 8 是 double。两边都得是能写成字面量的有限值。
    /// </summary>
    private static SemanticExpression? TryConditionalRodata(
        SemanticExpression.RuntimeIntrinsic load,
        IConstantMemoryReader memory,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        if (TrySelectOffsetRodata(load, memory, definitions) is { } fromSelect)
        {
            return fromSelect;
        }

        ulong page;
        SemanticExpression condition;
        int stride;
        if (load.Arguments.Length >= 2
            && TryAddressConstant(load.Arguments[0], definitions) is { } page2
            && TryScaledCondition(load.Arguments[1], definitions, out condition, out stride))
        {
            page = page2;
        }
        else if (load.Arguments.Length == 1
            && PeelConversions(DerefIfLocal(load.Arguments[0], definitions)) is SemanticExpression.Binary { Operator: "+", Left: var sumLeft, Right: var sumRight }
            && ((TryAddressConstant(sumLeft, definitions) is { } baseL
                    && TryScaledCondition(sumRight, definitions, out condition, out stride)
                    && (page = baseL) != 0)
                || (TryAddressConstant(sumRight, definitions) is { } baseR
                    && TryScaledCondition(sumLeft, definitions, out condition, out stride)
                    && (page = baseR) != 0)))
        {
        }
        else
        {
            return null;
        }

        if (!memory.TryRead(page, stride * 2, out var bytes) || bytes.Length < stride * 2)
        {
            return null;
        }

        var typed = IsFloatTyped(load);
        SemanticExpression? low;
        SemanticExpression? high;
        if (stride == 4)
        {
            var lo = bytes.AsSpan(0, 4);
            var hi = bytes.AsSpan(4, 4);
            if ((typed ? TryTypedFloat(lo) : TryNiceFloat(lo)) is not { } lowValue
                || (typed ? TryTypedFloat(hi) : TryNiceFloat(hi)) is not { } highValue)
            {
                return null;
            }

            var type = new TypeConstraint.Float(32, load.Evidence);
            low = new SemanticExpression.Constant(lowValue, type, load.Evidence);
            high = new SemanticExpression.Constant(highValue, type, load.Evidence);
        }
        else
        {
            var lo = bytes.AsSpan(0, 8);
            var hi = bytes.AsSpan(8, 8);
            if (TryNiceDouble(lo) is not { } lowValue || TryNiceDouble(hi) is not { } highValue)
            {
                return null;
            }

            var type = new TypeConstraint.Float(64, load.Evidence);
            low = new SemanticExpression.Constant(lowValue, type, load.Evidence);
            high = new SemanticExpression.Constant(highValue, type, load.Evidence);
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [condition, high, low],
            low.Type,
            load.Evidence);

        static SemanticExpression DerefIfLocal(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression>? defs) =>
            defs is not null ? SemanticDefinitions.Deref(expr, defs) : expr;
    }

    private static SemanticExpression? TrySelectOffsetRodata(
        SemanticExpression.RuntimeIntrinsic load,
        IConstantMemoryReader memory,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        SemanticExpression Deref(SemanticExpression expr) =>
            definitions is not null ? SemanticDefinitions.Deref(expr, definitions) : expr;

        SemanticExpression condition;
        ulong addrTrue;
        ulong addrFalse;
        if (load.Arguments.Length == 1)
        {
            var arg = PeelConversions(Deref(load.Arguments[0]));
            if (arg is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var c0, var t0, var f0] }
                && TryAddressConstant(t0, definitions) is { } at0
                && TryAddressConstant(f0, definitions) is { } af0)
            {
                condition = c0;
                addrTrue = at0;
                addrFalse = af0;
            }
            else if (arg is SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r })
            {
                if (TryAddressConstant(r, definitions) is { } baseR
                    && PeelConversions(Deref(l)) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cl, var tl, var fl] }
                    && TryAddressConstant(tl, definitions) is { } otl
                    && TryAddressConstant(fl, definitions) is { } ofl)
                {
                    condition = cl;
                    addrTrue = unchecked(baseR + otl);
                    addrFalse = unchecked(baseR + ofl);
                }
                else if (TryAddressConstant(l, definitions) is { } baseL
                    && PeelConversions(Deref(r)) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cr, var tr, var fr] }
                    && TryAddressConstant(tr, definitions) is { } otr
                    && TryAddressConstant(fr, definitions) is { } ofr)
                {
                    condition = cr;
                    addrTrue = unchecked(baseL + otr);
                    addrFalse = unchecked(baseL + ofr);
                }
                else
                {
                    return null;
                }
            }
            else
            {
                return null;
            }
        }
        else if (load.Arguments.Length == 2
            && TryAddressConstant(load.Arguments[0], definitions) is { } page
            && PeelConversions(Deref(load.Arguments[1])) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var c2, var t2, var f2] }
            && TryAddressConstant(t2, definitions) is { } ot2
            && TryAddressConstant(f2, definitions) is { } of2)
        {
            condition = c2;
            addrTrue = unchecked(page + ot2);
            addrFalse = unchecked(page + of2);
        }
        else
        {
            return null;
        }

        var stride = load.AccessWidth == 8 || load.Type is TypeConstraint.Float { Width: 64 } ? 8 : 4;
        if (!memory.IsReadOnly(addrTrue, stride)
            || !memory.IsReadOnly(addrFalse, stride)
            || !memory.TryRead(addrTrue, stride, out var trueBytes) || trueBytes.Length < stride
            || !memory.TryRead(addrFalse, stride, out var falseBytes) || falseBytes.Length < stride)
        {
            return null;
        }

        var typed = IsFloatTyped(load);
        if (stride == 4)
        {
            if ((typed ? TryTypedFloat(trueBytes.AsSpan(0, 4)) : TryNiceFloat(trueBytes.AsSpan(0, 4))) is not { } tv
                || (typed ? TryTypedFloat(falseBytes.AsSpan(0, 4)) : TryNiceFloat(falseBytes.AsSpan(0, 4))) is not { } fv)
            {
                return null;
            }

            var type = new TypeConstraint.Float(32, load.Evidence);
            return new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [condition, new SemanticExpression.Constant(tv, type, load.Evidence), new SemanticExpression.Constant(fv, type, load.Evidence)],
                type,
                load.Evidence);
        }

        double? ReadDouble(ReadOnlySpan<byte> span)
        {
            if (TryNiceDouble(span) is { } nice)
            {
                return nice;
            }

            if (!typed)
            {
                return null;
            }

            var raw = System.Buffers.Binary.BinaryPrimitives.ReadDoubleLittleEndian(span);
            return double.IsFinite(raw) ? raw : null;
        }

        if (ReadDouble(trueBytes.AsSpan(0, 8)) is not { } td
            || ReadDouble(falseBytes.AsSpan(0, 8)) is not { } fd)
        {
            return null;
        }

        var doubleType = new TypeConstraint.Float(64, load.Evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [condition, new SemanticExpression.Constant(td, doubleType, load.Evidence), new SemanticExpression.Constant(fd, doubleType, load.Evidence)],
            doubleType,
            load.Evidence);
    }

    private static ulong? TryAddressConstant(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        int depth = 0)
    {
        if (depth > 8)
        {
            return null;
        }

        var current = PeelConversions(definitions is not null ? SemanticDefinitions.Deref(expression, definitions) : expression);
        if (TryConstant(current) is { } value)
        {
            return value;
        }

        if (current is SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right } binary
            && TryAddressConstant(left, definitions, depth + 1) is { } a
            && TryAddressConstant(right, definitions, depth + 1) is { } b)
        {
            return binary.Operator == "+" ? unchecked(a + b) : unchecked(a - b);
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var ptrBase, var ptrOffset] }
            && TryAddressConstant(ptrBase, definitions, depth + 1) is { } pb
            && TryAddressConstant(ptrOffset, definitions, depth + 1) is { } po)
        {
            return unchecked(pb + po);
        }

        return null;
    }

    private static bool TryScaledCondition(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression condition,
        out int stride)
    {
        condition = default!;
        stride = 0;
        expression = PeelConversions(definitions is not null ? SemanticDefinitions.Deref(expression, definitions) : expression);
        if (expression is SemanticExpression.Binary { Operator: "<<" } shift
            && SemanticConstants.TryInt64(shift.Right, out var amount)
            && amount is 2 or 3
            && TryExtractSelectCondition(shift.Left, definitions, out condition))
        {
            stride = amount == 2 ? 4 : 8;
            return true;
        }

        if (expression is SemanticExpression.Binary { Operator: "*" or "*i" } scale)
        {
            if (SemanticConstants.TryInt64(scale.Right, out var right)
                && right is 4 or 8
                && TryExtractSelectCondition(scale.Left, definitions, out condition))
            {
                stride = (int)right;
                return true;
            }

            if (SemanticConstants.TryInt64(scale.Left, out var left)
                && left is 4 or 8
                && TryExtractSelectCondition(scale.Right, definitions, out condition))
            {
                stride = (int)left;
                return true;
            }
        }

        return false;
    }

    private static bool TryExtractSelectCondition(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression condition)
    {
        var current = PeelConversions(definitions is not null ? SemanticDefinitions.Deref(expression, definitions) : expression);
        if (IsSelectCondition(current))
        {
            condition = current;
            return true;
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var innerCond, var whenTrue, var whenFalse] }
            && TryAddressConstant(whenTrue, definitions) is { } tVal
            && TryAddressConstant(whenFalse, definitions) is { } fVal)
        {
            if (tVal == 1 && fVal == 0)
            {
                condition = innerCond;
                return true;
            }

            if (tVal == 0 && fVal == 1)
            {
                condition = new SemanticExpression.Unary("!", innerCond, new TypeConstraint.Integer(1, Signedness.Unsigned, current.Evidence), current.Evidence);
                return true;
            }
        }

        condition = default!;
        return false;
    }

    private static bool IsSelectCondition(SemanticExpression expression) =>
        expression is SemanticExpression.Binary
        {
            Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" or "compare.f"
        }
        || expression.Type is TypeConstraint.Integer { Width: 1 }
        || expression is SemanticExpression.Unary { Operator: "!" };

    private static ulong? TryConstant(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: { } value })
        {
            return null;
        }

        try
        {
            return value switch
            {
                ulong unsigned => unsigned,
                long signed when signed >= 0 => (ulong)signed,
                uint unsigned => unsigned,
                int signed when signed >= 0 => (ulong)signed,
                _ => Convert.ToUInt64(value, System.Globalization.CultureInfo.InvariantCulture)
            };
        }
        catch (Exception exception) when (
            exception is FormatException or InvalidCastException or OverflowException)
        {
            return null;
        }
    }

    /// <summary>
    /// 只收「源码里会写成小数或短整数」的浮点：<c>0.15</c>、<c>10</c>、<c>-10.6</c>。
    /// 另外认一组编译器/BCL 会写进 rodata 的角常量（π、Deg2Rad），短小数启发式
    /// 对不上它们。非规约数和 NaN 更像整数或哨兵，不碰；±Inf 是源码里的
    /// <c>float.PositiveInfinity</c> / <c>float.NegativeInfinity</c>。
    ///
    /// 位型必须按 <c>uint</c> 直接解，不能先 <c>BitConverter.GetBytes(uint)</c>：
    /// C# 14 的重载决议会把它收成 <c>BFloat16</c> / <c>Half</c>，<c>0x3E19999A</c>
    /// 就变成 <c>0x3E190000</c>，<c>0.15f</c> 整段折不上。
    /// </summary>
    public static float? TryNiceFloat(uint bits)
    {
        if (bits == 0x7F800000)
        {
            return float.PositiveInfinity;
        }

        if (bits == 0xFF800000)
        {
            return float.NegativeInfinity;
        }

        var exponent = (bits >> 23) & 0xFF;
        if (exponent is 0 or 255)
        {
            return null;
        }

        var value = BitConverter.UInt32BitsToSingle(bits);
        if (!float.IsFinite(value))
        {
            return null;
        }

        // MaxValue 超出下面的幅度门，但位型是编译器写出来的哨兵，不是指针。
        if (IsWellKnownFloat(value))
        {
            return value;
        }

        var magnitude = MathF.Abs(value);
        if (magnitude is < 1e-8f or > 1e7f)
        {
            return null;
        }

        // 用最短往返有效数字上限（<= 6 位）兜底，杜绝 float32 在 [83.88608f, 1e7f] 区间乘 100000 饱和后无小数位
        // 导致超过 2.85 亿个任意 32 位整数/ASCII 四字码（如 "ABCD"）全部通过 IsShortDecimal 的漏洞！
        if (SignificantDigits(value.ToString("R", System.Globalization.CultureInfo.InvariantCulture)) <= LiteralDigits)
        {
            return value;
        }

        return IsWellKnownFloat(value) || IsSimpleRatio(value) ? value : null;
    }

    public static float? TryNiceFloat(ReadOnlySpan<byte> bytes) =>
        bytes.Length < 4
            ? null
            : TryNiceFloat(System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes));

    /// <summary>
    /// 提升已经按 <c>ldr s</c> 定成 float 时，rodata 上任意有限值都是源码字面量，
    /// 包括 <c>Mathf.Epsilon</c> 这种非规约数。好看启发式只用来避免把
    /// 未知宽度的整数/指针位收成小数。
    /// </summary>
    public static float? TryTypedFloat(uint bits)
    {
        var value = BitConverter.UInt32BitsToSingle(bits);
        return float.IsFinite(value) ? value : null;
    }

    public static float? TryTypedFloat(ReadOnlySpan<byte> bytes) =>
        bytes.Length < 4
            ? null
            : TryTypedFloat(System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes));

    /// <summary>
    /// <c>ldr s</c> 从不可写段读 4 字节进浮点寄存器：那就是一个 float 字面量（寄存器之后当向量用、被定成 f128 也一样，
    /// ldr s 把其余位清零）。
    /// </summary>
    private static bool IsReadOnlySingle(SemanticExpression.RuntimeIntrinsic load, ulong address, IConstantMemoryReader memory) =>
        load.AccessWidth == 4
        && load.Type is TypeConstraint.Float
        && memory.IsReadOnly(address, 4);

    private static bool IsFloatTyped(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float { Width: 32 }
        || expression.Type is TypeConstraint.ManagedValue { Type: { Name: "Single" } };

    /// <summary>源码字面量的有效数字上限：随机位型的 double 要 15–17 位、float 要 8–9 位才能往返。</summary>
    private const int LiteralDigits = 6;

    private static SemanticExpression? TryShortLiteral(ReadOnlySpan<byte> bytes, EvidenceSet evidence)
    {
        var bits = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        var value = BitConverter.UInt64BitsToDouble(bits);
        if (((bits >> 52) & 0x7FF) is not (0 or 0x7FF)
            && SignificantDigits(value.ToString("R", System.Globalization.CultureInfo.InvariantCulture)) <= LiteralDigits)
        {
            return new SemanticExpression.Constant(value, new TypeConstraint.Float(64, evidence), evidence);
        }

        return TryLiteralPair(bytes, evidence, ShortFloatLane);
    }

    private static SemanticExpression? ShortFloatLane(uint bits, EvidenceSet evidence)
    {
        if (bits == 0)
        {
            return DecodeLane(bits, evidence);
        }

        // 拒绝非规约数（exponent == 0，如小整数 {7, 10} 被误解成 9.8E-45f, 1.4E-44f）与 NaN/Inf。
        var exponent = (bits >> 23) & 0xFF;
        if (exponent is 0 or 0xFF)
        {
            return null;
        }

        var value = BitConverter.UInt32BitsToSingle(bits);
        return float.IsFinite(value)
               && SignificantDigits(value.ToString("R", System.Globalization.CultureInfo.InvariantCulture)) <= LiteralDigits
            ? new SemanticExpression.Constant(value, new TypeConstraint.Float(32, evidence), evidence)
            : null;
    }

    /// <summary>8 字节按 double 读：规约的有限值、最短往返写法不超过 <see cref="LiteralDigits"/> 位时给出它和位数。</summary>
    private static (double Value, int Digits)? ShortDoubleDigits(ReadOnlySpan<byte> bytes)
    {
        var bits = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        var value = BitConverter.UInt64BitsToDouble(bits);
        if (((bits >> 52) & 0x7FF) is 0 or 0x7FF)
        {
            return null;
        }

        var digits = SignificantDigits(value.ToString("R", System.Globalization.CultureInfo.InvariantCulture));
        return digits <= LiteralDigits ? (value, digits) : null;
    }

    /// <summary><see cref="TryLiteralPair"/> 拆出的两格（低格在内层 insert、高格在外层）的最短十进制写法位数之和（0 算 1 位）。</summary>
    private static int PairDigits(SemanticExpression pair) =>
        pair is SemanticExpression.RuntimeIntrinsic
        {
            Name: "insert.compound_part",
            Arguments: [SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [_, _, var low] }, _, var high]
        }
            ? LaneDigits(low) + LaneDigits(high)
            : int.MaxValue;

    private static int LaneDigits(SemanticExpression lane) =>
        lane switch
        {
            SemanticExpression.Constant { Value: float single } =>
                Math.Max(1, SignificantDigits(single.ToString("R", System.Globalization.CultureInfo.InvariantCulture))),
            SemanticExpression.Constant when SemanticConstants.TryInt64(lane, out var integer) =>
                Math.Max(1, SignificantDigits(integer.ToString(System.Globalization.CultureInfo.InvariantCulture))),
            _ => int.MaxValue / 4
        };

    /// <summary>最短往返写法（<c>"4E-12"</c>、<c>"0.0001"</c>、<c>"1000"</c>）里去掉首尾 0 之后的数字个数。</summary>
    private static int SignificantDigits(string text)
    {
        var mantissa = text.Split('E', 'e')[0].TrimStart('-', '+').Replace(".", string.Empty, StringComparison.Ordinal);
        return mantissa.Trim('0').Length;
    }

    /// <summary>
    /// <c>ldr d</c> 的两格都是源码字面量：float，或不大的整数（枚举、计数）。
    /// 全 0 留给后面的清零，不拆成两个 <c>0</c>。
    /// </summary>
    private static SemanticExpression? TryLiteralPair(
        ReadOnlySpan<byte> bytes,
        EvidenceSet evidence,
        Func<uint, EvidenceSet, SemanticExpression?>? decode = null)
    {
        if (bytes.Length < 8)
        {
            return null;
        }

        decode ??= DecodeLane;
        var low = decode(System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes), evidence);
        var high = decode(System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes[4..]), evidence);
        if (low is null || high is null || (IsZeroConstant(low) && IsZeroConstant(high)))
        {
            return null;
        }

        if (IsZeroConstant(low) && high.Type is TypeConstraint.Float)
        {
            low = new SemanticExpression.Constant(0f, high.Type, evidence);
        }
        else if (IsZeroConstant(high) && low.Type is TypeConstraint.Float)
        {
            high = new SemanticExpression.Constant(0f, low.Type, evidence);
        }
        else if (IsZeroConstant(low))
        {
            low = new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);
        }
        else if (IsZeroConstant(high))
        {
            high = new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);
        }

        var laneType = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var inner = new SemanticExpression.RuntimeIntrinsic(
            "insert.compound_part",
            [
                new SemanticExpression.Constant(0L, laneType, evidence),
                new SemanticExpression.Constant(0L, laneType, evidence),
                low
            ],
            new TypeConstraint.Float(64, evidence),
            evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            "insert.compound_part",
            [
                inner,
                new SemanticExpression.Constant(1L, laneType, evidence),
                high
            ],
            new TypeConstraint.Float(64, evidence),
            evidence);
    }

    private static SemanticExpression? DecodeLane(uint bits, EvidenceSet evidence)
    {
        if (bits == 0)
        {
            return new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence);
        }

        if (TryNiceFloat(bits) is { } literal)
        {
            return new SemanticExpression.Constant(
                literal,
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        var signed = unchecked((int)bits);
        return signed is >= -1_000_000 and <= 1_000_000
            ? new SemanticExpression.Constant(
                signed,
                new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                evidence)
            : null;
    }

    private static bool IsZeroConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant
        && SemanticConstants.TryInt64(constant.Value, out var bits)
        && bits == 0;

    /// <summary>
    /// 与 <see cref="TryNiceFloat"/> 同一套「源码里会写成小数或短整数」的启发式，
    /// 用于 rodata 上的 <c>double</c>。指数全 0 / 全 1、非有限、过大过小的位型不碰，
    /// 避免把指针或相邻的两个 float 收成 double。
    /// </summary>
    public static double? TryNiceDouble(ulong bits)
    {
        var exponent = (int)((bits >> 52) & 0x7FF);
        if (exponent is 0 or 0x7FF)
        {
            return null;
        }

        var value = BitConverter.UInt64BitsToDouble(bits);
        if (!double.IsFinite(value))
        {
            return null;
        }

        var magnitude = Math.Abs(value);
        if (magnitude is < 1e-9 or > 1e12)
        {
            return null;
        }

        // 与 TryNiceFloat 一致：严格要求最短往返十进制有效数字 <= LiteralDigits（6 位），
        // 彻底消除原先 `|value*1000 - round| < 0.05` 导致约 10% 随机 64 位位型被误当 double 的漏洞。
        if (SignificantDigits(value.ToString("R", System.Globalization.CultureInfo.InvariantCulture)) <= LiteralDigits)
        {
            return value;
        }

        return IsWellKnownDouble(value) || IsSimpleRatio(value) ? value : null;
    }

    public static double? TryNiceDouble(ReadOnlySpan<byte> bytes) =>
        bytes.Length < 8
            ? null
            : TryNiceDouble(System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes));

    /// <summary>
    /// C# / Unity 会写进常量表的角常量：π、π/2、2π，以及度↔弧度。
    /// <c>Mathf.Deg2Rad</c> 是 <c>π/180</c>，不是某个脚本的魔法数。
    /// 只认几个 ULP 以内，避免把邻近的普通小数收进来。
    /// </summary>
    private static readonly float[] WellKnownFloats =
    [
        (float)Math.PI,
        (float)(-Math.PI),
        (float)(Math.PI / 2.0),
        (float)(-Math.PI / 2.0),
        (float)(Math.PI * 1.5),
        (float)(-Math.PI * 1.5),
        (float)(Math.PI * 2.0),
        (float)(-Math.PI * 2.0),
        (float)(Math.PI / 180.0),
        (float)(180.0 / Math.PI),
        // Roslyn 会把 Mathf.Sqrt(2f) 折进 rodata。圆角贝塞尔用的就是
        // Sqrt(2)-1 和 4*(Sqrt(2)-1)/3，位型和数学式差 1 ULP，BitsNear 认。
        (float)(Math.Sqrt(2.0) - 1.0),
        (float)Math.Sqrt(2.0),
        (float)(Math.Sqrt(2.0) / 2.0),
        (float)(4.0 * (Math.Sqrt(2.0) - 1.0) / 3.0),
        float.MaxValue,
        1e-5f,
        1e-6f,
        1e-7f
    ];

    private static readonly double[] WellKnownDoubles =
    [
        Math.PI,
        -Math.PI,
        Math.PI / 2.0,
        -Math.PI / 2.0,
        Math.PI * 1.5,
        -Math.PI * 1.5,
        Math.PI * 2.0,
        -Math.PI * 2.0,
        Math.PI / 180.0,
        180.0 / Math.PI
    ];

    private static bool IsShortDecimal(float value, float scale)
    {
        var scaled = value * scale;
        return MathF.Abs(scaled - MathF.Round(scaled)) < 0.05f;
    }

    /// <summary>
    /// C# / il2cpp 常把 <c>1/30f</c>、<c>1/60f</c>、<c>1/255f</c> 这类单位分数
    /// 放进 rodata。短小数启发式对不上（<c>0.0333…</c> 不是千分位），
    /// 但源码写的就是 <c>n/d</c>。分母限制在帧率、角度、8bit 色和 2 的幂，
    /// 不按某个脚本的魔法数扩。
    /// </summary>
    private static bool IsSimpleRatio(float value)
    {
        var bits = BitConverter.SingleToInt32Bits(value);
        foreach (var (numerator, denominator) in SimpleRatios())
        {
            if (SameFloatBits(bits, (float)numerator / denominator)
                || SameFloatBits(bits, (float)(-numerator) / denominator))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsSimpleRatio(double value)
    {
        var bits = BitConverter.DoubleToInt64Bits(value);
        foreach (var (numerator, denominator) in SimpleRatios())
        {
            if (SameDoubleBits(bits, (double)numerator / denominator)
                || SameDoubleBits(bits, (double)(-numerator) / denominator))
            {
                return true;
            }
        }

        return false;
    }

    private static IEnumerable<(int Numerator, int Denominator)> SimpleRatios()
    {
        for (var denominator = 2; denominator <= 360; denominator++)
        {
            for (var numerator = 1; numerator <= 16; numerator++)
            {
                yield return (numerator, denominator);
            }
        }

        foreach (var denominator in (int[])[512, 1000, 1024])
        {
            for (var numerator = 1; numerator <= 16; numerator++)
            {
                yield return (numerator, denominator);
            }
        }
    }

    /// <summary>
    /// 比较 IEEE 位型时不能用 <c>Math.Abs(long)</c>：差正好是
    /// <c>long.MinValue</c> 时会抛 OverflowException，静态构造里的常量表会整段失败。
    /// </summary>
    private static bool BitsNear(long left, long right, int slack)
    {
        var max = right > long.MaxValue - slack ? long.MaxValue : right + slack;
        var min = right < long.MinValue + slack ? long.MinValue : right - slack;
        return left >= min && left <= max;
    }

    private static bool SameFloatBits(int bits, float candidate) =>
        BitsNear(bits, BitConverter.SingleToInt32Bits(candidate), 1);

    private static bool SameDoubleBits(long bits, double candidate) =>
        BitsNear(bits, BitConverter.DoubleToInt64Bits(candidate), 1);

    private static bool IsWellKnownFloat(float value)
    {
        var bits = BitConverter.SingleToInt32Bits(value);
        foreach (var known in WellKnownFloats)
        {
            if (BitsNear(bits, BitConverter.SingleToInt32Bits(known), 2)
                || BitsNear(bits, BitConverter.SingleToInt32Bits(-known), 2))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// Unity <c>Mathf.Deg2Rad</c> / 编译器的 <c>π/180</c>。看见它才能把弧度 API
    /// 折回按度的 <c>Quaternion.Euler</c>，否则单位会错。
    /// </summary>
    public static bool IsDegreeRadian(float value)
    {
        var bits = BitConverter.SingleToInt32Bits(value);
        var known = BitConverter.SingleToInt32Bits((float)(Math.PI / 180.0));
        return BitsNear(bits, known, 2);
    }

    public static bool IsDegreeRadian(double value)
    {
        var bits = BitConverter.DoubleToInt64Bits(value);
        var known = BitConverter.DoubleToInt64Bits(Math.PI / 180.0);
        return BitsNear(bits, known, 2);
    }

    /// <summary>
    /// SIMD <c>arm64.dup</c> 常把 Deg2Rad 的 float 位型当整数广播。
    /// </summary>
    public static bool IsDegreeRadian(object? value) =>
        value switch
        {
            float number => IsDegreeRadian(number),
            double number => IsDegreeRadian(number),
            null => false,
            _ => TryIntegerBits(value) is { } bits
                && IsDegreeRadian(BitConverter.UInt32BitsToSingle(bits))
        };

    /// <summary>
    /// Unity <c>Mathf.Rad2Deg</c> / 编译器的 <c>180/π</c>。四元数转欧拉角乘的就是它。
    /// </summary>
    public static bool IsRadianDegree(float value)
    {
        var bits = BitConverter.SingleToInt32Bits(value);
        var known = BitConverter.SingleToInt32Bits((float)(180.0 / Math.PI));
        return BitsNear(bits, known, 2);
    }

    public static bool IsRadianDegree(double value)
    {
        var bits = BitConverter.DoubleToInt64Bits(value);
        var known = BitConverter.DoubleToInt64Bits(180.0 / Math.PI);
        return BitsNear(bits, known, 2);
    }

    public static bool IsRadianDegree(object? value) =>
        value switch
        {
            float number => IsRadianDegree(number),
            double number => IsRadianDegree(number),
            null => false,
            _ => TryIntegerBits(value) is { } bits
                && IsRadianDegree(BitConverter.UInt32BitsToSingle(bits))
        };

    private static bool IsWellKnownDouble(double value)
    {
        var bits = BitConverter.DoubleToInt64Bits(value);
        foreach (var known in WellKnownDoubles)
        {
            if (BitsNear(bits, BitConverter.DoubleToInt64Bits(known), 2)
                || BitsNear(bits, BitConverter.DoubleToInt64Bits(-known), 2))
            {
                return true;
            }
        }

        return false;
    }
}
