using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;

namespace Khymics.Decompiler.Semantics;

public readonly record struct FullySharedValueFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 完整泛型共享（2022+ 的 <c>__Il2CppFullySharedGenericType</c> / <c>__Il2CppFullySharedGenericStructType</c> 实例）里开放 <c>T</c> 的值
/// 不进寄存器，本机代码只拿着指向它的「数据指针」（<c>Il2CppFullySharedGenericAny</c> 就是 <c>void*</c>）：
/// <list type="bullet">
/// <item>局部与 IL 栈上的临时量：<c>alloca(il2cpp_codegen_sizeof(T))</c>，机器码是 <c>sp' = sp - ((size + 15) &amp; ~15)</c>，
/// size 是 <c>klass-&gt;stack_slot_size</c>（位移来自画像）。<c>Il2CppFakeBoxBuffer</c> 还要多出一个对象头，那块不是 T 的存储。</item>
/// <item>T 形参：T 是引用类型时寄存器里就是那个引用，值类型时是指向值的指针，取它的数据指针写成
/// <c>il2cpp_codegen_class_is_value_type(T) ? p : &amp;p</c>（<c>(int32)klass-&gt;byval_arg 那个字 &lt; 0</c>）；T 带 struct 约束时形参总是指针。</item>
/// <item>数组元素：<c>arr + kIl2CppSizeOfArray + i * arr-&gt;klass-&gt;element_size</c>（元素宽到运行时才知道）。</item>
/// <item>返回值：隐藏的 <c>il2cppRetVal</c>（<c>runtime.shared_return</c>）。</item>
/// </list>
/// 值的搬运是 <c>memcpy(dst, src, sizeof(T))</c>，清零是 <c>memset(dst, 0, sizeof(T))</c>，装箱是 <c>Box(T, src)</c>，约束调用的接收者是
/// <c>*src</c>，往 T 形参传值是 <c>is_value_type(T) ? src : *(void**)src</c>，返回 T 的被调方把结果写进调用方给的数据指针（sret）。
/// 源码里这些都是普通的 T 值（<c>array[i].Equals(item)</c>）。这里把每个数据指针换回它指的那个值——栈槽开一个 T 局部，形参就是形参，
/// 数组元素是 <c>arr[i]</c>——再把上面几种用法换成赋值、<c>default</c>、值本身、<c>return</c>。
///
/// 一个栈槽只要还有一处用法认不出（地址存进了内存、交给了不认识的调用），这个槽整个不动：只换一半，局部和那块内存就各说各的了。
/// clang 把几条 memcpy 的尾巴合并时，源地址成了几种数据指针的 φ（ArrayUtility.Insert 的 <c>&amp;array[i]</c> / <c>&amp;array[i - 1]</c> /
/// <c>&amp;item</c>）：各定义点就地取值，前提是定义点到用处之间没有写内存的语句。
/// </summary>
public static partial class FullySharedValueFolding
{
    // IL2CPP_TRACE_SHARED_VALUES=1：每轮报出认出的栈槽、因用法认不出而放弃的槽 / φ，以及是哪条语句。
    private static readonly bool Tracing = Environment.GetEnvironmentVariable("IL2CPP_TRACE_SHARED_VALUES") == "1";

    /// <param name="stackParameters">落在入口栈上的形参（相对入口 sp 的位移，见 <see cref="IncomingStackArgumentFolding.StackParameterSlots"/>）。</param>
    public static FullySharedValueFoldingResult Apply(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<long, SemanticExpression.Parameter>? stackParameters = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (layout?.ClassStackSlotSizeDisplacement is not { } sizeOffset
            || sizeOffset <= 0)
        {
            return new FullySharedValueFoldingResult(method, 0);
        }

        if (!FullySharedGenericAbi.IsFullySharedGenericMethod(method.Method))
        {
            // 非完全共享或闭合泛型实例化（例如 Unity 6000.3/6000.4 的 AsyncTaskMethodBuilder.Start<Foo_d__N>）
            // 在调用 il2cpp_codegen_runtime_constrained_call 时仍会分配 Il2CppFakeBoxBuffer；
            // 一旦受限调用已折成托管调用，这里必须清掉残留的死 FakeBoxBuffer 分配及尺寸计算。
            var cleaned = DropDeadFakeBoxAllocations(method, layout, sizeOffset, out var droppedFakeBoxes);
            return new FullySharedValueFoldingResult(cleaned, droppedFakeBoxes);
        }

        method = ForwardSpilledAllocations(method);
        method = ForwardBranchPassedSlots(method, layout);
        method = NameAllocations(method, layout, sizeOffset);
        if (Tracing && Environment.GetEnvironmentVariable("IL2CPP_TRACE_SHARED_VALUES_IR") == "1")
        {
            Console.Error.WriteLine("[shared-values-ir]\n" + SemanticDump.Render(method));
        }

        var shape = new Shape(method, layout, sizeOffset, stackParameters);
        var excluded = new HashSet<int>();
        for (var round = 0; round < 16; round++)
        {
            var plan = shape.Plan(excluded);
            if (plan.Leaked.Count == 0)
            {
                var resultMethod = plan.Folded == 0
                    ? method
                    : SemanticReachability.KeepReachable(method, plan.Rewritten);
                resultMethod = DropDeadFakeBoxAllocations(resultMethod, layout, sizeOffset, out var droppedFakeBoxes);
                return new FullySharedValueFoldingResult(resultMethod, plan.Folded + droppedFakeBoxes);
            }

            excluded.UnionWith(plan.Leaked);
        }

        var fallbackCleaned = DropDeadFakeBoxAllocations(method, layout, sizeOffset, out var fallbackDropped);
        return new FullySharedValueFoldingResult(fallbackCleaned, fallbackDropped);
    }

    /// <summary>
    /// 仅清理已失去活使用点的 <c>Il2CppFakeBoxBuffer</c> 动态栈分配（不触碰活跃 FGS 槽），
    /// 供早趟 <see cref="MethodInfoCallFolding"/> 刚折完受限调用后立即执行，以免残留死 <c>alloca</c> 干扰早趟帧恢复。
    /// </summary>
    public static SemanticMethod DropDeadFakeBoxBuffers(SemanticMethod method, IStaticFieldLookup? layout)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (layout?.ClassStackSlotSizeDisplacement is not { } sizeOffset || sizeOffset <= 0)
        {
            return method;
        }

        return DropDeadFakeBoxAllocations(method, layout, sizeOffset, out _);
    }

    /// <summary>
    /// 清理已经失去全部活使用点的 <c>Il2CppFakeBoxBuffer</c> 动态栈分配（<c>sp' = sp - ((stack_slot_size + ObjectHeaderSize + 15) &amp; ~15)</c>）
    /// 及其连带的死尺寸计算局部；若后续有链式动态分配把该假装箱缓冲当基址（<c>sp2 = fakeBox - nextSize</c>），
    /// 在确认假装箱缓冲无任何内存读写/调用实参引用后，将其基址安全改回上一级栈指针并删去死分配。
    /// </summary>
    private static SemanticMethod DropDeadFakeBoxAllocations(
        SemanticMethod method,
        IStaticFieldLookup layout,
        long sizeOffset,
        out int dropped)
    {
        dropped = 0;
        if (layout.ObjectHeaderSize is not { } header || header <= 0)
        {
            return method;
        }

        var current = method;
        for (var round = 0; round < 8; round++)
        {
            var definitions = SemanticDefinitions.Collect(current);
            var assignmentCounts = new Dictionary<int, int>();
            var reads = new Dictionary<int, int>();
            var nonChainReads = new HashSet<int>();
            foreach (var block in current.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defLocal } assign)
                    {
                        assignmentCounts[defLocal.Id] = assignmentCounts.GetValueOrDefault(defLocal.Id) + 1;
                        var isSubChain = assign.Value is SemanticExpression.Binary { Operator: "-" or "sub", Left: SemanticExpression.Local chainBase }
                            ? chainBase.Id
                            : -1;
                        var seenChainBase = false;
                        foreach (var expr in SemanticExpressionWalk.All(assign.Value))
                        {
                            if (expr is SemanticExpression.Local read)
                            {
                                reads[read.Id] = reads.GetValueOrDefault(read.Id) + 1;
                                if (read.Id == isSubChain && !seenChainBase)
                                {
                                    seenChainBase = true;
                                }
                                else
                                {
                                    nonChainReads.Add(read.Id);
                                }
                            }
                        }
                    }
                    else
                    {
                        foreach (var expr in SemanticExpressionWalk.All(statement))
                        {
                            if (expr is SemanticExpression.Local read)
                            {
                                reads[read.Id] = reads.GetValueOrDefault(read.Id) + 1;
                                nonChainReads.Add(read.Id);
                            }
                        }
                    }
                }
            }

            // 识别所有死 FakeBoxBuffer 分配：单赋值、满足 sp - Aligned(klass->stack_slot_size, header)、且无任何非链式读。
            var deadFakeBoxes = new Dictionary<int, SemanticExpression>();
            var sizeSources = new HashSet<int>();
            foreach (var block in current.Blocks)
            {
                foreach (var statement in block.Statements)
                {
                    if (statement is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local target,
                            Value: SemanticExpression.Binary { Operator: "-" or "sub", Left: var spBase, Right: var amount }
                        }
                        || assignmentCounts.GetValueOrDefault(target.Id) != 1
                        || nonChainReads.Contains(target.Id)
                        || !IsFakeBoxAlignedAmount(amount, definitions, sizeOffset, header))
                    {
                        continue;
                    }

                    deadFakeBoxes[target.Id] = spBase;
                    foreach (var expr in SemanticExpressionWalk.All(amount))
                    {
                        if (expr is SemanticExpression.Local src)
                        {
                            sizeSources.Add(src.Id);
                        }
                    }
                }
            }

            if (deadFakeBoxes.Count == 0)
            {
                break;
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            var roundDropped = 0;
            foreach (var block in current.Blocks)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var changed = false;
                foreach (var statement in block.Statements)
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                        && deadFakeBoxes.ContainsKey(target.Id))
                    {
                        roundDropped++;
                        changed = true;
                        continue;
                    }

                    if (statement is SemanticStatement.Assign
                        {
                            Value: SemanticExpression.Binary { Operator: "-" or "sub", Left: SemanticExpression.Local baseLocal } sub
                        } subAssign
                        && deadFakeBoxes.TryGetValue(baseLocal.Id, out var prevSp))
                    {
                        builder.Add(subAssign with { Value = sub with { Left = prevSp } });
                        changed = true;
                        continue;
                    }

                    builder.Add(statement);
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            if (roundDropped == 0)
            {
                break;
            }

            dropped += roundDropped;
            current = SemanticReachability.KeepReachable(current, rewritten);
            current = DropDeadFakeBoxSizeTemps(current, sizeSources, sizeOffset);
        }

        return current;
    }

    private static bool IsFakeBoxAlignedAmount(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long sizeOffset,
        long header)
    {
        // (klass->stack_slot_size + header + 15) & ~15  或  ~15 & (15 + zero_extend(16 + klass->stack_slot_size))
        // 降低层常把立即数规范到左操作数（如 `8589934576 & (15 + ...)`），必须双侧对称检查。
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Binary { Operator: "&" or "and" } masked)
        {
            foreach (var (maskExpr, payloadExpr) in new[] { (masked.Right, masked.Left), (masked.Left, masked.Right) })
            {
                if (SemanticConstants.TryInt64(maskExpr, out var mask)
                    && (mask & 0xF) == 0
                    && (mask & ~0xFL) != 0
                    && TryPeelLinearSize(payloadExpr, definitions, sizeOffset, out var totalAdd)
                    && totalAdd >= header
                    && totalAdd <= header + 31)
                {
                    return true;
                }
            }
        }

        if (TryPeelLinearSize(current, definitions, sizeOffset, out var directAdd) && directAdd == header)
        {
            return true;
        }

        return false;
    }

    private static bool TryPeelLinearSize(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long sizeOffset,
        out long added)
    {
        added = 0;
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            current = SemanticDefinitions.Deref(current, definitions);
            if (current is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "cast" or "truncate" } u)
            {
                current = u.Operand;
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "add" } add)
            {
                if (SemanticConstants.TryInt64(add.Right, out var rightConst))
                {
                    added += rightConst;
                    current = add.Left;
                    continue;
                }

                if (SemanticConstants.TryInt64(add.Left, out var leftConst))
                {
                    added += leftConst;
                    current = add.Right;
                    continue;
                }
            }

            if (current is SemanticExpression.Binary { Operator: "&" or "and" } innerMask
                && SemanticConstants.TryInt64(innerMask.Right, out var m)
                && (m & 0xF) == 0)
            {
                current = innerMask.Left;
                continue;
            }

            break;
        }

        return current is SemanticExpression.RuntimeIntrinsic { Name: "sizeof" }
            || (current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [_, var offsetArg] }
                && SemanticConstants.TryInt64(offsetArg, out var off)
                && off == sizeOffset);
    }

    private static SemanticMethod DropDeadFakeBoxSizeTemps(
        SemanticMethod method,
        HashSet<int> seedLocals,
        long sizeOffset)
    {
        var current = method;
        var candidates = new HashSet<int>(seedLocals);
        for (var pass = 0; pass < 6 && candidates.Count > 0; pass++)
        {
            var reads = new Dictionary<int, int>();
            var defCounts = new Dictionary<int, int>();
            foreach (var stmt in current.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    defCounts[target.Id] = defCounts.GetValueOrDefault(target.Id) + 1;
                    foreach (var expr in SemanticExpressionWalk.All(assign.Value))
                    {
                        if (expr is SemanticExpression.Local r)
                        {
                            reads[r.Id] = reads.GetValueOrDefault(r.Id) + 1;
                        }
                    }
                }
                else
                {
                    foreach (var expr in SemanticExpressionWalk.All(stmt))
                    {
                        if (expr is SemanticExpression.Local r)
                        {
                            reads[r.Id] = reads.GetValueOrDefault(r.Id) + 1;
                        }
                    }
                }
            }

            var nextCandidates = new HashSet<int>();
            var rewritten = new Dictionary<int, SemanticBlock>();
            var removed = false;
            foreach (var block in current.Blocks)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var changed = false;
                foreach (var stmt in block.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                        && candidates.Contains(target.Id)
                        && defCounts.GetValueOrDefault(target.Id) == 1
                        && reads.GetValueOrDefault(target.Id) == 0
                        && IsPureFakeBoxTemp(value, sizeOffset))
                    {
                        foreach (var expr in SemanticExpressionWalk.All(value))
                        {
                            if (expr is SemanticExpression.Local nested)
                            {
                                nextCandidates.Add(nested.Id);
                            }
                        }

                        changed = true;
                        removed = true;
                        continue;
                    }

                    builder.Add(stmt);
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            if (!removed)
            {
                break;
            }

            current = SemanticReachability.KeepReachable(current, rewritten);
            candidates = nextCandidates;
        }

        return current;
    }

    private static bool IsPureFakeBoxTemp(SemanticExpression value, long sizeOffset) =>
        value switch
        {
            SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" or "&" or "and" } => true,
            SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "cast" or "truncate" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "sizeof" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [_, var off] }
                when SemanticConstants.TryInt64(off, out var known) && known == sizeOffset => true,
            _ => false
        };

    /// <summary>
    /// alloca 出来的数据指针溢出到帧上又读回：运行期大小的块一多寄存器就不够（UniTask 的 <c>GetAwaiter&lt;T1, …&gt;</c> / <c>WhenAll</c>：
    /// <c>str x8, [x29, #-216]</c> … <c>ldr x9, [x29, #-216]</c>）。那一格只被这一个指针写过（8 字节一次写）、地址没交给调用也没被存走、
    /// 写支配每一次读时，读回的就是那个指针：读换回指针、删掉那次写。不然每一块都因为「地址存进了内存」整块放弃。
    /// </summary>
    private static SemanticMethod ForwardSpilledAllocations(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var assignedOnce = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .Where(group => group.Count() == 1)
            .Select(group => group.Key)
            .ToHashSet();
        var stores = new List<(long Offset, int Block, int Index, SemanticExpression Value)>();
        var touched = new Dictionary<long, int>();
        var escapes = new HashSet<long>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && AsyncAwaitPlan.StoreDestinationIndex(store) is { } destination
                    && Analyst.AddressForm.Of(store.Arguments[destination], definitions) is { IsFrame: true } form)
                {
                    var offset = form.Constant + (destination + 1 < store.Arguments.Length && SemanticConstants.TryInt64(store.Arguments[destination + 1], out var known) ? known : 0);
                    for (var lane = 0; lane < destination; lane++)
                    {
                        touched[offset + lane * 8] = touched.GetValueOrDefault(offset + lane * 8) + 1;
                    }

                    // 溢出的是 alloca 指针，或别的不会再变的寄存器值（只赋值一次的局部、常数：和指针一起成对溢出的 sizeof(T)，读回来当 memcpy 的长度）。
                    if (destination == 1
                        && store.Name == "store.unknown"
                        && store.AccessWidth is 0 or 8
                        && (IsDynamicStackAllocation(store.Arguments[0], definitions)
                            || store.Arguments[0] is SemanticExpression.Constant
                            || store.Arguments[0] is SemanticExpression.Local { Id: var spilledLocal } && assignedOnce.Contains(spilledLocal)))
                    {
                        stores.Add((offset, block.Id, index, store.Arguments[0]));
                    }

                    // 被存走的帧地址（值那一路本身是帧地址）也算逃逸。
                    foreach (var value in store.Arguments.Take(destination))
                    {
                        if (Analyst.AddressForm.Of(value, definitions) is { IsFrame: true } stored)
                        {
                            escapes.Add(stored.Constant);
                        }
                    }
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    var arguments = node switch
                    {
                        SemanticExpression.Call call => call.Arguments,
                        SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var parts } when name.StartsWith("call.", StringComparison.Ordinal) => parts,
                        _ => []
                    };
                    foreach (var argument in arguments)
                    {
                        if (Analyst.AddressForm.Of(argument, definitions) is { IsFrame: true } passed)
                        {
                            escapes.Add(passed.Constant);
                        }
                    }
                }
            }
        }

        if (Tracing)
        {
            foreach (var item in stores)
            {
                Console.Error.WriteLine($"[shared-values] {method.Method.Name} 溢出候选 {item.Offset}：写 {touched.GetValueOrDefault(item.Offset)} 次，逃逸 [{string.Join(",", escapes.Where(escaped => escaped > item.Offset - 16 && escaped < item.Offset + 8))}]");
            }
        }

        var candidates = stores
            .Where(item => touched.GetValueOrDefault(item.Offset) == 1
                && !escapes.Any(escaped => escaped > item.Offset - 16 && escaped < item.Offset + 8))
            .ToDictionary(item => item.Offset);
        if (candidates.Count == 0)
        {
            return method;
        }

        // 读：恰好读那一格的 8 字节 load.unknown，或 16 字节成对读（ldp → load.compound，非值类型目标）：
        // 在本 IR 的 ldp 语义里，目标局部的直接使用与 load.compound_part(pair, 0) 读低 8 字节（start），
        // load.compound_part(pair, 1) 读高 8 字节（start + 8）。有别的宽度、非 0/1 lane、或错位读碰到它，这一格不动。
        var dominators = SemanticDominators.Compute(method);
        var reads = new Dictionary<long, List<(int Block, int Index)>>();
        var pairLane0Parts = new Dictionary<int, int>();
        var pairLane1Parts = new Dictionary<int, int>();
        var pairOtherParts = new Dictionary<int, int>();
        var localReads = new Dictionary<int, int>();
        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign ? SemanticExpressionWalk.All(assign.Value) : SemanticExpressionWalk.All(statement)))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local pair, var lane] })
            {
                if (SemanticConstants.TryInt64(lane, out var laneIndex) && laneIndex == 0)
                {
                    pairLane0Parts[pair.Id] = pairLane0Parts.GetValueOrDefault(pair.Id) + 1;
                }
                else if (SemanticConstants.TryInt64(lane, out laneIndex) && laneIndex == 1)
                {
                    pairLane1Parts[pair.Id] = pairLane1Parts.GetValueOrDefault(pair.Id) + 1;
                }
                else
                {
                    pairOtherParts[pair.Id] = pairOtherParts.GetValueOrDefault(pair.Id) + 1;
                }
            }

            if (node is SemanticExpression.Local local)
            {
                localReads[local.Id] = localReads.GetValueOrDefault(local.Id) + 1;
            }
        }

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var pairTarget = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } } ? target : null;
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is not SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var address, .. var rest] } load
                        || !name.StartsWith("load.", StringComparison.Ordinal)
                        || Analyst.AddressForm.Of(address, definitions) is not { IsFrame: true } form)
                    {
                        continue;
                    }

                    var start = form.Constant + (rest is [var more, ..] && SemanticConstants.TryInt64(more, out var extra) ? extra : 0);
                    var width = load.AccessWidth > 0 ? load.AccessWidth : name == "load.compound" ? 16 : 8;
                    var isRegisterPair = name == "load.compound" && width == 16 && rest.Length <= 1
                        && pairTarget is not null
                        && pairTarget.Type is not TypeConstraint.ManagedValue
                        && definitions.ContainsKey(pairTarget.Id)
                        && ReferenceEquals(node, ((SemanticStatement.Assign)statement).Value)
                        && pairOtherParts.GetValueOrDefault(pairTarget.Id) == 0;
                    var lane0Parts = isRegisterPair ? pairLane0Parts.GetValueOrDefault(pairTarget!.Id) : 0;
                    var lane1Parts = isRegisterPair ? pairLane1Parts.GetValueOrDefault(pairTarget!.Id) : 0;
                    var directUses = isRegisterPair ? localReads.GetValueOrDefault(pairTarget!.Id) - lane0Parts - lane1Parts : 0;
                    var readsLow = isRegisterPair && (directUses > 0 || lane0Parts > 0);
                    var readsHigh = isRegisterPair && lane1Parts > 0;
                    foreach (var offset in candidates.Keys.Where(offset => start < offset + 8 && offset < start + width).ToArray())
                    {
                        if (isRegisterPair)
                        {
                            if (offset == start && !readsLow || offset == start + 8 && !readsHigh)
                            {
                                continue;
                            }
                        }

                        var exact = name == "load.unknown" && start == offset && load.AccessWidth is 0 or 8;
                        var lane = isRegisterPair && (offset == start || offset == start + 8);
                        if (!exact && !lane)
                        {
                            if (Tracing)
                            {
                                Console.Error.WriteLine($"[shared-values] {method.Method.Name} 溢出格 {offset} 有别的读：{SemanticDump.Expression(load)} 起点 {start} 宽 {load.AccessWidth}");
                            }

                            candidates.Remove(offset);
                            continue;
                        }

                        if (!reads.TryGetValue(offset, out var list))
                        {
                            reads[offset] = list = [];
                        }

                        list.Add((block.Id, index));
                    }
                }
            }
        }

        foreach (var (offset, store) in candidates.ToArray())
        {
            if (!reads.TryGetValue(offset, out var list)
                || list.Any(read => read.Block == store.Block ? read.Index <= store.Index : !dominators.Dominates(store.Block, read.Block)))
            {
                if (Tracing)
                {
                    Console.Error.WriteLine($"[shared-values] {method.Method.Name} 溢出格 {offset} 写在 B{store.Block}，读 [{string.Join(",", (list ?? []).Select(read => $"B{read.Block}"))}] 不全受它支配");
                }

                candidates.Remove(offset);
            }
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (candidates.Values.Any(item => item.Block == block.Id && item.Index == index))
                {
                    changed = true;
                    continue;
                }

                var next = SemanticExpressionRewrite.Statement(block.Statements[index], node =>
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pair, var lane] } part
                        && SemanticConstants.TryInt64(lane, out var laneIndex)
                        && laneIndex is 0 or 1
                        && Peel(pair, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [var pairAddress, .. var pairRest] }
                        && pairRest.Length <= 1
                        && Analyst.AddressForm.Of(pairAddress, definitions) is { IsFrame: true } pairForm)
                    {
                        var pairExtra = pairRest is [var pairMore] && SemanticConstants.TryInt64(pairMore, out var parsedExtra) ? parsedExtra : 0;
                        var pairStart = pairForm.Constant + pairExtra;
                        if (candidates.TryGetValue(pairStart + laneIndex * 8, out var laneSpilled))
                        {
                            return laneSpilled.Value;
                        }

                        // 低 8 字节将被改写为标量值、高 8 字节未命中候选：高 lane 拆成独立的 8 字节栈读，避免 pair 被改写后高 lane 失效。
                        if (laneIndex == 1 && candidates.ContainsKey(pairStart))
                        {
                            var highOffset = new SemanticExpression.Constant(pairExtra + 8, new TypeConstraint.Integer(64, Signedness.Signed, part.Evidence), part.Evidence);
                            return new SemanticExpression.RuntimeIntrinsic("load.unknown", [pairAddress, highOffset], part.Type, part.Evidence) { AccessWidth = 8 };
                        }
                    }

                    return node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var address, .. var rest] }
                        && Analyst.AddressForm.Of(address, definitions) is { IsFrame: true } form
                        && form.Constant + (rest is [var more, ..] && SemanticConstants.TryInt64(more, out var extra) ? extra : 0) is var start
                        && candidates.TryGetValue(start, out var spilled)
                            ? spilled.Value
                            : node;
                });
                // 成对读低 8 字节落在溢出格上：目标局部本身（非值类型）就是低 8 字节的指针值。
                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local lowTarget, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [var lowAddress, .. var lowRest] } } low
                    && lowTarget.Type is not TypeConstraint.ManagedValue
                    && lowRest.Length <= 1
                    && Analyst.AddressForm.Of(lowAddress, definitions) is { IsFrame: true } lowForm
                    && candidates.TryGetValue(lowForm.Constant + (lowRest is [var lowMore] && SemanticConstants.TryInt64(lowMore, out var lowExtra) ? lowExtra : 0), out var lowSpilled))
                {
                    next = low with { Value = lowSpilled.Value };
                }
                changed |= !ReferenceEquals(next, block.Statements[index]);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (Tracing)
        {
            Console.Error.WriteLine($"[shared-values] {method.Method.Name} 溢出又读回的数据指针 {candidates.Count} 格：{string.Join(",", candidates.Keys.Order())}");
        }

        return AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
    }

    /// <summary>
    /// 往 T 形参传值的帧格形式（寄存器形式见 <see cref="Shape"/> 的 BranchPassedValue）：实参先放进帧上一格，那一格先写一块 alloca 的地址 P，
    /// 再按 T 是不是值类型分叉——引用类型那臂写进 <c>*V</c>（那个引用本身），值类型那臂 <c>memcpy(P, V, sizeof(T))</c>、格子仍指着 P。
    /// 汇合以后读这一格交给调用（UniTask WhenAny 续延里 <c>(0, result, default(T2), default(T3))</c> 的各项，常是成对 <c>ldp</c> 读出来）。
    /// 两臂交出去的都是 V 指着的那个 T：格子换成一个局部，值类型那臂写 <c>L = V</c>、引用类型那臂写 <c>L = *V</c>，正好是 BranchPassedValue 认的形状；
    /// P 那块除了这次拷贝再没有访存时，拷贝一起删掉。格子的读只认正好落在它上面的 8 字节读、成对读里落在它上面的那一路，且都在分叉汇合之后。
    /// </summary>
    private static SemanticMethod ForwardBranchPassedSlots(SemanticMethod method, IStaticFieldLookup layout)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var writes = new Dictionary<long, List<(int Block, int Index, SemanticStatement.StoreIntrinsic Store)>>();
        var touched = new Dictionary<long, int>();
        var escapes = new HashSet<long>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                    && AsyncAwaitPlan.StoreDestinationIndex(store) is { } destination
                    && Analyst.AddressForm.Of(store.Arguments[destination], definitions) is { IsFrame: true } form)
                {
                    var offset = form.Constant + (destination + 1 < store.Arguments.Length && SemanticConstants.TryInt64(store.Arguments[destination + 1], out var known) ? known : 0);
                    for (var lane = 0; lane < destination; lane++)
                    {
                        touched[offset + lane * 8] = touched.GetValueOrDefault(offset + lane * 8) + 1;
                    }

                    if (destination == 1 && store.Name == "store.unknown" && store.AccessWidth is 0 or 8)
                    {
                        if (!writes.TryGetValue(offset, out var list))
                        {
                            writes[offset] = list = [];
                        }

                        list.Add((block.Id, index, store));
                    }

                    foreach (var value in store.Arguments.Take(destination))
                    {
                        if (Analyst.AddressForm.Of(value, definitions) is { IsFrame: true } stored)
                        {
                            escapes.Add(stored.Constant);
                        }
                    }
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    var arguments = node switch
                    {
                        SemanticExpression.Call call => call.Arguments,
                        SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var parts } when name.StartsWith("call.", StringComparison.Ordinal) => parts,
                        _ => []
                    };
                    foreach (var argument in arguments)
                    {
                        if (Analyst.AddressForm.Of(argument, definitions) is { IsFrame: true } handedOut)
                        {
                            escapes.Add(handedOut.Constant);
                        }
                    }
                }
            }
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var dominators = SemanticDominators.Compute(method);
        var plans = new Dictionary<long, (int ReferenceArm, int ReferenceIndex, int ValueArm, int CopyIndex, int Branch, SemanticExpression Pointer, SemanticExpression Source, int Allocation, int AllocationIndex)>();
        foreach (var (offset, list) in writes)
        {
            if (list.Count != 2
                || touched.GetValueOrDefault(offset) != 2
                || escapes.Any(escaped => escaped > offset - 16 && escaped < offset + 8))
            {
                continue;
            }

            var (allocated, dereferenced) = IsDynamicStackAllocation(list[0].Store.Arguments[0], definitions) ? (list[0], list[1]) : (list[1], list[0]);
            if (!IsDynamicStackAllocation(allocated.Store.Arguments[0], definitions)
                || dereferenced.Store.Arguments[0] is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var source] })
            {
                continue;
            }

            // 引用类型那臂就是这次 *V 写所在的块，它的前驱按 T 是不是值类型分叉，另一臂里有 memcpy(P, V, …)。
            var forks = method.Blocks
                .Where(block => block.Statements is [.., SemanticStatement.ConditionalBranch fork] && (fork.TrueBlock == dereferenced.Block || fork.FalseBlock == dereferenced.Block))
                .ToList();
            if (forks is not [var forkBlock]
                || forkBlock.Statements[^1] is not SemanticStatement.ConditionalBranch { Condition: var test, TrueBlock: var whenTrue, FalseBlock: var whenFalse }
                || whenTrue == whenFalse
                || !ValueTypeTest(test, layout, definitions, out var positive)
                || (positive ? whenFalse : whenTrue) != dereferenced.Block)
            {
                continue;
            }

            var valueArm = positive ? whenTrue : whenFalse;
            var copyAt = -1;
            var arm = blocks[valueArm].Statements;
            for (var index = 0; index < arm.Length; index++)
            {
                if (arm[index] is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments: [var to, var from, _] } }
                    && SemanticDefinitions.StructurallyEqual(Peel(to, definitions), Peel(allocated.Store.Arguments[0], definitions))
                    && SemanticDefinitions.StructurallyEqual(Peel(from, definitions), Peel(source, definitions)))
                {
                    copyAt = index;
                    break;
                }
            }

            if (copyAt < 0 || !dominators.Dominates(allocated.Block, forkBlock.Id) || allocated.Block == forkBlock.Id && allocated.Index >= forkBlock.Statements.Length - 1)
            {
                continue;
            }

            plans[offset] = (dereferenced.Block, dereferenced.Index, valueArm, copyAt, forkBlock.Id, allocated.Store.Arguments[0], source, allocated.Block, allocated.Index);
        }

        if (plans.Count == 0)
        {
            return method;
        }

        // 读：8 字节 load.unknown 正好落在格上，或 16 字节成对读（ldp → load.compound，非值类型目标）：
        // 目标局部的直接使用与 load.compound_part(pair, 0) 读低 8 字节（start），load.compound_part(pair, 1) 读高 8 字节（start + 8）。
        // 都得在分叉的块之后（受它支配、又不是分叉和两臂自己）。别的读碰到格子，这一格不动。
        var pairLane0Parts = new Dictionary<int, int>();
        var pairLane1Parts = new Dictionary<int, int>();
        var pairOtherParts = new Dictionary<int, int>();
        var localReads = new Dictionary<int, int>();
        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign ? SemanticExpressionWalk.All(assign.Value) : SemanticExpressionWalk.All(statement)))
        {
            if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [SemanticExpression.Local pair, var lane] })
            {
                if (SemanticConstants.TryInt64(lane, out var laneIndex) && laneIndex == 0)
                {
                    pairLane0Parts[pair.Id] = pairLane0Parts.GetValueOrDefault(pair.Id) + 1;
                }
                else if (SemanticConstants.TryInt64(lane, out laneIndex) && laneIndex == 1)
                {
                    pairLane1Parts[pair.Id] = pairLane1Parts.GetValueOrDefault(pair.Id) + 1;
                }
                else
                {
                    pairOtherParts[pair.Id] = pairOtherParts.GetValueOrDefault(pair.Id) + 1;
                }
            }

            if (node is SemanticExpression.Local local)
            {
                localReads[local.Id] = localReads.GetValueOrDefault(local.Id) + 1;
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                var pairTarget = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } } ? target : null;
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    if (node is not SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var address, .. var rest] } load
                        || !name.StartsWith("load.", StringComparison.Ordinal)
                        || Analyst.AddressForm.Of(address, definitions) is not { IsFrame: true } form)
                    {
                        continue;
                    }

                    var start = form.Constant + (rest is [var more, ..] && SemanticConstants.TryInt64(more, out var extra) ? extra : 0);
                    var width = load.AccessWidth > 0 ? load.AccessWidth : name == "load.compound" ? 16 : 8;
                    var isRegisterPair = name == "load.compound" && width == 16 && rest.Length <= 1
                        && pairTarget is not null
                        && pairTarget.Type is not TypeConstraint.ManagedValue
                        && definitions.ContainsKey(pairTarget.Id)
                        && ReferenceEquals(node, ((SemanticStatement.Assign)statement).Value)
                        && pairOtherParts.GetValueOrDefault(pairTarget.Id) == 0;
                    var lane0Parts = isRegisterPair ? pairLane0Parts.GetValueOrDefault(pairTarget!.Id) : 0;
                    var lane1Parts = isRegisterPair ? pairLane1Parts.GetValueOrDefault(pairTarget!.Id) : 0;
                    var directUses = isRegisterPair ? localReads.GetValueOrDefault(pairTarget!.Id) - lane0Parts - lane1Parts : 0;
                    var readsLow = isRegisterPair && (directUses > 0 || lane0Parts > 0);
                    var readsHigh = isRegisterPair && lane1Parts > 0;
                    foreach (var offset in plans.Keys.Where(offset => start < offset + 8 && offset < start + width).ToArray())
                    {
                        var plan = plans[offset];
                        if (isRegisterPair)
                        {
                            if (offset == start && !readsLow || offset == start + 8 && !readsHigh)
                            {
                                continue;
                            }
                        }

                        var shapeKnown = name == "load.unknown" && start == offset && width == 8 && rest.Length <= 1
                            || isRegisterPair && (offset == start || offset == start + 8);
                        if (!shapeKnown
                            || block.Id == plan.Branch
                            || block.Id == plan.ReferenceArm
                            || block.Id == plan.ValueArm
                            || !dominators.Dominates(plan.Branch, block.Id))
                        {
                            if (Tracing)
                            {
                                Console.Error.WriteLine($"[shared-values] {method.Method.Name} 传值格 {offset} 有认不出的读：B{block.Id} {SemanticDump.Expression(load)}");
                            }

                            plans.Remove(offset);
                        }
                    }
                }
            }
        }

        if (plans.Count == 0)
        {
            return method;
        }

        var next = method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id).DefaultIfEmpty(-1).Max() + 1;
        var passed = plans.Keys.Order().ToDictionary(offset => offset, offset => new SemanticExpression.Local(next++, null, new TypeConstraint.Unknown(plans[offset].Source.Evidence), plans[offset].Source.Evidence));

        // P 那块只在这次拷贝里当地址用（alloca 链上减出下一块不算）：拷贝没人看得见，删掉。
        bool OnlyCopiedInto(SemanticExpression pointer, int arm, int copy)
        {
            var target = Peel(pointer, definitions);
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (block.Id == arm && index == copy || block.Statements[index] is SemanticStatement.StoreIntrinsic store && plans.Values.Any(plan => plan.Allocation == block.Id && plan.AllocationIndex == index))
                    {
                        continue;
                    }

                    foreach (var node in SemanticExpressionWalk.All(block.Statements[index]))
                    {
                        var addresses = node switch
                        {
                            SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var first, ..] } when name.StartsWith("load.", StringComparison.Ordinal) => [first],
                            SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var parts } when name.StartsWith("call.", StringComparison.Ordinal) => parts,
                            SemanticExpression.Call call => call.Receiver is { } receiver ? call.Arguments.Add(receiver) : call.Arguments,
                            _ => ImmutableArray<SemanticExpression>.Empty
                        };
                        if (addresses.Any(address => SemanticDefinitions.StructurallyEqual(Peel(address, definitions), target)))
                        {
                            return false;
                        }
                    }

                    if (block.Statements[index] is SemanticStatement.StoreIntrinsic written
                        && AsyncAwaitPlan.StoreDestinationIndex(written) is { } at
                        && SemanticDefinitions.StructurallyEqual(Peel(written.Arguments[at], definitions), target))
                    {
                        return false;
                    }
                }
            }

            return true;
        }

        var dropCopies = plans.Where(pair => OnlyCopiedInto(pair.Value.Pointer, pair.Value.ValueArm, pair.Value.CopyIndex)).Select(pair => pair.Key).ToHashSet();
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (plans.Values.Any(plan => plan.Allocation == block.Id && plan.AllocationIndex == index))
                {
                    changed = true;
                    continue;
                }

                if (plans.FirstOrDefault(pair => pair.Value.ReferenceArm == block.Id && pair.Value.ReferenceIndex == index) is { Value.Source: not null } reference)
                {
                    statements.Add(new SemanticStatement.Assign(
                        passed[reference.Key],
                        new SemanticExpression.RuntimeIntrinsic("load.unknown", [reference.Value.Source], new TypeConstraint.Unknown(statement.Evidence), statement.Evidence),
                        statement.Evidence));
                    changed = true;
                    continue;
                }

                if (plans.FirstOrDefault(pair => pair.Value.ValueArm == block.Id && pair.Value.CopyIndex == index) is { Value.Source: not null } copied)
                {
                    if (!dropCopies.Contains(copied.Key))
                    {
                        statements.Add(statement);
                    }

                    statements.Add(new SemanticStatement.Assign(passed[copied.Key], copied.Value.Source, statement.Evidence));
                    changed = true;
                    continue;
                }

                var next1 = SemanticExpressionRewrite.Statement(statement, node =>
                {
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var pair, var lane] } part
                        && SemanticConstants.TryInt64(lane, out var laneIndex)
                        && laneIndex is 0 or 1
                        && Peel(pair, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [var pairAddress, .. var pairRest] }
                        && pairRest.Length <= 1
                        && Analyst.AddressForm.Of(pairAddress, definitions) is { IsFrame: true } pairForm)
                    {
                        var pairExtra = pairRest is [var pairMore] && SemanticConstants.TryInt64(pairMore, out var parsedExtra) ? parsedExtra : 0;
                        var pairStart = pairForm.Constant + pairExtra;
                        if (passed.TryGetValue(pairStart + laneIndex * 8, out var lanePassed))
                        {
                            return lanePassed;
                        }

                        if (laneIndex == 1 && passed.ContainsKey(pairStart))
                        {
                            var highOffset = new SemanticExpression.Constant(pairExtra + 8, new TypeConstraint.Integer(64, Signedness.Signed, part.Evidence), part.Evidence);
                            return new SemanticExpression.RuntimeIntrinsic("load.unknown", [pairAddress, highOffset], part.Type, part.Evidence) { AccessWidth = 8 };
                        }
                    }

                    if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var address, .. var rest] }
                        && Analyst.AddressForm.Of(address, definitions) is { IsFrame: true } form
                        && passed.TryGetValue(form.Constant + (rest is [var more, ..] && SemanticConstants.TryInt64(more, out var extra) ? extra : 0), out var read))
                    {
                        return read;
                    }

                    return node;
                });
                if (next1 is SemanticStatement.Assign { Target: SemanticExpression.Local lowTarget, Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Arguments: [var lowAddress, .. var lowRest] } } low
                    && lowTarget.Type is not TypeConstraint.ManagedValue
                    && lowRest.Length <= 1
                    && Analyst.AddressForm.Of(lowAddress, definitions) is { IsFrame: true } lowForm
                    && passed.TryGetValue(lowForm.Constant + (lowRest is [var lowMore] && SemanticConstants.TryInt64(lowMore, out var lowExtra) ? lowExtra : 0), out var lowPassed))
                {
                    next1 = low with { Value = lowPassed };
                }

                changed |= !ReferenceEquals(next1, statement);
                statements.Add(next1);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (Tracing)
        {
            Console.Error.WriteLine($"[shared-values] {method.Method.Name} 按值类型分叉传值的帧格 {plans.Count} 格：{string.Join(",", plans.Keys.Order())}（删拷贝 {dropCopies.Count}）");
        }

        return AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
    }

    /// <summary><c>(int32)load(klass, byval_arg 的类型字) &lt; 0</c> 或 <c>(word &amp; 0x80000000) != 0</c>：T 是值类型（positive 为真时条件成立即值类型）。</summary>
    private static bool ValueTypeTest(
        SemanticExpression condition,
        IStaticFieldLookup layout,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out bool positive)
    {
        positive = false;
        if (layout.ClassValueTypeWordDisplacement is not { } word)
        {
            return false;
        }

        if (Peel(condition, definitions) is SemanticExpression.Binary { Operator: "!=" or "==" } bit
            && SemanticConstants.TryInt64(bit.Right, out var none)
            && none == 0
            && Peel(bit.Left, definitions) is SemanticExpression.Binary { Operator: "&" or "and" } masked
            && (SemanticConstants.TryInt64(masked.Right, out var mask) ? masked.Left : SemanticConstants.TryInt64(masked.Left, out mask) ? masked.Right : null) is { } tested
            && mask == 0x80000000L
            && ClassWord(tested, word, definitions))
        {
            positive = bit.Operator == "!=";
            return true;
        }

        if (Peel(condition, definitions) is SemanticExpression.Binary { Operator: "<" or ">=" } compare
            && SemanticConstants.TryInt64(compare.Right, out var zero)
            && zero == 0
            && ClassWord(compare.Left, word, definitions))
        {
            positive = compare.Operator == "<";
            return true;
        }

        return false;

        static bool ClassWord(SemanticExpression expression, long word, IReadOnlyDictionary<int, SemanticExpression> definitions)
        {
            var current = Peel(expression, definitions);
            while (current is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" or "cast" } unary)
            {
                current = Peel(unary.Operand, definitions);
            }

            return current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var klass, var at] }
                && SemanticConstants.TryInt64(at, out var offset)
                && offset == word
                && Peel(klass, definitions) is SemanticExpression.RuntimeIntrinsic token
                && (token.Name.StartsWith("metadata.type", StringComparison.Ordinal) || token.Name.StartsWith("typeof", StringComparison.Ordinal));
        }
    }

    /// <summary>
    /// <c>base - ((x + 15) &amp; ~15)</c>，x 不是常数：<c>alloca</c> 按 16 对齐开出来的一块栈。装箱的载荷若是它，
    /// 装进去的是这块里的值，不是这个地址（更不是一个整数）。
    /// </summary>
    internal static bool IsDynamicStackAllocation(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = Peel(expression, definitions);
        return current is SemanticExpression.Binary { Operator: "-" or "sub" } subtract
            && AlignedDynamicAmount(subtract.Right, definitions) is not null;
    }

    private abstract record Pointer;

    /// <summary>alloca 开出来的一块 T。</summary>
    private sealed record SlotPointer(int Slot) : Pointer;

    /// <summary>形参的数据指针：值就是形参本身。</summary>
    private sealed record ParameterPointer(SemanticExpression.Parameter Parameter) : Pointer;

    private sealed record ElementPointer(SemanticExpression Array, SemanticExpression Index) : Pointer;

    /// <summary>
    /// 拆出来的值：<c>(T)obj</c> 的数据指针是 <c>UnBox(obj, T)</c>，ValueBoxFolding 按 C# 隐式拆箱的约定把它写成了 obj 本身。
    /// memcpy 的源是一个对象引用只能是这个来历——完整共享里 T 的数据指针指向的是槽（槽里才是引用），不会是对象。
    /// </summary>
    private sealed record UnboxedPointer(SemanticExpression Boxed) : Pointer;

    /// <summary>T 型实例字段的数据指针（SharedGenericFieldFolding 已经把 <c>get_instance_field_data_pointer</c> 收成字段）。</summary>
    private sealed record FieldPointer(SemanticExpression.Field Field) : Pointer;

    private sealed record ReturnPointer : Pointer;

    /// <summary>几种数据指针汇合的局部。</summary>
    private sealed record PhiPointer(int Local) : Pointer;

    private static readonly TypeKey UnsafeTypeKey = new("mscorlib.dll", "System.Runtime.CompilerServices", "Unsafe");

    /// <summary>
    /// 别的趟已经把一块 alloca 换成了值类型局部（AsyncLazy 构造里的 <c>awaiter</c>），memcpy 的一端还写着那个局部：它代表自己的存储。
    /// 只在 memcpy 两端、类型与 sizeof 令牌是同一个值类型时认。
    /// </summary>
    private sealed record ValuePointer(SemanticExpression.Local Variable) : Pointer;

    /// <summary>非托管裸指针（如 C# <c>stackalloc</c> / <c>void*</c> 缓冲区），经 <c>ldobj !!T</c> / <c>stobj !!T</c> 读写 T 值。</summary>
    private sealed record RawPointer(SemanticExpression Address) : Pointer;

    private sealed record PlanResult(Dictionary<int, SemanticBlock> Rewritten, int Folded, HashSet<int> Leaked);

    /// <summary><see cref="Shape"/> 改写时「这条语句删掉」的记号。</summary>
    private static readonly SemanticStatement Dropped = new SemanticStatement.Branch(-1, EvidenceSet.Empty);

    private sealed partial class Shape
    {
        private readonly SemanticMethod _method;
        private readonly IStaticFieldLookup _layout;
        private readonly long _sizeOffset;
        private readonly Dictionary<int, SemanticExpression> _definitions;
        private readonly Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> _writes = [];
        private readonly Dictionary<int, int> _reads = [];
        private readonly Dictionary<int, SemanticExpression> _slots = [];
        private readonly HashSet<int> _allocations = [];
        private readonly int _firstLocal;
        private readonly Lazy<List<FrameStore>> _frameStores;
        private readonly Lazy<HashSet<long>> _frameEscapes;
        private readonly IReadOnlyDictionary<long, SemanticExpression.Parameter> _stackParameters;
        private HashSet<int> _excluded = [];

        public Shape(SemanticMethod method, IStaticFieldLookup layout, long sizeOffset, IReadOnlyDictionary<long, SemanticExpression.Parameter>? stackParameters = null)
        {
            _method = method;
            _layout = layout;
            _sizeOffset = sizeOffset;
            _stackParameters = stackParameters ?? new Dictionary<long, SemanticExpression.Parameter>();
            _definitions = SemanticDefinitions.Collect(method);
            _frameStores = new Lazy<List<FrameStore>>(CollectFrameStores);
            _frameEscapes = new Lazy<HashSet<long>>(CollectFrameEscapes);
            var maxLocal = -1;
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                    {
                        if (!_writes.TryGetValue(target.Id, out var list))
                        {
                            list = [];
                            _writes[target.Id] = list;
                        }

                        list.Add((block.Id, index, value));
                    }

                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is SemanticExpression.Local local)
                        {
                            maxLocal = Math.Max(maxLocal, local.Id);
                        }
                    }

                    var reads = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                        ? SemanticExpressionWalk.All(assign.Value)
                        : SemanticExpressionWalk.All(statement);
                    foreach (var expression in reads)
                    {
                        if (expression is SemanticExpression.Local read)
                        {
                            _reads[read.Id] = _reads.GetValueOrDefault(read.Id) + 1;
                        }
                    }
                }
            }

            _firstLocal = maxLocal + 1;
            foreach (var (id, writes) in _writes)
            {
                if (writes.Count == 1
                    && TryAllocation(writes[0].Value, out var token, out var boxBuffer))
                {
                    _allocations.Add(id);
                    if (!boxBuffer)
                    {
                        _slots[id] = token;
                    }
                }
            }
        }

        public PlanResult Plan(HashSet<int> excluded)
        {
            _excluded = excluded;
            var phis = new Dictionary<int, SemanticExpression.Local>();
            var homes = new Dictionary<int, SemanticExpression.Local>();
            var nextLocal = _firstLocal;
            foreach (var (slot, token) in _slots.OrderBy(pair => pair.Key))
            {
                if (!excluded.Contains(slot))
                {
                    homes[slot] = new SemanticExpression.Local(nextLocal++, null, TokenType(token), token.Evidence);
                }
            }

            var leaked = new HashSet<int>();
            var rewritten = new Dictionary<int, SemanticBlock>();
            var folded = 0;
            var phiTypes = new Dictionary<int, TypeConstraint>();
            var statementIndexMap = new Dictionary<(int BlockId, int OldIndex), int>();
            foreach (var block in _method.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var changed = false;
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    var statement = block.Statements[index];
                    var next = Rewrite(statement, homes, phis, phiTypes, ref nextLocal);
                    if (!ReferenceEquals(next, statement))
                    {
                        changed = true;
                        folded++;
                    }

                    if (ReferenceEquals(next, Dropped))
                    {
                        continue;
                    }

                    statementIndexMap[(block.Id, index)] = statements.Count;
                    statements.Add(next);
                    if (next is SemanticStatement.Return && statement is not SemanticStatement.Return)
                    {
                        // memcpy(il2cppRetVal, …) 换成了 return：块里后面只剩跳到空 return 的那一跳。
                        break;
                    }
                }

                if (changed)
                {
                    rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            // φ 的定义点：换成值之后再看一遍，用处之外没有别的读、定义到用处之间没有写内存才算数。
            foreach (var (local, home) in phis)
            {
                if (!PhiIsStable(local))
                {
                    leaked.Add(local);
                    if (Tracing)
                    {
                        Console.Error.WriteLine($"[shared-values] {_method.Method.Name} φ {local} 定义到用处之间写了内存");
                    }

                    continue;
                }

                foreach (var (blockId, index, value) in _writes[local])
                {
                    var resolvedArm = Resolve(value);
                    if (resolvedArm is PhiPointer && UnboxedArm(value) is { } boxedArm)
                    {
                        resolvedArm = boxedArm;
                    }

                    if ((resolvedArm ?? UnboxedArm(value)) is not { } pointer
                        || Read(pointer, homes, phis, home.Type, home.Evidence) is not { } read)
                    {
                        leaked.Add(local);
                        break;
                    }

                    var block = rewritten.TryGetValue(blockId, out var already)
                        ? already
                        : _method.Blocks.First(candidate => candidate.Id == blockId);
                    var statements = block.Statements.ToBuilder();
                    var mappedIndex = statementIndexMap.TryGetValue((blockId, index), out var remapped) ? remapped : index;
                    if (mappedIndex < 0
                        || mappedIndex >= statements.Count
                        || statements[mappedIndex] is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } original
                        || target != local)
                    {
                        leaked.Add(local);
                        break;
                    }

                    statements[mappedIndex] = new SemanticStatement.Assign(home, read, original.Evidence);
                    rewritten[blockId] = block with { Statements = statements.ToImmutable() };
                    folded++;
                }
            }

            // 改写之后还提到栈槽 / φ 的语句：定义自己（以及以它为基址的下一块 alloca、原样的别名拷贝）之外都是认不出的用法。
            foreach (var block in _method.Blocks)
            {
                var statements = rewritten.TryGetValue(block.Id, out var changedBlock) ? changedBlock.Statements : block.Statements;
                foreach (var statement in statements)
                {
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } definition
                        && (_allocations.Contains(target.Id) || phis.ContainsKey(target.Id) || IsPointerAlias(target.Id) || IsUnreadArithmetic(definition)))
                    {
                        continue;
                    }

                    // AArch64 上动态栈分配（如 IL localloc：`sp' = prevSp - ((n + 15) & ~15)` 或其条件选择）在 prevSp 下方开辟互不相交的新栈区，
                    // 绝不读写或别名 prevSp 上方的 T 槽；仅检查偏移量本身不泄漏槽，不把 prevSp 基址算作槽泄漏。
                    if (statement is SemanticStatement.Assign { Value: var rhs }
                        && TryDisjointSubAllocationAmount(rhs, out var subAmount))
                    {
                        foreach (var expression in SemanticExpressionWalk.All(subAmount))
                        {
                            if (expression is SemanticExpression.Local amountLocal)
                            {
                                if (phis.ContainsKey(amountLocal.Id))
                                {
                                    leaked.Add(amountLocal.Id);
                                    Trace(amountLocal.Id, statement);
                                }

                                if (Resolve(amountLocal) is PhiPointer amountPhi && phis.ContainsKey(amountPhi.Local))
                                {
                                    leaked.Add(amountPhi.Local);
                                    Trace(amountPhi.Local, statement);
                                }

                                foreach (var slot in SlotsBehind(amountLocal))
                                {
                                    leaked.Add(slot);
                                    Trace(slot, statement);
                                }
                            }
                        }

                        continue;
                    }

                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is not SemanticExpression.Local local)
                        {
                            continue;
                        }

                        if (phis.ContainsKey(local.Id))
                        {
                            leaked.Add(local.Id);
                            Trace(local.Id, statement);
                        }

                        if (Resolve(local) is PhiPointer behindPhi && phis.ContainsKey(behindPhi.Local))
                        {
                            leaked.Add(behindPhi.Local);
                            Trace(behindPhi.Local, statement);
                        }

                        foreach (var slot in SlotsBehind(local))
                        {
                            leaked.Add(slot);
                            Trace(slot, statement);
                        }
                    }
                }
            }

            return new PlanResult(rewritten, folded, leaked);
        }

        private SemanticStatement Rewrite(
            SemanticStatement statement,
            Dictionary<int, SemanticExpression.Local> homes,
            Dictionary<int, SemanticExpression.Local> phis,
            Dictionary<int, TypeConstraint> phiTypes,
            ref int nextLocal)
        {
            var evidence = statement.Evidence;
            // 往 T 的存储里 memcpy 之后的 GC 写屏障（`Il2CppCodeGenWriteBarrierForClass(T, dst, src)`，src 是装值的那一块）：运行期簿记，
            // C# 里没有对应的语句。拷贝本身改写成赋值之后它还提到那一块，整块会被当成泄漏放弃（StylePropertyAnimationSystem 的
            // `timing[i] = timingData` 留成两次 memcpy）。只删提到本方法栈槽 / φ 的那几次。
            if (statement is SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier" } barrier }
                && SemanticExpressionWalk.All(barrier).OfType<SemanticExpression.Local>().Any(local => phis.ContainsKey(local.Id) || SlotsBehind(local).Any()))
            {
                return Dropped;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local passedLocal, Value: var passedRhs }
                && BranchPassedValue(passedLocal.Id) is { } passedPointer)
            {
                // 拆箱交的值：类型是引用臂那次转换写明的 T（见 UnboxedPassedValue）。
                var passedType = passedPointer is UnboxedPointer
                    && _writes[passedLocal.Id].Select(write => write.Value).OfType<SemanticExpression.Unary>().FirstOrDefault(unary => unary.Operator == "cast") is { } conversion
                        ? conversion.Type
                        : TestedType(passedPointer, homes);
                if (passedRhs is SemanticExpression.Local sourcePassed
                    && Resolve(sourcePassed) is null
                    && BranchPassedValue(sourcePassed.Id) == passedPointer)
                {
                    return new SemanticStatement.Assign(
                        passedLocal with { Type = passedType },
                        sourcePassed with { Type = passedType },
                        evidence);
                }

                if (Read(passedPointer, homes, EnsurePhi(passedPointer, phis, phiTypes, passedType, evidence, ref nextLocal), passedType, evidence) is { } passedValue)
                {
                    return new SemanticStatement.Assign(passedLocal with { Type = passedValue.Type }, passedValue, evidence);
                }
            }

            // 两臂现在写的是同一个值：按 T 是不是值类型分叉已经没有意义。
            // 一次分叉可以同时交好几个值（委托 `Invoke(op, index, oldItem, newItem)` 的两个 T 实参：两臂各写 oldItem、newItem 两个局部）。
            if (statement is SemanticStatement.ConditionalBranch { Condition: var armTest, TrueBlock: var whenTrue, FalseBlock: var whenFalse }
                && IsValueTypeTest(armTest, out _)
                && OnlyPassesValues(whenTrue) is { } trueLocals
                && OnlyPassesValues(whenFalse) is { } falseLocals
                && trueLocals.SetEquals(falseLocals))
            {
                return new SemanticStatement.Branch(whenTrue, evidence);
            }

            // 内联的 UnBox_Any：T 是值类型时拆箱（数据指针按 C# 隐式拆箱的约定已经写成对象本身），不是时 castclass，
            // 两臂把同样的对象交给同样的局部再汇合。源码里就是 `(T)obj`：留 castclass 那一臂。一臂可以转好几个对象
            // （DOTween ChangeValues 的 `(T2)newStartValue` 与 `(T2)newEndValue`），两臂里的先后可以不同。
            if (statement is SemanticStatement.ConditionalBranch { Condition: var unboxTest, TrueBlock: var unboxArm, FalseBlock: var castArm }
                && IsValueTypeTest(unboxTest, out var valueTypeWhenTrue)
                && OnlyConvertsObjects(unboxArm) is var (unboxed, unboxJoin)
                && OnlyConvertsObjects(castArm) is var (cast, castJoin)
                && unboxJoin == castJoin
                && unboxed.Count == cast.Count
                && unboxed.All(pair => cast.TryGetValue(pair.Key, out var other) && SemanticDefinitions.StructurallyEqual(pair.Value, other)))
            {
                return new SemanticStatement.Branch(valueTypeWhenTrue ? castArm : unboxArm, evidence);
            }

            // 调用已经定名，实参数组（invoker 的 `void** args`）里那一格没人读了：只是数据指针写进帧，不算用法。
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [var pointerValue, var cellAddress, .. var cellRest] }
                && Resolve(pointerValue) is SlotPointer
                && cellRest is [] or [SemanticExpression.Constant]
                && AddressForm.Of(cellAddress, _definitions) is { IsFrame: true } cellForm
                && !FrameCellIsRead(cellForm.Constant + (cellRest is [var cellOffset] && SemanticConstants.TryInt64(cellOffset, out var known) ? known : 0)))
            {
                return Dropped;
            }

            // 往 T 形参传值的那一臂把值拷进交出去的那块（目的地写成交值的局部本身）：交出去的值是这一刻 V 里的那颗，这次拷贝就是对那个局部的赋值。
            // 不能当成「值已经由那个局部交出去」删掉：P 的地址可以很早就写进了这个局部（开 alloca 的时候），V 是之后才写的
            // （UniTask WhenAny 续体里栈传的那一项：`L = P` 在 `GetResult()` 之前，值类型那臂只有这次拷贝——删掉它，T 是值类型时交出去的就是 default）。
            if ((TryCopy(statement, "memcpy", out var passingCopy) || TryCopy(statement, "memmove", out passingCopy))
                && PassingCopy(passingCopy) is var (passingTarget, passingFrom))
            {
                var passingType = TestedType(passingFrom, homes);
                return Read(passingFrom, homes, EnsurePhi(passingFrom, phis, phiTypes, passingType, evidence, ref nextLocal), passingType, evidence) is { } passingValue
                    ? new SemanticStatement.Assign(passingTarget with { Type = passingValue.Type }, passingValue, evidence)
                    : Dropped;
            }

            if ((TryCopy(statement, "memcpy", out var copy) || TryCopy(statement, "memmove", out copy)) && TryTypeOfSize(copy.Arguments[2]) is { } copied)
            {
                var type = TokenType(copied);
                var knownDestination = Resolve(copy.Arguments[0]) ?? WrittenParameter(copy.Arguments[0]) ?? ValueStorage(copy.Arguments[0], type);
                var knownSource = Resolve(copy.Arguments[1]) ?? Unboxed(copy.Arguments[1]) ?? ValueStorage(copy.Arguments[1], type);
                if (knownDestination is { } destination
                    && knownSource is { } source
                    && destination is not PhiPointer
                    && (destination is not SlotPointer slot || SameToken(_slots[slot.Slot], copied)))
                {
                    var value = Read(source, homes, EnsurePhi(source, phis, phiTypes, type, evidence, ref nextLocal), type, evidence);
                    if (value is not null)
                    {
                        if (destination is ReturnPointer)
                        {
                            return new SemanticStatement.Return(value, evidence);
                        }

                        if (Write(destination, homes, type, evidence) is { } target)
                        {
                            return new SemanticStatement.Assign(target, value, evidence);
                        }
                    }
                }
                else if (knownDestination is { } rawReadDest
                    && knownSource is null
                    && rawReadDest is not PhiPointer
                    && (rawReadDest is not SlotPointer rawDestSlot || SameToken(_slots[rawDestSlot.Slot], copied))
                    && KeyOf(type) is { } readTypeKey
                    && UnmanagedRawPointer(copy.Arguments[1], phis) is { } rawSrc)
                {
                    // ECMA-335 ldobj !!T：从非托管裸指针（如 stackalloc 缓冲区）拷贝 sizeof(T) 到 T 槽/返回槽 → Unsafe.ReadUnaligned<T>((void*)src)。
                    var readValue = MakeUnsafeReadUnaligned(rawSrc.Address, readTypeKey, type, evidence);
                    if (rawReadDest is ReturnPointer)
                    {
                        return new SemanticStatement.Return(readValue, evidence);
                    }

                    if (Write(rawReadDest, homes, type, evidence) is { } readTarget)
                    {
                        return new SemanticStatement.Assign(readTarget, readValue, evidence);
                    }
                }
                else if (knownDestination is null
                    && knownSource is { } rawWriteSrc
                    && rawWriteSrc is not ReturnPointer
                    && KeyOf(type) is { } writeTypeKey
                    && UnmanagedRawPointer(copy.Arguments[0], phis) is { } rawDest)
                {
                    // ECMA-335 stobj !!T：把 T 值拷贝到非托管裸指针（如 stackalloc 缓冲区）→ Unsafe.WriteUnaligned<T>((void*)dst, val)。
                    var writtenValue = Read(rawWriteSrc, homes, EnsurePhi(rawWriteSrc, phis, phiTypes, type, evidence, ref nextLocal), type, evidence);
                    if (writtenValue is not null)
                    {
                        return MakeUnsafeWriteUnaligned(rawDest.Address, writtenValue, writeTypeKey, type, evidence);
                    }
                }
            }

            if (TryCopy(statement, "memset", out var clear)
                && SemanticConstants.TryInt64(clear.Arguments[1], out var fill)
                && fill == 0
                && TryTypeOfSize(clear.Arguments[2]) is { } cleared
                && Resolve(clear.Arguments[0]) is { } zeroed
                && (zeroed is not SlotPointer zeroedSlot || SameToken(_slots[zeroedSlot.Slot], cleared)))
            {
                var type = TokenType(cleared);
                var initial = new SemanticExpression.RuntimeIntrinsic("Default", [], type, evidence);
                if (zeroed is ReturnPointer)
                {
                    return new SemanticStatement.Return(initial, evidence);
                }

                if (Write(zeroed, homes, type, evidence) is { } target)
                {
                    return new SemanticStatement.Assign(target, initial, evidence);
                }
            }

            // 在栈块上就地调结构体构造（完全共享里 `new UniTask<(T1, T2)>(promise, 0)`：先 memset 清零，再对块调 .ctor）：块的局部就是 `new T(args)`。
            // 实参里的数据指针按形参换成值（见 RewriteUse 的 NewObject）。
            if (Tracing && statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method: { Name: ".ctor" } traceConstructor, Receiver: { } traceReceiver } })
            {
                var tracedPointer = Resolve(traceReceiver);
                var tracedTarget = tracedPointer is null or PhiPointer or ReturnPointer ? null : Write(tracedPointer, homes, TestedType(tracedPointer, homes), evidence);
                Console.Error.WriteLine($"[shared-values] {_method.Method.Name} 块上构造 {traceConstructor}：接收者 {tracedPointer?.GetType().Name ?? "认不出"}，写到 {(tracedTarget is null ? "-" : SemanticDump.Expression(tracedTarget))}");
            }

            if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method: { Name: ".ctor" } constructor, Receiver: { } constructed } construct }
                && Resolve(constructed) is { } built and not (PhiPointer or ReturnPointer)
                && Write(built, homes, TestedType(built, homes), evidence) is { } builtTarget
                && KeyOf(builtTarget.Type) is { } builtType
                && TypeKey.SameDefinition(constructor.DeclaringType, builtType))
            {
                var creation = new SemanticExpression.NewObject(builtType, construct.Arguments, builtTarget.Type, construct.Evidence, construct.ParameterTypes);
                var builtPhis = phis;
                var builtTypes = phiTypes;
                var builtLocal = nextLocal;
                var assignedCreation = Map(
                    new SemanticStatement.Assign(builtTarget, creation, evidence),
                    expression => RewriteUse(expression, homes, builtPhis, builtTypes, ref builtLocal));
                nextLocal = builtLocal;
                return assignedCreation;
            }

            // 返回 T 的被调方把结果写进调用方给的数据指针。
            if (StructureReturnCall(statement) is { StructureReturn: { } written } call
                && Resolve(written) is { } result and not (PhiPointer or ReturnPointer)
                && Write(result, homes, call.Type, evidence) is { } resultTarget)
            {
                // 调用本身还可能拿着别的槽（`uniTask.GetAwaiter()` 的接收者是 UniTask<T> 的那块）：照常换一遍。
                var returnedPhis = phis;
                var returnedTypes = phiTypes;
                var returnedLocal = nextLocal;
                var assigned = Map(
                    new SemanticStatement.Assign(resultTarget, call with { StructureReturn = null }, evidence),
                    expression => RewriteUse(expression, homes, returnedPhis, returnedTypes, ref returnedLocal));
                nextLocal = returnedLocal;
                return assigned;
            }

            // il2cpp_codegen_write_instance_field_data(obj, field, src, sizeof(T))：SharedGenericFieldFolding 收成了 `obj.field = src`，
            // src 仍是 T 的数据指针（迭代器把 get_Result 的结果槽写进 `<>2__current`）。
            // 幂等性守卫：若 stored 是已折叠好的普通值局部（其定义已是 Field/Parameter，而非真正的数据指针 Slot/Element/Phi），
            // 绝不能跳过该局部把 `other.field` 跨写代换进来。
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field field, Value: var stored }
                && (SharedValueType(field.Type) ?? StoredSlotType(field.Type, stored)) is { } fieldType
                && Resolve(stored) is { } storedPointer and not ReturnPointer
                && !(stored is SemanticExpression.Local && storedPointer is FieldPointer or ParameterPointer)
                && Read(storedPointer, homes, EnsurePhi(storedPointer, phis, phiTypes, fieldType, evidence, ref nextLocal), fieldType, evidence) is { } storedValue
                && !ReferenceEquals(storedValue, stored))
            {
                // 写进的字段本身也可以在一块栈槽上（布局随 T 变的结构体局部：Mirror SyncList.AddOperation 的 `change.item = newItem`）：
                // 接收者照常换成槽的局部，否则这块整个因「还提到槽」放弃。
                var fieldPhis = phis;
                var fieldTypes = phiTypes;
                var fieldLocal = nextLocal;
                var fieldTarget = TopDown(field, expression => RewriteUse(expression, homes, fieldPhis, fieldTypes, ref fieldLocal));
                nextLocal = fieldLocal;
                return new SemanticStatement.Assign(fieldTarget, storedValue, evidence);
            }

            var phiDefinition = statement is SemanticStatement.Assign { Target: SemanticExpression.Local phiTarget }
                && phis.ContainsKey(phiTarget.Id);
            if (phiDefinition)
            {
                return statement;
            }

            var current = phis;
            var currentTypes = phiTypes;
            var allocated = nextLocal;
            var mapped = Map(statement, expression => RewriteUse(expression, homes, current, currentTypes, ref allocated));
            nextLocal = allocated;
            return mapped;
        }

        private static SemanticStatement Map(SemanticStatement statement, Func<SemanticExpression, SemanticExpression?> rewrite) =>
            statement switch
            {
                SemanticStatement.Assign assign => Rebuild(assign, rewrite),
                SemanticStatement.Expression expression when TopDown(expression.Value, rewrite) is var value
                    && !ReferenceEquals(value, expression.Value) => expression with { Value = value },
                SemanticStatement.Return { Value: { } returned } ret when TopDown(returned, rewrite) is var value
                    && !ReferenceEquals(value, returned) => ret with { Value = value },
                SemanticStatement.ConditionalBranch branch when TopDown(branch.Condition, rewrite) is var condition
                    && !ReferenceEquals(condition, branch.Condition) => branch with { Condition = condition },
                SemanticStatement.Throw thrown when TopDown(thrown.Value, rewrite) is var value
                    && !ReferenceEquals(value, thrown.Value) => thrown with { Value = value },
                _ => statement
            };

        private static SemanticStatement Rebuild(SemanticStatement.Assign assign, Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            var target = assign.Target is SemanticExpression.Local ? assign.Target : TopDown(assign.Target, rewrite);
            var value = TopDown(assign.Value, rewrite);
            return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
                ? assign
                : assign with { Target = target, Value = value };
        }

        /// <summary>先看整棵（装箱、按值传 T 的选择要在子表达式之前认），认不出再进子表达式。</summary>
        private static SemanticExpression TopDown(SemanticExpression expression, Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            if (rewrite(expression) is { } replaced)
            {
                return replaced;
            }

            return expression switch
            {
                SemanticExpression.Binary binary when (TopDown(binary.Left, rewrite), TopDown(binary.Right, rewrite)) is var (left, right)
                    && (!ReferenceEquals(left, binary.Left) || !ReferenceEquals(right, binary.Right)) =>
                    binary with { Left = left, Right = right },
                SemanticExpression.Unary unary when TopDown(unary.Operand, rewrite) is var operand
                    && !ReferenceEquals(operand, unary.Operand) => unary with { Operand = operand },
                SemanticExpression.Field { Receiver: { } receiver } field when TopDown(receiver, rewrite) is var rebuilt
                    && !ReferenceEquals(rebuilt, receiver) => field with { Receiver = rebuilt },
                SemanticExpression.ArrayElement element => RewriteArrayElement(element, rewrite),
                SemanticExpression.Call call => RebuildCall(call, rewrite),
                SemanticExpression.RuntimeIntrinsic intrinsic when Arguments(intrinsic.Arguments, rewrite) is var arguments
                    && arguments != intrinsic.Arguments => intrinsic with { Arguments = arguments },
                SemanticExpression.NewObject allocation when Arguments(allocation.Arguments, rewrite) is var arguments
                    && arguments != allocation.Arguments => allocation with { Arguments = arguments },
                _ => expression
            };
        }

        private static SemanticExpression RewriteArrayElement(SemanticExpression.ArrayElement element, Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            var array = TopDown(element.Array, rewrite);
            var index = TopDown(element.Index, rewrite);
            var second = element.Second is { } trailing ? TopDown(trailing, rewrite) : null;
            var extraChanged = false;
            var extras = element.ExtraIndices;
            if (!extras.IsDefaultOrEmpty)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticExpression>(extras.Length);
                foreach (var item in extras)
                {
                    var mapped = TopDown(item, rewrite);
                    extraChanged |= !ReferenceEquals(mapped, item);
                    builder.Add(mapped);
                }

                if (extraChanged)
                {
                    extras = builder.MoveToImmutable();
                }
            }

            return !ReferenceEquals(array, element.Array)
                || !ReferenceEquals(index, element.Index)
                || !ReferenceEquals(second, element.Second)
                || extraChanged
                ? element with { Array = array, Index = index, Second = second, ExtraIndices = extras }
                : element;
        }

        private static SemanticExpression RebuildCall(SemanticExpression.Call call, Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            var receiver = call.Receiver is { } original ? TopDown(original, rewrite) : null;
            var arguments = Arguments(call.Arguments, rewrite);
            return ReferenceEquals(receiver, call.Receiver) && arguments == call.Arguments
                ? call
                : call with { Receiver = receiver, Arguments = arguments };
        }

        private static ImmutableArray<SemanticExpression> Arguments(
            ImmutableArray<SemanticExpression> arguments,
            Func<SemanticExpression, SemanticExpression?> rewrite)
        {
            ImmutableArray<SemanticExpression>.Builder? builder = null;
            for (var index = 0; index < arguments.Length; index++)
            {
                var rebuilt = TopDown(arguments[index], rewrite);
                if (!ReferenceEquals(rebuilt, arguments[index]))
                {
                    builder ??= arguments.ToBuilder();
                    builder[index] = rebuilt;
                }
            }

            return builder?.ToImmutable() ?? arguments;
        }

        private SemanticExpression? RewriteUse(
            SemanticExpression expression,
            Dictionary<int, SemanticExpression.Local> homes,
            Dictionary<int, SemanticExpression.Local> phis,
            Dictionary<int, TypeConstraint> phiTypes,
            ref int nextLocal)
        {
            switch (expression)
            {
                // Box(T, src)：装进去的是 src 指着的那个 T（C# 里传给 object 就是隐式装箱）。值类型的值要留下装箱的标记（Unary("box")，
                // 与 ValueBoxFolding 同一约定）：没有标记的结构体交给 object 形参，按两寄存器值的约定读的是它的首寄存器字（FirstRegisterWordFolding），
                // Newtonsoft DictionaryWrapper.Add(KeyValuePair) 的 `((IList)_dictionary).Add(item)` 曾被写成 `Add(item.Key)`（静默错码）。
                case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box, Arguments.Length: >= 2 } box
                    when Resolve(box.Arguments[1]) is { } boxed and not ReturnPointer:
                {
                    var type = TryToken(box.Arguments[0]) is { } token ? TokenType(token) : box.Type;
                    var read = Read(boxed, homes, EnsurePhi(boxed, phis, phiTypes, type, box.Evidence, ref nextLocal), type, box.Evidence);
                    // 类型 usage 的值形一律写成引用（为了 object_new），值类型按 metadata 认。
                    var boxesValue = read?.Type switch
                    {
                        TypeConstraint.ManagedValue => true,
                        TypeConstraint.ManagedReference { Type: { } boxedKey } => (_layout as IInstanceFieldLookup)?.IsValueType(boxedKey) == true,
                        _ => false
                    };
                    return boxesValue
                        ? new SemanticExpression.Unary("box", read!, new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Object"), box.Evidence), box.Evidence)
                        : read;
                }

                // 往 T 形参传值：值类型传数据指针，引用类型传指针里的那个引用。
                case SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments.Length: 3 } select
                    when IsValueTypeTest(select.Arguments[0], out var positive)
                        && (positive ? (select.Arguments[1], select.Arguments[2]) : (select.Arguments[2], select.Arguments[1])) is var (pointerArm, referenceArm)
                        && referenceArm is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 1 } dereference
                        && Resolve(pointerArm) is { } passed and not ReturnPointer
                        && Resolve(dereference.Arguments[0]) is { } again
                        && again == passed:
                {
                    var type = SharedValueType(select.Type) ?? SharedValueType(dereference.Type) ?? select.Type;
                    return Read(passed, homes, EnsurePhi(passed, phis, phiTypes, type, select.Evidence, ref nextLocal), type, select.Evidence);
                }

                // 约束调用的接收者、按 T 读出来的值（含对具体泛型值类型槽如 Dictionary<T,T1>.Enumerator 的整颗解引用、
                // 以及开放泛型数组 T[] 元素的无位移受约束接收者读）：数据指针上那一读就是值本身。
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 1 } load
                    when Resolve(load.Arguments[0]) is { } loaded and not ReturnPointer
                        && (SharedValueType(load.Type)
                            ?? (loaded is SlotPointer loadedSlot
                                && load.Type is TypeConstraint.ManagedValue { Type: var loadKey }
                                && KeyOf(TokenType(_slots[loadedSlot.Slot])) is { } slotKey
                                && TypeKey.SameDefinition(loadKey, slotKey)
                                    ? load.Type
                                    : null)
                            ?? (loaded is ElementPointer loadedElement
                                && load.Type is TypeConstraint.Unknown
                                && ManagedArrayType.TryElement(Peel(loadedElement.Array, _definitions).Type, out var elementType)
                                    ? SharedValueType(elementType)
                                    : null)) is { } loadedType:
                    return Read(loaded, homes, EnsurePhi(loaded, phis, phiTypes, loadedType, load.Evidence, ref nextLocal), loadedType, load.Evidence);

                // would_box_to_non_null(T, src)（ValueBoxFolding 按引用类型收成 `*(void**)src == 0`）：问的是 src 指着的那个 T 是不是 null——
                // 引用类型看引用、可空值类型看 HasValue、别的值类型恒不为 null，C# 里都是 `t != null`。
                case SemanticExpression.Binary { Operator: "==" or "!=" } compare
                    when (IsNull(compare.Right) ? compare.Left : IsNull(compare.Left) ? compare.Right : null) is { } probed
                        && (probed is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 1 } probe
                                ? Resolve(probe.Arguments[0])
                                : Resolve(probed) as SlotPointer) is { } tested and not (ReturnPointer or PhiPointer)
                        && Read(tested, homes, phis, TestedType(tested, homes), compare.Evidence) is { } value:
                    return compare with
                    {
                        Left = value,
                        Right = new SemanticExpression.Constant(null, value.Type, compare.Evidence)
                    };

                // 经槽的数据指针读写槽里那颗结构体的字段：落在槽的局部上。
                case SemanticExpression.Field { Receiver: SemanticExpression.Local receiver } field
                    when Resolve(receiver) is SlotPointer owner
                        && homes.TryGetValue(owner.Slot, out var ownerHome)
                        && KeyOf(TokenType(_slots[owner.Slot])) is { } ownerType
                        && TypeKey.SameDefinition(field.Key.DeclaringType, ownerType):
                    return field with { Receiver = ownerHome };

                // 值类型实例方法接收者与调用实参统一改写：
                // 1) 值类型实例方法（含受约束泛型 T 继承自 System.Object / System.ValueType / System.Enum）
                //    的接收者是装着那个值的一块（如 `uniTask.GetAwaiter()`、`eventKey.ToString()`）时换为槽变量；
                // 2) 交给 ref / out T、按值 T / 布局随 T 变结构体或开放 T 形参的数据指针按形参协议换为变量或槽值；
                // 3) 只要改写了接收者或任一实参，仍必须对未直接替换的接收者（如 `stateMachine.<>t__builder.Start(ref stateMachine)`
                //    里的 `x25.<>t__builder`）及其余实参递归调用 TopDown，绝不可因为提前返回而漏改接收者导致槽泄漏。
                case SemanticExpression.Call call:
                {
                    SemanticExpression? rewrittenReceiver = null;
                    if (call.Receiver is SemanticExpression.Local receiver
                        && call.Method is { } method
                        && Resolve(receiver) is SlotPointer target
                        && homes.TryGetValue(target.Slot, out var receiverHome)
                        && (method.DeclaringType is { Namespace: "System", Name: "Object" or "ValueType" or "Enum" }
                            || KeyOf(TokenType(_slots[target.Slot])) is { } receiverType
                                && (TypeKey.SameDefinition(method.DeclaringType, receiverType)
                                    || (_layout as IInstanceFieldLookup)?.IsAssignableTo(receiverType, method.DeclaringType) == true)))
                    {
                        rewrittenReceiver = receiverHome;
                    }
                    else if (call.Receiver is { } rawReceiver
                        && call.Method is { } constrainedMethod
                        && Resolve(rawReceiver) is ElementPointer elem
                        && ManagedArrayType.TryElement(Peel(elem.Array, _definitions).Type, out var elemType)
                        && (constrainedMethod.DeclaringType is { Namespace: "System", Name: "Object" or "ValueType" or "Enum" }
                            || SharedValueType(elemType) is not null))
                    {
                        rewrittenReceiver = new SemanticExpression.ArrayElement(
                            elem.Array,
                            elem.Index,
                            SharedValueType(elemType) ?? elemType,
                            rawReceiver.Evidence);
                    }

                    ImmutableArray<SemanticExpression>.Builder? builder = null;
                    HashSet<int>? replacedArgs = null;
                    if (!call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        for (var index = 0; index < call.Arguments.Length && index < call.ParameterTypes.Length; index++)
                        {
                            if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef byRef
                                && Resolve(call.Arguments[index]) is { } referenced and not (ReturnPointer or PhiPointer)
                                && Write(referenced, homes, byRef.Type is { } pointee ? new TypeConstraint.ManagedReference(pointee, byRef.Evidence) : call.Arguments[index].Type, call.Evidence) is { } variable)
                            {
                                builder ??= call.Arguments.ToBuilder();
                                replacedArgs ??= [];
                                builder[index] = variable;
                                replacedArgs.Add(index);
                            }
                            // 按值的 T / 布局随 T 变的值类型形参收到的是数据指针（invoker 的 args[i]：`WhenAll(&t1, &t2, …)`）：实参是它指着的那颗值。
                            else if (call.ParameterTypes[index] is TypeConstraint.ManagedValue byValue
                                && (SharedValueType(byValue) is not null || DependsOnShared(byValue, _layout, _method.Method.DeclaringType))
                                && call.Arguments[index].Type is not TypeConstraint.ManagedValue
                                && Resolve(call.Arguments[index]) is { } passed and not (ReturnPointer or PhiPointer)
                                && Read(passed, homes, phis, byValue, call.Evidence) is { } value)
                            {
                                builder ??= call.Arguments.ToBuilder();
                                replacedArgs ??= [];
                                builder[index] = value;
                                replacedArgs.Add(index);
                            }
                            // 形参是被调方的开放 T（`UniTaskCompletionSourceCore<T>.TrySetResult(T)`），实参直接就是一块 alloca 的数据指针、没有按值类型分叉：
                            // 调用方知道这个 T 是值类型（`(0, result, default(T2), default(T3))` 这颗元组），传的是指向它的指针。实参是那块里的值。
                            else if (call.ParameterTypes[index] is TypeConstraint.ManagedReference openParameter
                                && SharedValueType(openParameter) is not null
                                && Resolve(call.Arguments[index]) is SlotPointer passedSlot
                                && TokenType(_slots[passedSlot.Slot]) is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
                                && Read(passedSlot, homes, phis, TokenType(_slots[passedSlot.Slot]), call.Evidence) is { } slotValue)
                            {
                                builder ??= call.Arguments.ToBuilder();
                                replacedArgs ??= [];
                                builder[index] = slotValue;
                                replacedArgs.Add(index);
                            }
                        }
                    }

                    if (rewrittenReceiver is null && builder is null)
                    {
                        return null;
                    }

                    var localNext = nextLocal;
                    SemanticExpression? Recurse(SemanticExpression sub) => RewriteUse(sub, homes, phis, phiTypes, ref localNext);
                    var finalReceiver = rewrittenReceiver
                        ?? (call.Receiver is { } origReceiver ? TopDown(origReceiver, Recurse) : null);
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (replacedArgs is not null && replacedArgs.Contains(index))
                        {
                            continue;
                        }

                        var sub = TopDown(call.Arguments[index], Recurse);
                        if (!ReferenceEquals(sub, call.Arguments[index]))
                        {
                            builder ??= call.Arguments.ToBuilder();
                            builder[index] = sub;
                        }
                    }

                    nextLocal = localNext;
                    return call with
                    {
                        Receiver = finalReceiver,
                        Arguments = builder?.ToImmutable() ?? call.Arguments
                    };
                }

                // 构造调用分配折叠之后成了 `new T(args)`（经 invoker 调的 `new WhenAllPromise<T1, T2>(&task1, &task2)`）：实参同上。
                case SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created:
                {
                    ImmutableArray<SemanticExpression>.Builder? builder = null;
                    HashSet<int>? replacedArgs = null;
                    for (var index = 0; index < created.Arguments.Length && index < created.ParameterTypes.Length; index++)
                    {
                        if (created.ParameterTypes[index] is TypeConstraint.ManagedValue byValue
                            && (SharedValueType(byValue) is not null || DependsOnShared(byValue, _layout, _method.Method.DeclaringType))
                            && created.Arguments[index].Type is not TypeConstraint.ManagedValue
                            && Resolve(created.Arguments[index]) is { } passed and not (ReturnPointer or PhiPointer)
                            && Read(passed, homes, phis, byValue, created.Evidence) is { } value)
                        {
                            builder ??= created.Arguments.ToBuilder();
                            replacedArgs ??= [];
                            builder[index] = value;
                            replacedArgs.Add(index);
                        }
                        // 形参是开放 T（`new UniTask<(T1, T2)>(result)`），实参直接是一块 alloca 的数据指针：同调用。
                        else if (created.ParameterTypes[index] is TypeConstraint.ManagedReference openParameter
                            && SharedValueType(openParameter) is not null
                            && Resolve(created.Arguments[index]) is SlotPointer passedSlot
                            && TokenType(_slots[passedSlot.Slot]) is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
                            && Read(passedSlot, homes, phis, TokenType(_slots[passedSlot.Slot]), created.Evidence) is { } slotValue)
                        {
                            builder ??= created.Arguments.ToBuilder();
                            replacedArgs ??= [];
                            builder[index] = slotValue;
                            replacedArgs.Add(index);
                        }
                    }

                    if (builder is null)
                    {
                        return null;
                    }

                    var localNext = nextLocal;
                    SemanticExpression? Recurse(SemanticExpression sub) => RewriteUse(sub, homes, phis, phiTypes, ref localNext);
                    for (var index = 0; index < created.Arguments.Length; index++)
                    {
                        if (replacedArgs is not null && replacedArgs.Contains(index))
                        {
                            continue;
                        }

                        var sub = TopDown(created.Arguments[index], Recurse);
                        if (!ReferenceEquals(sub, created.Arguments[index]))
                        {
                            builder[index] = sub;
                        }
                    }

                    nextLocal = localNext;
                    return created with { Arguments = builder.ToImmutable() };
                }

                default:
                    return null;
            }
        }

        private static TypeConstraint TestedType(Pointer pointer, Dictionary<int, SemanticExpression.Local> homes) =>
            pointer switch
            {
                SlotPointer slot when homes.TryGetValue(slot.Slot, out var home) => home.Type,
                ParameterPointer parameter => parameter.Parameter.Type,
                FieldPointer field => field.Field.Type,
                _ => new TypeConstraint.Unknown(EvidenceSet.Empty)
            };

        private SemanticExpression.Local? EnsurePhi(
            Pointer pointer,
            Dictionary<int, SemanticExpression.Local> phis,
            Dictionary<int, TypeConstraint> phiTypes,
            TypeConstraint type,
            EvidenceSet evidence,
            ref int nextLocal)
        {
            if (pointer is not PhiPointer phi)
            {
                return null;
            }

            if (!phis.TryGetValue(phi.Local, out var home))
            {
                home = new SemanticExpression.Local(nextLocal++, null, type, evidence);
                phis[phi.Local] = home;
                phiTypes[phi.Local] = type;
            }

            return home;
        }

        private static SemanticExpression? Read(
            Pointer pointer,
            Dictionary<int, SemanticExpression.Local> homes,
            SemanticExpression.Local? phiHome,
            TypeConstraint type,
            EvidenceSet evidence) =>
            pointer switch
            {
                SlotPointer slot => homes.TryGetValue(slot.Slot, out var home) ? home : null,
                ParameterPointer parameter => parameter.Parameter,
                ElementPointer element => new SemanticExpression.ArrayElement(element.Array, element.Index, type, evidence),
                FieldPointer field => OnHome(field.Field, homes),
                UnboxedPointer unboxed => new SemanticExpression.Unary("cast", unboxed.Boxed, type, evidence),
                PhiPointer => phiHome,
                ValuePointer value => value.Variable,
                _ => null
            };

        private SemanticExpression? Read(
            Pointer pointer,
            Dictionary<int, SemanticExpression.Local> homes,
            Dictionary<int, SemanticExpression.Local> phis,
            TypeConstraint type,
            EvidenceSet evidence) =>
            Read(pointer, homes, pointer is PhiPointer phi && phis.TryGetValue(phi.Local, out var home) ? home : null, type, evidence);

        private static SemanticExpression? Write(
            Pointer pointer,
            Dictionary<int, SemanticExpression.Local> homes,
            TypeConstraint type,
            EvidenceSet evidence) =>
            pointer switch
            {
                SlotPointer slot => homes.TryGetValue(slot.Slot, out var home) ? home : null,
                ParameterPointer parameter => parameter.Parameter,
                ElementPointer element => new SemanticExpression.ArrayElement(element.Array, element.Index, type, evidence),
                FieldPointer field => OnHome(field.Field, homes),
                ValuePointer value => value.Variable,
                _ => null
            };

        /// <summary>
        /// 装着 T 的结构体放在栈槽里时，它的字段是经槽的数据指针读写的（<c>块.Item1</c>：元组形参整颗拷进一块，再按运行期位移取 ItemN）。
        /// 槽开了局部，字段就落在那个局部上。
        /// </summary>
        private static SemanticExpression.Field OnHome(SemanticExpression.Field field, Dictionary<int, SemanticExpression.Local> homes) =>
            field.Receiver is SemanticExpression.Local receiver && homes.TryGetValue(receiver.Id, out var home)
                ? field with { Receiver = home }
                : field;

        /// <summary>
        /// 值类型字段（布局随 T 变的 <c>UniTask&lt;T&gt;.Awaiter</c>）上写进来的是一块同类型栈槽的数据指针：存的是槽里的值
        /// （<c>this.awaiter = awaiter</c>；以前留成指针，再被字段折叠拆成 <c>this.awaiter.source = (IUniTaskSource)指针</c>）。
        /// </summary>
        private TypeConstraint? StoredSlotType(TypeConstraint fieldType, SemanticExpression stored) =>
            fieldType is TypeConstraint.ManagedValue { Type: var held }
            && Resolve(stored) is SlotPointer slot
            && KeyOf(TokenType(_slots[slot.Slot])) is { } slotType
            && TypeKey.SameDefinition(held, slotType)
                ? fieldType
                : null;

        private static Pointer? ValueStorage(SemanticExpression expression, TypeConstraint copied) =>
            expression is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var held } } local
            && KeyOf(copied) is { } type
            && TypeKey.SameDefinition(held, type)
                ? new ValuePointer(local)
                : null;

        private static TypeKey? KeyOf(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.ManagedValue { Type: var key } => key,
                TypeConstraint.ManagedReference { Type: var key } => key,
                _ => null
            };

        private Pointer? Resolve(SemanticExpression expression, int depth = 0)
        {
            if (depth > 12)
            {
                return null;
            }

            switch (expression)
            {
                case SemanticExpression.Local local:
                    if (_slots.ContainsKey(local.Id))
                    {
                        return _excluded.Contains(local.Id) ? null : new SlotPointer(local.Id);
                    }

                    if (_definitions.TryGetValue(local.Id, out var definition))
                    {
                        return Resolve(definition, depth + 1);
                    }

                    if (_excluded.Contains(local.Id)
                        || !_writes.TryGetValue(local.Id, out var writes)
                        || writes.Count < 2)
                    {
                        return null;
                    }

                    var hasGenuinePointerArm = false;
                    foreach (var write in writes)
                    {
                        var arm = Resolve(write.Value, depth + 1);
                        if (arm is ReturnPointer)
                        {
                            return null;
                        }

                        if (arm is PhiPointer)
                        {
                            // 多处赋值的纯托管对象局部（例如各分支反序列化出的 ref Object）作为外层 φ 的一路时按拆箱源处理，
                            // 不当成嵌套的数据指针 φ 拒掉；自身在顶层被解析时仍保留为 PhiPointer（如 CastIterator）。
                            if (UnboxedArm(write.Value) is not null)
                            {
                                hasGenuinePointerArm = true;
                                continue;
                            }

                            return null;
                        }

                        if (arm is not null)
                        {
                            if (arm is SlotPointer or ElementPointer
                                || write.Value.Type is TypeConstraint.NativePointer or TypeConstraint.ManagedByRef or TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown)
                            {
                                hasGenuinePointerArm = true;
                            }

                            continue;
                        }

                        if (UnboxedArm(write.Value) is null)
                        {
                            return null;
                        }

                        hasGenuinePointerArm = true;
                    }

                    // 幂等性守卫：若所有分支都是已折叠的 Field/Parameter 值而非真实指针/拆箱源，本局部已是普通值 φ，不再当作 PhiPointer 重复克隆。
                    if (!hasGenuinePointerArm && local.Type is not (TypeConstraint.NativePointer or TypeConstraint.ManagedByRef or TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown))
                    {
                        return null;
                    }

                    return new PhiPointer(local.Id);

                case SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" }:
                    return new ReturnPointer();

                // 完全共享体里装 T 的形参只是数据指针（按值、按引用都一样）。本类的形参按定义视图写成了光秃的 T（OwnClassView），
                // 不再带 struct 占位名，也要认：AsyncUniTask<TStateMachine>.SetStateMachine 的 `memcpy(块, stateMachine, sizeof(T))` 以前认不出源，整块放弃。
                // 只认未受引用约束的光秃类型形参：名字里带着占位的泛型类（`this: OrderedDictionary<__Il2CppFullySharedGenericType, …>`）
                // 与带类约束 / `where T : class` 的形参（混合共享里的 `TObservable`）恒为对象引用，不是数据指针。
                case SemanticExpression.Parameter parameter
                    when IsStructMarker(parameter.Type)
                        || DependsOnShared(parameter.Type, _layout, _method.Method.DeclaringType)
                        || IsUnconstrainedSharedTypeParameter(parameter.Type, _layout, _method.Method.DeclaringType):
                    return new ParameterPointer(parameter);

                case SemanticExpression.Field field
                    when SharedValueType(field.Type) is not null
                        || DependsOnShared(field.Type, _layout, _method.Method.DeclaringType)
                        || IsStructMarker(field.Type):
                    return new FieldPointer(field);

                case SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments.Length: 3 } select
                    when IsValueTypeTest(select.Arguments[0], out _)
                        && (SharedParameter(select.Arguments[1]) ?? SpilledParameter(select.Arguments[1]) ?? DereferencedSharedParameter(select.Arguments[1])) is { } first
                        && (SharedParameter(select.Arguments[2]) ?? SpilledParameter(select.Arguments[2]) ?? DereferencedSharedParameter(select.Arguments[2])) is { } second
                        && first.Index == second.Index:
                    return new ParameterPointer(first);

                default:
                    return TryElement(expression) is var (array, index)
                        ? new ElementPointer(array, index)
                        : null;
            }
        }

        /// <summary>memcpy 的目的地直接是 T 形参：按值的 T 形参从来不会被这样写，这是 <c>out T</c> / <c>ref T</c>，形参就是那个数据指针。</summary>
        private static Pointer? WrittenParameter(SemanticExpression destination) =>
            destination is SemanticExpression.Parameter parameter && SharedValueType(parameter.Type) is not null
                ? new ParameterPointer(parameter)
                : null;

        /// <summary>
        /// φ 的一路是一颗对象引用（不是任何一种数据指针）：完全共享体里只有 UnBox / UnBox_Any 交回的数据指针会是这样——按隐式拆箱的约定
        /// 写成了对象本身（带缓冲的 UnBox_Any 引用类型那臂交的是缓冲，同样写成对象）。另一路是 T 的栈槽时这次汇合就是「(T)obj 或那颗 T」：
        /// actor ReflectionHelper.GetAttribute&lt;T&gt; 的 `return (attrs == null || attrs.Length == 0) ? default(T) : (T)attrs[0]`，
        /// 认不出时整块放弃、返回缺失写成 `throw null`。
        /// 源局部本身也可以是多处赋值的 φ（每条写都是托管对象引用或装箱结果，例如 ComplexTypeSerializer.ReadValue 汇合各分支反序列化出的 object）。
        /// </summary>
        private Pointer? UnboxedArm(SemanticExpression value) =>
            IsBoxedObject(value, []) ? new UnboxedPointer(value) : null;

        /// <summary>拷贝的源是一颗对象引用（拆箱交回的数据指针按隐式拆箱的约定写成了对象本身）。局部还没定型时看它的定义（与 <see cref="UnboxedArm"/> 同一口径）。</summary>
        private Pointer? Unboxed(SemanticExpression source) =>
            IsBoxedObject(source, []) ? new UnboxedPointer(source) : null;

        private bool IsBoxedObject(SemanticExpression value, HashSet<int> visited)
        {
            var peeled = Peel(value, _definitions);
            if (peeled.Type is TypeConstraint.ManagedReference { Type: { } boxed }
                && !IsShared(boxed)
                && !ManagedArrayType.IsArray(boxed))
            {
                return true;
            }

            if (peeled is SemanticExpression.Unary { Operator: "box" }
                or SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Box })
            {
                return true;
            }

            if (peeled is SemanticExpression.ArrayElement { Array: var array }
                && ManagedArrayType.TryElement(Peel(array, _definitions).Type, out var element)
                && element is TypeConstraint.ManagedReference { Type: { } held }
                && !IsShared(held))
            {
                return true;
            }

            if (peeled is SemanticExpression.Local local
                && !_slots.ContainsKey(local.Id)
                && !_allocations.Contains(local.Id)
                && visited.Add(local.Id)
                && _writes.TryGetValue(local.Id, out var writes)
                && writes.Count > 0)
            {
                var sawNonSelf = false;
                foreach (var write in writes)
                {
                    if (write.Value is SemanticExpression.Local same && same.Id == local.Id)
                    {
                        continue;
                    }

                    sawNonSelf = true;
                    if (!IsBoxedObject(write.Value, visited))
                    {
                        return false;
                    }
                }

                return sawNonSelf;
            }

            return false;
        }

        private bool IsPointerAlias(int local) =>
            !_slots.ContainsKey(local)
            && _definitions.TryGetValue(local, out var definition)
            && Resolve(definition) is SlotPointer or PhiPointer;

        /// <summary>
        /// 从一块的地址算出来、却没有人读的局部：算完就丢了，不是这块的用法。调用前把 sp 挪到最低一块下面给栈传实参腾地方
        /// （<c>sub sp, x10, #16</c>）就是这样——那几格写进调用的实参表之后，这个 sp 再没人提。
        /// </summary>
        private bool IsUnreadArithmetic(SemanticStatement.Assign assign) =>
            assign.Target is SemanticExpression.Local target && (_unreadArithmetic ??= UnreadArithmetic()).Contains(target.Id);

        private HashSet<int>? _unreadArithmetic;

        /// <summary>每次赋值都只是地址算术、读它的又只有这样的局部的定义：一串算完没人用的地址（调用后 <c>add sp, sp, #16</c> 挪回去的那个 sp 也在里面）。</summary>
        private HashSet<int> UnreadArithmetic()
        {
            static bool Arithmetic(SemanticExpression value) =>
                SemanticExpressionWalk.All(value).All(node => node is SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Binary
                    or SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback });

            // 读者：读到这个局部的语句是给哪个局部赋值（不是给局部赋值的语句记 -1）。
            var readers = new Dictionary<int, HashSet<int>>();
            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {
                var (reader, reads) = statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    ? (target.Id, SemanticExpressionWalk.All(assign.Value))
                    : (-1, SemanticExpressionWalk.All(statement));
                foreach (var read in reads.OfType<SemanticExpression.Local>())
                {
                    if (!readers.TryGetValue(read.Id, out var set))
                    {
                        readers[read.Id] = set = [];
                    }

                    set.Add(reader);
                }
            }

            var candidates = _writes.Where(pair => pair.Value.All(write => Arithmetic(write.Value))).Select(pair => pair.Key).ToHashSet();
            var unread = new HashSet<int>();
            var grown = true;
            while (grown)
            {
                grown = false;
                foreach (var local in candidates)
                {
                    if (!unread.Contains(local)
                        && (!readers.TryGetValue(local, out var set) || set.All(reader => reader == local || unread.Contains(reader))))
                    {
                        unread.Add(local);
                        grown = true;
                    }
                }
            }

            return unread;
        }

        private void Trace(int local, SemanticStatement statement)
        {
            if (Tracing)
            {
                Console.Error.WriteLine($"[shared-values] {_method.Method.Name} 放弃 {local}：{SemanticDump.Statement(statement)}");
            }
        }

        private IEnumerable<int> SlotsBehind(SemanticExpression.Local local)
        {
            switch (Resolve(local))
            {
                case SlotPointer slot:
                    yield return slot.Slot;
                    break;
                case PhiPointer phi:
                    foreach (var write in _writes[phi.Local])
                    {
                        if (Resolve(write.Value) is SlotPointer member)
                        {
                            yield return member.Slot;
                        }
                    }

                    break;
            }
        }

        /// <summary>
        /// φ 的每个定义点往后走到用处：途中写内存（存储、调用、memcpy）就不能把读提前到定义点。
        /// </summary>
        private bool PhiIsStable(int local)
        {
            var blocks = _method.Blocks.ToDictionary(block => block.Id);
            foreach (var (blockId, index, _) in _writes[local])
            {
                var pending = new Stack<(int Block, int Index)>();
                var seen = new HashSet<(int, int)>();
                pending.Push((blockId, index + 1));
                while (pending.Count > 0)
                {
                    var (current, position) = pending.Pop();
                    if (!seen.Add((current, position)) || !blocks.TryGetValue(current, out var block))
                    {
                        continue;
                    }

                    if (position >= block.Statements.Length)
                    {
                        foreach (var successor in SemanticReachability.StatementSuccessors(block))
                        {
                            pending.Push((successor, 0));
                        }

                        continue;
                    }

                    var statement = block.Statements[position];
                    var uses = SemanticExpressionWalk.All(statement)
                        .Any(expression => expression is SemanticExpression.Local { Id: var id } && id == local);
                    if (uses)
                    {
                        continue;
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var redefined } } && redefined == local)
                    {
                        continue;
                    }

                    if (WritesMemory(statement))
                    {
                        return false;
                    }

                    pending.Push((current, position + 1));
                }
            }

            return true;
        }

        private static bool WritesMemory(SemanticStatement statement) =>
            statement is SemanticStatement.StoreIntrinsic
            || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local }
            || SemanticExpressionWalk.All(statement).Any(expression =>
                expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                || expression is SemanticExpression.RuntimeIntrinsic intrinsic
                    && (intrinsic.Name.StartsWith("call.", StringComparison.Ordinal) || intrinsic.Name.StartsWith("store.", StringComparison.Ordinal)));

        private bool TryAllocation(SemanticExpression value, out SemanticExpression token, out bool boxBuffer)
        {
            token = null!;
            boxBuffer = false;
            if (value is not SemanticExpression.Binary { Operator: "-" or "sub" } subtract
                || AlignedAmount(subtract.Right) is not var (sized, extra)
                || !IsStackBase(subtract.Left, 0))
            {
                return false;
            }

            if (extra == 0)
            {
                token = sized;
                return true;
            }

            // Il2CppFakeBoxBuffer：对象头 + T。
            if (_layout.ObjectHeaderSize is { } header && extra == header)
            {
                token = sized;
                boxBuffer = true;
                return true;
            }

            return false;
        }

        /// <summary>局部是不是栈上地址（帧基址、或从它一路减出来的 alloca）。按局部记下：一串 alloca 一块接一块从上一块减出来，十几块的链按深度截断会够不到帧基址。</summary>
        private readonly Dictionary<int, bool> _stackBases = [];

        private RawPointer? UnmanagedRawPointer(SemanticExpression expression, Dictionary<int, SemanticExpression.Local> phis)
        {
            if (IsBoxedObject(expression, []))
            {
                return null;
            }

            foreach (var node in SemanticExpressionWalk.All(expression))
            {
                if (node is SemanticExpression.Local loc
                    && (_slots.ContainsKey(loc.Id) || _allocations.Contains(loc.Id) || phis.ContainsKey(loc.Id)))
                {
                    return null;
                }

                if (node is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" })
                {
                    return null;
                }
            }

            // 仅接受明确证成非托管裸指针的表达式：NativePointer / IntPtr / UIntPtr、
            // 或由动态栈子分配（IL localloc 菱形/选择）产生的栈指针；绝不把未定型的堆地址（如未声明类型的 arr + 32）误当裸指针。
            if (!IsProvenUnmanagedRawPointer(expression, []))
            {
                return null;
            }

            return new RawPointer(expression);
        }

        private bool IsProvenUnmanagedRawPointer(SemanticExpression expression, HashSet<int> visited)
        {
            var current = StripCasts(expression);
            if (current.Type is TypeConstraint.NativePointer
                or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } })
            {
                return true;
            }

            if (current is SemanticExpression.RuntimeIntrinsic { Name: "stackalloc" or "ptr.to_pointer" }
                || current is SemanticExpression.Call { Method.Name: "AsPointer" or "ToPointer" or "AddrOfPinnedObject" })
            {
                return true;
            }

            if (TryDisjointSubAllocationAmount(current, out _))
            {
                return true;
            }

            if (current is SemanticExpression.Local loc
                && !_slots.ContainsKey(loc.Id)
                && !_allocations.Contains(loc.Id)
                && visited.Add(loc.Id)
                && _writes.TryGetValue(loc.Id, out var writes)
                && writes.Count > 0)
            {
                var sawNonZero = false;
                foreach (var write in writes)
                {
                    if (SemanticConstants.TryInt64(write.Value, out var z) && z == 0)
                    {
                        continue;
                    }

                    if (!IsProvenUnmanagedRawPointer(write.Value, visited))
                    {
                        return false;
                    }

                    sawNonZero = true;
                }

                return sawNonZero;
            }

            return false;
        }

        private static SemanticExpression MakeUnsafeReadUnaligned(
            SemanticExpression address,
            TypeKey typeKey,
            TypeConstraint type,
            EvidenceSet evidence)
        {
            var rawVoidPtr = new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence);
            var ptrArg = address.Type is TypeConstraint.NativePointer
                ? address
                : new SemanticExpression.Unary("cast", address, rawVoidPtr, evidence);
            return new SemanticExpression.Call(
                new MethodKey(UnsafeTypeKey, "ReadUnaligned", GenericArity: 1, GenericArguments: [typeKey]),
                "Unsafe.ReadUnaligned",
                null,
                [ptrArg],
                CallDispatch.Direct,
                type,
                evidence,
                [rawVoidPtr])
            {
                GenericArgumentsProven = true
            };
        }

        private static SemanticStatement MakeUnsafeWriteUnaligned(
            SemanticExpression address,
            SemanticExpression value,
            TypeKey typeKey,
            TypeConstraint type,
            EvidenceSet evidence)
        {
            var rawVoidPtr = new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence);
            var ptrArg = address.Type is TypeConstraint.NativePointer
                ? address
                : new SemanticExpression.Unary("cast", address, rawVoidPtr, evidence);
            var voidType = new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "Void"), evidence);
            var call = new SemanticExpression.Call(
                new MethodKey(UnsafeTypeKey, "WriteUnaligned", GenericArity: 1, GenericArguments: [typeKey]),
                "Unsafe.WriteUnaligned",
                null,
                [ptrArg, value],
                CallDispatch.Direct,
                voidType,
                evidence,
                [rawVoidPtr, type])
            {
                GenericArgumentsProven = true
            };
            return new SemanticStatement.Expression(call, evidence);
        }

        private bool TryDisjointSubAllocationAmount(SemanticExpression expression, out SemanticExpression amount)
        {
            amount = null!;
            if (expression is SemanticExpression.Binary { Operator: "-" or "sub", Left: var left, Right: var right }
                && AlignedDynamicAmount(right, _definitions) is not null
                && IsStackBase(left, 0))
            {
                amount = right;
                return true;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [_, var whenTrue, var whenFalse] })
            {
                if (SemanticConstants.TryInt64(whenFalse, out var fz) && fz == 0 && TryDisjointSubAllocationAmount(whenTrue, out amount))
                {
                    return true;
                }

                if (SemanticConstants.TryInt64(whenTrue, out var tz) && tz == 0 && TryDisjointSubAllocationAmount(whenFalse, out amount))
                {
                    return true;
                }
            }

            return false;
        }

        private bool IsStackBase(SemanticExpression expression, int depth)
        {
            if (depth > 16)
            {
                return false;
            }

            if (FramePointerAddressFolding.IsFrameAddress(expression) || FramePointerAddressFolding.IsLostStackAllocation(expression))
            {
                return true;
            }

            switch (expression)
            {
                case SemanticExpression.Local local:
                    if (_stackBases.TryGetValue(local.Id, out var known))
                    {
                        return known;
                    }

                    // 先记成否：定义链回到自己（环）时不算。算出来再改写。
                    _stackBases[local.Id] = false;
                    return _stackBases[local.Id] = _definitions.TryGetValue(local.Id, out var definition) && IsStackBase(definition, 0);
                case SemanticExpression.Binary { Operator: "-" or "sub" or "+" or "add" } binary
                    when binary.Right is SemanticExpression.Constant:
                    return IsStackBase(binary.Left, depth + 1);
                case SemanticExpression.Binary { Operator: "-" or "sub" } dynamic
                    when AlignedAmount(dynamic.Right) is not null || AlignedDynamicAmount(dynamic.Right, _definitions) is not null:
                    return IsStackBase(dynamic.Left, depth + 1);
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback", Arguments.Length: >= 1 } writeback:
                    return IsStackBase(writeback.Arguments[0], depth + 1);
                default:
                    return false;
            }
        }

        /// <summary><c>((sizeof(T) + extra) + 15) &amp; ~15</c>：返回 T 的类型令牌和多出来的字节数。</summary>
        private (SemanticExpression Token, long Extra)? AlignedAmount(SemanticExpression expression)
        {
            if (Peel(expression, _definitions) is not SemanticExpression.Binary { Operator: "&" } mask)
            {
                return null;
            }

            var (bits, padded) = SemanticConstants.TryInt64(mask.Right, out var right)
                ? (right, mask.Left)
                : SemanticConstants.TryInt64(mask.Left, out var left)
                    ? (left, mask.Right)
                    : (0L, null);
            if (padded is null || (bits & 0xF) != 0 || bits == 0)
            {
                return null;
            }

            var constant = 0L;
            SemanticExpression? sized = null;
            foreach (var term in Terms(padded, 0))
            {
                if (SemanticConstants.TryInt64(term, out var value))
                {
                    constant += value;
                }
                else if (sized is null)
                {
                    sized = term;
                }
                else
                {
                    return null;
                }
            }

            return sized is not null && constant >= 15 && TryTypeOfSize(sized) is { } token
                ? (token, constant - 15)
                : null;
        }

        /// <summary>加法链拆成各项。局部的定义是加法才展开；别的项原样返回（数组、下标是那个局部本身，不是它的定义）。</summary>
        private IEnumerable<SemanticExpression> Terms(SemanticExpression expression, int depth)
        {
            // 指针加法 `ptr.add(32, arr)` 与整数加法同一个和（循环外提的 `arr + kIl2CppSizeOfArray` 定成数组引用时就是它）。
            var peeled = depth < 6 ? Peel(expression, _definitions) : expression;
            var (left, right) = peeled switch
            {
                SemanticExpression.Binary { Operator: "+" or "add" } add => (add.Left, add.Right),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } => (first, second),
                _ => (null, null)
            };
            if (depth < 6 && left is not null && right is not null)
            {
                foreach (var term in Terms(left, depth + 1))
                {
                    yield return term;
                }

                foreach (var term in Terms(right, depth + 1))
                {
                    yield return term;
                }

                yield break;
            }

            yield return expression;
        }

        /// <summary><c>klass-&gt;stack_slot_size</c>（<c>il2cpp_codegen_sizeof</c>）或已经收好的 <c>sizeof(T)</c>：返回 T 的类型令牌。</summary>
        private SemanticExpression? TryTypeOfSize(SemanticExpression expression)
        {
            var current = PeelThroughCasts(expression);
            return current switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: 2 } load
                    when SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                        && offset == _sizeOffset
                        && TryToken(load.Arguments[0]) is { } token => token,
                SemanticExpression.RuntimeIntrinsic { Name: "sizeof", Arguments.Length: 1 } size
                    when TryToken(size.Arguments[0]) is { } token => token,
                _ => null
            };
        }

        /// <summary>
        /// 分支形式的「往 T 形参传值」（cselect 形式见 <see cref="RewriteUse"/>）：<c>tbnz</c> 一臂 <c>x = src</c>，另一臂 <c>x = *src</c>。
        /// 两次赋值给的都是 src 指着的那个 T，x 就是这个值。
        /// </summary>
        private Pointer? BranchPassedValue(int local, HashSet<int>? visited = null)
        {
            if (!_writes.TryGetValue(local, out var writes) || writes.Count < 2)
            {
                return null;
            }

            // 引用类型那臂是 `x = *src`，值类型那臂是 `x = src`（或把 src 拷进一块 P 再 `x = P`）。
            // 同一个交值局部可能被多个 switch case / 调用点合用，也可能经出 SSA 的 φ 拷贝接收另一个同源的交值局部
            // （SyncList<T>.OnSerializeDelta 的 OP_ADD 经 x4#1646 汇进 x4#1659，再交给共用的 writer.Write(x4#1659)）：
            // 允许有多次 `x = *src`、多次 `x = src` 以及来自同源交值局部的拷贝。
            Pointer? derefPointer = null;
            Pointer? directPointer = null;
            Pointer? forwardedPointer = null;
            var referenceBlocks = new HashSet<int>();
            foreach (var (blockId, _, written) in writes)
            {
                if (written is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var dereferenced] })
                {
                    if (Resolve(dereferenced) is not { } resolvedDeref
                        || resolvedDeref is ReturnPointer or PhiPointer
                        || (derefPointer is not null && resolvedDeref != derefPointer))
                    {
                        return null;
                    }

                    derefPointer = resolvedDeref;
                    referenceBlocks.Add(blockId);
                    continue;
                }

                if (Resolve(written) is { } arm)
                {
                    if (arm is ReturnPointer or PhiPointer || (directPointer is not null && arm != directPointer))
                    {
                        return null;
                    }

                    directPointer = arm;
                    continue;
                }

                if (written is SemanticExpression.Local other)
                {
                    var seen = visited ?? [local];
                    if (seen.Add(other.Id)
                        && BranchPassedValue(other.Id, seen) is { } forwarded
                        && (forwardedPointer is null || forwarded == forwardedPointer))
                    {
                        forwardedPointer = forwarded;
                        continue;
                    }
                }

                return null;
            }

            if (derefPointer is null)
            {
                return UnboxedPassedValue(writes);
            }

            if (directPointer is null || (forwardedPointer is not null && forwardedPointer != derefPointer))
            {
                return null;
            }

            // 值类型那臂交的也可以是 V 拷出来的一块 P（`memcpy(P, V, sizeof(T))` 之后交 P；P 还可以在分叉之前就写进这个局部，引用类型那臂再覆盖）：
            // 交出去的仍是 V 那颗值（WhenAll<T1, T2> 成功路径的 `(GetResult(), GetResult())`）。
            return derefPointer == directPointer
                || (directPointer is SlotPointer && OnlyCopiedFrom(directPointer, derefPointer, local, referenceBlocks))
                    ? derefPointer
                    : null;
        }

        /// <summary>
        /// 内联的 <c>UnBox_Any(obj, T, 缓冲)</c> 交给 T 形参（Newtonsoft DictionaryWrapper.CopyTo 的
        /// <c>new KeyValuePair&lt;TKey, TValue&gt;((TKey)entry.Key, (TValue)entry.Value)</c>）：引用类型那臂的 <c>*UnBox_Any(…)</c> 已按隐式拆箱收成
        /// <c>(T)obj</c>，值类型那臂把拆出来的值拷进一块 P（<c>memcpy(P, obj, sizeof(T))</c>，数据指针按约定写成对象本身）再交 P。
        /// 两臂交的都是 obj 拆出来的那颗 T。P 只被这一次拷贝写过、源与引用臂转换的是同一颗对象时才认。
        /// </summary>
        private Pointer? UnboxedPassedValue(List<(int Block, int Index, SemanticExpression Value)> writes)
        {
            SemanticExpression? boxed = null;
            Pointer? pointer = null;
            foreach (var (_, _, written) in writes)
            {
                if (written is SemanticExpression.Unary { Operator: "cast", Operand: var converted }
                    && Unboxed(converted) is not null)
                {
                    if (boxed is not null && !SemanticDefinitions.StructurallyEqual(Peel(converted, _definitions), Peel(boxed, _definitions)))
                    {
                        return null;
                    }

                    boxed = converted;
                    continue;
                }

                if (Resolve(written) is not SlotPointer arm || (pointer is not null && arm != pointer))
                {
                    return null;
                }

                pointer = arm;
            }

            if (boxed is null || pointer is null)
            {
                return null;
            }

            var copies = 0;
            foreach (var statement in _method.Blocks.SelectMany(block => block.Statements))
            {
                if ((TryCopy(statement, "memcpy", out var call) || TryCopy(statement, "memmove", out call))
                    && Resolve(call.Arguments[0]) is { } destination
                    && destination == pointer)
                {
                    if (++copies > 1
                        || Unboxed(call.Arguments[1]) is null
                        || !SemanticDefinitions.StructurallyEqual(Peel(call.Arguments[1], _definitions), Peel(boxed, _definitions)))
                    {
                        return null;
                    }
                }
            }

            return copies == 1 ? Unboxed(boxed) : null;
        }

        /// <summary>
        /// <paramref name="copy"/> 那块只被一次 <c>memcpy(copy, source, …)</c> 写过（清零不算写进值）。拷贝的目的地也可以写成交值的那个局部本身：
        /// 它只有两次写，引用类型那臂之外它就是 copy（<c>x24 = P; memcpy(x24, V, size)</c>，或 P 在分叉之前就写进了它）。
        /// </summary>
        private bool OnlyCopiedFrom(Pointer copy, Pointer source, int passed, HashSet<int> referenceBlocks)
        {
            var found = false;
            foreach (var block in _method.Blocks)
            foreach (var statement in block.Statements)
            {
                if ((TryCopy(statement, "memcpy", out var call) || TryCopy(statement, "memmove", out call))
                    && (Resolve(call.Arguments[0]) is { } destination && destination == copy
                        || !referenceBlocks.Contains(block.Id) && call.Arguments[0] is SemanticExpression.Local { Id: var into } && into == passed))
                {
                    if (found || Resolve(call.Arguments[1]) is not { } from || from != source)
                    {
                        return false;
                    }

                    found = true;
                }
            }

            return found;
        }

        /// <summary>
        /// 这一臂只写一个按值传 T 的局部，给出那个局部：引用类型那臂是一句赋值（<c>L = *V</c>），
        /// 值类型那臂可以是一句赋值（<c>L = V</c>），也可以是往它拿着的那块里拷（<c>memcpy(L, V, sizeof(T))</c>，地址早先已经写进 L）。
        /// </summary>
        /// <summary>这一臂只往 T 形参交值（每句都是给交值的局部赋值、或值类型那臂把值拷进交出去的那块），以分支收尾：交了哪几个局部。</summary>
        private HashSet<int>? OnlyPassesValues(int blockId)
        {
            var block = _method.Blocks.FirstOrDefault(candidate => candidate.Id == blockId);
            if (block?.Statements is not [.. var passing, SemanticStatement.Branch] || passing.Length == 0)
            {
                return null;
            }

            var locals = new HashSet<int>();
            foreach (var only in passing)
            {
                var passed = only is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    ? target.Id
                    : (TryCopy(only, "memcpy", out var copy) || TryCopy(only, "memmove", out copy)) && PassingCopy(copy) is var (into, _)
                        ? into.Id
                        : (int?)null;
                if (passed is not { } local || BranchPassedValue(local) is null || !locals.Add(local))
                {
                    return null;
                }
            }

            return locals;
        }

        /// <summary>
        /// 值类型那臂「把 V 拷进交出去的那块」的那次拷贝：给出交值的局部和 V。目的地有两种写法——交值的局部本身（它此刻拿着那块的地址），
        /// 或那块自己的名字（地址早先写进交值的局部，这一处读只被那一次赋值到达、定名时换成了块名）。后一种要那块除了垫这一次再没有别的用处：
        /// 它的名字只出现在自己的定义、写进交值局部的赋值、清零和这次拷贝里。
        /// </summary>
        private (SemanticExpression.Local Passed, Pointer From)? PassingCopy(SemanticExpression.RuntimeIntrinsic copy)
        {
            if (copy.Arguments[0] is SemanticExpression.Local direct
                && BranchPassedValue(direct.Id) is { } from
                && Resolve(copy.Arguments[1]) is { } source
                && source == from)
            {
                return (direct, from);
            }

            if (copy.Arguments[0] is not SemanticExpression.Local { Id: var block }
                || !_slots.ContainsKey(block)
                || Resolve(copy.Arguments[1]) is not { } copied)
            {
                return null;
            }

            SemanticExpression.Local? passed = null;
            foreach (var statement in _method.Blocks.SelectMany(item => item.Statements))
            {
                if (!SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local { Id: var id } && id == block))
                {
                    continue;
                }

                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defined } } when defined == block:
                        continue;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local holder, Value: SemanticExpression.Local { Id: var held } }
                        when held == block && (passed is null || passed.Id == holder.Id):
                        passed = holder;
                        continue;
                    // alloca 链上紧挨在它下面的那一块从它的地址减出来：用的是地址，不是这块里的值。
                    case SemanticStatement.Assign { Value: SemanticExpression.Binary { Operator: "-" or "sub", Left: SemanticExpression.Local { Id: var above } } below }
                        when above == block && TryAllocation(below, out _, out _):
                        continue;
                }

                if ((TryCopy(statement, "memset", out var cleared) && cleared.Arguments[0] is SemanticExpression.Local { Id: var zeroed } && zeroed == block)
                    || ((TryCopy(statement, "memcpy", out var other) || TryCopy(statement, "memmove", out other)) && ReferenceEquals(other, copy)))
                {
                    continue;
                }

                return null;
            }

            return passed is not null && BranchPassedValue(passed.Id) is { } through && through == copied ? (passed, through) : null;
        }

        /// <summary>
        /// 这一臂只把几个对象引用（可以隔着转换）各交给一个局部就汇合：给出 局部 → 对象、汇合块。右边不读本臂赋值的那些局部，
        /// 几句的先后无关；同一个局部赋两次的不算。
        /// </summary>
        private (Dictionary<int, SemanticExpression> Converted, int Join)? OnlyConvertsObjects(int blockId)
        {
            if (_method.Blocks.FirstOrDefault(candidate => candidate.Id == blockId)?.Statements is not [.. var assigns, SemanticStatement.Branch { TargetBlock: var join }]
                || assigns.Length == 0)
            {
                return null;
            }

            var converted = new Dictionary<int, SemanticExpression>();
            foreach (var statement in assigns)
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                    || StripCasts(value) is not { Type: TypeConstraint.ManagedReference } source
                    || !converted.TryAdd(target.Id, source))
                {
                    return null;
                }
            }

            return converted.Values.Any(source => SemanticExpressionWalk.All(source).Any(node => node is SemanticExpression.Local local && converted.ContainsKey(local.Id)))
                ? null
                : (converted, Landing(join));
        }

        /// <summary>隔着只有一句跳转的跳板（φ 边上的空块）落到的块。</summary>
        private int Landing(int blockId)
        {
            for (var hop = 0; hop < _method.Blocks.Count; hop++)
            {
                if (_method.Blocks.FirstOrDefault(candidate => candidate.Id == blockId)?.Statements is not [SemanticStatement.Branch { TargetBlock: var next }])
                {
                    break;
                }

                blockId = next;
            }

            return blockId;
        }

        private SemanticExpression? TryToken(SemanticExpression expression) =>
            Peel(expression, _definitions) is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("metadata.type", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("typeof", StringComparison.Ordinal))
                ? intrinsic
                : null;

        /// <summary><c>(int32)load(klass, byval_arg 的类型字) &lt; 0</c>：T 是值类型（<c>&gt;= 0</c> 时反过来）。</summary>
        private bool IsValueTypeTest(SemanticExpression condition, out bool positive)
        {
            positive = false;
            // 分支形式（tbnz w8, #31）：`(word & 0x80000000) != 0`，同一个位。
            if (_layout.ClassValueTypeWordDisplacement is { } signWord
                && Peel(condition, _definitions) is SemanticExpression.Binary { Operator: "!=" or "==" } bit
                && SemanticConstants.TryInt64(bit.Right, out var none)
                && none == 0
                && Peel(bit.Left, _definitions) is SemanticExpression.Binary { Operator: "&" or "and" } masked
                && (SemanticConstants.TryInt64(masked.Right, out var mask) ? masked.Left : SemanticConstants.TryInt64(masked.Left, out mask) ? masked.Right : null) is { } tested
                && mask == 0x80000000L
                && PeelThroughCasts(tested) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 2 } bitLoad
                && SemanticConstants.TryInt64(bitLoad.Arguments[1], out var bitOffset)
                && bitOffset == signWord
                && TryToken(bitLoad.Arguments[0]) is not null)
            {
                positive = bit.Operator == "!=";
                return true;
            }

            if (_layout.ClassValueTypeWordDisplacement is not { } word
                || Peel(condition, _definitions) is not SemanticExpression.Binary { Operator: "<" or ">=" } compare
                || !SemanticConstants.TryInt64(compare.Right, out var zero)
                || zero != 0
                || PeelThroughCasts(compare.Left) is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments.Length: 2
                } load
                || !SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                || offset != word
                || TryToken(load.Arguments[0]) is null)
            {
                return false;
            }

            positive = compare.Operator == "<";
            return true;
        }

        /// <summary>
        /// T 形参的数据指针另一臂 <c>&amp;p</c>：引用类型的形参先溢出到帧上，再取那一格的地址（<c>stur x1, [sp, #-16]; sub x8, sp, #16</c>）。
        /// 那一格只被这个形参写过、地址也没交给过调用时，它就是这个形参。
        /// 落在入口栈上的形参（x0–x7 占满之后，<c>LightLambda.Run10</c> 的 arg7 起）本来就在那一格里：调用方按 AAPCS64 摆好，
        /// 本方法没写过它时，那一格的地址就是 <c>&amp;p</c>。
        /// </summary>
        private SemanticExpression.Parameter? SpilledParameter(SemanticExpression expression)
        {
            // 来源引擎先答：这个地址是帧上一格，那一格在整个方法里只被整格存过同一颗值、那颗值正是某个形参入口时的值
            // （成对存 `stp x2, x1, [x29, #-0x30]` 的一路、地址怎么算出来的都一样）。答不出再按写法认。
            if (Analysis.Origins.OriginScope.Current is { } facts
                && Analysis.Origins.OriginScope.CurrentTypes is { } types
                && Analysis.Origins.OriginScope.FormOf(expression) is { } address
                && facts.Classify(address) is { Kind: Analysis.Origins.AddressKind.Frame, Offset: var cell }
                && OriginSemanticFrame.For(facts, types, _method).OnlyValueStoredAt(cell, cell + 8) is { } stored
                && facts.FormOf(stored).TrySingleRoot(out var entry, out var moved)
                && moved == 0
                && entry.Kind == Analysis.Origins.OriginRootKind.Entry
                && Analysis.Origins.OriginScope.EntryExpression(entry.Value) is { } bound
                && SharedParameter(bound) is { } spilled)
            {
                return spilled;
            }

            var form = AddressForm.Of(expression, _definitions);
            if (!form.IsFrame || _frameEscapes.Value.Contains(form.Constant))
            {
                return null;
            }

            var stores = _frameStores.Value.Where(store => store.Offset < form.Constant + 8 && form.Constant < store.Offset + 8).ToList();
            if (stores.Count == 0)
            {
                return _stackParameters.TryGetValue(form.Constant, out var incoming) ? SharedParameter(incoming) : null;
            }

            return stores is [var only] && only.Offset == form.Constant ? SharedParameter(only.Value) : null;
        }

        private readonly record struct FrameStore(long Offset, SemanticExpression Value, int Block, int Index);

        /// <summary>这一格（8 字节）有读，或者地址交给了调用。</summary>
        private bool FrameCellIsRead(long offset)
        {
            if (_frameEscapes.Value.Any(escaped => escaped <= offset && offset < escaped + 8))
            {
                return true;
            }

            foreach (var node in _method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                if (node is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var address, .. var rest] }
                    && name.StartsWith("load.", StringComparison.Ordinal)
                    && AddressForm.Of(address, _definitions) is { IsFrame: true } form
                    && form.Constant + (rest is [var more, ..] && SemanticConstants.TryInt64(more, out var extra) ? extra : 0) is var start
                    && start < offset + 8
                    && offset < start + 16)
                {
                    return true;
                }
            }

            return false;
        }

        private List<FrameStore> CollectFrameStores()
        {
            var stores = new List<FrameStore>();
            foreach (var block in _method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (block.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                        && AsyncAwaitPlan.StoreDestinationIndex(store) is { } destination
                        && AddressForm.Of(store.Arguments[destination], _definitions) is { IsFrame: true } form)
                    {
                        // `stp x2, x1, [sp, #-32]` 一次写两格。
                        var offset = form.Constant + (destination + 1 < store.Arguments.Length && SemanticConstants.TryInt64(store.Arguments[destination + 1], out var known) ? known : 0);
                        for (var lane = 0; lane < destination; lane++)
                        {
                            stores.Add(new FrameStore(offset + lane * 8, store.Arguments[lane], block.Id, index));
                        }
                    }
                }
            }

            return stores;
        }

        /// <summary>帧地址交给了调用（可能被写）的位移。</summary>
        private HashSet<long> CollectFrameEscapes()
        {
            var escapes = new HashSet<long>();
            foreach (var node in _method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                var arguments = node switch
                {
                    SemanticExpression.Call call => call.Arguments,
                    SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: var parts } when name.StartsWith("call.", StringComparison.Ordinal) => parts,
                    _ => []
                };
                foreach (var argument in arguments)
                {
                    if (AddressForm.Of(argument, _definitions) is { IsFrame: true } form)
                    {
                        escapes.Add(form.Constant);
                    }
                }
            }

            return escapes;
        }

        /// <summary>
        /// 溢出的 T 形参格地址被折成 <c>param</c> 后，对它的 1 参读 <c>load.unknown(param)</c> 就是溢出的形参值本身
        /// （即值类型臂 <c>*(&amp;spill)</c> 对照引用类型臂 <c>&amp;spill</c>：<c>isValueType ? load.unknown(value) : value</c>）。
        /// </summary>
        private SemanticExpression.Parameter? DereferencedSharedParameter(SemanticExpression expression) =>
            Peel(expression, _definitions) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var target] }
                ? SharedParameter(target)
                : null;

        private SemanticExpression.Parameter? SharedParameter(SemanticExpression expression)
        {
            var current = expression;
            for (var depth = 0; depth < 8; depth++)
            {
                if (current is SemanticExpression.Parameter parameter)
                {
                    return SharedValueType(parameter.Type) is not null ? parameter : null;
                }

                if (current is not SemanticExpression.Local local || !_definitions.TryGetValue(local.Id, out var definition))
                {
                    return null;
                }

                current = definition;
            }

            return null;
        }

        /// <summary>
        /// <c>arr + kIl2CppSizeOfArray + i * arr-&gt;klass-&gt;element_size</c>（项的先后、乘法两边的次序都不定），
        /// 返回数组和下标。元素宽必须读自同一个数组的 klass，否则不是这个数组的元素。
        /// </summary>
        private (SemanticExpression Array, SemanticExpression Index)? TryElement(SemanticExpression expression)
        {
            if (_layout.ClassElementSizeDisplacement is not { } elementSize)
            {
                return null;
            }

            var constant = 0L;
            var others = new List<SemanticExpression>();
            foreach (var term in Terms(expression, 0))
            {
                if (SemanticConstants.TryInt64(term, out var value))
                {
                    constant += value;
                }
                else
                {
                    others.Add(term);
                }
            }

            // 下标 0 的元素：`0 * element_size` 被编译器消掉，只剩 `arr + kIl2CppSizeOfArray`（bd StructExtensions.Next<T> 的
            // `return (Arr.Length == j) ? Arr[0] : Arr[j]`，Arr[0] 那一臂的 memcpy 源认不出，整个槽放弃）。没有乘法那一项替它证明
            // 是数组，就看它的类型 / 赋给它的局部声明成的类型是不是一维数组。
            if (constant == ManagedArrayType.VectorOffset && others.Count == 1 && IsVectorArray(others[0]))
            {
                return (others[0], new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, expression.Evidence), expression.Evidence));
            }

            if (constant != ManagedArrayType.VectorOffset || others.Count != 2)
            {
                return null;
            }

            for (var side = 0; side < 2; side++)
            {
                var array = others[side];
                if (Peel(others[1 - side], _definitions) is not SemanticExpression.Binary { Operator: "*" or "mul" } product)
                {
                    continue;
                }

                if (IsElementSizeOf(product.Right, array, elementSize))
                {
                    return (array, StripExtension(product.Left));
                }

                if (IsElementSizeOf(product.Left, array, elementSize))
                {
                    return (array, StripExtension(product.Right));
                }
            }

            return null;
        }

        private HashSet<int>? _vectorArrayLocals;

        /// <summary>一维数组：值自己的类型，或它（局部）在哪次赋值里被声明成的类型。</summary>
        private bool IsVectorArray(SemanticExpression value)
        {
            var peeled = Peel(value, _definitions);
            if (ManagedArrayType.RankOf(peeled.Type) == 1 || ManagedArrayType.RankOf(value.Type) == 1)
            {
                return true;
            }

            if (value is not SemanticExpression.Local local)
            {
                return false;
            }

            _vectorArrayLocals ??= [.. _method.Blocks
                .SelectMany(block => block.Statements)
                .OfType<SemanticStatement.Assign>()
                .Select(assign => assign.Target)
                .OfType<SemanticExpression.Local>()
                .Where(target => ManagedArrayType.RankOf(target.Type) == 1)
                .Select(target => target.Id)];
            return _vectorArrayLocals.Contains(local.Id);
        }

        private bool IsElementSizeOf(SemanticExpression size, SemanticExpression array, long elementSize) =>
            PeelThroughCasts(size) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: 2 } load
            && SemanticConstants.TryInt64(load.Arguments[1], out var offset)
            && offset == elementSize
            && Peel(load.Arguments[0], _definitions) is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } klass
            && (klass.Arguments.Length == 1
                || klass.Arguments.Length == 2 && SemanticConstants.TryInt64(klass.Arguments[1], out var zero) && zero == 0)
            && SameValue(klass.Arguments[0], array);

        private SemanticExpression PeelThroughCasts(SemanticExpression expression)
        {
            var current = expression;
            for (var depth = 0; depth < 8; depth++)
            {
                var next = StripCasts(Peel(current, _definitions));
                if (ReferenceEquals(next, current))
                {
                    return current;
                }

                current = next;
            }

            return current;
        }

        private bool SameValue(SemanticExpression left, SemanticExpression right) =>
            SemanticDump.Expression(Peel(left, _definitions)) == SemanticDump.Expression(Peel(right, _definitions));

        private static SemanticExpression StripExtension(SemanticExpression expression) =>
            expression is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" } extension
                ? extension.Operand
                : expression;

        private static SemanticExpression StripCasts(SemanticExpression expression)
        {
            var current = expression;
            while (current is SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" or "cast"
                } unary)
            {
                current = unary.Operand;
            }

            return current;
        }

        private SemanticExpression.Call? StructureReturnCall(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: not null } call } => call,
                // 别的趟给结果配了个没人读的临时（`t = task.GetAwaiter()`）：值其实写进了 sret 指着的那块。
                SemanticStatement.Assign { Target: SemanticExpression.Local temporary, Value: SemanticExpression.Call { StructureReturn: not null } call }
                    when _reads.GetValueOrDefault(temporary.Id) == 0 => call,
                _ => null
            };

        private bool TryCopy(SemanticStatement statement, string kind, out SemanticExpression.RuntimeIntrinsic call)
        {
            call = null!;
            var value = statement switch
            {
                SemanticStatement.Expression { Value: var expression } => expression,
                SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned }
                    when _reads.GetValueOrDefault(target.Id) == 0 => assigned,
                SemanticStatement.Return { Value: { } returned } => returned,
                _ => null
            };
            if (value is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 3 } intrinsic
                || intrinsic.Name != "call." + kind && intrinsic.Name != kind)
            {
                return false;
            }

            // return memcpy/memset(…) 只在写的是 il2cppRetVal 时才是 return 本身。
            if (statement is SemanticStatement.Return
                && intrinsic.Arguments[0] is not SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" })
            {
                return false;
            }

            call = intrinsic;
            return true;
        }
    }

    private static TypeConstraint TokenType(SemanticExpression token) =>
        token.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
            ? token.Type
            : new TypeConstraint.Unknown(token.Evidence);

    private static bool SameToken(SemanticExpression left, SemanticExpression right) =>
        SemanticDump.Expression(left) == SemanticDump.Expression(right);

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var value) && value == 0;

    /// <summary>T 本身（类型形参，或 Il2Cpp 给完整共享实例起的占位类型）。</summary>
    private static TypeConstraint? SharedValueType(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } when IsShared(key) => type,
            TypeConstraint.ManagedValue { Type: { } key } when IsShared(key) => type,
            _ => null
        };

    private static bool IsBareTypeParameter(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: var value } && SharedGenericUseFolding.IsTypeParameter(value)
        || type is TypeConstraint.ManagedReference { Type: { } reference } && SharedGenericUseFolding.IsTypeParameter(reference);

    private static bool IsUnconstrainedSharedTypeParameter(TypeConstraint type, IStaticFieldLookup? layout, TypeKey context) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: var value } when SharedGenericUseFolding.IsTypeParameter(value) =>
                FullySharedGenericAbi.LayoutVariesWithShared(value, layout as IInstanceFieldLookup, context),
            TypeConstraint.ManagedReference { Type: { } reference } when SharedGenericUseFolding.IsTypeParameter(reference) =>
                FullySharedGenericAbi.LayoutVariesWithShared(reference, layout as IInstanceFieldLookup, context),
            _ => false
        };

    private static bool IsShared(TypeKey key) =>
        SharedGenericUseFolding.IsTypeParameter(key)
        || !key.IsConstructed && FullySharedGenericAbi.ContainsMarker(key.Name);

    /// <summary>值类型的布局随 T 变（<c>ValueTuple&lt;UniTask&lt;T1&gt;, …&gt;</c>）：完全共享里它和 struct 占位一样按数据指针传。</summary>
    private static bool DependsOnShared(TypeConstraint type, IStaticFieldLookup? layout, TypeKey context) =>
        type is TypeConstraint.ManagedValue { Type: { } key }
        && !key.Arguments.IsDefaultOrEmpty
        && FullySharedGenericAbi.LayoutVariesWithShared(key, layout as IInstanceFieldLookup, context);

    private static bool IsStructMarker(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: { } value } => value,
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            _ => (TypeKey?)null
        } is { } key
        && key.Name.Contains(FullySharedGenericAbi.StructTypeName, StringComparison.Ordinal);

    private static SemanticExpression Peel(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current;
        }

        return current;
    }

    private static (SemanticExpression Token, long Extra)? AlignedDynamicAmount(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (Peel(expression, definitions) is not SemanticExpression.Binary { Operator: "&" } mask)
        {
            return null;
        }

        var (bits, padded) = SemanticConstants.TryInt64(mask.Right, out var right)
            ? (right, mask.Left)
            : SemanticConstants.TryInt64(mask.Left, out var left)
                ? (left, mask.Right)
                : (0L, null);
        if (padded is null || (bits & 0xF) != 0 || bits == 0)
        {
            return null;
        }

        var current = Peel(padded, definitions);
        return current is SemanticExpression.Binary { Operator: "+" or "add" } add
            && (SemanticConstants.TryInt64(add.Right, out _) ^ SemanticConstants.TryInt64(add.Left, out _))
            ? (current, 0)
            : null;
    }
}
