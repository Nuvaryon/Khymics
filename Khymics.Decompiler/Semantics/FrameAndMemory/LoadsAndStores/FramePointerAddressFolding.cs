using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record FramePointerAddressFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「类型是 float、却拿来当指针」的栈帧基址收成真正的 <c>sp</c>。
///
/// AAPCS64 里首个 float 形参在 <c>s0</c>，栈指针是 <c>sp</c>。lifting / SSA 合流偶发
/// 会把 <c>stp qzr, qzr, [sp, #N]</c> 的基址写成那个 float 形参。随后
/// <c>sincosf(&amp;sp+8, &amp;sp+12, angle)</c> 也对不上栈上的 load，源码里的
/// <c>MathF.Sin/Cos</c> 就接不到赋值。
///
/// 只改地址位置：store / load / ptr.add / 带整数位移的指针算术。形参自己当 float
/// 用（<c>_cachedStep = step</c>、<c>speed * step</c>）不动。
/// </summary>
public static class FramePointerAddressFolding
{
    private const string LiveInPrefix = "未绑定的 SSA live-in ";

    /// <summary>IL2CPP_TRACE_FLOATFRAME=1：每次把地址位置上的 float 值换成帧指针都打一行（这条规则只凭类型形状，要逐条核对）。</summary>
    private static readonly bool TraceFloatFrame = Environment.GetEnvironmentVariable("IL2CPP_TRACE_FLOATFRAME") == "1";

    public static FramePointerAddressFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var abi = TargetAbiDescriptor.For(method.Abi);
        if (FindFramePointer(method, abi) is not { } frame)
        {
            return new FramePointerAddressFoldingResult(method, 0);
        }

        var traceMethod = TraceFloatFrame ? method.Method.ToString() : null;
        // 清栈的 stp qzr 没有读者；strb wzr, [sp, #off] 再把 sp+off 传去装箱，
        // 那个 0 就是 false。只删没有对应读或取址的零写入。
        var derivedFrameOffsets = CollectDerivedFrameOffsets(method, frame);
        var derivedFrameOffsetSets = CollectDerivedFrameOffsetSets(method, frame, derivedFrameOffsets);
        var observed = ObservedFrameOffsets(method, frame, derivedFrameOffsets, derivedFrameOffsetSets);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(statement, frame, traceMethod, abi, ref folded);
                if (IsUnreadZeroStore(next, frame, derivedFrameOffsets, derivedFrameOffsetSets, observed))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new FramePointerAddressFoldingResult(method, 0)
            : new FramePointerAddressFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticExpression? FindFramePointer(SemanticMethod method, TargetAbiDescriptor abi)
    {
        SemanticExpression.Local? named = null;
        SemanticExpression.Local? derived = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (abi.IsStackPointerRegister(local.PreferredName))
            {
                named = local;
            }

            if (IsFrameDerivation(assign.Value))
            {
                derived ??= local;
            }
        }

        return named ?? derived;
    }

    /// <summary>
    /// live-in <c>sp</c> 丢失后，帧分配会变成 <c>placeholder - N</c>（N 按 16 字节对齐）。
    /// 寄存器名经常已经不是 <c>sp</c>，只剩「未绑定 live-in / default / 0」减一个栈尺寸。
    /// 仍然是 <c>sub sp, sp, #N</c>，不是普通整数减法。
    /// </summary>
    public static bool IsLostStackAllocation(SemanticExpression expression) =>
        TryLostStackPointer(expression, out _);

    /// <summary>
    /// 丢失的入口 <c>sp</c> 开槽结果相对原 sp 的位移。
    /// <c>default - N</c>、<c>0 - N</c>、<c>store_writeback(default, -N)</c>
    /// 都是 <c>sub sp, sp, #N</c> / <c>str xzr, [sp, #-N]!</c>，不是普通整数运算。
    /// </summary>
    public static bool TryLostStackPointer(SemanticExpression expression, out long offset)
    {
        offset = 0;
        if (expression is SemanticExpression.Binary { Operator: "-" } binary
            && SemanticConstants.TryInt64(binary.Right, out var size)
            && IsAlignedStackSize(size))
        {
            if (IsZeroLikeBase(binary.Left) || IsStackPointerLiveIn(binary.Left))
            {
                offset = -size;
                return true;
            }

            // 连着两次开槽：`(default - 160) - 736` 是 `sub sp, sp, #160` 之后再
            // `sub sp, sp, #736` —— 还是同一个帧上的地址。链**必须**根在零值上
            // （`IsZeroLikeBase` 只在链根判），所以不像普通减法那样有误判风险。
            if (TryLostStackPointer(binary.Left, out var inner))
            {
                offset = inner - size;
                return true;
            }
        }

        // `str xzr, [sp, #-N]!` / `stp …, [sp, #-N]!`：结果是新的 sp。
        // 第一实参是清零/占位时才是开槽，不是往对象上写回。
        if (TryWriteback(expression, out var stored, out var displacement)
            && displacement < 0
            && IsAlignedStackSize(-displacement)
            && IsZeroLikeBase(stored))
        {
            offset = displacement;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 一次开槽（<c>sub sp, sp, #N</c> / <c>[sp, #-N]!</c>）的结果相对入口 sp 的位移。开帧常分两步
    /// （<c>stp x29, x30, [sp, #-0x60]!</c> 之后 <c>sub sp, sp, #0x1d0</c>），后一步的基址是前一步定义的局部：
    /// 沿 <paramref name="definitions"/> 的定义链算到入口 sp，不止认内联在一颗表达式里的链。
    /// </summary>
    public static long? StackAllocationOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth = 0)
    {
        if (TryLostStackPointer(expression, out var direct))
        {
            return direct;
        }

        if (depth >= 8)
        {
            return null;
        }

        if (expression is SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Local below } binary
            && SemanticConstants.TryInt64(binary.Right, out var size)
            && IsAlignedStackSize(size)
            && definitions.TryGetValue(below.Id, out var previous)
            && StackAllocationOffset(previous, definitions, depth + 1) is { } origin)
        {
            return origin - size;
        }

        return TryWriteback(expression, out var stored, out var displacement)
            && displacement < 0
            && IsAlignedStackSize(-displacement)
            && stored is SemanticExpression.Local based
            && definitions.TryGetValue(based.Id, out var basis)
            && StackAllocationOffset(basis, definitions, depth + 1) is { } root
                ? root + displacement
                : null;
    }

    /// <summary>
    /// 方法体的 sp（相对入口 sp）：最低的那次开槽。il2cpp 的方法序言之后不再挪 sp，帧里的调用（<c>bl</c> / <c>blr</c>）
    /// 都在它上面发出，出参区从它起。没有开槽时为空。
    /// </summary>
    public static long? BodyStackPointer(IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        long? lowest = null;
        foreach (var definition in definitions.Values)
        {
            if (!IsSyntheticInlinedSubFrame(definition, definitions, 0)
                && StackAllocationOffset(definition, definitions) is { } offset
                && (lowest is null || offset < lowest))
            {
                lowest = offset;
            }
        }

        return lowest;
    }

    private static bool IsSyntheticInlinedSubFrame(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (expression.Evidence.Items.Any(item => item.RuleId == "inline.subframe"))
        {
            return true;
        }

        if (depth >= 8)
        {
            return false;
        }

        return expression switch
        {
            SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined) =>
                IsSyntheticInlinedSubFrame(defined, definitions, depth + 1),
            SemanticExpression.Binary { Operator: "-" or "+" } binary =>
                IsSyntheticInlinedSubFrame(binary.Left, definitions, depth + 1)
                || IsSyntheticInlinedSubFrame(binary.Right, definitions, depth + 1),
            _ => TryWriteback(expression, out var stored, out _)
                && IsSyntheticInlinedSubFrame(stored, definitions, depth + 1)
        };
    }

    /// <summary>
    /// 相对丢失入口 <c>sp</c> 的位移：开槽本身，或再加/减常量、再一次 writeback。
    /// 装箱第二实参 <c>num+12</c> 和 <c>store(v, writeback(default,-N), 12)</c>
    /// 对不上同一个局部编号时，靠这个位移对齐。
    /// </summary>
    internal static bool TryOffsetFromLostFrame(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? assignments,
        out long offset) =>
        TryOffsetFromLostFrame(expression, assignments, [], out offset);

    private static bool TryOffsetFromLostFrame(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? assignments,
        HashSet<int> visited,
        out long offset)
    {
        offset = 0;
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is not SemanticExpression.Local local
                || assignments is null
                || !assignments.TryGetValue(local.Id, out var definition))
            {
                break;
            }

            // writeback / ptr.add 经常把同一号局部写回自己：v = [v, #-N]!
            // 每次递归都会再剥一遍定义，深度上限挡不住环。
            if (!visited.Add(local.Id))
            {
                return false;
            }

            current = definition;
        }

        if (TryLostStackPointer(current, out offset))
        {
            return true;
        }

        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } add:
                if (SemanticConstants.TryInt64(add.Right, out var addend)
                    && TryOffsetFromLostFrame(add.Left, assignments, visited, out offset))
                {
                    offset += addend;
                    return true;
                }

                if (SemanticConstants.TryInt64(add.Left, out addend)
                    && TryOffsetFromLostFrame(add.Right, assignments, visited, out offset))
                {
                    offset += addend;
                    return true;
                }

                return false;
            case SemanticExpression.Binary { Operator: "-" or "sub" } subtract
                when SemanticConstants.TryInt64(subtract.Right, out var subtrahend)
                    && TryOffsetFromLostFrame(subtract.Left, assignments, visited, out offset):
                offset -= subtrahend;
                return true;
            case SemanticExpression.Binary { Operator: "|" } orred:
                if (SemanticConstants.TryInt64(orred.Right, out var rightBits)
                    && rightBits is > 0 and < 16
                    && TryOffsetFromLostFrame(orred.Left, assignments, visited, out var leftAligned)
                    && (leftAligned & rightBits) == 0)
                {
                    offset = leftAligned + rightBits;
                    return true;
                }

                if (SemanticConstants.TryInt64(orred.Left, out var leftBits)
                    && leftBits is > 0 and < 16
                    && TryOffsetFromLostFrame(orred.Right, assignments, visited, out var rightAligned)
                    && (rightAligned & leftBits) == 0)
                {
                    offset = rightAligned + leftBits;
                    return true;
                }

                return false;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: 2
            } added:
                if (SemanticConstants.TryInt64(added.Arguments[1], out var delta)
                    && TryOffsetFromLostFrame(added.Arguments[0], assignments, visited, out offset))
                {
                    offset += delta;
                    return true;
                }

                if (SemanticConstants.TryInt64(added.Arguments[0], out delta)
                    && TryOffsetFromLostFrame(added.Arguments[1], assignments, visited, out offset))
                {
                    offset += delta;
                    return true;
                }

                return false;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.subtract" or "arm64.sub",
                Arguments.Length: 2
            } subtracted
                when SemanticConstants.TryInt64(subtracted.Arguments[1], out var minus)
                    && TryOffsetFromLostFrame(subtracted.Arguments[0], assignments, visited, out offset):
                offset -= minus;
                return true;
            default:
                if (!TryWriteback(current, out var stored, out var displacement))
                {
                    return false;
                }

                if (TryOffsetFromLostFrame(stored, assignments, visited, out offset))
                {
                    offset += displacement;
                    return true;
                }

                if (IsZeroLikeBase(stored)
                    && displacement < 0
                    && IsAlignedStackSize(-displacement))
                {
                    offset = displacement;
                    return true;
                }

                return false;
        }
    }

    private static bool IsAlignedStackSize(long size) =>
        size >= 16 && size % 16 == 0 && size <= 1 << 20;

    private static bool TryWriteback(
        SemanticExpression expression,
        out SemanticExpression stored,
        out long displacement)
    {
        stored = null!;
        displacement = 0;
        ImmutableArray<SemanticExpression> arguments = default;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.store_writeback",
                Arguments: { Length: >= 2 } intrinsicArgs
            })
        {
            arguments = intrinsicArgs;
        }
        else if (expression is SemanticExpression.Call
            {
                DisplayName: "arm64.store_writeback",
                Arguments: { Length: >= 2 } callArgs
            })
        {
            arguments = callArgs;
        }
        else
        {
            return false;
        }

        stored = arguments[0];
        return SemanticConstants.TryInt64(arguments[1], out displacement);
    }

    /// <summary>
    /// 表达式是不是从 <c>sp</c> 长出来的帧地址。AAPCS64 的 sret 把结果槽放进
    /// <c>x8</c>，调用点上那一枚就是 <c>add x8, sp, #imm</c>。
    /// </summary>
    internal static bool IsFrameAddress(SemanticExpression expression) =>
        IsFrameDerivation(expression);

    internal static bool IsZeroLikeBase(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var zero) && zero == 0
        || expression is SemanticExpression.Unknown unknown
            && (unknown.Reason.StartsWith("调用破坏了 caller-saved", StringComparison.Ordinal)
                || unknown.Reason.StartsWith("未绑定的 SSA live-in ", StringComparison.Ordinal))
        || expression is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" };

    private static bool IsFrameDerivation(SemanticExpression expression) =>
        IsLostStackAllocation(expression)
        || expression switch
        {
            SemanticExpression.Unknown unknown => IsStackPointerLiveIn(unknown.Reason),
            SemanticExpression.Binary { Operator: "+" or "-" } binary =>
                (IsFrameDerivation(binary.Left) && binary.Right is SemanticExpression.Constant)
                || (IsFrameDerivation(binary.Right) && binary.Left is SemanticExpression.Constant),
            SemanticExpression.RuntimeIntrinsic intrinsic
                when intrinsic.Name is "arm64.add" or "arm64.sub" or "ptr.add" or "ptr.subtract" =>
                intrinsic.Arguments.Any(IsFrameDerivation),
            _ => false
        };

    internal static bool IsStackPointerLiveIn(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown unknown && IsStackPointerLiveIn(unknown.Reason);

    private static bool IsStackPointerLiveIn(string reason)
    {
        if (!reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        var rest = reason.AsSpan(LiveInPrefix.Length);
        var hash = rest.IndexOf('#');
        var register = hash >= 0 ? rest[..hash] : rest;
        return register.SequenceEqual("sp") || register.SequenceEqual("wsp");
    }

    /// <summary>
    /// 序言里 <c>stp qzr, qzr, [sp, #N]</c> 清栈，不是 C# 赋值。
    /// 同一位移上还有 load，或者有人算出 <c>sp+N</c> 拿去调用（装箱的字节槽），
    /// 这次 0 就是程序数据，必须留下。
    /// </summary>
    private static bool IsUnreadZeroStore(
        SemanticStatement statement,
        SemanticExpression frame,
        IReadOnlyDictionary<int, long> derivedFrameOffsets,
        IReadOnlyDictionary<int, HashSet<long>> derivedFrameOffsetSets,
        IReadOnlySet<long> observed)
    {
        if (!IsZeroStoreToFrame(statement, frame, derivedFrameOffsets, derivedFrameOffsetSets)
            || statement is not SemanticStatement.StoreIntrinsic store
            || !TryFrameStoreOffsets(store, frame, derivedFrameOffsets, derivedFrameOffsetSets, out var offsets))
        {
            return false;
        }

        // 未知宽度的写绝不退化为 1 字节，保守按 store.compound=32B / store.unknown=16B 核对观测覆盖。
        var width = FrameByteIntervals.ConservativeStoreWidth(store);
        foreach (var offset in offsets)
        {
            for (var at = offset; at < offset + width; at++)
            {
                if (observed.Contains(at))
                {
                    return false;
                }
            }
        }

        return offsets.Count > 0;
    }

    /// <summary>
    /// 帧上被读过、或被取址的位移。零写入自己不算，否则清栈会把自己保下来。
    /// </summary>
    private static HashSet<long> ObservedFrameOffsets(
        SemanticMethod method,
        SemanticExpression frame,
        IReadOnlyDictionary<int, long> derivedFrameOffsets,
        IReadOnlyDictionary<int, HashSet<long>> derivedFrameOffsetSets)
    {
        // 记录所有派生帧基址局部（`p = frame + baseOff`、`p = ptr.add(baseOff, frame)` 等，最多沿单赋值链追 4 步）：
        // 若后续通过 `load.unknown(p, disp)` 读帧内存，实际读到的是 `baseOff + disp`，绝不能把该处的清零写当死写删掉。
        var offsets = new HashSet<long>();
        // 出参区保护：可能被调方读到的栈传实参（NSAA）偏移记作已观测，避免误删清零栈传实参。
        var defs = SemanticDefinitions.Collect(method);
        var outgoingReads = StackArgumentBinding.OutgoingReads(method, defs);
        if (outgoingReads.Count > 0)
        {
            var frameBaseSp0 = FramePointerAddressFolding.BodyStackPointer(defs);
            foreach (var (outStart, outEnd) in outgoingReads)
            {
                var relStart = frameBaseSp0 is { } sp0 ? outStart - sp0 : outStart;
                var relEnd = frameBaseSp0 is { } sp0End ? outEnd - sp0End : outEnd;
                for (var at = relStart; at < relEnd && at < relStart + 4096; at++)
                {
                    offsets.Add(at);
                }
            }
        }

        // 记录可能向高地址延伸的逃逸帧指针起点（如传给调用的 &struct / 多赋值帧地址 φ），
        // 供后面扩展至最大候选零写边界（不再截断在 1B 或 16B）。
        var escapedFloors = new List<long>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (IsZeroStoreToFrame(statement, frame, derivedFrameOffsets, derivedFrameOffsetSets))
            {
                continue;
            }

            // 对多赋值派生帧指针（如各臂分别为 `sp+48` / `sp+64` 的汇合局部）：定义它自身的语句（`x8 = sp + 48`）不算观测；
            // 只要该局部在任何非零写、读、调用或其它运算中被引用，就保守把其全部可能偏移标为逃逸起点。
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assignTarget }
                && derivedFrameOffsetSets.ContainsKey(assignTarget.Id))
            {
                continue;
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local usedLocal
                    && derivedFrameOffsetSets.TryGetValue(usedLocal.Id, out var possibleOffsets))
                {
                    escapedFloors.AddRange(possibleOffsets);
                }
            }

            CollectAddressOffsets(statement, frame, derivedFrameOffsets, offsets, escapedFloors);
        }

        if (escapedFloors.Count > 0)
        {
            // 按逃逸起点覆盖向上直至最高零写末端（保守上限 1024B 内覆盖大结构体初始化，不截断在 1B/16B）。
            var maxZeroEnd = 0L;
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (IsZeroStoreToFrame(statement, frame, derivedFrameOffsets, derivedFrameOffsetSets)
                    && statement is SemanticStatement.StoreIntrinsic zeroStore
                    && TryFrameStoreOffsets(zeroStore, frame, derivedFrameOffsets, derivedFrameOffsetSets, out var zeroOffsets))
                {
                    var zw = FrameByteIntervals.ConservativeStoreWidth(zeroStore);
                    foreach (var zo in zeroOffsets)
                    {
                        if (zo + zw > maxZeroEnd)
                        {
                            maxZeroEnd = zo + zw;
                        }
                    }
                }
            }

            foreach (var floor in escapedFloors)
            {
                var limit = Math.Max(floor + 64, Math.Min(maxZeroEnd, floor + 4096));
                for (var at = floor; at < limit; at++)
                {
                    offsets.Add(at);
                }
            }
        }

        return offsets;
    }

    /// <summary>
    /// 多赋值（φ 汇合）的纯帧地址局部：每条赋值右值都是 <c>frame + 常量偏移</c>（如 catch/finally 两臂汇合的
    /// <c>x8 = sp + 48</c> 与 <c>x8 = sp + 64</c> 后接死清零 <c>store.unknown(0L, x8)</c>）。
    /// 只要其中任意一条赋值不是常量帧偏移就整体放弃，保证保守安全。
    /// </summary>
    private static Dictionary<int, HashSet<long>> CollectDerivedFrameOffsetSets(
        SemanticMethod method,
        SemanticExpression frame,
        IReadOnlyDictionary<int, long> singleDerived)
    {
        var sets = new Dictionary<int, HashSet<long>>();
        var disqualified = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            if (singleDerived.ContainsKey(target.Id) || disqualified.Contains(target.Id))
            {
                continue;
            }

            if (TryOffsetFromFrame(value, frame, singleDerived, out var offset))
            {
                if (!sets.TryGetValue(target.Id, out var bucket))
                {
                    sets[target.Id] = bucket = [];
                }

                bucket.Add(offset);
            }
            else
            {
                disqualified.Add(target.Id);
                sets.Remove(target.Id);
            }
        }

        return sets;
    }

    private static Dictionary<int, long> CollectDerivedFrameOffsets(
        SemanticMethod method,
        SemanticExpression frame)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var result = new Dictionary<int, long>();
        for (var round = 0; round < 4; round++)
        {
            var added = false;
            foreach (var (id, value) in definitions)
            {
                if (result.ContainsKey(id))
                {
                    continue;
                }

                if (TryOffsetFromFrame(value, frame, result, out var offset))
                {
                    result[id] = offset;
                    added = true;
                }
            }

            if (!added)
            {
                break;
            }
        }

        return result;
    }

    private static bool TryOffsetFromFrame(
        SemanticExpression expression,
        SemanticExpression frame,
        IReadOnlyDictionary<int, long> derived,
        out long offset)
    {
        offset = 0;
        if (SameFrame(expression, frame))
        {
            return true;
        }

        if (expression is SemanticExpression.Local local && derived.TryGetValue(local.Id, out offset))
        {
            return true;
        }

        if (expression is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary)
        {
            if (TryOffsetFromFrame(binary.Left, frame, derived, out var leftBase)
                && SemanticConstants.TryInt64(binary.Right, out var rightDelta))
            {
                offset = binary.Operator is "-" or "sub" ? leftBase - rightDelta : leftBase + rightDelta;
                return true;
            }

            if (binary.Operator is "+" or "add"
                && TryOffsetFromFrame(binary.Right, frame, derived, out var rightBase)
                && SemanticConstants.TryInt64(binary.Left, out var leftDelta))
            {
                offset = rightBase + leftDelta;
                return true;
            }
        }

        if (expression is SemanticExpression.Binary { Operator: "|" } orred)
        {
            if (TryOffsetFromFrame(orred.Left, frame, derived, out var leftBase)
                && SemanticConstants.TryInt64(orred.Right, out var rightBits)
                && rightBits is > 0 and < 16
                && (leftBase & rightBits) == 0)
            {
                offset = leftBase + rightBits;
                return true;
            }

            if (TryOffsetFromFrame(orred.Right, frame, derived, out var rightBase)
                && SemanticConstants.TryInt64(orred.Left, out var leftBits)
                && leftBits is > 0 and < 16
                && (rightBase & leftBits) == 0)
            {
                offset = rightBase + leftBits;
                return true;
            }
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] })
        {
            if (TryOffsetFromFrame(first, frame, derived, out var firstBase)
                && SemanticConstants.TryInt64(second, out var secondDelta))
            {
                offset = firstBase + secondDelta;
                return true;
            }

            if (TryOffsetFromFrame(second, frame, derived, out var secondBase)
                && SemanticConstants.TryInt64(first, out var firstDelta))
            {
                offset = secondBase + firstDelta;
                return true;
            }
        }

        return false;
    }

    private static void CollectAddressOffsets(
        SemanticStatement statement,
        SemanticExpression frame,
        IReadOnlyDictionary<int, long> derivedFrameOffsets,
        ISet<long> offsets,
        List<long> escapedFloors)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                var escapesIntoMemory = assign.Target is not SemanticExpression.Local;
                if (escapesIntoMemory)
                {
                    CollectAddressOffsets(assign.Target, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: false);
                }

                CollectAddressOffsets(assign.Value, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: escapesIntoMemory);
                break;
            case SemanticStatement.Expression expression:
                CollectAddressOffsets(expression.Value, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: false);
                break;
            case SemanticStatement.Return { Value: { } value }:
                CollectAddressOffsets(value, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: false);
                break;
            case SemanticStatement.Throw thrown:
                CollectAddressOffsets(thrown.Value, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: false);
                break;
            case SemanticStatement.ConditionalBranch branch:
                CollectAddressOffsets(branch.Condition, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: false);
                break;
            case SemanticStatement.IndirectBranch indirect:
                CollectAddressOffsets(indirect.Target, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: false);
                break;
            case SemanticStatement.StoreIntrinsic store:
                var destIndex = DestinationIndex(store);
                for (var index = 0; index < store.Arguments.Length; index++)
                {
                    CollectAddressOffsets(store.Arguments[index], frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: index < destIndex);
                }

                break;
        }
    }

    private static void CollectAddressOffsets(
        SemanticExpression expression,
        SemanticExpression frame,
        IReadOnlyDictionary<int, long> derivedFrameOffsets,
        ISet<long> offsets,
        List<long> escapedFloors,
        bool insideEscapingCall)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary:
                if (SameFrame(binary.Left, frame)
                    && SemanticConstants.TryInt64(binary.Right, out var right))
                {
                    var off = binary.Operator is "-" or "sub" ? -right : right;
                    offsets.Add(off);
                    if (insideEscapingCall)
                    {
                        escapedFloors.Add(off);
                    }
                }
                else if ((binary.Operator is "+" or "add")
                    && SameFrame(binary.Right, frame)
                    && SemanticConstants.TryInt64(binary.Left, out var left))
                {
                    offsets.Add(left);
                    if (insideEscapingCall)
                    {
                        escapedFloors.Add(left);
                    }
                }

                CollectAddressOffsets(binary.Left, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall);
                CollectAddressOffsets(binary.Right, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall);
                break;
            case SemanticExpression.Local local when insideEscapingCall && derivedFrameOffsets.TryGetValue(local.Id, out var derivedOff):
                offsets.Add(derivedOff);
                escapedFloors.Add(derivedOff);
                break;
            case var self when SameFrame(self, frame):
                offsets.Add(0);
                if (insideEscapingCall)
                {
                    escapedFloors.Add(0);
                }
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                    && TryMemoryOffset(intrinsic.Arguments, frame, derivedFrameOffsets, out var loaded))
                {
                    // 宽读（ldp / ldr q）盖住的每个字节都算读过；load.compound 保守按 32B（覆盖 ldp q,q）。
                    var width = FrameByteIntervals.ConservativeLoadWidth(intrinsic);
                    for (var at = loaded; at < loaded + width; at++)
                    {
                        offsets.Add(at);
                    }
                }

                var escapingIntrinsic = intrinsic.Name.StartsWith("call.", StringComparison.Ordinal);
                if (intrinsic.StructureReturn is { } intrinsicSret)
                {
                    CollectAddressOffsets(intrinsicSret, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: true);
                }

                foreach (var argument in intrinsic.Arguments)
                {
                    CollectAddressOffsets(argument, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: insideEscapingCall || escapingIntrinsic);
                }

                break;
            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    CollectAddressOffsets(receiver, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: true);
                }

                if (call.StructureReturn is { } sret)
                {
                    CollectAddressOffsets(sret, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: true);
                }

                foreach (var argument in call.Arguments)
                {
                    CollectAddressOffsets(argument, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: true);
                }

                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    CollectAddressOffsets(argument, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: true);
                }

                break;
            case SemanticExpression.ArrayElement element:
                CollectAddressOffsets(element.Array, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall);
                CollectAddressOffsets(element.Index, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall);
                if (element.Second is { } second)
                {
                    CollectAddressOffsets(second, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall);
                }

                if (!element.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in element.ExtraIndices)
                    {
                        CollectAddressOffsets(extra, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall);
                    }
                }

                break;
            case SemanticExpression.Dereference deref:
                CollectAddressOffsets(deref.Pointer, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: true);
                break;
            case SemanticExpression.AddressOf addressOf:
                CollectAddressOffsets(addressOf.Target, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall: true);
                break;
            case SemanticExpression.Lambda lambda:
                foreach (var innerStmt in lambda.BodyStatements)
                {
                    CollectAddressOffsets(innerStmt, frame, derivedFrameOffsets, offsets, escapedFloors);
                }

                break;
            case SemanticExpression.Unary unary:
                CollectAddressOffsets(unary.Operand, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall);
                break;
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
                CollectAddressOffsets(fieldReceiver, frame, derivedFrameOffsets, offsets, escapedFloors, insideEscapingCall);
                break;
        }
    }

    private static bool TryMemoryOffset(
        ImmutableArray<SemanticExpression> arguments,
        SemanticExpression frame,
        IReadOnlyDictionary<int, long> derivedFrameOffsets,
        out long offset)
    {
        offset = 0;
        if (arguments.Length == 0 || !TryOffsetFromFrame(arguments[0], frame, derivedFrameOffsets, out var basis))
        {
            return false;
        }

        if (arguments.Length == 1)
        {
            offset = basis;
            return true;
        }

        if (arguments.Length >= 2 && SemanticConstants.TryInt64(arguments[1], out var displacement))
        {
            offset = basis + displacement;
            return true;
        }

        return false;
    }

    private static bool TryFrameStoreOffsets(
        SemanticStatement.StoreIntrinsic store,
        SemanticExpression frame,
        IReadOnlyDictionary<int, long> derivedFrameOffsets,
        IReadOnlyDictionary<int, HashSet<long>> derivedFrameOffsetSets,
        out List<long> offsets)
    {
        offsets = [];
        if (!TryStoreDestination(store, out var destination, out var displacementIndex))
        {
            return false;
        }

        long displacement = 0;
        if (displacementIndex >= 0 && !SemanticConstants.TryInt64(store.Arguments[displacementIndex], out displacement))
        {
            return false;
        }

        if (TryOffsetFromFrame(destination, frame, derivedFrameOffsets, out var basis))
        {
            offsets.Add(basis + displacement);
            return true;
        }

        if (destination is SemanticExpression.Local multiLocal
            && derivedFrameOffsetSets.TryGetValue(multiLocal.Id, out var multiBases)
            && multiBases.Count > 0)
        {
            foreach (var multiBase in multiBases)
            {
                offsets.Add(multiBase + displacement);
            }

            return true;
        }

        return false;
    }

    internal static bool TryStoreDestination(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression destination,
        out int displacementIndex)
    {
        destination = null!;
        displacementIndex = -1;
        if (store.Name == "store.compound" && store.Arguments.Length >= 4)
        {
            destination = store.Arguments[2];
            displacementIndex = 3;
            return true;
        }

        if (store.Name == "store.compound" && store.Arguments.Length == 3)
        {
            if (SemanticConstants.TryInt64(store.Arguments[2], out _))
            {
                destination = store.Arguments[1];
                displacementIndex = 2;
            }
            else
            {
                destination = store.Arguments[2];
                displacementIndex = -1;
            }

            return true;
        }

        if (store.Arguments.Length >= 2)
        {
            destination = store.Arguments[1];
            displacementIndex = store.Arguments.Length >= 3 ? 2 : -1;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 序言里 <c>stp qzr, qzr, [sp, #N]</c> / <c>str xzr, [sp + N]</c> 清栈，不是 C# 赋值。
    /// </summary>
    private static bool IsZeroStoreToFrame(
        SemanticStatement statement,
        SemanticExpression frame,
        IReadOnlyDictionary<int, long> derivedFrameOffsets,
        IReadOnlyDictionary<int, HashSet<long>> derivedFrameOffsetSets)
    {
        if (statement is not SemanticStatement.StoreIntrinsic store
            || store.Name is not ("store.compound" or "store.unknown")
            || store.Arguments.Length < 2)
        {
            return false;
        }

        SemanticExpression destination;
        int valueCount;
        if (store.Name == "store.compound" && store.Arguments.Length >= 4)
        {
            destination = store.Arguments[2];
            valueCount = 2;
        }
        else if (store.Name == "store.compound" && store.Arguments.Length == 3)
        {
            if (SemanticConstants.TryInt64(store.Arguments[2], out _))
            {
                destination = store.Arguments[1];
                valueCount = 1;
            }
            else
            {
                destination = store.Arguments[2];
                valueCount = 2;
            }
        }
        else
        {
            destination = store.Arguments[1];
            valueCount = 1;
        }

        for (var index = 0; index < valueCount; index++)
        {
            if (!IsZeroValue(store.Arguments[index]))
            {
                return false;
            }
        }

        return TryOffsetFromFrame(destination, frame, derivedFrameOffsets, out _)
            || (destination is SemanticExpression.Local multiLocal && derivedFrameOffsetSets.ContainsKey(multiLocal.Id));
    }

    private static bool IsZeroValue(SemanticExpression expression) =>
        expression is SemanticExpression.Constant
        {
            Value: 0 or 0L or 0UL or 0u or 0f or 0d or (int)0 or null
        };

    private static bool SameFrame(SemanticExpression expression, SemanticExpression frame) =>
        (expression, frame) switch
        {
            (SemanticExpression.Local left, SemanticExpression.Local right) =>
                left.Id == right.Id,
            (SemanticExpression.Parameter left, SemanticExpression.Parameter right) =>
                left.Index == right.Index,
            _ => false
        };

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        SemanticExpression frame,
        string? traceMethod,
        TargetAbiDescriptor abi,
        ref int folded) =>
        new FrameRewriter(frame, traceMethod, abi).RewriteStatement(statement, ref folded);

    private sealed class FrameRewriter(SemanticExpression frame, string? traceMethod, TargetAbiDescriptor abi)
    {
        public SemanticStatement RewriteStatement(SemanticStatement statement, ref int folded) =>
            statement switch
            {
                SemanticStatement.Assign assign => RewriteAssign(assign, ref folded),
                SemanticStatement.Expression expression => RewriteExpression(expression, ref folded),
                SemanticStatement.Return { Value: { } value } returned => RewriteReturn(returned, value, ref folded),
                SemanticStatement.Throw thrown => RewriteThrow(thrown, ref folded),
                SemanticStatement.ConditionalBranch branch => RewriteBranch(branch, ref folded),
                SemanticStatement.StoreIntrinsic store => RewriteStoreStatement(store, ref folded),
                _ => statement
            };

        private SemanticStatement RewriteAssign(SemanticStatement.Assign assign, ref int folded)
        {
            var target = Rewrite(assign.Target, address: false, ref folded);
            var value = Rewrite(assign.Value, address: false, ref folded);
            return ReferenceEquals(target, assign.Target) && ReferenceEquals(value, assign.Value)
                ? assign
                : assign with { Target = target, Value = value };
        }

        private SemanticStatement RewriteExpression(SemanticStatement.Expression expression, ref int folded)
        {
            var value = Rewrite(expression.Value, address: false, ref folded);
            return ReferenceEquals(value, expression.Value)
                ? expression
                : expression with { Value = value };
        }

        private SemanticStatement RewriteReturn(SemanticStatement.Return returned, SemanticExpression value, ref int folded)
        {
            var next = Rewrite(value, address: false, ref folded);
            return ReferenceEquals(next, value) ? returned : returned with { Value = next };
        }

        private SemanticStatement RewriteThrow(SemanticStatement.Throw thrown, ref int folded)
        {
            var value = Rewrite(thrown.Value, address: false, ref folded);
            return ReferenceEquals(value, thrown.Value) ? thrown : thrown with { Value = value };
        }

        private SemanticStatement RewriteBranch(SemanticStatement.ConditionalBranch branch, ref int folded)
        {
            var condition = Rewrite(branch.Condition, address: false, ref folded);
            return ReferenceEquals(condition, branch.Condition)
                ? branch
                : branch with { Condition = condition };
        }

        private SemanticStatement RewriteStoreStatement(SemanticStatement.StoreIntrinsic store, ref int folded)
        {
            var arguments = RewriteStore(store, ref folded);
            return arguments == store.Arguments ? store : store with { Arguments = arguments };
        }

        private ImmutableArray<SemanticExpression> RewriteStore(SemanticStatement.StoreIntrinsic store, ref int folded)
        {
            if (store.Arguments.IsDefaultOrEmpty)
            {
                return store.Arguments;
            }

            var destIndex = DestinationIndex(store);
            ImmutableArray<SemanticExpression>.Builder? builder = null;
            for (var index = 0; index < store.Arguments.Length; index++)
            {
                var next = Rewrite(store.Arguments[index], address: index == destIndex, ref folded);
                if (ReferenceEquals(next, store.Arguments[index]))
                {
                    continue;
                }

                builder ??= store.Arguments.ToBuilder();
                builder[index] = next;
            }

            return builder?.ToImmutable() ?? store.Arguments;
        }

        private SemanticExpression Rewrite(SemanticExpression expression, bool address, ref int folded)
        {
            if (address)
            {
                var pointer = RewritePointer(expression, ref folded);
                if (!ReferenceEquals(pointer, expression))
                {
                    return pointer;
                }
            }

            return expression switch
            {
                SemanticExpression.Call call => RewriteCall(call, ref folded),
                SemanticExpression.RuntimeIntrinsic intrinsic => RewriteIntrinsic(intrinsic, ref folded),
                SemanticExpression.NewObject created => RewriteNewObject(created, ref folded),
                SemanticExpression.Binary binary => RewriteBinary(binary, ref folded),
                SemanticExpression.Unary unary => RewriteUnary(unary, ref folded),
                SemanticExpression.Field field when field.Receiver is { } receiver => RewriteField(field, receiver, ref folded),
                SemanticExpression.ArrayElement element => RewriteElement(element, ref folded),
                _ => expression
            };
        }

        private SemanticExpression RewriteCall(SemanticExpression.Call call, ref int folded)
        {
            var receiver = call.Receiver is { } value ? Rewrite(value, address: false, ref folded) : null;
            var arguments = RewriteCallArguments(call, ref folded);
            return ReferenceEquals(receiver, call.Receiver) && arguments == call.Arguments
                ? call
                : call with { Receiver = receiver, Arguments = arguments };
        }

        private SemanticExpression RewriteNewObject(SemanticExpression.NewObject created, ref int folded)
        {
            var arguments = RewriteAll(created.Arguments, address: false, ref folded);
            return arguments == created.Arguments ? created : created with { Arguments = arguments };
        }

        private SemanticExpression RewriteBinary(SemanticExpression.Binary binary, ref int folded)
        {
            var left = Rewrite(binary.Left, address: false, ref folded);
            var right = Rewrite(binary.Right, address: false, ref folded);
            return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                ? binary
                : binary with { Left = left, Right = right };
        }

        private SemanticExpression RewriteUnary(SemanticExpression.Unary unary, ref int folded)
        {
            var operand = Rewrite(unary.Operand, address: false, ref folded);
            return ReferenceEquals(operand, unary.Operand)
                ? unary
                : unary with { Operand = operand };
        }

        private SemanticExpression RewriteField(SemanticExpression.Field field, SemanticExpression receiver, ref int folded)
        {
            var next = Rewrite(receiver, address: false, ref folded);
            return ReferenceEquals(next, receiver) ? field : field with { Receiver = next };
        }

        private SemanticExpression RewriteElement(SemanticExpression.ArrayElement element, ref int folded)
        {
            var array = Rewrite(element.Array, address: false, ref folded);
            var index = Rewrite(element.Index, address: false, ref folded);
            var second = element.Second is { } trailing ? Rewrite(trailing, address: false, ref folded) : null;
            return ReferenceEquals(array, element.Array) && ReferenceEquals(index, element.Index) && ReferenceEquals(second, element.Second)
                ? element
                : element with { Array = array, Index = index, Second = second };
        }

        private SemanticExpression RewriteIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic, ref int folded)
        {
            ImmutableArray<SemanticExpression> arguments;
            if (intrinsic.Name is "load.unknown" or "load.compound" && intrinsic.Arguments.Length >= 1)
            {
                arguments = RewriteLoad(intrinsic.Arguments, ref folded);
            }
            else if (intrinsic.Name is "load.compound_part")
            {
                arguments = RewriteAll(intrinsic.Arguments, address: false, ref folded);
            }
            else if (intrinsic.Name is "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub")
            {
                arguments = RewriteAll(intrinsic.Arguments, address: true, ref folded);
            }
            else if (intrinsic.Name is "call.unknown" or "call.indirect")
            {
                arguments = RewriteUnknownCallArgs(intrinsic.Arguments, ref folded);
            }
            else
            {
                arguments = RewriteAll(intrinsic.Arguments, address: false, ref folded);
            }

            var rewritten = arguments == intrinsic.Arguments ? intrinsic : intrinsic with { Arguments = arguments };
            var pointerBits = abi.PointerBits;
            if (TryLostStackPointer(rewritten, out var offset) && offset < 0)
            {
                folded++;
                return new SemanticExpression.Binary(
                    "-",
                    new SemanticExpression.RuntimeIntrinsic("Default", [], rewritten.Type, rewritten.Evidence),
                    new SemanticExpression.Constant(pointerBits <= 32 ? unchecked((uint)(-offset)) : (ulong)(-offset), new TypeConstraint.Integer(pointerBits, Signedness.Unsigned, rewritten.Evidence), rewritten.Evidence),
                    rewritten.Type,
                    rewritten.Evidence);
            }

            return rewritten;
        }

        private ImmutableArray<SemanticExpression> RewriteLoad(ImmutableArray<SemanticExpression> arguments, ref int folded)
        {
            ImmutableArray<SemanticExpression>.Builder? builder = null;
            var first = RewritePointer(arguments[0], ref folded);
            if (!ReferenceEquals(first, arguments[0]))
            {
                builder = arguments.ToBuilder();
                builder[0] = first;
            }

            for (var index = 1; index < arguments.Length; index++)
            {
                var next = Rewrite(arguments[index], address: false, ref folded);
                if (ReferenceEquals(next, arguments[index]))
                {
                    continue;
                }

                builder ??= arguments.ToBuilder();
                builder[index] = next;
            }

            return builder?.ToImmutable() ?? arguments;
        }

        private ImmutableArray<SemanticExpression> RewriteCallArguments(SemanticExpression.Call call, ref int folded)
        {
            if (call.Arguments.IsDefaultOrEmpty)
            {
                return call.Arguments;
            }

            var unknown = call.DisplayName is "call.unknown" or "call.indirect";
            return RewriteAll(call.Arguments, address: false, ref folded, pointerShaped: unknown);
        }

        private ImmutableArray<SemanticExpression> RewriteAll(
            ImmutableArray<SemanticExpression> arguments,
            bool address,
            ref int folded,
            bool pointerShaped = false)
        {
            if (arguments.IsDefaultOrEmpty)
            {
                return arguments;
            }

            ImmutableArray<SemanticExpression>.Builder? builder = null;
            for (var index = 0; index < arguments.Length; index++)
            {
                var current = arguments[index];
                var next = address || (pointerShaped && LooksLikeAddress(current))
                    ? RewritePointer(current, ref folded)
                    : Rewrite(current, address: false, ref folded);
                if (ReferenceEquals(next, current))
                {
                    continue;
                }

                builder ??= arguments.ToBuilder();
                builder[index] = next;
            }

            return builder?.ToImmutable() ?? arguments;
        }

        private ImmutableArray<SemanticExpression> RewriteUnknownCallArgs(ImmutableArray<SemanticExpression> arguments, ref int folded)
        {
            if (arguments.IsDefaultOrEmpty)
            {
                return arguments;
            }

            ImmutableArray<SemanticExpression>.Builder? builder = null;
            for (var index = 0; index < arguments.Length; index++)
            {
                var current = arguments[index];
                var next = LooksLikeAddress(current)
                    ? RewritePointer(current, ref folded)
                    : Rewrite(current, address: false, ref folded);
                if (ReferenceEquals(next, current))
                {
                    continue;
                }

                builder ??= arguments.ToBuilder();
                builder[index] = next;
            }

            return builder?.ToImmutable() ?? arguments;
        }

        private SemanticExpression RewritePointer(SemanticExpression expression, ref int folded)
        {
            if (IsFloatScalar(expression, abi))
            {
                folded++;
                if (traceMethod is not null)
                {
                    Console.Error.WriteLine($"[floatframe] {traceMethod} {SemanticDump.Expression(expression)} → {SemanticDump.Expression(frame)}");
                }

                return frame;
            }

            switch (expression)
            {
                case SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub" } binary:
                    var left = IsPointerSide(binary.Left, binary.Right)
                        ? RewritePointer(binary.Left, ref folded)
                        : Rewrite(binary.Left, address: false, ref folded);
                    var right = IsPointerSide(binary.Right, binary.Left)
                        ? RewritePointer(binary.Right, ref folded)
                        : Rewrite(binary.Right, address: false, ref folded);
                    return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                        ? binary
                        : binary with { Left = left, Right = right };
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub"
                } add:
                    return add with
                    {
                        Arguments = RewriteAll(add.Arguments, address: true, ref folded)
                    };
                default:
                    return expression;
            }
        }

        private bool LooksLikeAddress(SemanticExpression expression) =>
            expression switch
            {
                // 真正的浮点算式（如 float 类型的 s0 + 1 或 s0 + s1）绝不能误改写成 sp + 1；
                // 仅当结果本身不是浮点且存在整数常量位移时，才认作地址算术。
                SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub", Type: not TypeConstraint.Float } binary =>
                    (IsFloatScalar(binary.Left, abi) && SemanticConstants.TryInt64(binary.Right, out _))
                    || (IsFloatScalar(binary.Right, abi) && SemanticConstants.TryInt64(binary.Left, out _)),
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub"
                } => true,
                _ => false
            };

        private bool IsPointerSide(SemanticExpression side, SemanticExpression other) =>
            IsFloatScalar(side, abi)
            || SemanticConstants.TryInt64(other, out _);
    }

    private static int DestinationIndex(SemanticStatement.StoreIntrinsic store)
    {
        if (store.Name == "store.compound" && store.Arguments.Length >= 4)
        {
            return 2;
        }

        if (store.Name == "store.compound"
            && store.Arguments.Length == 3
            && !SemanticConstants.TryInt64(store.Arguments[2], out _))
        {
            return 2;
        }

        return 1;
    }

    /// <summary>
    /// 真正被误当成指针的是 32 位 <c>s</c> 寄存器（形参 <c>s0</c> 与 <c>sp</c> 合流）。
    /// 64/128 位是打包 SIMD 值（<c>ldr d</c> / <c>ldr q</c> 的 xy 对），
    /// <c>load.compound_part</c> 取的是 lane，不能收成帧指针。
    /// </summary>
    /// <remarks>帧变量（帧变量恢复建的无名槽局部）是那一格的值，不是帧基址：「槽 + 位移」读的是它自己的 lane。</remarks>
    /// <remarks>
    /// 只认形参和 SIMD 寄存器名的局部（<c>s0</c> / <c>v0</c>…）：前提是「float 形参所在的 s 寄存器与 sp 合流」。通用寄存器名的局部（x8 / x9 / x20）
    /// 被定成 f32 是别处的定型错（同一帧格先后装过指针和 float、两张网并成一个变量），它装的是那颗指针，换成 sp 就成了读帧基址
    /// （TextCore GenerateTextMesh，静默错码）。
    /// </remarks>
    /// <summary>
    /// 地址若是入口 <c>sp</c> 加减常数，给出相对入口 <c>sp</c> 的位移。
    /// </summary>
    public static bool TryFrameOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out long offset)
    {
        offset = 0;
        var current = expression;
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 12; depth++)
        {
            if (TryLostStackPointer(current, out var allocated))
            {
                offset += allocated;
                return true;
            }

            if (current is SemanticExpression.Local origin
                && Analysis.Origins.OriginScope.IsFrameAddress(origin, out var exact) is true)
            {
                offset += exact;
                return true;
            }

            if (current is SemanticExpression.Local { PreferredName: "sp" } root
                && !definitions.ContainsKey(root.Id))
            {
                return true;
            }

            if (current is SemanticExpression.Unknown unknown
                && unknown.Reason.Contains("sp#0", StringComparison.Ordinal))
            {
                return true;
            }

            if (current is SemanticExpression.Local local
                && seen.Add(local.Id)
                && definitions.TryGetValue(local.Id, out var defined))
            {
                current = defined;
                continue;
            }

            switch (current)
            {
                case SemanticExpression.Binary { Operator: "+" or "add" } sum
                    when SemanticConstants.TryInt64(sum.Right, out var right):
                    offset += right;
                    current = sum.Left;
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add" } sum
                    when SemanticConstants.TryInt64(sum.Left, out var left):
                    offset += left;
                    current = sum.Right;
                    continue;
                case SemanticExpression.Binary { Operator: "-" or "sub" } difference
                    when SemanticConstants.TryInt64(difference.Right, out var subtracted):
                    offset -= subtracted;
                    current = difference.Left;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var basis, var added] }
                    when SemanticConstants.TryInt64(added, out var addend):
                    offset += addend;
                    current = basis;
                    continue;
            }

            return false;
        }

        return false;
    }

    private static bool IsFloatScalar(SemanticExpression expression, TargetAbiDescriptor? abi = null) =>
        (expression is SemanticExpression.Parameter
            || expression is SemanticExpression.Local { PreferredName: { Length: > 0 } name }
                && (abi ?? TargetAbiDescriptor.Aapcs64).IsVectorOrFloatRegister(name))
        && expression.Type is TypeConstraint.Float { Width: <= 32 };
}
