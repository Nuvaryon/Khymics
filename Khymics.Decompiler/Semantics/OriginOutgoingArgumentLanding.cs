using System.Collections.Immutable;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 栈传实参的占位（<see cref="StackArgumentBinding.Placeholder"/>：<c>stack.argument(位移, 宽度)</c>）按来源引擎的事实填上，
/// 限调用时 sp 已经被挪到运行期栈块之下的情形（docs/ORIGIN_ENGINE.md §10）。
///
/// 旧的 <see cref="StackArgumentBinding"/> 的前提是「序言之后不再挪 sp，调用时的 sp 就是帧上最低那个开槽根」。完全共享泛型的方法先按
/// <c>sizeof(T)</c> 开出一串栈块，实参多于八个时再在最低那块之下开一小段摆栈传实参（<c>sub sp, sp, #16</c>，或 <c>str x8, [块底, #-16]!</c>）——
/// 那条前提不成立：出参区的写留成 <c>store.unknown</c>，占位留成残留；更糟的是最低那块的地址（它同时是挪之前的 sp）因此被当成「拿去做了运算」，
/// 值模型整块放弃，后面的拷贝、构造全留下（UniTask 八元以上的 WhenAll / WhenAny 每个续体十来处）。
///
/// 这里问的是机器事实（<see cref="FrameContents.OutgoingStoresBelowBlocks"/>）：调用时那颗 sp 是另一个栈地址减一个常数，
/// 那一小段里、这次调用之前写下去的值就是它的栈传实参，按 AAPCS64 的位移对上占位。降层刚出来、语句与指令还一一对应时做：
/// 占位换成写进去的那颗值，那几句写（连同只为这次调用摆的隐藏实参——签名之后的 <c>MethodInfo*</c>）一并去掉。
/// 有一个占位对不上就整次调用不动。
/// </summary>
public static class OriginOutgoingArgumentLanding
{
    private static readonly bool s_trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

    public static (SemanticMethod Method, int Landed) Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (OriginScope.Current is not { } facts
            || OriginScope.CurrentTypes is not { } types
            || !method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).Any(node => IsPending(node) || IsFullGprUnknownCall(node)))
        {
            return (method, 0);
        }

        var frame = OriginSemanticFrame.For(facts, types, method);
        var landed = 0;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var removed = new HashSet<int>();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                // 目标未定型的调用（如 8+ 实参的完全共享泛型 ValueTuple`7/.`8..ctor）没有 stack.argument 占位，
                // 但出参区里紧挨着调用压下去的 [sp+0], [sp+8]...（含隐藏的 MethodInfo*）仍由来源引擎精确标出。
                if (TryLandUnknownCall(statements, index, facts, frame, removed, method.Method.Name))
                {
                    changed = true;
                    landed++;
                    continue;
                }

                if (SemanticExpressionWalk.All(statements[index]).FirstOrDefault(IsPending) is not SemanticExpression.Call call
                    || facts.CallsIn(call.Evidence) is not [var operation]
                    || frame.OutgoingStoresBelowBlocks(operation) is not { Count: > 0 } stores)
                {
                    continue;
                }

                // 每条存储指令对回它在这一块里、这次调用之前的那一句。
                var written = new Dictionary<SsaOperation, int>(ReferenceEqualityComparer.Instance);
                for (var earlier = index - 1; earlier >= 0; earlier--)
                {
                    if (OriginFrameNodes.StoreOperation(facts, statements[earlier]) is { } store
                        && stores.Any(item => ReferenceEquals(item.Store, store)))
                    {
                        written.TryAdd(store, earlier);
                    }
                }

                var arguments = call.Arguments;
                var used = new List<OutgoingStore>();
                var declared = 0L;
                var complete = true;
                for (var position = 0; position < arguments.Length && complete; position++)
                {
                    if (!StackArgumentBinding.IsPlaceholder(arguments[position], out var offset, out var size, out var tailCall))
                    {
                        continue;
                    }

                    declared = Math.Max(declared, offset + (long)size);
                    var hit = stores.FirstOrDefault(item => item.Offset == offset && item.Width == size);
                    if (tailCall
                        || hit.Store is null
                        || !written.TryGetValue(hit.Store, out var at)
                        || ValueOf(statements[at], hit.Lane) is not { } value)
                    {
                        complete = false;
                        break;
                    }

                    arguments = arguments.SetItem(position, value);
                    used.Add(hit);
                }

                if (!complete || used.Count == 0)
                {
                    if (s_trace)
                    {
                        Console.Error.WriteLine($"[origin-outgoing?] {method.Method.Name} {call.DisplayName} 0x{OriginFacts.CallAddress(operation) ?? 0:X} 出参区 {string.Join(",", stores.Select(item => $"+{item.Offset}:{item.Width}"))} 对不上占位");
                    }

                    continue;
                }

                var replacement = call with { Arguments = arguments };
                // 隐藏的 MethodInfo*（降层按签名算出了它在出参区的位移）说的是这次调用的实例。写下面要收走，写进那一格的值先挂在调用上：
                // 这时它多半还只是 RGCTX 里读出来的一颗值，等运行时结构认出它是哪个方法 usage 时定（StackArgumentBinding.BindStackPassedInstances）。
                if (call is { RuntimeMethodStackOffset: { } passedAt, HiddenMethodInfo: null }
                    && stores.FirstOrDefault(item => item.Offset == passedAt && item.Width == 8) is { Store: { } methodStore } methodCell
                    && written.TryGetValue(methodStore, out var methodAt)
                    && ValueOf(statements[methodAt], methodCell.Lane) is { } runtimeMethod)
                {
                    replacement = replacement with { HiddenMethodInfo = runtimeMethod };
                }

                statements[index] = SemanticExpressionRewrite.Statement(statements[index], node => ReferenceEquals(node, call) ? replacement : node);
                changed = true;
                // 用掉的写，和签名之后只为这次调用摆的隐藏实参（MethodInfo* / il2cppRetVal）：整句的每一路都归这次调用的才删。
                foreach (var (store, at) in written)
                {
                    if (stores.Where(item => ReferenceEquals(item.Store, store)).All(item => used.Contains(item) || item.Offset >= declared))
                    {
                        removed.Add(at);
                    }
                }

                landed++;
                if (s_trace)
                {
                    Console.Error.WriteLine($"[origin-outgoing] {method.Method.Name} {call.DisplayName} 0x{OriginFacts.CallAddress(operation) ?? 0:X} 栈传实参 {used.Count} 个，去掉写 {written.Count(pair => removed.Contains(pair.Value))} 句");
                }
            }

            if (!changed)
            {
                blocks.Add(block);
                continue;
            }

            blocks.Add(block with { Statements = [.. statements.Where((_, index) => !removed.Contains(index))] });
        }

        return landed == 0 ? (method, 0) : (AccessPathFolding.WithBlocks(method, blocks), landed);
    }

    /// <summary>还带着栈传实参占位的调用。</summary>
    private static bool IsPending(SemanticExpression expression) =>
        expression is SemanticExpression.Call call && StackArgumentBinding.HasPendingStackArguments(call);

    /// <summary>占满 8 个整型实参寄存器的未定名调用：多余实参（含共享泛型的隐藏 MethodInfo*）按 AAPCS64 走栈。</summary>
    private static bool IsFullGprUnknownCall(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "call.unknown" or "call.indirect",
            Operation: null,
            Arguments.Length: var length
        } intrinsic
        && length >= 8 + (intrinsic.Name == "call.indirect" ? 1 : 0);

    private static bool TryLandUnknownCall(
        ImmutableArray<SemanticStatement>.Builder statements,
        int index,
        OriginFacts facts,
        FrameContents frame,
        HashSet<int> removed,
        string methodName)
    {
        var statement = statements[index];
        var call = statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic value } => value,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic value } => value,
            _ => null
        };
        if (call is null
            || !IsFullGprUnknownCall(call)
            || facts.CallsIn(call.Evidence) is not [var operation]
            || frame.OutgoingStoresBelowBlocks(operation) is not { Count: > 0 } stores)
        {
            return false;
        }

        var written = new Dictionary<SsaOperation, int>(ReferenceEqualityComparer.Instance);
        for (var earlier = index - 1; earlier >= 0; earlier--)
        {
            if (OriginFrameNodes.StoreOperation(facts, statements[earlier]) is { } store
                && stores.Any(item => ReferenceEquals(item.Store, store)))
            {
                written.TryAdd(store, earlier);
            }
        }

        var tail = ImmutableArray.CreateBuilder<SemanticExpression>();
        var used = new List<OutgoingStore>();
        for (var offset = 0L; ; offset += 8)
        {
            var hit = stores.FirstOrDefault(item => item.Offset == offset && item.Width == 8);
            if (hit.Store is null
                || !written.TryGetValue(hit.Store, out var at)
                || ValueOf(statements[at], hit.Lane) is not { } value)
            {
                break;
            }

            tail.Add(value);
            used.Add(hit);
        }

        if (tail.Count == 0)
        {
            return false;
        }

        var insertAt = 8;
        if (!call.ArgumentRegisters.IsDefaultOrEmpty && call.ArgumentRegisters.Length == call.Arguments.Length)
        {
            var lastGpr = -1;
            for (var i = 0; i < call.ArgumentRegisters.Length; i++)
            {
                if (call.ArgumentRegisters[i] is ['x' or 'w', >= '0' and <= '7'])
                {
                    lastGpr = i;
                }
            }

            if (lastGpr < 7)
            {
                return false;
            }

            insertAt = lastGpr + 1;
        }

        var nextArgs = call.Arguments.InsertRange(insertAt, tail);
        var nextRegs = call.ArgumentRegisters;
        if (!nextRegs.IsDefaultOrEmpty && nextRegs.Length == call.Arguments.Length)
        {
            var stackRegs = ImmutableArray.CreateBuilder<string>(tail.Count);
            for (var i = 0; i < tail.Count; i++)
            {
                stackRegs.Add($"stack+{i * 8}");
            }

            nextRegs = nextRegs.InsertRange(insertAt, stackRegs);
        }

        var replacement = call with { Arguments = nextArgs, ArgumentRegisters = nextRegs };
        statements[index] = statement switch
        {
            SemanticStatement.Assign assign => assign with { Value = replacement },
            SemanticStatement.Expression expression => expression with { Value = replacement },
            _ => statement
        };
        foreach (var (store, at) in written)
        {
            if (stores.Where(item => ReferenceEquals(item.Store, store)).All(used.Contains))
            {
                removed.Add(at);
            }
        }

        if (s_trace)
        {
            Console.Error.WriteLine($"[origin-outgoing-unknown] {methodName} 0x{OriginFacts.CallAddress(operation) ?? 0:X} 挂上栈传实参 {tail.Count} 个，去掉写 {written.Count(pair => removed.Contains(pair.Value))} 句");
        }

        return true;
    }

    /// <summary>这句写的第 <paramref name="lane"/> 路写下去的值（降层记了值的个数的才认）。</summary>
    private static SemanticExpression? ValueOf(SemanticStatement statement, int lane) =>
        statement is SemanticStatement.StoreIntrinsic { KnownAddressStart: { } values, Arguments: var arguments }
        && lane >= 0
        && lane < values
        && lane < arguments.Length
            ? arguments[lane]
            : null;
}
