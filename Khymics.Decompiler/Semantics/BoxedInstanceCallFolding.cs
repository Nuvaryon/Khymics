using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record BoxedInstanceCallFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 值类型/枚举的 <c>ToString</c> / <c>GetHashCode</c> 在 IL2CPP 里是先在栈上装箱再调
/// <c>object</c> 方法。语义层看到的是 <c>store.compound(typeof(T), …, sp, off)</c>
/// 加一次对 <c>sp+off</c> 的调用。C# 里就是 <c>value.ToString()</c>，接收者是那个
/// 被装箱的值（通常是同类型的形参）。
/// </summary>
public static class BoxedInstanceCallFolding
{
    private static readonly HashSet<string> ObjectMethods = new(StringComparer.Ordinal)
    {
        "ToString",
        "GetHashCode",
        "Equals",
        "GetType"
    };

    private static bool SupportsBoxedCallArity(string methodName, int userArgCount) =>
        methodName switch
        {
            "GetHashCode" or "GetType" => userArgCount == 0,
            "Equals" => userArgCount == 1,
            "ToString" => userArgCount <= 2,
            _ => false
        };

    private static readonly TypeKey SystemObject = new("mscorlib.dll", "System", "Object");

    public static BoxedInstanceCallFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assignments = SingleAssignments(method);
        var nextLocal = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(-1)
            .Max() + 1;
        var boxes = CollectBoxes(method, assignments, ref nextLocal);
        if (boxes.Count == 0)
        {
            return new BoxedInstanceCallFoldingResult(method, 0);
        }

        var consumed = new HashSet<(int BlockId, int Index)>();
        var deferredWrites = new List<DeferredBoxWrite>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(
                    statements[index],
                    block,
                    index,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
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
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        if (folded == 0)
        {
            return new BoxedInstanceCallFoldingResult(method, 0);
        }

        var replacedByDeferred = deferredWrites
            .Where(write => write.ReplaceStatement)
            .Select(write => (write.BlockId, write.StatementIndex))
            .ToHashSet();
        foreach (var site in boxes.Where(site => !site.MergedPayloads.IsDefaultOrEmpty && consumed.Contains((site.BlockId, site.StoreIndex))))
        {
            foreach (var (blockId, index, value) in site.MergedPayloads)
            {
                if (replacedByDeferred.Contains((blockId, index)))
                {
                    continue;
                }

                var block = rewritten.GetValueOrDefault(blockId, blocks[blockId]);
                rewritten[blockId] = block with
                {
                    Statements = block.Statements.SetItem(index, new SemanticStatement.Assign((SemanticExpression.Local)site.Payload!, value, block.Statements[index].Evidence))
                };
            }
        }

        if (deferredWrites.Count > 0)
        {
            return new BoxedInstanceCallFoldingResult(
                FinalizeBlocks(method, rewritten, blocks, deferredWrites, consumed),
                folded);
        }

        var replaced = SemanticReachability.KeepReachable(method, rewritten);
        return new BoxedInstanceCallFoldingResult(
            StripConsumedStores(replaced, consumed),
            folded);
    }

    private readonly record struct BoxSlot(int BaseId, long Offset);

    private sealed record DeferredBoxWrite(
        int BlockId,
        int StatementIndex,
        bool ReplaceStatement,
        SemanticStatement Statement);

    private sealed record BoxedCallMatch(
        SemanticExpression Receiver,
        TypeKey DeclaringType,
        CallDispatch Dispatch,
        IReadOnlyList<BoxSite> Sites,
        (int BlockId, int Index)? ExtraConsumedStore = null,
        IReadOnlyList<DeferredBoxWrite>? DeferredWrites = null);

    private sealed record BoxSite(
        BoxSlot Slot,
        TypeKey Type,
        int BlockId,
        int StoreIndex,
        SemanticExpression? Payload,
        int? PayloadIndex,
        ImmutableArray<(int BlockId, int Index, SemanticExpression Value)> MergedPayloads = default);

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        HashSet<(int BlockId, int Index)> consumed,
        List<DeferredBoxWrite> deferredWrites,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
        ref int folded)
    {
        return statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(
                    assign.Value,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(
                    expression.Value,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = Rewrite(
                        value,
                        block,
                        statementIndex,
                        assignments,
                        boxes,
                        consumed,
                        deferredWrites,
                        method,
                        blocks,
                        predecessors,
                        ref nextLocal,
                        ref folded)
                },
            _ => statement
        };
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        HashSet<(int BlockId, int Index)> consumed,
        List<DeferredBoxWrite> deferredWrites,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
        ref int folded)
    {
        if (expression is SemanticExpression.Call call
            && call.Receiver is { } receiver
            && (SimpleName(call.DisplayName) ?? call.Method?.Name ?? "") is var callMethodName
            && ObjectMethods.Contains(callMethodName)
            && (call.Arguments.IsDefaultOrEmpty
                ? ImmutableArray<SemanticExpression>.Empty
                : call.Arguments.Where(arg => !IsMetadataUsage(arg)).ToImmutableArray()) is var callUserArgs
            && SupportsBoxedCallArity(callMethodName, callUserArgs.Length)
            && TryBoxedCall(
                receiver,
                block,
                statementIndex,
                assignments,
                boxes,
                method,
                blocks,
                predecessors,
                ref nextLocal,
                out var match))
        {
            folded++;
            Consume(match, consumed, deferredWrites);
            var rewrittenArgs = callUserArgs.IsEmpty
                ? callUserArgs
                : Rewrite(callUserArgs, block, statementIndex, assignments, boxes, consumed, deferredWrites, method, blocks, predecessors, ref nextLocal, ref folded);
            // 声明类型用被装箱的值类型。留在 System.Object 上时，整数接收者会走
            // int.ToString()，枚举打出来的是数字而不是成员名。
            return call with
            {
                Receiver = match.Receiver,
                Method = new MethodKey(match.DeclaringType, callMethodName),
                DisplayName = callMethodName,
                Dispatch = match.Dispatch,
                Arguments = rewrittenArgs
            };
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect"
            } intrinsic
            && SemanticCallNames.MethodName(intrinsic) is { } intrinsicMethodName
            && ObjectMethods.Contains(intrinsicMethodName)
            && UserArguments(intrinsic) is [var boxedReceiver, .. var extraUserArgs]
            && SupportsBoxedCallArity(intrinsicMethodName, extraUserArgs.Length)
            && TryBoxedCall(
                boxedReceiver,
                block,
                statementIndex,
                assignments,
                boxes,
                method,
                blocks,
                predecessors,
                ref nextLocal,
                out var unknownMatch))
        {
            folded++;
            Consume(unknownMatch, consumed, deferredWrites);
            var rewrittenExtra = extraUserArgs.Length == 0
                ? ImmutableArray<SemanticExpression>.Empty
                : Rewrite([.. extraUserArgs], block, statementIndex, assignments, boxes, consumed, deferredWrites, method, blocks, predecessors, ref nextLocal, ref folded);
            return new SemanticExpression.Call(
                new MethodKey(unknownMatch.DeclaringType, intrinsicMethodName),
                intrinsicMethodName,
                unknownMatch.Receiver,
                rewrittenExtra,
                unknownMatch.Dispatch,
                expression.Type,
                expression.Evidence);
        }

        return expression switch
        {
            SemanticExpression.Call nested => nested with
            {
                Receiver = nested.Receiver is { } inner
                    ? Rewrite(
                        inner,
                        block,
                        statementIndex,
                        assignments,
                        boxes,
                        consumed,
                        deferredWrites,
                        method,
                        blocks,
                        predecessors,
                        ref nextLocal,
                        ref folded)
                    : null,
                Arguments = Rewrite(
                    nested.Arguments,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    ref folded)
            },
            SemanticExpression.RuntimeIntrinsic nestedIntrinsic => nestedIntrinsic with
            {
                Arguments = Rewrite(
                    nestedIntrinsic.Arguments,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    consumed,
                    deferredWrites,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    ref folded)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        HashSet<(int BlockId, int Index)> consumed,
        List<DeferredBoxWrite> deferredWrites,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                block,
                statementIndex,
                assignments,
                boxes,
                consumed,
                deferredWrites,
                method,
                blocks,
                predecessors,
                ref nextLocal,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static List<BoxSite> CollectBoxes(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ref int nextLocal)
    {
        var boxes = new List<BoxSite>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound",
                        Arguments.Length: >= 3
                    } store)
                {
                    continue;
                }

                // 哨兵必须是 UINTPTR_MAX。2020.3–6000.3 的
                // IL2CPP_FAKE_BOX_SENTRY 都是这个值；普通的成对存储不是装箱。
                if (store.Arguments.Length < 2
                    || !SemanticConstants.TryInt64(store.Arguments[1], out var sentry)
                    || sentry != -1
                    || !TryTypeUsage(store.Arguments[0], assignments, out var type)
                    || !TrySlot(store, assignments, out var slot))
                {
                    continue;
                }

                var payload = FindPayloadInBlock(
                    block,
                    slot,
                    index,
                    assignments,
                    out var payloadIndex);
                var merged = default(ImmutableArray<(int BlockId, int Index, SemanticExpression Value)>);
                if (payload is null && FindPayloadsBeforeBlock(method, block, slot, assignments) is { Count: > 0 } before)
                {
                    if (before.All(write => SameBoxedValue(write.Value, before[0].Value)))
                    {
                        payload = before[0].Value;
                    }
                    else
                    {
                        // 各路写的是不同的值：汇合到一个新局部，调用的接收者就是它。
                        payload = new SemanticExpression.Local(nextLocal++, null, new TypeConstraint.ManagedValue(type, store.Evidence), store.Evidence);
                        merged = [.. before];
                    }
                }

                boxes.Add(new BoxSite(slot, type, block.Id, index, payload, payloadIndex, merged));
            }
        }

        return boxes;
    }

    private static bool TrySlot(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        slot = default;
        if (store.Arguments.Length == 4
            && TryLocalId(store.Arguments[2], assignments, out var dest)
            && SemanticConstants.TryInt64(store.Arguments[3], out var offset))
        {
            slot = new BoxSlot(dest, offset);
            return true;
        }

        if (store.Arguments.Length == 3
            && TryLocalId(store.Arguments[1], assignments, out var destAt)
            && SemanticConstants.TryInt64(store.Arguments[2], out var at))
        {
            slot = new BoxSlot(destAt, at);
            return true;
        }

        if (store.Arguments.Length == 3
            && TryLocalId(store.Arguments[2], assignments, out var boxed)
            && SemanticConstants.TryInt64(store.Arguments[1], out _))
        {
            slot = new BoxSlot(boxed, 0);
            return true;
        }

        return false;
    }

    private static bool TryBoxSlot(
        SemanticExpression expression,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        if (TryPointerAdd(expression, assignments, out slot)
            || TryPointerAdd(Unwrap(expression, assignments), assignments, out slot))
        {
            return true;
        }

        if (expression is SemanticExpression.Local local
            && PrecedingDefinition(local.Id, block, statementIndex) is { } defined)
        {
            if (TryPointerAdd(defined, assignments, out slot))
            {
                return true;
            }

            if (TryLocalId(defined, assignments, out var boxed))
            {
                slot = new BoxSlot(boxed, 0);
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression? PrecedingDefinition(
        int localId,
        SemanticBlock block,
        int statementIndex)
    {
        for (var index = statementIndex - 1; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: var value
                }
                && id == localId)
            {
                return value;
            }
        }

        return null;
    }

    private static bool TryPointerAdd(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        slot = default;
        if (expression is SemanticExpression.Binary { Operator: "+" } binary)
        {
            if (TryLocalId(binary.Left, assignments, out var leftId)
                && SemanticConstants.TryInt64(binary.Right, out var rightOff))
            {
                slot = new BoxSlot(leftId, rightOff);
                return true;
            }

            if (TryLocalId(binary.Right, assignments, out var rightId)
                && SemanticConstants.TryInt64(binary.Left, out var leftOff))
            {
                slot = new BoxSlot(rightId, leftOff);
                return true;
            }
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: 2
            } add
            && TryLocalId(add.Arguments[0], assignments, out var baseId)
            && SemanticConstants.TryInt64(add.Arguments[1], out var offset))
        {
            slot = new BoxSlot(baseId, offset);
            return true;
        }

        return false;
    }

    private static bool TryTypeUsage(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out TypeKey type)
    {
        type = default!;
        var current = Unwrap(expression, assignments);
        if (IsGetTypeFromHandle(current, out var token))
        {
            current = Unwrap(token, assignments);
        }

        if (TryTypeToken(current, out var tokenType) && !IsSystemTypeName(tokenType))
        {
            type = tokenType;
            return true;
        }

        TypeKey? resolved = current.Type switch
        {
            TypeConstraint.ManagedValue { Type: { } value } => value,
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.Enum { Type: { } enumeration } => enumeration,
            _ => null
        };
        if (resolved is not { Name.Length: > 0 } found || IsSystemTypeName(found))
        {
            return false;
        }

        type = found;
        return true;
    }

    private static bool TryTypeToken(SemanticExpression expression, out TypeKey type)
    {
        type = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return false;
        }

        if (FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out var assembly,
                out var fullName)
            && FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is { } parsed
            && !IsSystemTypeName(parsed))
        {
            type = parsed;
            return true;
        }

        const string typeofPrefix = "typeof:";
        if (!intrinsic.Name.StartsWith(typeofPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        var name = intrinsic.Name[typeofPrefix.Length..];
        if (string.IsNullOrWhiteSpace(name)
            || FactDbVirtualDispatchResolver.TypeKeyFromFullName("", name) is not { } fromTypeof
            || IsSystemTypeName(fromTypeof))
        {
            return false;
        }

        type = fromTypeof;
        return true;
    }

    private static bool IsGetTypeFromHandle(
        SemanticExpression expression,
        out SemanticExpression token)
    {
        token = null!;
        if (expression is not SemanticExpression.Call call
            || call.Arguments.Length != 1)
        {
            return false;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        if (!name.EndsWith("GetTypeFromHandle", StringComparison.Ordinal))
        {
            return false;
        }

        token = call.Arguments[0];
        return true;
    }

    private static bool IsSystemTypeName(TypeKey type) =>
        type.Namespace == "System"
        && type.Name is "Type" or "RuntimeTypeHandle" or "RuntimeType";

    /// <summary>
    /// 装箱槽旁边那次 <c>store.unknown(value, sp, header)</c> 就是被装箱的值。
    /// 没有 payload 时，类型唯一的形参仍可用——和 6000 单测同一条退路。
    /// 同一栈槽在方法里会反复装箱，payload 必须绑在这次 <c>store.compound</c>
    /// 所在的块上，不能在全方法里要求唯一。
    /// </summary>
    private static bool TryBoxedCall(
        SemanticExpression expression,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
        out BoxedCallMatch match)
    {
        match = null!;
        // 调用接收者就是装箱槽：`store.compound(klass, -1, slot)` 然后 `slot.ToString()`。
        // 槽局部在本块里往往还有 `fp-N` 这种定义，顺着定义看会落到别的基址上。
        if (expression is SemanticExpression.Local boxLocal)
        {
            var directSlot = new BoxSlot(boxLocal.Id, 0);
            if (TryTailMergedHeaderBox(
                    directSlot,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    out match))
            {
                return true;
            }

            if (TryBuildSitesMatch(
                    MatchAllReachingSites(directSlot, block.Id, statementIndex, boxes, predecessors),
                    method,
                    blocks,
                    ref nextLocal,
                    out match))
            {
                return true;
            }
        }

        if (TryBoxSlot(expression, block, statementIndex, assignments, out var slot))
        {
            if (TryTailMergedHeaderBox(
                    slot,
                    block,
                    statementIndex,
                    assignments,
                    boxes,
                    method,
                    blocks,
                    predecessors,
                    ref nextLocal,
                    out match))
            {
                return true;
            }

            if (TryBuildSitesMatch(
                    MatchAllReachingSites(slot, block.Id, statementIndex, boxes, predecessors),
                    method,
                    blocks,
                    ref nextLocal,
                    out match))
            {
                return true;
            }
        }

        if (expression is not SemanticExpression.Local local
            || !TryReachingDefs(
                local.Id,
                block.Id,
                statementIndex,
                blocks,
                predecessors,
                out var defs))
        {
            return false;
        }

        SemanticExpression? common = null;
        var matched = new List<BoxSite>();
        foreach (var def in defs)
        {
            if (!TrySlotFromDefinition(def.Expression, assignments, out var reaching)
                || !TrySitesValue(
                    MatchAllReachingSites(reaching, def.BlockId, int.MaxValue, boxes, predecessors),
                    method,
                    out var next,
                    out var nextSites))
            {
                return false;
            }

            if (common is null)
            {
                common = next;
            }
            else if (!SameBoxedValue(common, next))
            {
                return false;
            }

            matched.AddRange(nextSites);
        }

        if (common is null || matched.Count == 0)
        {
            return false;
        }

        match = new BoxedCallMatch(common, matched[0].Type, CallDispatch.Direct, matched);
        return true;
    }

    /// <summary>
    /// 另一种尾合并（与 <see cref="FindPayloadsBeforeBlock"/> 对称）：各分支各自写装箱头
    /// <c>store.compound(klass_i, -1, sp, off)</c> 并把载荷放进汇合局部，跳到公共汇合块再写
    /// <c>store.unknown(payload, sp, off + 16)</c> 并调 <c>ToString / GetHashCode</c>。
    /// 同类型直接以 payload 为接收者；不同类型（如分支一装 <c>EnumA</c>、分支二装 <c>EnumB</c>）
    /// 则在各分支定义处装箱到同一个 <c>object</c> 局部再虚调 <c>Object.ToString / GetHashCode</c>，
    /// 既消掉栈槽残留又保持各分支的真实枚举/值类型语义。
    /// </summary>
    private static bool TryTailMergedHeaderBox(
        BoxSlot slot,
        SemanticBlock block,
        int statementIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyList<BoxSite> boxes,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        ref int nextLocal,
        out BoxedCallMatch match)
    {
        match = null!;
        if (boxes.Any(site => site.Slot == slot && site.BlockId == block.Id && site.StoreIndex < statementIndex))
        {
            return false;
        }

        var payload = FindPayloadInBlock(block, slot, statementIndex, assignments, out var payloadIndex);
        if (payload is null || payloadIndex is not { } callPayloadIndex || callPayloadIndex >= statementIndex)
        {
            return false;
        }

        var reachingSites = MatchAllReachingSites(slot, block.Id, statementIndex, boxes, predecessors);
        if (reachingSites.Count == 0)
        {
            return false;
        }

        var firstType = reachingSites[0].Type;
        if (reachingSites.All(site => TypeKey.SameDefinition(site.Type, firstType)))
        {
            var receiver = payload is SemanticExpression.Field { Key.Name: "value__", Receiver: { } owner }
                ? owner
                : payload;
            match = new BoxedCallMatch(
                receiver,
                firstType,
                CallDispatch.Direct,
                reachingSites,
                ExtraConsumedStore: (block.Id, callPayloadIndex));
            return true;
        }

        if (payload is not SemanticExpression.Local payloadLocal
            || !TryReachingDefLocations(
                payloadLocal.Id,
                block.Id,
                callPayloadIndex,
                blocks,
                predecessors,
                out var rawDefs))
        {
            return false;
        }

        var defLocations = rawDefs
            .GroupBy(item => (item.BlockId, item.StatementIndex))
            .Select(group => group.First())
            .ToList();
        if (defLocations.Count == 0)
        {
            return false;
        }

        var defTypes = new List<(int BlockId, int StatementIndex, SemanticExpression Expression, TypeKey BoxType)>(defLocations.Count);
        foreach (var def in defLocations)
        {
            var sitesAtDef = MatchAllReachingSites(slot, def.BlockId, int.MaxValue, boxes, predecessors);
            if (sitesAtDef.Count == 0)
            {
                return false;
            }

            var branchType = sitesAtDef[0].Type;
            if (!sitesAtDef.All(site => TypeKey.SameDefinition(site.Type, branchType)))
            {
                return false;
            }

            defTypes.Add((def.BlockId, def.StatementIndex, def.Expression, branchType));
        }

        var objectType = new TypeConstraint.ManagedReference(SystemObject, payloadLocal.Evidence);
        var boxedLocal = new SemanticExpression.Local(nextLocal++, null, objectType, payloadLocal.Evidence);
        CountLocalOccurrences(method, payloadLocal.Id, out var totalDefs, out var totalReads);
        var replaceDefs = totalReads == 1 && totalDefs == defTypes.Count;

        var writes = new List<DeferredBoxWrite>(defTypes.Count);
        foreach (var (defBlockId, defStmtIndex, defExpr, branchType) in defTypes)
        {
            var sourceExpr = replaceDefs ? defExpr : payloadLocal;
            var typedSource = TypedBoxOperand(sourceExpr, branchType);
            var evidence = blocks[defBlockId].Statements[defStmtIndex].Evidence;
            writes.Add(new DeferredBoxWrite(
                defBlockId,
                defStmtIndex,
                replaceDefs,
                new SemanticStatement.Assign(boxedLocal, typedSource, evidence)));
        }

        match = new BoxedCallMatch(
            boxedLocal,
            SystemObject,
            CallDispatch.Virtual,
            reachingSites,
            ExtraConsumedStore: (block.Id, callPayloadIndex),
            DeferredWrites: writes);
        return true;
    }

    private static SemanticExpression TypedBoxOperand(SemanticExpression expression, TypeKey boxType)
    {
        if (expression is SemanticExpression.Field { Key.Name: "value__", Receiver: { } owner }
            && SameType(owner.Type, boxType))
        {
            return owner;
        }

        if (SameType(expression.Type, boxType))
        {
            return expression;
        }

        return new SemanticExpression.Unary(
            "cast",
            expression,
            new TypeConstraint.ManagedValue(boxType, expression.Evidence),
            expression.Evidence);
    }

    private static IReadOnlyList<BoxSite> MatchAllReachingSites(
        BoxSlot slot,
        int blockId,
        int beforeStatementIndex,
        IReadOnlyList<BoxSite> boxes,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors)
    {
        var inBlock = boxes
            .Where(site => site.Slot == slot && site.BlockId == blockId && site.StoreIndex < beforeStatementIndex)
            .OrderByDescending(site => site.StoreIndex)
            .FirstOrDefault();
        if (inBlock is not null)
        {
            return [inBlock];
        }

        if (!predecessors.TryGetValue(blockId, out var directPreds) || directPreds.IsDefaultOrEmpty)
        {
            return [];
        }

        var seen = new HashSet<int> { blockId };
        var pending = new Stack<int>();
        foreach (var pred in directPreds)
        {
            pending.Push(pred);
        }

        var found = new List<BoxSite>();
        var foundKeys = new HashSet<(int BlockId, int StoreIndex)>();
        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id))
            {
                continue;
            }

            if (seen.Count > 256)
            {
                return [];
            }

            var site = boxes
                .Where(candidate => candidate.Slot == slot && candidate.BlockId == id)
                .OrderByDescending(candidate => candidate.StoreIndex)
                .FirstOrDefault();
            if (site is not null)
            {
                if (foundKeys.Add((site.BlockId, site.StoreIndex)))
                {
                    found.Add(site);
                }

                continue;
            }

            if (!predecessors.TryGetValue(id, out var preds) || preds.IsDefaultOrEmpty)
            {
                return [];
            }

            foreach (var pred in preds)
            {
                pending.Push(pred);
            }
        }

        return found;
    }

    private static bool TryReachingDefLocations(
        int localId,
        int blockId,
        int before,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        out List<(int BlockId, int StatementIndex, SemanticExpression Expression)> defs)
    {
        defs = [];
        return CollectReachingLocations(localId, blockId, before, blocks, predecessors, [], defs)
            && defs.Count > 0;
    }

    private static bool CollectReachingLocations(
        int localId,
        int blockId,
        int before,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        HashSet<int> walking,
        List<(int BlockId, int StatementIndex, SemanticExpression Expression)> defs)
    {
        if (!blocks.TryGetValue(blockId, out var block))
        {
            return false;
        }

        for (var index = before - 1; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: var value
                }
                && id == localId)
            {
                defs.Add((blockId, index, value));
                return true;
            }
        }

        if (!walking.Add(blockId))
        {
            return true;
        }

        if (!predecessors.TryGetValue(blockId, out var preds) || preds.IsDefaultOrEmpty)
        {
            return false;
        }

        foreach (var pred in preds)
        {
            if (!blocks.TryGetValue(pred, out var predBlock)
                || !CollectReachingLocations(
                    localId,
                    pred,
                    predBlock.Statements.Length,
                    blocks,
                    predecessors,
                    walking,
                    defs))
            {
                return false;
            }
        }

        return true;
    }

    private static void CountLocalOccurrences(
        SemanticMethod method,
        int localId,
        out int definitions,
        out int reads)
    {
        definitions = 0;
        reads = 0;
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var targetId } } assign)
                {
                    if (targetId == localId)
                    {
                        definitions++;
                    }

                    reads += SemanticExpressionWalk.All(assign.Value)
                        .OfType<SemanticExpression.Local>()
                        .Count(local => local.Id == localId);
                    continue;
                }

                reads += SemanticExpressionWalk.All(statement)
                    .OfType<SemanticExpression.Local>()
                    .Count(local => local.Id == localId);
            }
        }
    }

    private static bool TrySlotFromDefinition(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        if (TryPointerAdd(expression, assignments, out slot)
            || TryPointerAdd(Unwrap(expression, assignments), assignments, out slot))
        {
            return true;
        }

        if (TryLocalId(expression, assignments, out var boxed))
        {
            slot = new BoxSlot(boxed, 0);
            return true;
        }

        slot = default;
        return false;
    }

    /// <summary>
    /// 将到达当前调用点的全部装箱点（所有前驱路径均必须到达一次装箱，不可仅取 BFS 第一条前驱）合并为合法的接收者：
    /// 各路同类型同值时直接复用该值；各路同类型但载荷不同（如一路写局部、另一路写常量 0）时，
    /// 建一个汇合局部并在各路载荷存储处赋进该局部；各路类型不同时装箱到公共 <c>object</c> 局部并虚调。
    /// </summary>
    private static bool TryBuildSitesMatch(
        IReadOnlyList<BoxSite> sites,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        ref int nextLocal,
        out BoxedCallMatch match)
    {
        match = null!;
        if (sites.Count == 0)
        {
            return false;
        }

        var firstType = sites[0].Type;
        var sameType = sites.All(site => TypeKey.SameDefinition(site.Type, firstType));
        if (sameType && TrySitesValue(sites, method, out var singleValue, out var matchedSites))
        {
            match = new BoxedCallMatch(singleValue, firstType, CallDispatch.Direct, matchedSites);
            return true;
        }

        // 多条前驱路径各自写入不同载荷（或不同值类型）到同一栈槽再尾合并到公共调用点：
        // 每条到达点都必须有明确的载荷存储，以便在各路写点写入同一个汇合局部。
        if (sites.Count < 2)
        {
            return false;
        }

        foreach (var site in sites)
        {
            if (site.Payload is null || (site.PayloadIndex is null && site.MergedPayloads.IsDefaultOrEmpty))
            {
                return false;
            }
        }

        var evidence = blocks[sites[0].BlockId].Statements[sites[0].StoreIndex].Evidence;
        var mergedType = sameType
            ? (TypeConstraint)new TypeConstraint.ManagedValue(firstType, evidence)
            : new TypeConstraint.ManagedReference(SystemObject, evidence);
        var mergedLocal = new SemanticExpression.Local(nextLocal++, null, mergedType, evidence);
        var writes = new List<DeferredBoxWrite>();
        var writtenLocations = new HashSet<(int BlockId, int StatementIndex)>();

        foreach (var site in sites)
        {
            if (!site.MergedPayloads.IsDefaultOrEmpty)
            {
                foreach (var (mBlockId, mIndex, mValue) in site.MergedPayloads)
                {
                    if (!writtenLocations.Add((mBlockId, mIndex)))
                    {
                        continue;
                    }

                    var rhs = sameType
                        ? UnwrapEnumPayload(mValue)
                        : TypedBoxOperand(mValue, site.Type);
                    writes.Add(new DeferredBoxWrite(
                        mBlockId,
                        mIndex,
                        ReplaceStatement: true,
                        new SemanticStatement.Assign(mergedLocal, rhs, blocks[mBlockId].Statements[mIndex].Evidence)));
                }
            }
            else if (site.PayloadIndex is { } pIndex && site.Payload is { } pValue)
            {
                if (!writtenLocations.Add((site.BlockId, pIndex)))
                {
                    continue;
                }

                var rhs = sameType
                    ? UnwrapEnumPayload(pValue)
                    : TypedBoxOperand(pValue, site.Type);
                writes.Add(new DeferredBoxWrite(
                    site.BlockId,
                    pIndex,
                    ReplaceStatement: true,
                    new SemanticStatement.Assign(mergedLocal, rhs, blocks[site.BlockId].Statements[pIndex].Evidence)));
            }
        }

        if (writes.Count == 0)
        {
            return false;
        }

        match = sameType
            ? new BoxedCallMatch(mergedLocal, firstType, CallDispatch.Direct, sites, DeferredWrites: writes)
            : new BoxedCallMatch(mergedLocal, SystemObject, CallDispatch.Virtual, sites, DeferredWrites: writes);
        return true;
    }

    private static SemanticExpression UnwrapEnumPayload(SemanticExpression payload) =>
        payload is SemanticExpression.Field { Key.Name: "value__", Receiver: { } owner }
            ? owner
            : payload;

    private static bool TrySitesValue(
        IReadOnlyList<BoxSite> sites,
        SemanticMethod method,
        out SemanticExpression value,
        out IReadOnlyList<BoxSite> matched)
    {
        value = null!;
        matched = [];
        if (sites.Count == 0)
        {
            return false;
        }

        SemanticExpression? common = null;
        foreach (var site in sites)
        {
            if (FindBoxedValue(site, method) is not { } next)
            {
                return false;
            }

            if (common is null)
            {
                common = next;
            }
            else if (!SameBoxedValue(common, next))
            {
                return false;
            }
        }

        value = common!;
        matched = sites;
        return true;
    }

    private static bool TryReachingDefs(
        int localId,
        int blockId,
        int before,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        out List<(SemanticExpression Expression, int BlockId)> defs)
    {
        defs = [];
        return CollectReaching(localId, blockId, before, blocks, predecessors, [], defs)
            && defs.Count > 0;
    }

    private static bool CollectReaching(
        int localId,
        int blockId,
        int before,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        HashSet<int> walking,
        List<(SemanticExpression Expression, int BlockId)> defs)
    {
        if (!blocks.TryGetValue(blockId, out var block))
        {
            return false;
        }

        for (var index = before - 1; index >= 0; index--)
        {
            if (block.Statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: var value
                }
                && id == localId)
            {
                defs.Add((value, blockId));
                return true;
            }
        }

        if (!walking.Add(blockId))
        {
            return true;
        }

        if (!predecessors.TryGetValue(blockId, out var preds) || preds.IsDefaultOrEmpty)
        {
            return false;
        }

        foreach (var pred in preds)
        {
            if (!blocks.TryGetValue(pred, out var predBlock)
                || !CollectReaching(
                    localId,
                    pred,
                    predBlock.Statements.Length,
                    blocks,
                    predecessors,
                    walking,
                    defs))
            {
                return false;
            }
        }

        return true;
    }

    private static SemanticExpression? FindBoxedValue(BoxSite site, SemanticMethod method)
    {
        if (site.Payload is { } payload)
        {
            // 字段折叠有时先把槽里的枚举收成 value__。源码调用的是枚举，不是底层整数。
            return payload is SemanticExpression.Field { Key.Name: "value__", Receiver: { } owner }
                ? owner
                : payload;
        }

        // 绝不退回到"唯一同类型形参"瞎猜——那会把 .ToString()/.GetHashCode() 错挂到无关形参上。
        return null;
    }

    /// <summary>
    /// 尾巴合并之后，值先写好再跳到造对象头和调用的那一块（几个 case 共用 <c>stp klass, #-1; ToString</c>）：沿前驱往回，每条路上最后一次写值那一格的语句。
    /// 有一条路找不到就不认：退到「唯一同类型形参」是猜，猜错了就把调用挂到别的值上。
    /// </summary>
    private static List<(int BlockId, int Index, SemanticExpression Value)>? FindPayloadsBeforeBlock(
        SemanticMethod method,
        SemanticBlock block,
        BoxSlot slot,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var blocks = method.Blocks.ToDictionary(candidate => candidate.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var seen = new HashSet<int>();
        var pending = new Stack<int>(predecessors.GetValueOrDefault(block.Id) ?? []);
        var writes = new List<(int BlockId, int Index, SemanticExpression Value)>();
        if (pending.Count == 0)
        {
            return null;
        }

        while (pending.TryPop(out var id))
        {
            if (!seen.Add(id) || seen.Count > 64 || !blocks.TryGetValue(id, out var current))
            {
                continue;
            }

            var found = false;
            for (var index = current.Statements.Length - 1; index >= 0; index--)
            {
                if (current.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    && TryPayloadSlot(store, assignments, out var written)
                    && written.BaseId == slot.BaseId
                    && written.Offset - slot.Offset == InstanceOffsetFields.ObjectHeader)
                {
                    writes.Add((id, index, store.Arguments[0]));
                    found = true;
                    break;
                }
            }

            if (found)
            {
                continue;
            }

            if (predecessors.GetValueOrDefault(id) is not { Count: > 0 } before)
            {
                return null;
            }

            foreach (var predecessor in before)
            {
                pending.Push(predecessor);
            }
        }

        return writes;
    }

    private static SemanticExpression? FindPayloadInBlock(
        SemanticBlock block,
        BoxSlot slot,
        int compoundIndex,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int? payloadIndex)
    {
        payloadIndex = null;
        var matches = new List<(int Index, SemanticExpression Value, long Delta)>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (block.Statements[index] is not SemanticStatement.StoreIntrinsic
                {
                    Name: "store.unknown"
                } store
                || !TryPayloadSlot(store, assignments, out var payload)
                || payload.BaseId != slot.BaseId)
            {
                continue;
            }

            var delta = payload.Offset - slot.Offset;
            // Il2CppObject 头是两个指针：64 位游戏值在 +16，32 位在 +8。
            // 64 位优先，避免把 monitor 槽当成值。
            if (delta != InstanceOffsetFields.ObjectHeader && delta != 8)
            {
                continue;
            }

            matches.Add((index, store.Arguments[0], delta));
        }

        if (matches.Count == 0)
        {
            return null;
        }

        var wide = matches
            .Where(match => match.Delta == InstanceOffsetFields.ObjectHeader)
            .ToList();
        if (wide.Count > 0)
        {
            matches = wide;
        }

        var chosen = matches
            .Where(match => match.Index < compoundIndex)
            .LastOrDefault();
        if (chosen.Value is null)
        {
            chosen = matches[0];
        }

        payloadIndex = chosen.Index;
        return chosen.Value;
    }

    private static bool TryPayloadSlot(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out BoxSlot slot)
    {
        slot = default;
        if (store.Arguments.Length == 3
            && TryLocalId(store.Arguments[1], assignments, out var baseId)
            && SemanticConstants.TryInt64(store.Arguments[2], out var offset))
        {
            slot = new BoxSlot(baseId, offset);
            return true;
        }

        return false;
    }

    private static bool SameType(TypeConstraint type, TypeKey key) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: { } value } =>
                TypeKey.SameDefinition(value, key),
            TypeConstraint.ManagedReference { Type: { } reference } =>
                TypeKey.SameDefinition(reference, key),
            TypeConstraint.Enum { Type: { } enumeration } =>
                TypeKey.SameDefinition(enumeration, key),
            _ => false
        };

    private static SemanticMethod StripConsumedStores(
        SemanticMethod method,
        HashSet<(int BlockId, int Index)> consumed)
    {
        if (consumed.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (consumed.Contains((block.Id, index)))
                {
                    changed = true;
                    continue;
                }

                statements.Add(block.Statements[index]);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticMethod FinalizeBlocks(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> rewritten,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        List<DeferredBoxWrite> deferredWrites,
        HashSet<(int BlockId, int Index)> consumed)
    {
        var replacements = deferredWrites
            .Where(write => write.ReplaceStatement)
            .GroupBy(write => (write.BlockId, write.StatementIndex))
            .ToDictionary(group => group.Key, group => group.Last().Statement);
        var insertions = deferredWrites
            .Where(write => !write.ReplaceStatement)
            .GroupBy(write => (write.BlockId, write.StatementIndex))
            .ToDictionary(group => group.Key, group => group.Select(item => item.Statement).ToList());

        var finalBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var originalBlock in method.Blocks)
        {
            var block = rewritten.GetValueOrDefault(originalBlock.Id, blocks[originalBlock.Id]);
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = rewritten.ContainsKey(originalBlock.Id);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (consumed.Contains((block.Id, index)))
                {
                    changed = true;
                    continue;
                }

                if (replacements.TryGetValue((block.Id, index), out var replacement))
                {
                    statements.Add(replacement);
                    changed = true;
                }
                else
                {
                    statements.Add(block.Statements[index]);
                }

                if (insertions.TryGetValue((block.Id, index), out var extra))
                {
                    foreach (var added in extra)
                    {
                        statements.Add(added);
                    }

                    changed = true;
                }
            }

            if (changed)
            {
                finalBlocks[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return finalBlocks.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, finalBlocks);
    }

    private static void Consume(
        BoxedCallMatch match,
        HashSet<(int BlockId, int Index)> consumed,
        List<DeferredBoxWrite> deferredWrites)
    {
        var replacedByDeferred = match.DeferredWrites?
            .Where(write => write.ReplaceStatement)
            .Select(write => (write.BlockId, write.StatementIndex))
            .ToHashSet();
        foreach (var site in match.Sites)
        {
            consumed.Add((site.BlockId, site.StoreIndex));
            if (match.ExtraConsumedStore is null
                && site.PayloadIndex is { } payload
                && (replacedByDeferred is null || !replacedByDeferred.Contains((site.BlockId, payload))))
            {
                consumed.Add((site.BlockId, payload));
            }
        }

        if (match.ExtraConsumedStore is { } extra)
        {
            consumed.Add(extra);
        }

        if (match.DeferredWrites is { Count: > 0 } writes)
        {
            deferredWrites.AddRange(writes);
        }
    }

    private static bool SameBoxedValue(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key == second.Key
                && first.IsStatic == second.IsStatic
                && ((first.Receiver, second.Receiver) switch
                {
                    (null, null) => true,
                    ({ } leftReceiver, { } rightReceiver) =>
                        SameBoxedValue(leftReceiver, rightReceiver),
                    _ => false
                }),
            _ => left.Equals(right)
        };

    private static Dictionary<int, ImmutableArray<int>> Predecessors(SemanticMethod method)
    {
        var predecessors = method.Blocks.ToDictionary(
            block => block.Id,
            _ => ImmutableArray.CreateBuilder<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(block.Id);
                }
            }
        }

        return predecessors.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutable());
    }

    private static ImmutableArray<SemanticExpression> UserArguments(
        SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Arguments.IsDefaultOrEmpty)
        {
            return [];
        }

        return [.. intrinsic.Arguments.Where(argument => !IsMetadataUsage(argument))];
    }

    private static bool IsMetadataUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
            || intrinsic.Name.StartsWith("got.", StringComparison.Ordinal)
            || FactDbVirtualDispatchResolver.TryParseUsageName(
                intrinsic.Name,
                out _,
                out _,
                out _)
            || FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out _,
                out _));

    /// <summary>
    /// 栈槽身份就是那个局部。不能跟着赋值解到 <c>sp-80</c> 这种二进制，
    /// 否则 <c>store.compound(..., num2, 8)</c> 和 <c>num3 = num2+8</c> 对不上。
    /// </summary>
    private static bool TryLocalId(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int id)
    {
        if (expression is SemanticExpression.Local local)
        {
            id = local.Id;
            return true;
        }

        var current = Unwrap(expression, assignments);
        if (current is SemanticExpression.Local unwrapped)
        {
            id = unwrapped.Id;
            return true;
        }

        id = -1;
        return false;
    }

    private static string? SimpleName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return name;
        }

        var tick = name.IndexOf('`');
        if (tick >= 0)
        {
            name = name[..tick];
        }

        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        return separator >= 0 ? name[(separator + 2)..] : name;
    }

    private static SemanticExpression Unwrap(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current;
        }

        return current;
    }

    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                values[local.Id] = assign.Value;
            }
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }
}
