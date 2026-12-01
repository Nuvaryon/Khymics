using System.Collections.Generic;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public readonly record struct SharedGenericReturnFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 完整泛型共享的本机函数是 <c>void</c>，结果写在隐藏的 <c>il2cppRetVal</c> 里，
/// 末尾 <c>memcpy(il2cppRetVal, temp, sizeof(T))</c>。降层把缓冲绑成
/// <c>runtime.shared_return</c>；Invoker 折出来的调用若带着同一块
/// <see cref="SemanticExpression.Call.StructureReturn"/>，这次拷贝就是
/// <c>return call()</c>。
/// </summary>
public static class SharedGenericReturnFolding
{
    public static SharedGenericReturnFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var result = ApplyToCalls(method);
        if (ReturnedLocals(result.Method) is { } returned)
        {
            result = new SharedGenericReturnFoldingResult(returned, result.Folded + 1);
        }

        if (MaterializeValueReturnBuffer(result.Method, lookup) is { } materialized)
        {
            result = new SharedGenericReturnFoldingResult(materialized, result.Folded + 1);
        }

        return result;
    }

    /// <summary>
    /// 返回类型是已知布局的值类型（如 <c>UniTask&lt;T&gt;</c> / <c>Enumerator</c> / <c>Nullable&lt;T&gt;</c>），
    /// 机器特化把末尾的 <c>memcpy(il2cppRetVal, &amp;val, sizeof(T))</c> 展开成定长写（<c>store.compound</c> + <c>store.unknown</c>）之后，
    /// 隐藏缓冲 <c>runtime.shared_return</c> 就是返回值的存储。把它物化成一颗返回类型的值类型局部 <c>retVal</c>，
    /// 各处空 <c>return;</c> 改成 <c>return retVal;</c>——后面的 <see cref="AccessPathFolding.SliceLeftoverStores"/> 与
    /// <see cref="FieldwiseValueConstruction"/> 自动把逐字写收成字段写再并回 <c>return uniTask;</c>。
    /// </summary>
    private static SemanticMethod? MaterializeValueReturnBuffer(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        if (lookup is null)
        {
            return null;
        }

        var returnType = method.ReturnType;
        var canMaterialize = returnType switch
        {
            TypeConstraint.ManagedValue { Type: var returnKey } =>
                returnKey is not { Namespace: "System", Name: "Void" }
                && lookup.UnboxedInstanceSize(returnKey, method.Method.DeclaringType) is > 0,
            TypeConstraint.Enum => true,
            TypeConstraint.ManagedReference { Type: { } openKey } =>
                FactDbSemanticAdapters.IsBareTypeParameter(openKey)
                || FullySharedGenericAbi.IsFullySharedGenericType(openKey),
            _ => false
        };
        if (!canMaterialize)
        {
            return null;
        }

        // 收集所有只存放 runtime.shared_return 的纯拷贝局部。
        var assignCounts = new Dictionary<int, int>();
        var singleDefs = new Dictionary<int, SemanticExpression>();
        var hasSharedReturn = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } assign)
            {
                assignCounts[assigned.Id] = assignCounts.GetValueOrDefault(assigned.Id) + 1;
                singleDefs[assigned.Id] = assign.Value;
            }

            if (!hasSharedReturn
                && SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" }))
            {
                hasSharedReturn = true;
            }
        }

        if (!hasSharedReturn)
        {
            return null;
        }

        var bufferLocals = new HashSet<int>();
        var grew = true;
        while (grew)
        {
            grew = false;
            foreach (var (id, def) in singleDefs)
            {
                if (assignCounts.GetValueOrDefault(id) != 1 || bufferLocals.Contains(id))
                {
                    continue;
                }

                if (def is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" }
                    || def is SemanticExpression.Local { Id: var src } && bufferLocals.Contains(src))
                {
                    bufferLocals.Add(id);
                    grew = true;
                }
            }
        }

        bool IsBuffer(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: "runtime.shared_return" }
            || expression is SemanticExpression.Local { Id: var id } && bufferLocals.Contains(id);

        bool IsBufferOrOffset(SemanticExpression expression) =>
            IsBuffer(expression)
            || expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add",
                Arguments: [var baseExpr, var offExpr]
            }
            && IsBuffer(baseExpr)
            && SemanticConstants.TryInt64(offExpr, out _);

        // 只有在至少有一处直接内存写（store.compound / store.unknown / memset / memcpy 目标或 Call.StructureReturn），
        // 且所有对缓冲的使用都是写缓冲、偏移写缓冲、拷贝缓冲、或者作为 StructureReturn 时才物化（不碰仍作为未知调用实参传出的地址）。
        var sawStore = false;
        var hasVoidReturn = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Return { Value: null })
            {
                hasVoidReturn = true;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                && bufferLocals.Contains(target.Id))
            {
                continue;
            }

            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var storeArgs } store)
            {
                var addrIdx = store.Name == "store.compound" ? 2 : 1;
                if (storeArgs.Length > addrIdx && IsBufferOrOffset(storeArgs[addrIdx]))
                {
                    sawStore = true;
                    // 值操作数本身不能引用缓冲地址
                    for (var i = 0; i < addrIdx; i++)
                    {
                        if (SemanticExpressionWalk.All(storeArgs[i]).Any(IsBuffer))
                        {
                            return null;
                        }
                    }

                    continue;
                }
            }

            // 检查 memcpy / memset 写向缓冲，以及 Call.StructureReturn，以及其它地方是否逃逸
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (!IsBuffer(node))
                {
                    continue;
                }

                var safeUse = statement switch
                {
                    SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "memcpy" or "call.memset" or "memset", Arguments: [var dst, ..] } }
                        when ReferenceEquals(dst, node) => true,
                    SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "memcpy" or "call.memset" or "memset", Arguments: [var dst, ..] } }
                        when ReferenceEquals(dst, node) => true,
                    SemanticStatement.Expression { Value: SemanticExpression.Call { StructureReturn: { } sr } }
                        when ReferenceEquals(sr, node) => true,
                    SemanticStatement.Assign { Value: SemanticExpression.Call { StructureReturn: { } sr } }
                        when ReferenceEquals(sr, node) => true,
                    _ => false
                };
                if (safeUse)
                {
                    sawStore = true;
                    continue;
                }

                return null;
            }
        }

        if (!sawStore || !hasVoidReturn)
        {
            return null;
        }

        var retLocal = new SemanticExpression.Local(
            NextLocalId(method),
            "retVal",
            returnType,
            method.Blocks[0].Statements.FirstOrDefault()?.Evidence ?? EvidenceSet.Empty);

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 1);
            if (block.Id == method.EntryBlockId)
            {
                statements.Add(new SemanticStatement.Assign(
                    retLocal,
                    new SemanticExpression.RuntimeIntrinsic("Default", [], returnType, retLocal.Evidence),
                    retLocal.Evidence));
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && bufferLocals.Contains(target.Id))
                {
                    continue;
                }

                if (statement is SemanticStatement.Return { Value: null } ret)
                {
                    statements.Add(new SemanticStatement.Return(retLocal, ret.Evidence));
                    continue;
                }

                statements.Add(SemanticExpressionMap.Map(statement, expression => IsBuffer(expression) ? retLocal : expression));
            }

            rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
        }

        return SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 不是调用的结果（<c>Enum.TryParse(s, out T result); return result;</c>）：<c>memcpy(il2cppRetVal, &amp;result, sizeof(T))</c> 之后就返回，就是返回这个值类型局部。
    /// </summary>
    private static SemanticMethod? ReturnedLocals(SemanticMethod method)
    {
        var assignments = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length - 1; index++)
            {
                if (TryMemcpyToSharedReturn(block.Statements[index], assignments, out var source)
                    && source is SemanticExpression.Local
                    {
                        Type: TypeConstraint.ManagedValue
                            or TypeConstraint.Enum
                            or TypeConstraint.Unknown
                            or TypeConstraint.ManagedReference
                    } localSource
                    && (localSource.Type is not TypeConstraint.ManagedReference { Type: { } refKey }
                        || FactDbSemanticAdapters.IsBareTypeParameter(refKey)
                        || FullySharedGenericAbi.IsFullySharedGenericType(refKey))
                    && ReturnsNothingNext(block.Statements[index + 1], blocks))
                {
                    rewritten[block.Id] = block with
                    {
                        Statements = [.. block.Statements[..index], new SemanticStatement.Return(source, block.Statements[index].Evidence)]
                    };
                    break;
                }
            }
        }

        return rewritten.Count == 0 ? null : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool ReturnsNothingNext(SemanticStatement next, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        next is SemanticStatement.Return { Value: null }
        || next is SemanticStatement.Branch { TargetBlock: var target }
            && blocks.TryGetValue(target, out var tail)
            && tail.Statements is [SemanticStatement.Return { Value: null }];

    private static SharedGenericReturnFoldingResult ApplyToCalls(SemanticMethod method)
    {
        var assignments = SemanticDefinitions.Collect(method);
        var writers = CollectStructureWriters(method, assignments);
        if (writers.Count == 0)
        {
            return new SharedGenericReturnFoldingResult(method, 0);
        }

        var homes = LocateCalls(method);
        var sites = new List<ReturnSite>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (!TryMemcpyToSharedReturn(block.Statements[index], assignments, out var source)
                    || TryReturnedCall(source, writers, assignments) is not { } call)
                {
                    continue;
                }

                sites.Add(new ReturnSite(
                    block.Id,
                    index,
                    call,
                    IsImmediatelyBefore(block, index, call)));
            }
        }

        if (sites.Count == 0)
        {
            return new SharedGenericReturnFoldingResult(method, 0);
        }

        var nextLocal = NextLocalId(method);
        var temps = new Dictionary<SemanticExpression.Call, SemanticExpression>(
            ReferenceEqualityComparer.Instance);
        foreach (var site in sites)
        {
            if (site.Adjacent)
            {
                continue;
            }

            if (homes.TryGetValue(site.Call, out var home)
                && home.Assigned is { } existing)
            {
                temps[site.Call] = existing;
                continue;
            }

            temps[site.Call] = new SemanticExpression.Local(
                nextLocal++,
                site.Call.DisplayName,
                site.Call.Type,
                site.Call.Evidence);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (TrySite(sites, block.Id, index) is { } site)
                {
                    changed = true;
                    var value = site.Adjacent
                        ? site.Call with { StructureReturn = null }
                        : temps[site.Call];
                    statements.Add(new SemanticStatement.Return(value, statement.Evidence));
                    break;
                }

                if (TryHomeCall(statement) is { } homeCall
                    && sites.Exists(item => ReferenceEquals(item.Call, homeCall)))
                {
                    var home = sites.First(item => ReferenceEquals(item.Call, homeCall));
                    if (home.Adjacent)
                    {
                        changed = true;
                        continue;
                    }

                    if (statement is SemanticStatement.Assign assign)
                    {
                        var stripped = homeCall with { StructureReturn = null };
                        if (!ReferenceEquals(assign.Value, stripped))
                        {
                            statements.Add(assign with { Value = stripped });
                            changed = true;
                            continue;
                        }

                        statements.Add(statement);
                        continue;
                    }

                    changed = true;
                    statements.Add(new SemanticStatement.Assign(
                        temps[homeCall],
                        homeCall with { StructureReturn = null },
                        statement.Evidence));
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var current = SemanticReachability.KeepReachable(method, rewritten);
        current = DropEmptyReturnAfterValue(current);
        return new SharedGenericReturnFoldingResult(current, sites.Count);
    }

    private static Dictionary<(int Base, long Offset), List<SemanticExpression.Call>> CollectStructureWriters(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var writers = new Dictionary<(int Base, long Offset), List<SemanticExpression.Call>>();
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.Call { StructureReturn: { } slot } call
                || !TrySlot(slot, assignments, out var key))
            {
                continue;
            }

            if (!writers.TryGetValue(key, out var list))
            {
                list = [];
                writers[key] = list;
            }

            list.Add(call);
        }

        return writers;
    }

    private sealed record ReturnSite(
        int BlockId,
        int Index,
        SemanticExpression.Call Call,
        bool Adjacent);

    private sealed record CallHome(int BlockId, int Index, SemanticExpression? Assigned);

    private static Dictionary<SemanticExpression.Call, CallHome> LocateCalls(SemanticMethod method)
    {
        var homes = new Dictionary<SemanticExpression.Call, CallHome>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (TryHomeCall(block.Statements[index]) is not { } call)
                {
                    continue;
                }

                homes[call] = new CallHome(
                    block.Id,
                    index,
                    block.Statements[index] is SemanticStatement.Assign { Target: { } target }
                        ? target
                        : null);
            }
        }

        return homes;
    }

    private static SemanticExpression.Call? TryHomeCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call call } => call,
            SemanticStatement.Assign { Value: SemanticExpression.Call call } => call,
            SemanticStatement.Return { Value: SemanticExpression.Call call } => call,
            _ => null
        };

    private static ReturnSite? TrySite(List<ReturnSite> sites, int blockId, int index)
    {
        foreach (var site in sites)
        {
            if (site.BlockId == blockId && site.Index == index)
            {
                return site;
            }
        }

        return null;
    }

    private static bool IsImmediatelyBefore(
        SemanticBlock block,
        int memcpyIndex,
        SemanticExpression.Call call)
    {
        for (var index = memcpyIndex - 1; index >= 0; index--)
        {
            if (TryHomeCall(block.Statements[index]) is { } home
                && ReferenceEquals(home, call))
            {
                return true;
            }

            return false;
        }

        return false;
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max + 1;
    }

    private static SemanticExpression.Call? TryReturnedCall(
        SemanticExpression source,
        IReadOnlyDictionary<(int Base, long Offset), List<SemanticExpression.Call>> writers,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (!TrySlot(source, assignments, out var key)
            || !writers.TryGetValue(key, out var calls)
            || calls.Count != 1)
        {
            return null;
        }

        return calls[0];
    }

    private static bool TryMemcpyToSharedReturn(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression source)
    {
        source = default!;
        var value = statement switch
        {
            SemanticStatement.Expression { Value: { } expression } => expression,
            SemanticStatement.Assign { Value: { } assigned } => assigned,
            _ => null
        };
        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.memcpy" or "memcpy",
                Arguments.Length: >= 2
            } memcpy
            || !IsSharedReturn(memcpy.Arguments[0], assignments))
        {
            return false;
        }

        source = memcpy.Arguments[1];
        return true;
    }

    private static bool IsSharedReturn(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Local local
                && assignments.TryGetValue(local.Id, out var definition))
            {
                current = definition;
                continue;
            }

            return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "runtime.shared_return"
            };
        }

        return false;
    }

    private static bool TrySlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out (int Base, long Offset) slot)
    {
        slot = default;
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                if (assignments.TryGetValue(local.Id, out var definition)
                    && definition is SemanticExpression.Binary { Operator: "+" or "-" } binary
                    && binary.Left is SemanticExpression.Local frame
                    && SemanticConstants.TryInt64(binary.Right, out var delta))
                {
                    slot = (frame.Id, binary.Operator == "-" ? -delta : delta);
                    return true;
                }

                slot = (local.Id, 0);
                return true;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "-" } offset
                && offset.Left is SemanticExpression.Local baseLocal
                && SemanticConstants.TryInt64(offset.Right, out var amount))
            {
                slot = (baseLocal.Id, offset.Operator == "-" ? -amount : amount);
                return true;
            }

            return false;
        }

        return false;
    }

    private static SemanticMethod DropEmptyReturnAfterValue(SemanticMethod method)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Length < 2
                || block.Statements[^1] is not SemanticStatement.Return { Value: null }
                || block.Statements[^2] is not SemanticStatement.Return { Value: not null })
            {
                continue;
            }

            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                block.Statements.RemoveAt(block.Statements.Length - 1),
                block.ExceptionSuccessors);
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }
}
