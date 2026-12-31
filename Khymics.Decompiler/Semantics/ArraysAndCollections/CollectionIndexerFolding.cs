using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record CollectionIndexerFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 统一内联 <c>List&lt;T&gt;</c> 索引器（<c>get_Item</c> / <c>set_Item</c>）与 <c>ArgumentOutOfRangeException</c> 边界守卫第一性原理求解器：
/// <list type="number">
/// <item><b>左值与别名严格隔离</b>：全方法预扫描剔除处于 <c>AddressOf</c>（<c>ref/out/in</c>）、嵌套值类型字段赋值左值（如 <c>list._items[i].x = v</c>，防止 <c>CS1612</c>）、或按引用调用实参中的元素访问。</item>
/// <item><b>右值元素读取折叠</b>：将 <c>list._items[i]</c>（含单定义且期间 <c>list</c> 未发生突变的 <c>items = list._items</c> 局部缓存）折叠为内联访问器 <c>list.get_Item(i)</c>（C# 发射器自然输出 <c>list[i]</c>）。</item>
/// <item><b>整元素写入与版本守恒折叠</b>：将 <c>list._items[i] = val</c> 配对同块相邻的 <c>list._version++</c> 折叠为 <c>list.set_Item(i, val)</c>（发射为 <c>list[i] = val</c>）并守恒消去配对版本递增。</item>
/// <item><b>支配范围守卫吸收</b>：当 <c>if ((uint)i &gt;= (uint)list.Count) throw new ArgumentOutOfRangeException();</c> 的存活分支首个可观测效果即为同一接收者与 32 位同余下标的 <c>list[i]</c> 读写时，吸收冗余显式异常守卫（支持无异常边私有访问块安全继承 <c>throwRegion.ExceptionSuccessors</c>）。</item>
/// </list>
/// </summary>
public static class CollectionIndexerFolding
{
    public static CollectionIndexerFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fieldLookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var result = ApplyCore(method, fieldLookup);
        return result.Folded > 0 && SelfCallGuard.Introduced(method, result.Method)
            ? new CollectionIndexerFoldingResult(method, 0)
            : result;
    }

    private static CollectionIndexerFoldingResult ApplyCore(
        SemanticMethod method,
        IInstanceFieldLookup? fieldLookup)
    {
        if (!HasPotentialItemsAccess(method))
        {
            return new CollectionIndexerFoldingResult(method, 0);
        }

        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, fieldLookup);
        var definitions = SemanticDefinitions.Collect(method);
        var listLocals = CollectKnownListLocals(method);
        var (unsafeElements, directAssignTargets) = CollectAddressOrFieldLvalueElements(method);
        var unsafeGetterElements = directAssignTargets.Count == 0
            ? unsafeElements
            : CreateMergedElementSet(unsafeElements, directAssignTargets);
        var safeCachedItems = CollectSafeItemsCacheLocals(method, definitions, listLocals);

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var blockChanged = false;

            // 1) 先折叠整元素写入 `list._items[i] = val`（优先匹配并吸收同块配对的 `list._version++`）
            for (var i = 0; i < statements.Count; i++)
            {
                if (statements[i] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.ArrayElement { Second: null, ExtraIndices.IsDefaultOrEmpty: true } targetElem,
                        Value: var assignedValue
                    } assignStmt
                    || unsafeElements.Contains(targetElem)
                    || !TryResolveListItemsReceiver(targetElem.Array, definitions, listLocals, safeCachedItems, coreLib, out var listReceiver, out var listType))
                {
                    continue;
                }

                var matchedVersionIdx = FindPairedVersionBump(statements, i, listReceiver, definitions);
                var hasDominatingRangeGuard = matchedVersionIdx < 0
                    && HasImmediatePredecessorRangeGuard(method, block, i, listReceiver, targetElem.Index, definitions);
                if (matchedVersionIdx < 0 && !hasDominatingRangeGuard)
                {
                    continue;
                }

                var rewrittenIndex = RewriteExpression(targetElem.Index, unsafeGetterElements, definitions, listLocals, safeCachedItems, fieldLookup, coreLib, ref folded);
                var rewrittenValue = RewriteExpression(assignedValue, unsafeGetterElements, definitions, listLocals, safeCachedItems, fieldLookup, coreLib, ref folded);
                var elemConstraint = ResolveElementConstraint(listType, targetElem.Type, assignStmt.Evidence, fieldLookup);
                var indexConstraint = new TypeConstraint.Integer(32, Signedness.Signed, assignStmt.Evidence);
                var voidConstraint = new TypeConstraint.ManagedValue(new TypeKey(coreLib, "System", "Void"), assignStmt.Evidence);
                var setCall = new SemanticExpression.Call(
                    new MethodKey(listType, "set_Item"),
                    "set_Item",
                    listReceiver,
                    [NormalizeIndex(rewrittenIndex, assignStmt.Evidence), rewrittenValue],
                    CallDispatch.Direct,
                    voidConstraint,
                    assignStmt.Evidence,
                    [indexConstraint, elemConstraint])
                {
                    InlinedAccessor = InlinedAccessorKind.Setter,
                    InlinedField = new FieldKey(listType, "_items")
                };
                statements[i] = new SemanticStatement.Expression(setCall, assignStmt.Evidence);
                folded++;
                blockChanged = true;

                if (matchedVersionIdx >= 0)
                {
                    statements.RemoveAt(matchedVersionIdx);
                    if (matchedVersionIdx < i)
                    {
                        i--;
                    }
                }
            }

            // 2) 折叠所有非左值 / 非取址的 `list._items[i]` 读取为 `list.get_Item(i)`
            for (var i = 0; i < statements.Count; i++)
            {
                var before = statements[i];
                var after = RewriteStatementReads(before, unsafeGetterElements, definitions, listLocals, safeCachedItems, fieldLookup, coreLib, ref folded);
                if (!ReferenceEquals(after, before))
                {
                    statements[i] = after;
                    blockChanged = true;
                }
            }

            if (blockChanged)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        var current = rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);

        // 3) 吸收支配 `list.get_Item(i)` / `list.set_Item(i, v)` 的冗余 `ArgumentOutOfRangeException` 守卫
        var guardFolded = AbsorbDominantIndexerRangeGuards(current, out var guardCleaned);
        if (guardFolded > 0)
        {
            current = guardCleaned;
            folded += guardFolded;
        }

        if (folded == 0)
        {
            return new CollectionIndexerFoldingResult(method, 0);
        }

        // 4) 清理失去所有读点的死 `_items` / `_version` / `_size` 临时局部
        current = PruneDeadItemsAndCountTemporaries(current);
        return new CollectionIndexerFoldingResult(current, folded);
    }

    private static bool HasPotentialItemsAccess(SemanticMethod method)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Field { IsStatic: false, Key.Name: "_items" })
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 收集绝不可折叠为属性 getter <c>list[i]</c> 的 <see cref="SemanticExpression.ArrayElement"/> 实例（按引用相等）：
    /// 1) 自身是 <c>Assign.Target</c>（整元素写入由步骤 1 单独按 <c>set_Item</c> 处理，绝不能当右值 <c>get_Item</c>）；
    /// 2) 嵌套值类型字段赋值的根（<c>list._items[i].field = v</c>，折成 <c>list[i].field = v</c> 会触发 <c>CS1612</c>）；
    /// 3) <c>AddressOf</c> 的目标或其嵌套字段链根（<c>ref list._items[i]</c>）；
    /// 4) 作为调用 / 构造的 <c>ManagedByRef</c>（<c>ref/out/in</c>）实参或其字段链根。
    /// </summary>
    private static HashSet<SemanticExpression.ArrayElement> CreateMergedElementSet(
        HashSet<SemanticExpression.ArrayElement> left,
        HashSet<SemanticExpression.ArrayElement> right)
    {
        var merged = new HashSet<SemanticExpression.ArrayElement>(left, ReferenceEqualityComparer.Instance);
        merged.UnionWith(right);
        return merged;
    }

    private static (HashSet<SemanticExpression.ArrayElement> AddressOrFieldLvalues, HashSet<SemanticExpression.ArrayElement> DirectAssignTargets) CollectAddressOrFieldLvalueElements(SemanticMethod method)
    {
        var excluded = new HashSet<SemanticExpression.ArrayElement>(ReferenceEqualityComparer.Instance);
        var directTargets = new HashSet<SemanticExpression.ArrayElement>(ReferenceEqualityComparer.Instance);

        static void MarkRootArrayElement(SemanticExpression expr, HashSet<SemanticExpression.ArrayElement> set)
        {
            var cur = UnwrapCasts(expr);
            while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } recv })
            {
                cur = UnwrapCasts(recv);
            }

            if (cur is SemanticExpression.ArrayElement arrElem)
            {
                set.Add(arrElem);
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign assign)
                {
                    if (assign.Target is SemanticExpression.ArrayElement directElem)
                    {
                        directTargets.Add(directElem);
                    }
                    else if (assign.Target is SemanticExpression.Field targetField)
                    {
                        // 仅当穿过纯值类型字段链落到数组元素时才构成原地修改元素（若中间穿过引用类型字段如 `list[i].RefObj.x = 1`，C# 中 `list[i].RefObj.x = 1` 完全合法！）
                        var cur = targetField.Receiver;
                        var allValueChain = true;
                        while (cur is SemanticExpression.Field { IsStatic: false } innerField)
                        {
                            if (innerField.Type is not TypeConstraint.ManagedValue)
                            {
                                allValueChain = false;
                                break;
                            }

                            cur = innerField.Receiver;
                        }

                        if (allValueChain && cur is SemanticExpression.ArrayElement lvalueElem
                            && lvalueElem.Type is not TypeConstraint.ManagedReference)
                        {
                            excluded.Add(lvalueElem);
                        }
                    }
                }

                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.AddressOf addr)
                    {
                        MarkRootArrayElement(addr.Target, excluded);
                    }
                    else if (node is SemanticExpression.Call call)
                    {
                        // 值类型元素上的实例方法调用：在语义 IR 中若接收者仍是值类型 ArrayElement 且未装箱，
                        // 为避免可变 struct 方法修改临时副本导致静默语义偏差，当元素明确是 ManagedValue 时保守保留或仅对只读 BCL 方法开放。
                        if (call.Receiver is SemanticExpression.ArrayElement recvElem
                            && recvElem.Type is TypeConstraint.ManagedValue
                            && call.Method?.Name is not ("ToString" or "GetHashCode" or "Equals"))
                        {
                            excluded.Add(recvElem);
                        }

                        if (!call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            for (var i = 0; i < Math.Min(call.Arguments.Length, call.ParameterTypes.Length); i++)
                            {
                                if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                                {
                                    MarkRootArrayElement(call.Arguments[i], excluded);
                                }
                            }
                        }
                    }
                    else if (node is SemanticExpression.NewObject created && !created.ParameterTypes.IsDefaultOrEmpty)
                    {
                        for (var i = 0; i < Math.Min(created.Arguments.Length, created.ParameterTypes.Length); i++)
                        {
                            if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                            {
                                MarkRootArrayElement(created.Arguments[i], excluded);
                            }
                        }
                    }
                }
            }
        }

        return (excluded, directTargets);
    }

    private static Dictionary<int, TypeKey> CollectKnownListLocals(SemanticMethod method)
    {
        var lists = new Dictionary<int, TypeKey>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
                {
                    if (TryDirectListType(target.Type, out var tType))
                    {
                        lists.TryAdd(target.Id, tType);
                    }
                    else if (TryExpressionListType(rhs, lists, out var rType))
                    {
                        lists.TryAdd(target.Id, rType);
                    }
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Local loc && TryDirectListType(loc.Type, out var locListType))
                    {
                        lists.TryAdd(loc.Id, locListType);
                    }
                    else if (expr is SemanticExpression.Call { Receiver: SemanticExpression.Local callRecv, Method: { } mKey }
                        && CollectionAddFolding.IsList(mKey.DeclaringType))
                    {
                        lists.TryAdd(callRecv.Id, mKey.DeclaringType);
                    }
                    else if (expr is SemanticExpression.Field { IsStatic: false, Key: var fKey, Receiver: SemanticExpression.Local fRecv }
                        && CollectionAddFolding.IsList(fKey.DeclaringType))
                    {
                        lists.TryAdd(fRecv.Id, fKey.DeclaringType);
                    }
                }
            }
        }

        return lists;
    }

    /// <summary>
    /// 识别安全的单定义 <c>T[] items = list._items;</c> 缓存局部：
    /// 仅当 (1) <c>items</c> 在全方法中唯一定义为 <c>list._items</c>，
    /// (2) <c>items</c> 的所有读取位置全部是 <c>ArrayElement.Array</c>（不取 <c>items.Length</c>，不把 <c>items</c> 传给其它方法），
    /// 且 (3) 从定义点到每个使用点都在同一基本块内且中间没有可能令 <c>list</c> 扩容/重绑的调用或写入（或者全方法内 <c>list</c> 完全只读），
    /// 才允许将 <c>items[i]</c> 安全折叠回 <c>list[i]</c>。
    /// </summary>
    private static Dictionary<int, (SemanticExpression Receiver, TypeKey ListType)> CollectSafeItemsCacheLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> listLocals)
    {
        var result = new Dictionary<int, (SemanticExpression Receiver, TypeKey ListType)>();
        var assignCounts = new Dictionary<int, int>();
        var defLocations = new Dictionary<int, (int BlockId, int StmtIdx, SemanticExpression Receiver, TypeKey ListType)>();

        foreach (var block in method.Blocks)
        {
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
                {
                    assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
                    if (UnwrapCasts(rhs) is SemanticExpression.Field { IsStatic: false, Key: var fKey, Receiver: { } recv }
                        && fKey.Name == "_items"
                        && TryResolveReceiverListType(recv, fKey.DeclaringType, definitions, listLocals, "mscorlib.dll", out var listType))
                    {
                        defLocations[target.Id] = (block.Id, i, recv, listType);
                    }
                }
            }
        }

        foreach (var (localId, (defBlockId, defIdx, listRecv, listType)) in defLocations)
        {
            if (assignCounts.GetValueOrDefault(localId) != 1)
            {
                continue;
            }

            // 检查所有使用点是否均仅作为 ArrayElement.Array，且是否跨块
            var allUsesAreSubscript = true;
            var sameBlockUsesOnly = true;
            var maxUseIdxInDefBlock = defIdx;

            foreach (var block in method.Blocks)
            {
                for (var i = 0; i < block.Statements.Length; i++)
                {
                    if (block.Id == defBlockId && i == defIdx)
                    {
                        continue;
                    }

                    var stmt = block.Statements[i];
                    if (!MentionsLocalRead(stmt, localId))
                    {
                        continue;
                    }

                    if (block.Id != defBlockId || i < defIdx)
                    {
                        sameBlockUsesOnly = false;
                    }
                    else
                    {
                        maxUseIdxInDefBlock = Math.Max(maxUseIdxInDefBlock, i);
                    }

                    if (!AllLocalOccurrencesAreArrayBase(stmt, localId))
                    {
                        allUsesAreSubscript = false;
                        break;
                    }
                }

                if (!allUsesAreSubscript)
                {
                    break;
                }
            }

            if (!allUsesAreSubscript)
            {
                continue;
            }

            if (sameBlockUsesOnly)
            {
                var defBlock = method.Blocks.First(b => b.Id == defBlockId);
                var mutated = false;
                for (var k = defIdx + 1; k < maxUseIdxInDefBlock; k++)
                {
                    if (MayMutateListOrReceiver(defBlock.Statements[k], listRecv, definitions))
                    {
                        mutated = true;
                        break;
                    }
                }

                if (!mutated)
                {
                    result[localId] = (listRecv, listType);
                }
            }
            else
            {
                // 跨块使用时，要求整个方法体绝不改写该接收者或调用任何非常数只读方法
                var mutatedAnywhere = method.Blocks
                    .SelectMany(b => b.Statements)
                    .Any(s => MayMutateListOrReceiver(s, listRecv, definitions));
                if (!mutatedAnywhere)
                {
                    result[localId] = (listRecv, listType);
                }
            }
        }

        return result;
    }

    private static bool MentionsLocalRead(SemanticStatement stmt, int localId)
    {
        var nodes = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
            ? SemanticExpressionWalk.All(assign.Value)
            : SemanticExpressionWalk.All(stmt);
        return nodes.Any(n => n is SemanticExpression.Local l && l.Id == localId);
    }

    private static bool AllLocalOccurrencesAreArrayBase(SemanticStatement stmt, int localId)
    {
        var totalReads = 0;
        var validSubscriptBases = 0;
        var roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
            ? [assign.Value]
            : SemanticExpressionWalk.Roots(stmt).ToArray();
        foreach (var root in roots)
        {
            foreach (var node in SemanticExpressionWalk.All(root))
            {
                if (node is SemanticExpression.Local l && l.Id == localId)
                {
                    totalReads++;
                }
                else if (node is SemanticExpression.ArrayElement { Second: null, ExtraIndices.IsDefaultOrEmpty: true } elem
                    && UnwrapCasts(elem.Array) is SemanticExpression.Local baseLoc
                    && baseLoc.Id == localId)
                {
                    validSubscriptBases++;
                }
            }
        }

        return totalReads > 0 && totalReads == validSubscriptBases;
    }

    private static bool MayMutateListOrReceiver(
        SemanticStatement stmt,
        SemanticExpression listReceiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var receiverLocals = SemanticExpressionWalk.All(listReceiver).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } && receiverLocals.Contains(target.Id))
        {
            return true;
        }

        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Field { Key.Name: "_items" or "_size" } })
        {
            return true;
        }

        if (stmt is SemanticStatement.StoreIntrinsic)
        {
            return true;
        }

        foreach (var expr in SemanticExpressionWalk.All(stmt))
        {
            if (expr is SemanticExpression.Call call)
            {
                if (call.InlinedAccessor == InlinedAccessorKind.Getter
                    || call.Method?.Name is "get_Count" or "get_Item")
                {
                    continue;
                }

                return true;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic { Name: var name }
                && name.StartsWith("call.", StringComparison.Ordinal))
            {
                return true;
            }
        }

        _ = definitions;
        return false;
    }

    private static SemanticStatement RewriteStatementReads(
        SemanticStatement statement,
        HashSet<SemanticExpression.ArrayElement> unsafeElements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> listLocals,
        IReadOnlyDictionary<int, (SemanticExpression Receiver, TypeKey ListType)> safeCachedItems,
        IInstanceFieldLookup? fieldLookup,
        string coreLib,
        ref int folded)
    {
        var count = folded;
        var rewritten = SemanticExpressionRewrite.StatementReads(
            statement,
            expr => RewriteNode(expr, unsafeElements, definitions, listLocals, safeCachedItems, fieldLookup, coreLib, ref count));
        folded = count;
        return rewritten;
    }

    private static SemanticExpression RewriteExpression(
        SemanticExpression expression,
        HashSet<SemanticExpression.ArrayElement> unsafeElements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> listLocals,
        IReadOnlyDictionary<int, (SemanticExpression Receiver, TypeKey ListType)> safeCachedItems,
        IInstanceFieldLookup? fieldLookup,
        string coreLib,
        ref int folded)
    {
        var count = folded;
        var rewritten = SemanticExpressionMap.Map(
            expression,
            expr => RewriteNode(expr, unsafeElements, definitions, listLocals, safeCachedItems, fieldLookup, coreLib, ref count));
        folded = count;
        return rewritten;
    }

    private static SemanticExpression RewriteNode(
        SemanticExpression expr,
        HashSet<SemanticExpression.ArrayElement> unsafeElements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> listLocals,
        IReadOnlyDictionary<int, (SemanticExpression Receiver, TypeKey ListType)> safeCachedItems,
        IInstanceFieldLookup? fieldLookup,
        string coreLib,
        ref int folded)
    {
        if (expr is not SemanticExpression.ArrayElement { Second: null, ExtraIndices.IsDefaultOrEmpty: true } elem
            || unsafeElements.Contains(elem)
            || !TryResolveListItemsReceiver(elem.Array, definitions, listLocals, safeCachedItems, coreLib, out var listReceiver, out var listType))
        {
            return expr;
        }

        folded++;
        var elemType = ResolveElementConstraint(listType, elem.Type, elem.Evidence, fieldLookup);
        var idxConstraint = new TypeConstraint.Integer(32, Signedness.Signed, elem.Evidence);
        return new SemanticExpression.Call(
            new MethodKey(listType, "get_Item"),
            "get_Item",
            listReceiver,
            [NormalizeIndex(elem.Index, elem.Evidence)],
            CallDispatch.Direct,
            elemType,
            elem.Evidence,
            [idxConstraint])
        {
            InlinedAccessor = InlinedAccessorKind.Getter,
            InlinedField = new FieldKey(listType, "_items")
        };
    }

    private static SemanticExpression NormalizeIndex(SemanticExpression index, EvidenceSet evidence)
    {
        // C# List<T>[int] 下标类型为 int；若机器码将 32 位 int 做了 sign_extend/zero_extend 到 64 位数组寻址，还原回原 32 位有符号整数表达式。
        var current = index;
        while (current is SemanticExpression.Unary
            {
                Operator: "sign_extend" or "zero_extend" or "zext" or "sext" or "cast" or "int_convert" or "uint_convert",
                Type: TypeConstraint.Integer { Width: 64 },
                Operand: { Type: TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } } inner32
            })
        {
            current = inner32;
        }

        if (current is SemanticExpression.Constant { Value: long l and >= 0 and <= int.MaxValue } c)
        {
            return new SemanticExpression.Constant((int)l, new TypeConstraint.Integer(32, Signedness.Signed, evidence), c.Evidence);
        }

        return current;
    }

    private static TypeConstraint ResolveElementConstraint(
        TypeKey listType,
        TypeConstraint fallback,
        EvidenceSet evidence,
        IInstanceFieldLookup? fieldLookup)
    {
        if (listType.Arguments.Length != 1)
        {
            return fallback;
        }

        var elemKey = listType.Arguments[0];
        if (FactDbSemanticAdapters.IsBareTypeParameter(elemKey)
            || JointSolver.SharedStorageFacts.Marker(elemKey))
        {
            return fallback;
        }

        return elemKey.FullName switch
        {
            "System.Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            "System.Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
            "System.SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
            "System.Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
            "System.UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
            "System.Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
            "System.UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
            "System.Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            "System.UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            "System.Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "System.Single" => new TypeConstraint.Float(32, evidence),
            "System.Double" => new TypeConstraint.Float(64, evidence),
            "System.String" => new TypeConstraint.ManagedReference(elemKey, evidence),
            _ => fallback is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference or TypeConstraint.Enum
                ? fallback
                : fieldLookup?.IsValueType(elemKey) == true
                    ? new TypeConstraint.ManagedValue(elemKey, evidence)
                    : new TypeConstraint.ManagedReference(elemKey, evidence)
        };
    }

    private static bool TryResolveListItemsReceiver(
        SemanticExpression arrayExpr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> listLocals,
        IReadOnlyDictionary<int, (SemanticExpression Receiver, TypeKey ListType)> safeCachedItems,
        string coreLib,
        out SemanticExpression listReceiver,
        out TypeKey listType)
    {
        listReceiver = null!;
        listType = default;
        var peeled = UnwrapCasts(arrayExpr);

        if (peeled is SemanticExpression.Field { IsStatic: false, Key: var fKey, Receiver: { } directRecv }
            && fKey.Name == "_items"
            && TryResolveReceiverListType(directRecv, fKey.DeclaringType, definitions, listLocals, coreLib, out listType))
        {
            listReceiver = directRecv;
            return true;
        }

        if (peeled is SemanticExpression.Local loc && safeCachedItems.TryGetValue(loc.Id, out var cached))
        {
            listReceiver = cached.Receiver;
            listType = cached.ListType;
            return true;
        }

        return false;
    }

    private static bool TryResolveReceiverListType(
        SemanticExpression receiver,
        TypeKey fieldDeclaringType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> listLocals,
        string coreLib,
        out TypeKey listType)
    {
        listType = default;
        if (TryExpressionListType(receiver, listLocals, out listType) && !HasErasedElement(listType))
        {
            return true;
        }

        if (receiver is SemanticExpression.Local loc
            && definitions.TryGetValue(loc.Id, out var def)
            && TryExpressionListType(def, listLocals, out var defListType)
            && !HasErasedElement(defListType))
        {
            listType = defListType;
            return true;
        }

        if (CollectionAddFolding.IsList(fieldDeclaringType))
        {
            listType = TryExpressionListType(receiver, listLocals, out var fallbackType) ? fallbackType : fieldDeclaringType;
            return true;
        }

        if (TryExpressionListType(receiver, listLocals, out listType))
        {
            return true;
        }

        _ = coreLib;
        return false;
    }

    private static bool HasErasedElement(TypeKey type) =>
        type.Arguments.IsDefaultOrEmpty
        || type.Arguments.Any(a => a is { Namespace: "System", Name: "Object" } || JointSolver.SharedStorageFacts.Marker(a));

    private static bool TryExpressionListType(
        SemanticExpression expr,
        IReadOnlyDictionary<int, TypeKey> listLocals,
        out TypeKey listType)
    {
        listType = default;
        if (TryDirectListType(expr.Type, out listType))
        {
            return true;
        }

        var peeled = UnwrapCasts(expr);
        if (TryDirectListType(peeled.Type, out listType))
        {
            return true;
        }

        if (peeled is SemanticExpression.Local loc && listLocals.TryGetValue(loc.Id, out listType))
        {
            return true;
        }

        if (peeled is SemanticExpression.NewObject created && CollectionAddFolding.IsList(created.ObjectType))
        {
            listType = created.ObjectType;
            return true;
        }

        return false;
    }

    private static bool TryDirectListType(TypeConstraint type, out TypeKey listType)
    {
        if (type is TypeConstraint.ManagedReference { Type: { } key } && CollectionAddFolding.IsList(key))
        {
            listType = key;
            return true;
        }

        listType = default;
        return false;
    }

    private static int FindPairedVersionBump(
        ImmutableArray<SemanticStatement>.Builder statements,
        int writeIndex,
        SemanticExpression listReceiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // 先向后扫描（BCL 标准顺序：`_items[index] = value; _version++;`），再向前扫描（Clang 重排后 `_version++` 在写槽前）。
        for (var j = writeIndex + 1; j < statements.Count; j++)
        {
            if (IsListVersionIncrement(statements[j], listReceiver, definitions))
            {
                return j;
            }

            if (MayMutateListOrReceiver(statements[j], listReceiver, definitions))
            {
                break;
            }
        }

        for (var j = writeIndex - 1; j >= 0; j--)
        {
            if (IsListVersionIncrement(statements[j], listReceiver, definitions))
            {
                return j;
            }

            if (MayMutateListOrReceiver(statements[j], listReceiver, definitions))
            {
                break;
            }
        }

        return -1;
    }

    private static bool IsListVersionIncrement(
        SemanticStatement statement,
        SemanticExpression expectedReceiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: { } verRecv },
                Value: var rhs
            }
            || !SameListReceiver(verRecv, expectedReceiver, definitions))
        {
            return false;
        }

        var cur = UnwrapCasts(rhs);
        if (cur is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def))
        {
            cur = UnwrapCasts(def);
        }

        if (cur is not SemanticExpression.Binary { Operator: "+" or "add" } add)
        {
            return false;
        }

        SemanticExpression? baseSide = null;
        if (SemanticConstants.TryInt64(UnwrapCasts(add.Right), out var rk) && rk == 1)
        {
            baseSide = UnwrapCasts(add.Left);
        }
        else if (SemanticConstants.TryInt64(UnwrapCasts(add.Left), out var lk) && lk == 1)
        {
            baseSide = UnwrapCasts(add.Right);
        }

        if (baseSide is SemanticExpression.Local baseLoc && definitions.TryGetValue(baseLoc.Id, out var baseDef))
        {
            baseSide = UnwrapCasts(baseDef);
        }

        return baseSide is SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: { } readRecv }
            && SameListReceiver(readRecv, expectedReceiver, definitions);
    }

    private static bool HasImmediatePredecessorRangeGuard(
        SemanticMethod method,
        SemanticBlock storeBlock,
        int storeStmtIdx,
        SemanticExpression listReceiver,
        SemanticExpression indexExpr,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var k = 0; k < storeStmtIdx; k++)
        {
            if (storeBlock.Statements[k] is not SemanticStatement.Assign { Target: SemanticExpression.Local } a
                || !ConditionEvaluation.CanDiscard(a.Value))
            {
                return false;
            }
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var preds = method.Blocks.Where(b => SemanticReachability.Successors(b).Contains(storeBlock.Id)).ToArray();
        if (preds is not [var pred]
            || pred.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
            || branch.TrueBlock == branch.FalseBlock)
        {
            return false;
        }

        var failBlock = branch.TrueBlock == storeBlock.Id ? branch.FalseBlock : branch.TrueBlock;
        if (!JointSolver.ExceptionPathFacts.TryProtectedThrow(failBlock, blocks, "ArgumentOutOfRangeException", out _, out _))
        {
            return false;
        }

        var expectInRangeTrue = branch.TrueBlock == storeBlock.Id;
        return TryMatchListCountBound(branch.Condition, definitions, out var guardedList, out var guardedIndex, out var inRangeWhenTrue)
            && inRangeWhenTrue == expectInRangeTrue
            && SameListReceiver(guardedList, listReceiver, definitions)
            && SameIndex32(guardedIndex, indexExpr, definitions);
    }

    /// <summary>
    /// 吸收支配已折叠 <c>list.get_Item(i)</c> / <c>list.set_Item(i, v)</c> 的冗余
    /// <c>if ((uint)i &gt;= (uint)list.Count) throw new ArgumentOutOfRangeException();</c> 边界守卫。
    /// </summary>
    private static int AbsorbDominantIndexerRangeGuards(
        SemanticMethod method,
        out SemanticMethod updatedMethod)
    {
        updatedMethod = method;
        if (method.Blocks.Count < 2)
        {
            return 0;
        }

        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            return 0;
        }

        var blocks = cfg.Blocks;
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var absorbed = 0;

        foreach (var block in method.Blocks)
        {
            if (rewritten.ContainsKey(block.Id)
                || block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock)
            {
                continue;
            }

            var failsWhenTrue = JointSolver.ExceptionPathFacts.TryProtectedThrow(
                branch.TrueBlock, blocks, "ArgumentOutOfRangeException", out var throwRegion, out _);
            if (!failsWhenTrue
                && !JointSolver.ExceptionPathFacts.TryProtectedThrow(
                    branch.FalseBlock, blocks, "ArgumentOutOfRangeException", out throwRegion, out _))
            {
                continue;
            }

            var overlay = BuildBlockOverlay(block, block.Statements.Length - 1, definitions);
            if (!TryMatchListCountBound(branch.Condition, overlay, out var guardedList, out var guardedIndex, out var inRangeWhenTrue)
                || inRangeWhenTrue == failsWhenTrue)
            {
                continue;
            }

            var failEntry = failsWhenTrue ? branch.TrueBlock : branch.FalseBlock;
            var successEntry = inRangeWhenTrue ? branch.TrueBlock : branch.FalseBlock;
            if (!HasOnlyUnobservedFailureWrites(failEntry, throwRegion, blocks, cfg))
            {
                continue;
            }

            var inherited = new Dictionary<int, SemanticBlock>();
            if (!MustFirstExecuteListIndexer(
                    block,
                    successEntry,
                    throwRegion,
                    guardedList,
                    guardedIndex,
                    blocks,
                    cfg,
                    definitions,
                    inherited)
                || inherited.Keys.Any(rewritten.ContainsKey))
            {
                continue;
            }

            foreach (var (inhId, inhBlk) in inherited)
            {
                rewritten[inhId] = inhBlk;
            }

            rewritten[block.Id] = block with
            {
                Statements = block.Statements.SetItem(
                    block.Statements.Length - 1,
                    new SemanticStatement.Branch(successEntry, branch.Evidence))
            };
            absorbed++;
        }

        if (absorbed > 0)
        {
            updatedMethod = SemanticReachability.KeepReachable(method, rewritten);
        }

        return absorbed;
    }

    private static bool MustFirstExecuteListIndexer(
        SemanticBlock guardBlock,
        int startBlockId,
        SemanticBlock throwRegion,
        SemanticExpression guardedList,
        SemanticExpression guardedIndex,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<int, SemanticBlock> inherited)
    {
        var guardSameAsThrow = JointSolver.ExceptionPathFacts.SameHandlers(guardBlock, throwRegion, blocks);
        if (!guardBlock.ExceptionSuccessors.IsDefaultOrEmpty && !guardSameAsThrow)
        {
            return false;
        }

        var depLocals = SemanticExpressionWalk.All(guardedList)
            .Concat(SemanticExpressionWalk.All(guardedIndex))
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .ToHashSet();

        var visiting = new HashSet<int>();
        var memo = new Dictionary<int, bool>();
        return VerifyBlock(startBlockId, guardBlock.Id, 0);

        bool VerifyBlock(int blockId, int fromPredId, int depth)
        {
            if (depth > 8 || blockId == cfg.EntryBlockId || !blocks.TryGetValue(blockId, out var block))
            {
                return false;
            }

            if (memo.TryGetValue(blockId, out var cached))
            {
                return cached;
            }

            if (!visiting.Add(blockId))
            {
                return false;
            }

            var sameHandlers = JointSolver.ExceptionPathFacts.SameHandlers(throwRegion, block, blocks);
            if (!sameHandlers && !block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                visiting.Remove(blockId);
                return memo[blockId] = false;
            }

            var overlay = BuildBlockOverlay(block, block.Statements.Length, definitions);
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (FirstObservableEffect(stmt) is { } firstEffect)
                {
                    visiting.Remove(blockId);
                    if (!IsMatchingIndexerCall(firstEffect, guardedList, guardedIndex, overlay))
                    {
                        return memo[blockId] = false;
                    }

                    if (sameHandlers)
                    {
                        return memo[blockId] = true;
                    }

                    // 访问块自身无异常边时，仅在单前驱私有块上安全继承 throwRegion.ExceptionSuccessors
                    if (block.ExceptionSuccessors.IsDefaultOrEmpty
                        && cfg.PredecessorsOf(blockId) is [var onlyPred]
                        && onlyPred == fromPredId
                        && !throwRegion.ExceptionSuccessors.IsDefaultOrEmpty)
                    {
                        inherited[blockId] = block with { ExceptionSuccessors = throwRegion.ExceptionSuccessors };
                        return memo[blockId] = true;
                    }

                    return memo[blockId] = false;
                }

                if (stmt is SemanticStatement.Branch jump)
                {
                    var ok = VerifyBlock(jump.TargetBlock, blockId, depth + 1);
                    visiting.Remove(blockId);
                    return memo[blockId] = ok;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (target.Type is TypeConstraint.ManagedByRef
                        || depLocals.Contains(target.Id)
                        || !ConditionEvaluation.CanDiscard(assign.Value))
                    {
                        visiting.Remove(blockId);
                        return memo[blockId] = false;
                    }

                    continue;
                }

                visiting.Remove(blockId);
                return memo[blockId] = false;
            }

            visiting.Remove(blockId);
            return memo[blockId] = false;
        }
    }

    private static SemanticExpression? FirstObservableEffect(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } nonLocalAssign)
        {
            foreach (var root in SemanticExpressionWalk.Roots(nonLocalAssign))
            {
                if (FirstObservableNode(root) is { } subEffect)
                {
                    return subEffect;
                }
            }

            return nonLocalAssign.Target;
        }

        if (statement is SemanticStatement.StoreIntrinsic or SemanticStatement.IndirectBranch or SemanticStatement.Throw)
        {
            return new SemanticExpression.Unknown("non-indexer-effect", null, new TypeConstraint.Unknown(statement.Evidence), statement.Evidence);
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            if (FirstObservableNode(root) is { } effect)
            {
                return effect;
            }
        }

        return null;
    }

    private static SemanticExpression? FirstObservableNode(SemanticExpression node)
    {
        if (IsListIndexerCall(node))
        {
            foreach (var child in SemanticExpressionWalk.Children(node))
            {
                if (FirstObservableNode(child) is { } childEffect)
                {
                    return childEffect;
                }
            }

            return node;
        }

        if (ConditionEvaluation.CanDiscard(node))
        {
            return null;
        }

        while (true)
        {
            if (IsListIndexerCall(node))
            {
                foreach (var child in SemanticExpressionWalk.Children(node))
                {
                    if (FirstObservableNode(child) is { } childEffect)
                    {
                        return childEffect;
                    }
                }

                return node;
            }

            if (node is SemanticExpression.Binary { Operator: "&&" or "||" or "??" } lazy)
            {
                node = lazy.Left;
                continue;
            }

            if (node is SemanticExpression.RuntimeIntrinsic { Arguments: [var test, ..] } sel
                && SemanticSubstitution.IsSelect(sel.Name))
            {
                node = test;
                continue;
            }

            if (node is not (SemanticExpression.Call or SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.Field))
            {
                return node;
            }

            var firstEffectChild = SemanticExpressionWalk.Children(node)
                .Select(FirstObservableNode)
                .FirstOrDefault(e => e is not null);
            return firstEffectChild ?? node;
        }
    }

    private static bool IsListIndexerCall(SemanticExpression expr) =>
        expr is SemanticExpression.Call
        {
            Receiver: not null,
            Method: { Name: "get_Item" or "set_Item", DeclaringType: var dt }
        } && CollectionAddFolding.IsList(dt);

    private static bool IsMatchingIndexerCall(
        SemanticExpression effect,
        SemanticExpression guardedList,
        SemanticExpression guardedIndex,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        effect is SemanticExpression.Call
        {
            Receiver: { } callRecv,
            Method: { Name: "get_Item" or "set_Item", DeclaringType: var dt },
            Arguments.Length: >= 1
        } call
        && CollectionAddFolding.IsList(dt)
        && SameListReceiver(callRecv, guardedList, definitions)
        && SameIndex32(call.Arguments[0], guardedIndex, definitions);

    private static bool TryMatchListCountBound(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression listReceiver,
        out SemanticExpression indexExpr,
        out bool inRangeWhenTrue)
    {
        listReceiver = null!;
        indexExpr = null!;
        inRangeWhenTrue = false;

        var negated = false;
        var current = condition;
        while (current is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
        {
            negated = !negated;
            current = inner;
        }

        if (current is not SemanticExpression.Binary cmp)
        {
            return false;
        }

        // List<T>.get_Item / set_Item 边界检查固定为 32 位无符号比较 `(uint)index >= (uint)_size`（含零扩展至 64 位无符号比较 `(ulong)(uint)i >= (ulong)(uint)count`）。
        var isUnsigned = cmp.Operator.EndsWith('u')
            || IsUnsigned32Extended(cmp.Left) && IsUnsigned32Extended(cmp.Right);
        if (!isUnsigned)
        {
            return false;
        }

        var op = cmp.Operator.TrimEnd('u');
        if (op is not ("<" or ">=" or ">" or "<="))
        {
            return false;
        }

        var leftCount = TryExtractListCountOwner(cmp.Left, definitions, out var leftOwner);
        var rightCount = TryExtractListCountOwner(cmp.Right, definitions, out var rightOwner);
        if (leftCount == rightCount)
        {
            return false;
        }

        if (rightCount)
        {
            // index op count
            if (op is not ("<" or ">="))
            {
                return false;
            }

            listReceiver = rightOwner;
            indexExpr = Peel32BitWidthConversions(cmp.Left);
            inRangeWhenTrue = (op == "<") != negated;
            return ConditionEvaluation.CanDiscard(indexExpr);
        }
        else
        {
            // count op index -> count > index (in range) 或 count <= index (out of range)
            if (op is not (">" or "<="))
            {
                return false;
            }

            listReceiver = leftOwner;
            indexExpr = Peel32BitWidthConversions(cmp.Right);
            inRangeWhenTrue = (op == ">") != negated;
            return ConditionEvaluation.CanDiscard(indexExpr);
        }
    }

    private static bool IsUnsigned32Extended(SemanticExpression expr)
    {
        if (expr.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: >= 32 })
        {
            return true;
        }

        var cur = expr;
        while (cur is SemanticExpression.Unary
            {
                Operator: "zero_extend" or "zext" or "uint_convert" or "cast",
                Type: TypeConstraint.Integer { Width: >= 32 } t,
                Operand: var inner
            })
        {
            if (t.Signedness == Signedness.Unsigned)
            {
                return true;
            }

            cur = inner;
        }

        return false;
    }

    private static bool TryExtractListCountOwner(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression owner)
    {
        owner = null!;
        var cur = Peel32BitWidthConversions(expr);
        var seen = new HashSet<int>();
        while (cur is SemanticExpression.Local loc
               && seen.Add(loc.Id)
               && definitions.TryGetValue(loc.Id, out var def))
        {
            cur = Peel32BitWidthConversions(def);
        }

        if (cur is SemanticExpression.Call
            {
                Receiver: { } callRecv,
                Arguments.IsEmpty: true,
                Method: { Name: "get_Count", DeclaringType: var dt }
            } && CollectionAddFolding.IsList(dt))
        {
            owner = callRecv;
            return true;
        }

        if (cur is SemanticExpression.Field
            {
                IsStatic: false,
                Key: { Name: "_size" or "Count", DeclaringType: var fdt },
                Receiver: { } fieldRecv
            } && CollectionAddFolding.IsList(fdt))
        {
            owner = fieldRecv;
            return true;
        }

        return false;
    }

    private static SemanticExpression Peel32BitWidthConversions(SemanticExpression expr)
    {
        var cur = expr;
        while (cur is SemanticExpression.Unary
            {
                Operator: "cast" or "uint_convert" or "int_convert" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc",
                Type: TypeConstraint.Integer { Width: >= 32 },
                Operand: { Type: TypeConstraint.Integer { Width: >= 32 } } inner
            })
        {
            cur = inner;
        }

        if (cur is SemanticExpression.Binary { Operator: "&" or "and" } andExpr)
        {
            if (SemanticConstants.TryInt64(andExpr.Right, out var m1) && m1 == uint.MaxValue)
            {
                return Peel32BitWidthConversions(andExpr.Left);
            }

            if (SemanticConstants.TryInt64(andExpr.Left, out var m2) && m2 == uint.MaxValue)
            {
                return Peel32BitWidthConversions(andExpr.Right);
            }
        }

        return cur;
    }

    private static bool SameIndex32(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var a = Peel32BitWidthConversions(left);
        var b = Peel32BitWidthConversions(right);
        if (SameSimpleValue(a, b))
        {
            return true;
        }

        if (a is SemanticExpression.Local la && definitions.TryGetValue(la.Id, out var da))
        {
            a = Peel32BitWidthConversions(da);
        }

        if (b is SemanticExpression.Local lb && definitions.TryGetValue(lb.Id, out var db))
        {
            b = Peel32BitWidthConversions(db);
        }

        return SameSimpleValue(a, b);
    }

    private static bool SameSimpleValue(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local l, SemanticExpression.Local r) => l.Id == r.Id,
            (SemanticExpression.Parameter l, SemanticExpression.Parameter r) => l.Index == r.Index,
            (SemanticExpression.Constant, SemanticExpression.Constant) =>
                SemanticConstants.TryInt64(left, out var lv) && SemanticConstants.TryInt64(right, out var rv) && (int)lv == (int)rv,
            (SemanticExpression.Field l, SemanticExpression.Field r) =>
                l.IsStatic == r.IsStatic
                && l.Key.Name == r.Key.Name
                && TypeKey.SameDefinition(l.Key.DeclaringType, r.Key.DeclaringType)
                && ((l.Receiver is null && r.Receiver is null)
                    || (l.Receiver is not null && r.Receiver is not null && SameSimpleValue(UnwrapCasts(l.Receiver), UnwrapCasts(r.Receiver)))),
            _ => false
        };

    private static bool SameListReceiver(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var a = UnwrapCasts(left);
        var b = UnwrapCasts(right);
        if (SameSimpleValue(a, b))
        {
            return true;
        }

        var seenA = new HashSet<int>();
        while (a is SemanticExpression.Local la
               && seenA.Add(la.Id)
               && definitions.TryGetValue(la.Id, out var da)
               && UnwrapCasts(da) is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
        {
            a = UnwrapCasts(da);
        }

        var seenB = new HashSet<int>();
        while (b is SemanticExpression.Local lb
               && seenB.Add(lb.Id)
               && definitions.TryGetValue(lb.Id, out var db)
               && UnwrapCasts(db) is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field)
        {
            b = UnwrapCasts(db);
        }

        return SameSimpleValue(a, b);
    }

    private static bool HasOnlyUnobservedFailureWrites(
        int failureEntry,
        SemanticBlock throwRegion,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticCfg cfg)
    {
        var path = new HashSet<int>();
        var writes = new HashSet<int>();
        var cur = failureEntry;
        while (path.Add(cur) && blocks.TryGetValue(cur, out var blk))
        {
            foreach (var s in blk.Statements)
            {
                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local loc })
                {
                    writes.Add(loc.Id);
                }
            }

            if (blk.Statements.LastOrDefault() is not SemanticStatement.Branch jump)
            {
                break;
            }

            cur = jump.TargetBlock;
        }

        if (writes.Count == 0 || throwRegion.ExceptionSuccessors.IsDefaultOrEmpty)
        {
            return true;
        }

        var visited = new HashSet<int>();
        var queue = new Queue<int>();
        foreach (var eh in throwRegion.ExceptionSuccessors)
        {
            if (visited.Add(eh))
            {
                queue.Enqueue(eh);
            }
        }

        while (queue.Count > 0)
        {
            var id = queue.Dequeue();
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (SemanticExpressionWalk.All(assign.Value).Any(n => n is SemanticExpression.Local l && writes.Contains(l.Id)))
                    {
                        return false;
                    }

                    writes.Remove(target.Id);
                    if (writes.Count == 0)
                    {
                        return true;
                    }

                    continue;
                }

                if (SemanticExpressionWalk.All(stmt).Any(n => n is SemanticExpression.Local l && writes.Contains(l.Id)))
                {
                    return false;
                }
            }

            foreach (var succ in cfg.SuccessorsOf(id))
            {
                if (visited.Add(succ))
                {
                    queue.Enqueue(succ);
                }
            }

            foreach (var eh in block.ExceptionSuccessors)
            {
                if (visited.Add(eh))
                {
                    queue.Enqueue(eh);
                }
            }
        }

        return true;
    }

    private static DefinitionOverlay BuildBlockOverlay(
        SemanticBlock block,
        int exclusiveEnd,
        IReadOnlyDictionary<int, SemanticExpression> globalDefs)
    {
        var localDefs = new Dictionary<int, SemanticExpression>();
        for (var i = 0; i < exclusiveEnd && i < block.Statements.Length; i++)
        {
            if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local loc } assign)
            {
                localDefs[loc.Id] = assign.Value;
            }
        }

        return new DefinitionOverlay(localDefs, globalDefs);
    }

    private static SemanticMethod PruneDeadItemsAndCountTemporaries(SemanticMethod method)
    {
        var current = method;
        for (var pass = 0; pass < 3; pass++)
        {
            var readIds = new HashSet<int>();
            foreach (var blk in current.Blocks)
            {
                foreach (var stmt in blk.Statements)
                {
                    var walked = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                        ? SemanticExpressionWalk.All(assign.Value)
                        : SemanticExpressionWalk.All(stmt);
                    foreach (var loc in walked.OfType<SemanticExpression.Local>())
                    {
                        readIds.Add(loc.Id);
                    }
                }
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var blk in current.Blocks)
            {
                var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
                var changed = false;
                foreach (var stmt in blk.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var rhs }
                        && !readIds.Contains(loc.Id)
                        && IsDiscardableListHeaderRead(rhs))
                    {
                        changed = true;
                        continue;
                    }

                    builder.Add(stmt);
                }

                if (changed)
                {
                    rewritten[blk.Id] = blk with { Statements = builder.ToImmutable() };
                }
            }

            if (rewritten.Count == 0)
            {
                break;
            }

            current = SemanticReachability.KeepReachable(current, rewritten);
        }

        return current;
    }

    private static bool IsDiscardableListHeaderRead(SemanticExpression rhs)
    {
        var peeled = UnwrapCasts(rhs);
        return peeled switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field { IsStatic: false, Key.Name: "_items" or "_size" or "_version" or "Count", Receiver: { } r }
                => ConditionEvaluation.CanDiscard(r),
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Arguments.IsEmpty: true, Receiver: { } r }
                => ConditionEvaluation.CanDiscard(r),
            SemanticExpression.Binary { Operator: "+" or "-" or "add" or "sub" } bin
                => IsDiscardableListHeaderRead(bin.Left) && IsDiscardableListHeaderRead(bin.Right),
            _ => false
        };
    }

    private static SemanticExpression UnwrapCasts(SemanticExpression expr)
    {
        var cur = expr;
        while (cur is SemanticExpression.Unary
            {
                Operator: "cast" or "as" or "conv" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc" or "int_convert" or "uint_convert",
                Operand: var inner
            })
        {
            cur = inner;
        }

        return cur;
    }

    private sealed class DefinitionOverlay(
        Dictionary<int, SemanticExpression> localOverlay,
        IReadOnlyDictionary<int, SemanticExpression> fallback)
        : IReadOnlyDictionary<int, SemanticExpression>
    {
        public SemanticExpression this[int key] =>
            localOverlay.TryGetValue(key, out var val) ? val : fallback[key];

        public IEnumerable<int> Keys => localOverlay.Keys.Concat(fallback.Keys).Distinct();
        public IEnumerable<SemanticExpression> Values => Keys.Select(k => this[k]);
        public int Count => Keys.Count();
        public bool ContainsKey(int key) => localOverlay.ContainsKey(key) || fallback.ContainsKey(key);

        public bool TryGetValue(int key, out SemanticExpression value)
        {
            if (localOverlay.TryGetValue(key, out value!))
            {
                return true;
            }

            return fallback.TryGetValue(key, out value!);
        }

        public IEnumerator<KeyValuePair<int, SemanticExpression>> GetEnumerator() =>
            Keys.Select(k => new KeyValuePair<int, SemanticExpression>(k, this[k])).GetEnumerator();

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }
}
