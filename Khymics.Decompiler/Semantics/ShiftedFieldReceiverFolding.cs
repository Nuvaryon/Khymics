using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 还原 LLVM InstCombine 的「预偏移内部指针汇合后再读字段」优化：
/// 当源码为 <c>c ? obj.fieldA : obj.fieldB</c>（其中 <c>off(fieldA) = d1 + U</c>、<c>off(fieldB) = d2 + U</c>）时，
/// Clang 生成 <c>p = select/phi(base1 + d1, base2 + d2); … = *(p + U)</c>。
/// 降层常把 <c>*(p + U)</c> 提前解成字段链 <c>p.F1…Fk</c>（偏移和为 <c>U</c>），导致被偏移后的臂静默读错字段并残留指针加法。
///
/// 本趟按纯字段偏移代数 <c>(base + delta).F ≡ FieldAt(base, delta + offset(F))</c> 将每一臂还原为对应字段读：
/// 仅当 <c>p</c> 至少有一臂带非零偏移、所有臂都能在 <c>delta + U</c> 处解析出与原字段同类型的合法字段、
/// 且 <c>p</c> 自身不被用于其他无关用途时改写。通用覆盖单块 <c>ssa.select</c> 与多块 PHI。
/// </summary>
public static class ShiftedFieldReceiverFolding
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup, out int folded)
    {
        ArgumentNullException.ThrowIfNull(method);
        folded = 0;
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        var allWrites = CollectWrites(method);
        var inferredOwnerTypes = CollectFieldReceiverOwnerTypes(method);
        var readCounts = CollectLocalReadCounts(method);

        // 先收集所有根为 Local 的最外层 Field 链（含单层与嵌套，如 x.config.unitName）。
        // 记录每个根 Local 被作为此类字段链访问时的所有不同链（要求所有读取都走同一条偏移链，避免破坏其他用途）。
        var chainsByRoot = new Dictionary<int, List<ChainUse>>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                CollectOutermostFieldChains(stmt, chainsByRoot);
            }
        }

        var localReplacements = new Dictionary<int, (SemanticExpression.Local NewLocal, Dictionary<(int BlockId, int Index), SemanticExpression> ArmValues)>();
        var selectFieldReplacements = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
        var nextLocal = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

        foreach (var (rootId, uses) in chainsByRoot)
        {
            if (!allWrites.TryGetValue(rootId, out var writes) || writes.Count == 0)
            {
                continue;
            }

            // 要求该根局部只被用于这些字段链（没有别的直接读取或写内存基址逃逸）。
            if (readCounts.GetValueOrDefault(rootId) != uses.Count)
            {
                continue;
            }

            // 所有读取必须使用同一段字段偏移链。
            var firstUse = uses[0];
            if (TotalFieldOffset(firstUse.Chain, lookup, context) is not { } fieldOffset)
            {
                continue;
            }

            if (uses.Any(u => TotalFieldOffset(u.Chain, lookup, context) != fieldOffset
                || !SameResultType(u.OuterField.Type, firstUse.OuterField.Type)))
            {
                continue;
            }

            // 单定义且直接为 ssa.select / cselect：直接内联替换每个字段链为 ssa.select(cond, fieldT, fieldF)。
            if (writes.Count == 1
                && writes[0].Value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" } selectExpr)
            {
                var sawNonZero = false;
                if (TryResolveArmExpression(
                        selectExpr,
                        fieldOffset,
                        firstUse.OuterField.Type,
                        definitions,
                        inferredOwnerTypes,
                        lookup,
                        context,
                        ref sawNonZero,
                        depth: 0) is { } resolvedSelect
                    && sawNonZero)
                {
                    foreach (var use in uses)
                    {
                        selectFieldReplacements[use.OuterField] = resolvedSelect;
                    }

                    folded += uses.Count;
                    continue;
                }
            }

            // 多块 PHI（或带偏移的单定义写）：把每条对 rootId 的赋值改写为向新值局部赋解析出的字段表达式。
            var sawShift = false;
            var resolvedArms = new Dictionary<(int BlockId, int Index), SemanticExpression>();
            var allOk = true;
            foreach (var write in writes)
            {
                var resolved = TryResolveArmExpression(
                    write.Value,
                    fieldOffset,
                    firstUse.OuterField.Type,
                    definitions,
                    inferredOwnerTypes,
                    lookup,
                    context,
                    ref sawShift,
                    depth: 0);
                if (resolved is null)
                {
                    allOk = false;
                    break;
                }

                resolvedArms[(write.BlockId, write.StatementIndex)] = resolved;
            }

            if (!allOk || !sawShift)
            {
                continue;
            }

            var valueLocal = new SemanticExpression.Local(
                nextLocal++,
                null,
                firstUse.OuterField.Type,
                firstUse.OuterField.Evidence);
            localReplacements[rootId] = (valueLocal, resolvedArms);
            foreach (var use in uses)
            {
                selectFieldReplacements[use.OuterField] = valueLocal;
            }

            folded += uses.Count;
        }

        if (folded == 0)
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
                var stmt = block.Statements[index];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal } assign
                    && localReplacements.TryGetValue(targetLocal.Id, out var plan)
                    && plan.ArmValues.TryGetValue((block.Id, index), out var armValue))
                {
                    statements.Add(assign with { Target = plan.NewLocal, Value = armValue });
                    changed = true;
                    continue;
                }

                var mapped = SemanticExpressionRewrite.Statement(stmt, expr =>
                    selectFieldReplacements.TryGetValue(expr, out var replacement) ? replacement : expr);
                changed |= !ReferenceEquals(mapped, stmt);
                statements.Add(mapped);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten.Count == 0
            ? method
            : DeadLocalElimination.Apply(SemanticReachability.KeepReachable(method, rewritten)).Method;
    }

    private sealed record ChainUse(SemanticExpression.Field OuterField, List<SemanticExpression.Field> Chain);

    private static void CollectOutermostFieldChains(SemanticStatement stmt, Dictionary<int, List<ChainUse>> byRoot)
    {
        foreach (var root in SemanticExpressionWalk.Roots(stmt))
        {
            Walk(root, insideFieldReceiver: false);
        }

        void Walk(SemanticExpression expr, bool insideFieldReceiver)
        {
            if (expr is SemanticExpression.Field { IsStatic: false } field)
            {
                if (!insideFieldReceiver && TryExtractLocalRootChain(field, out var rootId, out var chain))
                {
                    if (!byRoot.TryGetValue(rootId, out var list))
                    {
                        list = [];
                        byRoot[rootId] = list;
                    }

                    list.Add(new ChainUse(field, chain));
                    return;
                }

                if (field.Receiver is not null)
                {
                    Walk(field.Receiver, insideFieldReceiver: true);
                }

                return;
            }

            foreach (var child in SemanticExpressionWalk.Children(expr))
            {
                Walk(child, insideFieldReceiver: false);
            }
        }
    }

    private static bool TryExtractLocalRootChain(
        SemanticExpression.Field outer,
        out int rootLocalId,
        out List<SemanticExpression.Field> chain)
    {
        rootLocalId = 0;
        var reversed = new List<SemanticExpression.Field>();
        SemanticExpression? current = outer;
        while (current is SemanticExpression.Field { IsStatic: false } f)
        {
            reversed.Add(f);
            current = f.Receiver;
        }

        if (current is SemanticExpression.Local local && reversed.Count > 0)
        {
            reversed.Reverse();
            rootLocalId = local.Id;
            chain = reversed;
            return true;
        }

        chain = [];
        return false;
    }

    private static long? TotalFieldOffset(
        List<SemanticExpression.Field> chain,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        long total = 0;
        for (var i = 0; i < chain.Count; i++)
        {
            var field = chain[i];
            long? step = lookup.InstanceFieldOffset(field.Key.DeclaringType, field.Key, context)
                ?? lookup.InstanceFieldOffset(field.Key);
            if (step is null)
            {
                step = UnboxedFieldOffset(field.Key, lookup, context);
            }

            if (step is null)
            {
                return null;
            }

            total += step.Value;
        }

        return total;
    }

    private static long? UnboxedFieldOffset(FieldKey key, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (lookup.CompleteUnboxedInstanceFields(key.DeclaringType, context) is { } fields)
        {
            foreach (var (offset, binding) in fields)
            {
                if (string.Equals(binding.Key.Name, key.Name, StringComparison.Ordinal))
                {
                    return offset;
                }
            }
        }

        return null;
    }

    private static SemanticExpression? TryResolveArmExpression(
        SemanticExpression expr,
        long targetOffset,
        TypeConstraint expectedType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> inferredOwnerTypes,
        IInstanceFieldLookup lookup,
        TypeKey context,
        ref bool sawNonZeroShift,
        int depth)
    {
        if (depth > 8)
        {
            return null;
        }

        var current = SemanticDefinitions.Deref(expr, definitions);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: ("ssa.select" or "cselect") and var selectName,
                Arguments: [var cond, var whenTrue, var whenFalse]
            } select)
        {
            var resolvedTrue = TryResolveArmExpression(
                whenTrue, targetOffset, expectedType, definitions, inferredOwnerTypes, lookup, context, ref sawNonZeroShift, depth + 1);
            var resolvedFalse = TryResolveArmExpression(
                whenFalse, targetOffset, expectedType, definitions, inferredOwnerTypes, lookup, context, ref sawNonZeroShift, depth + 1);
            if (resolvedTrue is null || resolvedFalse is null)
            {
                return null;
            }

            return new SemanticExpression.RuntimeIntrinsic(
                selectName,
                [cond, resolvedTrue, resolvedFalse],
                expectedType,
                select.Evidence);
        }

        var (baseExpr, delta) = PeelPointerShift(expr, definitions, 0);
        if (delta != 0)
        {
            sawNonZeroShift = true;
        }

        var combinedOffset = targetOffset + delta;
        if (combinedOffset < 0)
        {
            return null;
        }

        var ownerType = OwnerTypeOf(baseExpr, inferredOwnerTypes);
        if (ownerType is not { } owner)
        {
            return null;
        }

        var resolvedField = ResolveFieldAtOffset(baseExpr, owner, combinedOffset, expectedType, lookup, context, expr.Evidence, 0);
        return resolvedField;
    }

    private static (SemanticExpression Base, long Delta) PeelPointerShift(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 8)
        {
            return (expr, 0);
        }

        var current = SemanticDefinitions.Deref(expr, definitions);
        if (current is SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right } bin)
        {
            var sign = bin.Operator == "+" ? 1L : -1L;
            if (SemanticConstants.TryInt64(right, out var rConst))
            {
                var (innerBase, innerDelta) = PeelPointerShift(left, definitions, depth + 1);
                return (innerBase, innerDelta + sign * rConst);
            }

            if (bin.Operator == "+" && SemanticConstants.TryInt64(left, out var lConst))
            {
                var (innerBase, innerDelta) = PeelPointerShift(right, definitions, depth + 1);
                return (innerBase, innerDelta + lConst);
            }
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or WritebackFolding.AddressWriteback,
                Arguments: [var a, var b]
            })
        {
            if (SemanticConstants.TryInt64(b, out var bConst))
            {
                var (innerBase, innerDelta) = PeelPointerShift(a, definitions, depth + 1);
                return (innerBase, innerDelta + bConst);
            }

            if (SemanticConstants.TryInt64(a, out var aConst))
            {
                var (innerBase, innerDelta) = PeelPointerShift(b, definitions, depth + 1);
                return (innerBase, innerDelta + aConst);
            }
        }

        return (expr, 0);
    }

    private static TypeKey? OwnerTypeOf(SemanticExpression expr, IReadOnlyDictionary<int, TypeKey> inferredOwnerTypes) =>
        expr.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } r } => r,
            TypeConstraint.ManagedValue { Type: { } v } => v,
            TypeConstraint.ManagedByRef { Type: { } b } => b,
            _ when expr is SemanticExpression.Local loc && inferredOwnerTypes.TryGetValue(loc.Id, out var inferred) => inferred,
            _ => null
        };

    private static SemanticExpression.Field? ResolveFieldAtOffset(
        SemanticExpression receiver,
        TypeKey owner,
        long offset,
        TypeConstraint expectedType,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        int depth)
    {
        if (depth > 4 || offset < 0)
        {
            return null;
        }

        if (lookup.FindInstanceField(owner, offset, context) is { } exact)
        {
            var fieldExpr = new SemanticExpression.Field(exact.Key, receiver, false, exact.Type, evidence);
            if (SameResultType(exact.Type, expectedType))
            {
                return fieldExpr;
            }

            if (exact.Type is TypeConstraint.ManagedValue { Type: var nested }
                && ResolveFieldAtOffset(fieldExpr, nested, 0, expectedType, lookup, context, evidence, depth + 1) is { } drilled)
            {
                return drilled;
            }
        }

        // 若 offset 落在某个嵌套值类型字段内部，递归钻入该嵌套值类型。
        var ownerIsValue = lookup.IsValueType(owner, context) == true;
        if (ownerIsValue && lookup.CompleteUnboxedInstanceFields(owner, context) is { } unboxedFields)
        {
            foreach (var (fieldOff, binding) in unboxedFields)
            {
                if (binding.Type is TypeConstraint.ManagedValue { Type: var nested }
                    && offset >= fieldOff
                    && lookup.UnboxedInstanceSize(nested, context) is { } size
                    && offset < fieldOff + size)
                {
                    var parent = new SemanticExpression.Field(binding.Key, receiver, false, binding.Type, evidence);
                    if (ResolveFieldAtOffset(parent, nested, offset - fieldOff, expectedType, lookup, context, evidence, depth + 1) is { } inner)
                    {
                        return inner;
                    }
                }
            }
        }
        else if (!ownerIsValue)
        {
            // 引用类型上的嵌套值类型字段：从 offset 往前找最近的包含该偏移的值类型字段。
            for (long probe = offset - 4; probe >= 16 && offset - probe <= 256; probe -= 4)
            {
                if (lookup.FindInstanceField(owner, probe, context) is { Type: TypeConstraint.ManagedValue { Type: var nested } } parentBinding
                    && lookup.UnboxedInstanceSize(nested, context) is { } size
                    && offset < probe + size)
                {
                    var parent = new SemanticExpression.Field(parentBinding.Key, receiver, false, parentBinding.Type, evidence);
                    if (ResolveFieldAtOffset(parent, nested, offset - probe, expectedType, lookup, context, evidence, depth + 1) is { } inner)
                    {
                        return inner;
                    }
                }
            }
        }

        return null;
    }

    private static bool SameResultType(TypeConstraint actual, TypeConstraint expected) =>
        (actual, expected) switch
        {
            (TypeConstraint.ManagedReference { Type: { } a }, TypeConstraint.ManagedReference { Type: { } e }) =>
                TypeKey.SameDefinition(a, e),
            (TypeConstraint.ManagedValue { Type: var a }, TypeConstraint.ManagedValue { Type: var e }) =>
                TypeKey.SameDefinition(a, e),
            (TypeConstraint.Float { Width: var a }, TypeConstraint.Float { Width: var e }) => a == e,
            (TypeConstraint.Integer { Width: var a }, TypeConstraint.Integer { Width: var e }) => a == e,
            (TypeConstraint.Enum { Type: var a }, TypeConstraint.Enum { Type: var e }) => TypeKey.SameDefinition(a, e),
            _ => false
        };

    private static Dictionary<int, List<(int BlockId, int StatementIndex, SemanticExpression Value)>> CollectWrites(SemanticMethod method)
    {
        var result = new Dictionary<int, List<(int, int, SemanticExpression)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (!result.TryGetValue(target.Id, out var list))
                    {
                        list = [];
                        result[target.Id] = list;
                    }

                    list.Add((block.Id, index, assign.Value));
                }
            }
        }

        return result;
    }

    private static Dictionary<int, TypeKey> CollectFieldReceiverOwnerTypes(SemanticMethod method)
    {
        var result = new Dictionary<int, TypeKey>();
        var conflicts = new HashSet<int>();
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local loc } field)
            {
                if (result.TryGetValue(loc.Id, out var existing))
                {
                    if (!TypeKey.SameDefinition(existing, field.Key.DeclaringType))
                    {
                        conflicts.Add(loc.Id);
                    }
                }
                else
                {
                    result[loc.Id] = field.Key.DeclaringType;
                }
            }
        }

        foreach (var id in conflicts)
        {
            result.Remove(id);
        }

        return result;
    }

    private static Dictionary<int, int> CollectLocalReadCounts(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            var walked = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                ? SemanticExpressionWalk.All(value)
                : SemanticExpressionWalk.All(stmt);
            foreach (var loc in walked.OfType<SemanticExpression.Local>())
            {
                counts[loc.Id] = counts.GetValueOrDefault(loc.Id) + 1;
            }
        }

        return counts;
    }
}
