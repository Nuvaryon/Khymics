using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RegisterPairPhiMergingResult(SemanticMethod Method, int Merged);

/// <summary>
/// 9–16 字节的值按 AAPCS64 放在 x0:x1 里经过汇合：一条路上是调用返回的整颗值（<c>x0 = v; x1 = load.register_lane(v, 1)</c>），
/// 另一条路上两个都清零（<c>mov x0, xzr; mov x1, xzr</c>），汇合后再按两寄存器打包 <c>insert.register_lane(insert.register_lane(Default(T), 0, x0), 1, x1)</c>
/// （g3 AnalyticsStorageHelper.GetFirstAppLaunchDate：<c>return v &gt;= 1 ? TimeUtils.TimeStampToDateTime(v) : null;</c>）。两条 lane 是两个各自汇合的局部，
/// 后面各趟只能把它们当两个 long 处理，写成 <c>hasValue = (long)ToPointer(dateTime_)</c>。
///
/// 两个 lane 局部在同样的几块里各赋值一次、每块要么是同一颗 T 值的 lane 0 / lane 1、要么都是 0，且除了这条打包之外不在别处用：
/// 在这几块里各补一句整值局部 <c>w = v</c> / <c>w = default(T)</c>，打包换成 w。判据只用赋值的位置与形状、类型定义，不看类型名。
/// </summary>
public static class RegisterPairPhiMerging
{
    public static RegisterPairPhiMergingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var context = method.Method.DeclaringType;
        var sites = new Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>>();
        var uses = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!sites.TryGetValue(target.Id, out var list))
                    {
                        sites[target.Id] = list = [];
                    }

                    list.Add((block.Id, index, value));
                    CountUses(value, uses);
                    continue;
                }

                foreach (var root in SemanticExpressionWalk.Roots(statement))
                {
                    CountUses(root, uses);
                }
            }
        }

        var singleDefinitions = sites
            .Where(pair => pair.Value.Count == 1)
            .ToDictionary(pair => pair.Key, pair => pair.Value[0].Value);
        var next = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var merged = new Dictionary<(int Low, int High), (SemanticExpression.Local Whole, Dictionary<int, (int After, SemanticExpression Value)> Inserts)>();
        var identityLow = new Dictionary<(int Low, int High), SemanticExpression.Local>();
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (Pack(expression, lookup, context) is not var (type, low, high)
                || merged.ContainsKey((low.Id, high.Id))
                || identityLow.ContainsKey((low.Id, high.Id))
                || !sites.TryGetValue(low.Id, out var lows)
                || !sites.TryGetValue(high.Id, out var highs)
                || lows.Count < 1
                || highs.Count < 1)
            {
                continue;
            }

            // 恒等打包：low 局部的每处赋值都已是完整的 T 值，且 high 局部的每处赋值要么直接是 load.register_lane(low, 1)
            // （例如循环体写 low、循环出口块抽 high = load.register_lane(low, 1)），要么与 low 同块配对且是同一颗 T 值的 lane 1。
            // 此时 insert.register_lane(insert.register_lane(Default(T), 0, low), 1, high) 恒等于 low 本身。
            if (low.Type is TypeConstraint.ManagedValue { Type: var lowKey }
                && TypeKey.SameDefinition(lowKey, type.Type)
                && lows.All(site => site.Value.Type is TypeConstraint.ManagedValue { Type: var vKey }
                    && TypeKey.SameDefinition(vKey, type.Type)
                    && site.Value is not SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load })
                && highs.All(highSite =>
                {
                    var resolvedHigh = DerefPure(highSite.Value, singleDefinitions);
                    if (resolvedHigh is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load or "load.compound_part", Arguments: [SemanticExpression.Local src, var lane] }
                        && src.Id == low.Id
                        && SemanticConstants.TryInt64(lane, out var laneIdx)
                        && laneIdx == 1)
                    {
                        return true;
                    }

                    var matchingLows = lows.Where(l => l.Block == highSite.Block).ToList();
                    return matchingLows.Count == 1
                        && Whole(matchingLows[0].Value, highSite.Value, type, singleDefinitions, 0) is not null;
                }))
            {
                identityLow[(low.Id, high.Id)] = low;
                continue;
            }

            if (uses.GetValueOrDefault(low.Id) != 1
                || uses.GetValueOrDefault(high.Id) != 1
                || lows.Count != highs.Count
                || lows.Select(site => site.Block).Distinct().Count() != lows.Count
                || !lows.Select(site => site.Block).ToHashSet().SetEquals(highs.Select(site => site.Block)))
            {
                continue;
            }

            var inserts = new Dictionary<int, (int After, SemanticExpression Value)>();
            foreach (var site in lows)
            {
                var pair = highs.First(other => other.Block == site.Block);
                if (Whole(site.Value, pair.Value, type, singleDefinitions, 0) is not { } value)
                {
                    inserts.Clear();
                    break;
                }

                inserts[site.Block] = (Math.Max(site.Index, pair.Index), value);
            }

            if (inserts.Count != lows.Count)
            {
                continue;
            }

            // 打包的类型来自形参（共享泛型里常是 Nullable<object>）：真正装进来的值的类型更准，清零那一路也写成它。
            var carried = inserts.Values
                .Select(insert => insert.Value)
                .Where(value => value is not SemanticExpression.RuntimeIntrinsic { Name: "Default" })
                .Select(value => value.Type)
                .OfType<TypeConstraint.ManagedValue>()
                .FirstOrDefault() ?? type;
            foreach (var block in inserts.Keys.ToList())
            {
                if (inserts[block].Value is SemanticExpression.RuntimeIntrinsic { Name: "Default" } cleared)
                {
                    inserts[block] = (inserts[block].After, cleared with { Type = carried });
                }
            }

            merged[(low.Id, high.Id)] = (new SemanticExpression.Local(next++, null, carried, expression.Evidence), inserts);
        }

        if (merged.Count == 0 && identityLow.Count == 0)
        {
            return new RegisterPairPhiMergingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = new List<SemanticStatement>(block.Statements.Length + 1);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = SemanticExpressionRewrite.Statement(
                    block.Statements[index],
                    expression => Pack(expression, lookup, context) is var (_, low, high)
                        ? merged.TryGetValue((low.Id, high.Id), out var whole)
                            ? whole.Whole
                            : identityLow.TryGetValue((low.Id, high.Id), out var direct)
                                ? direct
                                : expression
                        : expression);
                changed |= !ReferenceEquals(statement, block.Statements[index]);
                statements.Add(statement);
                foreach (var (_, (whole, inserts)) in merged)
                {
                    if (inserts.TryGetValue(block.Id, out var insert) && insert.After == index)
                    {
                        statements.Add(new SemanticStatement.Assign(whole, insert.Value, statement.Evidence));
                        changed = true;
                    }
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors);
            }
        }

        var result = SemanticReachability.KeepReachable(method, rewritten);
        if (identityLow.Count > 0)
        {
            result = DeadLocalElimination.Apply(result).Method;
        }

        return new RegisterPairPhiMergingResult(result, merged.Count + identityLow.Count);
    }

    /// <summary><c>insert.register_lane(insert.register_lane(Default(T), 0, a), 1, b)</c>（两层次序不限）：T 与两个 lane 局部。</summary>
    private static (TypeConstraint.ManagedValue Type, SemanticExpression.Local Low, SemanticExpression.Local High)? Pack(
        SemanticExpression expression,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Insert, Arguments: [var inner, var outerLane, var outerRaw] }
            || inner is not SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Insert, Arguments: [SemanticExpression.RuntimeIntrinsic { Name: "Default", Type: TypeConstraint.ManagedValue type }, var innerLane, var innerRaw] }
            || !SemanticConstants.TryInt64(outerLane, out var outer)
            || !SemanticConstants.TryInt64(innerLane, out var lane))
        {
            return null;
        }

        var (lowRaw, highRaw) = (lane, outer) switch
        {
            (0, 1) => (innerRaw, outerRaw),
            (1, 0) => (outerRaw, innerRaw),
            _ => (null, null)
        };
        if (lowRaw is not SemanticExpression.Local low)
        {
            return null;
        }

        var high = UnwrapLane1Local(highRaw, type.Type, lookup, context);
        return high is not null ? (type, low, high) : null;
    }

    /// <summary>
    /// 9–15 字节结构体在 AAPCS64 第二寄存器（x1）只使用低 <c>size - 8</c> 字节（如 12 字节 ObscuredBool 仅用低 32 位，
    /// clang 发 <c>mov w1, w21</c> 降为 <c>0xFFFFFFFF &amp; x21</c> 或 <c>zero_extend(truncate(x21))</c>）：
    /// 掩码 / 零扩展完整覆盖全部有效位时就是那个高字局部本身。
    /// </summary>
    private static SemanticExpression.Local? UnwrapLane1Local(
        SemanticExpression? expr,
        TypeKey valueType,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (expr is SemanticExpression.Local local)
        {
            return local;
        }

        if (lookup?.UnboxedInstanceSize(valueType, context) is not int size || size is <= 8 or >= 16)
        {
            return null;
        }

        var liveBits = (size - 8) * 8;
        var neededMask = (1UL << liveBits) - 1;
        if (expr is SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
        {
            if (SemanticConstants.TryInt64(left, out var maskL) && ((ulong)maskL & neededMask) == neededMask && right is SemanticExpression.Local rightLocal)
            {
                return rightLocal;
            }

            if (SemanticConstants.TryInt64(right, out var maskR) && ((ulong)maskR & neededMask) == neededMask && left is SemanticExpression.Local leftLocal)
            {
                return leftLocal;
            }
        }

        if (expr is SemanticExpression.Unary { Operator: "zero_extend" or "cast", Operand: SemanticExpression.Unary { Operator: "truncate", Operand: SemanticExpression.Local truncLocal, Type: TypeConstraint.Integer { Width: var w } } }
            && w >= liveBits)
        {
            return truncLocal;
        }

        return null;
    }

    /// <summary>
    /// 一块里的两个 lane：同一颗 T 值的 lane 0 / lane 1 时给出那颗值，两个都是 0 时给出 <c>Default(T)</c>；
    /// 两路都是同条件的 <c>ssa.select</c> / <c>cselect</c> 时逐臂合回整颗值的条件选择。
    /// </summary>
    private static SemanticExpression? Whole(
        SemanticExpression low,
        SemanticExpression high,
        TypeConstraint.ManagedValue type,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 8)
        {
            return null;
        }

        var resolvedLow = DerefPure(low, definitions);
        var resolvedHigh = DerefPure(high, definitions);
        if ((resolvedLow is SemanticExpression.RuntimeIntrinsic { Name: "Default" } || SemanticConstants.TryInt64(resolvedLow, out var lowBits) && lowBits == 0)
            && SemanticConstants.TryInt64(resolvedHigh, out var highBits) && highBits == 0)
        {
            return new SemanticExpression.RuntimeIntrinsic("Default", [], type, low.Evidence);
        }

        if (resolvedLow is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condL, var trueL, var falseL] } selectLow
            && resolvedHigh is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condH, var trueH, var falseH] }
            && SemanticDefinitions.StructurallyEqual(condL, condH)
            && Whole(trueL, trueH, type, definitions, depth + 1) is { } wholeTrue
            && Whole(falseL, falseH, type, definitions, depth + 1) is { } wholeFalse)
        {
            var mergedType = wholeTrue is not SemanticExpression.RuntimeIntrinsic { Name: "Default" } && wholeTrue.Type is TypeConstraint.ManagedValue
                ? wholeTrue.Type
                : wholeFalse.Type is TypeConstraint.ManagedValue
                    ? wholeFalse.Type
                    : type;
            if (wholeTrue is SemanticExpression.RuntimeIntrinsic { Name: "Default" } defaultTrue)
            {
                wholeTrue = defaultTrue with { Type = mergedType };
            }

            if (wholeFalse is SemanticExpression.RuntimeIntrinsic { Name: "Default" } defaultFalse)
            {
                wholeFalse = defaultFalse with { Type = mergedType };
            }

            return selectLow with { Arguments = [condL, wholeTrue, wholeFalse], Type = mergedType };
        }

        var value = resolvedLow is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load or "load.compound_part", Arguments: [var whole, var lane] } && SemanticConstants.TryInt64(lane, out var index) && index == 0
            ? whole
            : resolvedLow;
        if (resolvedHigh is SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load or "load.compound_part", Arguments: [var source, var upper] }
            && SemanticConstants.TryInt64(upper, out var second)
            && second == 1
            && source.Type is TypeConstraint.ManagedValue { Type: var carried }
            && TypeKey.SameDefinition(carried, type.Type)
            && (SemanticDefinitions.StructurallyEqual(source, value)
                || value is SemanticExpression.Field { IsStatic: false, Receiver: { } owner } && SemanticDefinitions.StructurallyEqual(source, owner)))
        {
            return source;
        }

        return null;
    }

    private static SemanticExpression DerefPure(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var step = 0; step < 8; step++)
        {
            if (current is not SemanticExpression.Local local
                || !definitions.TryGetValue(local.Id, out var next)
                || next is not (SemanticExpression.Local
                    or SemanticExpression.Constant
                    or SemanticExpression.Field { IsStatic: false }
                    or SemanticExpression.RuntimeIntrinsic { Name: RegisterLanes.Load or "load.compound_part" or "ssa.select" or "cselect" or "Default" }))
            {
                return current;
            }

            current = next;
        }

        return current;
    }

    private static void CountUses(SemanticExpression expression, Dictionary<int, int> uses)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            if (node is SemanticExpression.Local local)
            {
                uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
            }
        }
    }
}
