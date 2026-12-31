using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 只有当每条到达汇合点的路径都先定义了局部，且其读写不逃离区域，才能收掉汇合临时变量。
/// 单个拷贝可以合并存储。多个输入保留各自的求值位置，只把后继语句放到各自的出口。
/// </summary>
public sealed class StructuredJoinTempPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return new Solver(body).Rewrite(body);
    }

    private sealed class Solver
    {
        private readonly Dictionary<int, int> mentions;
        private readonly HashSet<int> pinned;
        private readonly Dictionary<int, int> declarations = [];
        private readonly HashSet<int> removed = [];
        private readonly StructuredLocalNumbering numbering;

        public Solver(StructuredStatement.Block root)
        {
            mentions = StructuredExpressionWalk.CountLocals(root);
            pinned = StructuredLiveness.CollectCaptured(root);
            SemanticAliasing.CollectAliased(root, AliasPinOptions.ForStructuringAliasPinning, pinned, []);
            numbering = new StructuredLocalNumbering(root);
        }

        private static int? Declaration(SemanticStatement statement) =>
            statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsDefaultOrEmpty: true }
            } ? local.Id : null;

        private static bool IsInstanceCtorChain(SemanticExpression expression) =>
            expression is SemanticExpression.Call
            {
                Method.Name: ".ctor",
                Receiver: SemanticExpression.Parameter { Index: -1 }
            }
            || expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments: [SemanticExpression.Parameter { Index: -1 }, ..]
            } && name.EndsWith("::.ctor", StringComparison.Ordinal);

        public StructuredStatement.Block Rewrite(StructuredStatement.Block body)
        {
            var result = Block(body, new HashSet<int>());
            return removed.Count == 0 ? result : Prune(result);
        }

        private StructuredStatement.Block Prune(StructuredStatement.Block block)
        {
            var output = new List<StructuredStatement>();
            var changed = false;
            foreach (var item in block.Statements)
            {
                if (item is StructuredStatement.Semantic leaf && Declaration(leaf.Statement) is { } id && removed.Contains(id))
                {
                    changed = true;
                    continue;
                }

                var next = StructuredRewrite.MapBlocks(item, Prune);
                changed |= !ReferenceEquals(item, next);
                output.Add(next);
            }

            return changed ? block with { Statements = [.. output] } : block;
        }

        private StructuredStatement.Block Block(StructuredStatement.Block block, IReadOnlySet<int> protectedByTry)
        {
            var statements = new List<StructuredStatement>(block.Statements.Length);
            var changed = false;
            List<int>? declaredHere = null;
            foreach (var item in block.Statements)
            {
                if (item is StructuredStatement.Semantic leaf && Declaration(leaf.Statement) is { } local)
                {
                    declarations[local] = declarations.GetValueOrDefault(local) + 1;
                    (declaredHere ??= []).Add(local);
                }

                var protectedHere = protectedByTry;
                if (item is StructuredStatement.Try guarded)
                {
                    var observed = new HashSet<int>(protectedByTry);
                    foreach (var clause in guarded.AllCatches())
                    {
                        observed.UnionWith(StructuredExpressionWalk.CountLocals(clause.Body).Keys);
                        if (clause.Filter is { } filter)
                        {
                            observed.UnionWith(SemanticExpressionWalk.All(filter).OfType<SemanticExpression.Local>().Select(l => l.Id));
                        }
                    }

                    if (guarded.EffectiveFinally is { } fin)
                    {
                        observed.UnionWith(StructuredExpressionWalk.CountLocals(fin).Keys);
                    }

                    protectedHere = observed;
                }

                var next = StructuredRewrite.MapBlocks(item, child => Block(child, protectedHere));
                changed |= !ReferenceEquals(item, next);
                if (next is StructuredStatement.Semantic use
                    && statements.Count != 0 && statements[^1] is StructuredStatement.If or StructuredStatement.Switch
                    && TryJoin(statements[^1], use, protectedByTry) is { } joined)
                {
                    statements[^1] = joined;
                    changed = true;
                }
                else
                {
                    statements.Add(next);
                }
            }

            if (declaredHere is not null)
            {
                foreach (var id in declaredHere)
                {
                    if (--declarations[id] == 0)
                    {
                        declarations.Remove(id);
                    }
                }
            }

            return changed ? block with { Statements = [.. statements] } : block;
        }

        private StructuredStatement? TryJoin(
            StructuredStatement region, StructuredStatement.Semantic use, IReadOnlySet<int> protectedByTry)
        {
            var copy = use.Statement as SemanticStatement.Assign;
            var target = copy?.Target as SemanticExpression.Local;
            var source = copy?.Value as SemanticExpression.Local;
            var coalesce = target is not null && source is not null;
            if (!coalesce
                && (declarations.Count == 0
                    || use.Statement is not SemanticStatement.Expression exprStmt
                    || IsInstanceCtorChain(exprStmt.Value)))
            {
                return null;
            }

            var used = StructuredExpressionWalk.CountLocals(use);
            var candidates = coalesce
                ? new HashSet<int> { source!.Id }
                : used.Keys.Where(declarations.ContainsKey).ToHashSet();
            if (candidates.Count == 0 || pinned.Overlaps(candidates))
            {
                return null;
            }

            var inside = StructuredExpressionWalk.CountLocals(region);
            if (candidates.Any(id => !inside.ContainsKey(id)
                    || mentions.GetValueOrDefault(id) != inside[id] + used[id] + declarations.GetValueOrDefault(id))
                || StructuredExpressionWalk.All(region).Concat(StructuredExpressionWalk.All(use))
                    .Any(e => e is SemanticExpression.Lambda)
                || !StructuredDefiniteAssignment.DefinesOnExit(region, candidates, allowOuterTransfers: !coalesce))
            {
                return null;
            }

            StructuredStatement? replacement;
            if (coalesce)
            {
                // 即使分支不会抛异常，return 也会经过外层 finally，提前覆盖的值仍然可见。
                if (inside.ContainsKey(target!.Id) || pinned.Contains(target.Id)
                    || !TypeConstraintShape.Same(target.Type, source!.Type)
                    || protectedByTry.Contains(target.Id))
                {
                    return null;
                }

                replacement = StructuredExpressionMap.Map(region, expression =>
                    expression is SemanticExpression.Local local && local.Id == source.Id ? target : expression);
            }
            else
            {
                replacement = Distribute(region, use, candidates);
                if (replacement is null)
                {
                    return null;
                }
            }

            foreach (var (id, count) in inside.Concat(used))
            {
                mentions[id] -= count;
            }

            foreach (var (id, count) in StructuredExpressionWalk.CountLocals(replacement))
            {
                mentions[id] = mentions.GetValueOrDefault(id) + count;
            }

            removed.UnionWith(candidates.Where(declarations.ContainsKey));
            return replacement;
        }

        private StructuredStatement? Distribute(
            StructuredStatement region, StructuredStatement.Semantic use, HashSet<int> candidates)
        {
            var isSwitch = region is StructuredStatement.Switch;
            var failed = false;
            var replacement = StructuredRewrite.MapBlocks(region, arm =>
            {
                if (failed || arm.Statements.IsEmpty)
                {
                    return arm;
                }

                // 仅在通向后继的边执行 use。分支内部提前 break 会绕过块尾，不能在此处分发。
                var last = arm.Statements.Length - 1;
                var endsInBreak = isSwitch && arm.Statements[last] is StructuredStatement.Break;
                var end = endsInBreak ? last : arm.Statements.Length;
                if (isSwitch && FreeJumps.Of(arm.Statements.Take(end)).Break)
                {
                    failed = true;
                    return arm;
                }

                var reaches = endsInBreak || StructuredContinuation.CanCompleteNormally(arm);
                var ids = StructuredExpressionWalk.CountLocals(arm);
                if (!reaches && !candidates.Overlaps(ids.Keys))
                {
                    return arm;
                }

                var rename = new Dictionary<int, int>();
                foreach (var id in candidates)
                {
                    if (numbering.Allocate(id) is not { } fresh)
                    {
                        failed = true;
                        return arm;
                    }

                    rename.Add(id, fresh);
                }

                var result = reaches ? arm with { Statements = arm.Statements.Insert(end, use) } : arm;
                return StructuredExpressionMap.Map(result, expression =>
                    expression is SemanticExpression.Local local && rename.TryGetValue(local.Id, out var fresh)
                        ? local with { Id = fresh, SsaIdentity = 0 } : expression);
            });

            return failed || candidates.Overlaps(StructuredExpressionWalk.CountLocals(replacement).Keys)
                ? null : replacement;
        }
    }
}
