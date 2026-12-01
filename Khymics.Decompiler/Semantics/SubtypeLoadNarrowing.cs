using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record SubtypeLoadNarrowingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 控制流敏感的子类型收窄（dominator-based flow-sensitive narrowing）与兄弟子类尾合并读拆分：
/// <list type="bullet">
/// <item>判型真分支 <c>(x as Sub) != null</c>、已执行的显式向下转型 <c>(Sub)x</c> 或严格子类成员访问所支配的块内，
/// 对基类无字段而子类有字段的访存按 <c>(Sub)x</c> 收窄。</item>
/// <item>Clang 尾合并兄弟分支（<c>if (x is SubA) ...; if (x is SubB) ...;</c>）在汇合块合并成单条基类偏移读时，
/// 按入边证明的子类型拆回各入边。</item>
/// </list>
/// 独立于遗留 <see cref="UnknownLoadFolding"/>，排在 <see cref="AccessPathFolding"/> 之前，使访问路径引擎直接解出收窄后的字段读。
/// </summary>
public static class SubtypeLoadNarrowing
{
    public static SubtypeLoadNarrowingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new SubtypeLoadNarrowingResult(method, 0);
        }

        var folded = 0;
        var next = NarrowTestedLoadBases(method, lookup, ref folded);
        return new SubtypeLoadNarrowingResult(next, folded);
    }

    private static SemanticMethod NarrowTestedLoadBases(SemanticMethod method, IInstanceFieldLookup lookup, ref int folded)
    {
        var predecessors = new Dictionary<int, int>();
        var assigned = new Dictionary<int, int>();
        var assignedParameters = new HashSet<int>();
        var tests = new List<(int Entry, int AfterStatement, SemanticExpression Subject, TypeKey Narrowed, bool RequireSinglePredecessor)>();
        var edgeTests = new List<(int PredBlock, int TargetBlock, SemanticExpression Subject, TypeKey Narrowed)>();
        foreach (var block in method.Blocks)
        {
            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                var statement = block.Statements[stmtIndex];
                switch (statement)
                {
                    case SemanticStatement.Branch branch:
                        predecessors[branch.TargetBlock] = predecessors.GetValueOrDefault(branch.TargetBlock) + 1;
                        break;
                    case SemanticStatement.ConditionalBranch conditional:
                        predecessors[conditional.TrueBlock] = predecessors.GetValueOrDefault(conditional.TrueBlock) + 1;
                        predecessors[conditional.FalseBlock] = predecessors.GetValueOrDefault(conditional.FalseBlock) + 1;
                        if (conditional.Condition is SemanticExpression.Binary { Operator: "!=" or "ne" or "==" or "eq" } compare
                            && (compare.Left, compare.Right) is var (left, right)
                            && (IsNullOrZero(right) ? left : IsNullOrZero(left) ? right : null) is SemanticExpression.Unary
                            {
                                Operator: "as",
                                Operand: SemanticExpression.Local or SemanticExpression.Parameter,
                                Type: TypeConstraint.ManagedReference { Type: { } narrowed }
                            } tested)
                        {
                            var matchTarget = compare.Operator is "!=" or "ne" ? conditional.TrueBlock : conditional.FalseBlock;
                            tests.Add((matchTarget, -1, tested.Operand, narrowed, true));
                            edgeTests.Add((block.Id, matchTarget, tested.Operand, narrowed));
                        }

                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local local }:
                        assigned[local.Id] = assigned.GetValueOrDefault(local.Id) + 1;
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Parameter parameter }:
                        assignedParameters.Add(parameter.Index);
                        break;
                }

                // 块内已经成功执行的显式向下转型 `((Sub)x)`，或以严格子类成员为目标的字段/方法访问：
                // 在该语句之后及所有被该块严格支配的块里，`x` 的动态类型均已被证明为 `Sub`（否则 `castclass` 已抛异常）。
                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    switch (node)
                    {
                        case SemanticExpression.Unary
                        {
                            Operator: "cast",
                            Operand: SemanticExpression.Local or SemanticExpression.Parameter,
                            Type: TypeConstraint.ManagedReference { Type: { } castTo }
                        } downcast when downcast.Operand.Type is TypeConstraint.ManagedReference { Type: { } opType }
                            && !TypeKey.SameDefinition(castTo, opType):
                            tests.Add((block.Id, stmtIndex, downcast.Operand, castTo, false));
                            break;
                        case SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Local or SemanticExpression.Parameter,
                            Key.DeclaringType: var fieldOwner
                        } subtypeField when subtypeField.Receiver.Type is TypeConstraint.ManagedReference { Type: { } recType }
                            && !TypeKey.SameDefinition(fieldOwner, recType):
                            tests.Add((block.Id, stmtIndex, subtypeField.Receiver, fieldOwner, false));
                            break;
                        case SemanticExpression.Call
                        {
                            Receiver: SemanticExpression.Local or SemanticExpression.Parameter,
                            Method.DeclaringType: var callOwner
                        } subtypeCall when subtypeCall.Receiver.Type is TypeConstraint.ManagedReference { Type: { } recType }
                            && !TypeKey.SameDefinition(callOwner, recType):
                            tests.Add((block.Id, stmtIndex, subtypeCall.Receiver, callOwner, false));
                            break;
                    }
                }
            }
        }

        tests.RemoveAll(test => (test.RequireSinglePredecessor && predecessors.GetValueOrDefault(test.Entry) != 1)
            || test.Subject is SemanticExpression.Local { Id: var id } && assigned.GetValueOrDefault(id) > 1
            || test.Subject is SemanticExpression.Parameter { Index: var index } && assignedParameters.Contains(index)
            || test.Subject.Type is not TypeConstraint.ManagedReference { Type: { } declared }
            || TypeKey.SameDefinition(test.Narrowed, declared)
            || lookup.IsAssignableTo(test.Narrowed, declared, method.Method.DeclaringType) != true);

        edgeTests.RemoveAll(test =>
            test.Subject is SemanticExpression.Local { Id: var id } && assigned.GetValueOrDefault(id) > 1
            || test.Subject is SemanticExpression.Parameter { Index: var index } && assignedParameters.Contains(index)
            || test.Subject.Type is not TypeConstraint.ManagedReference { Type: { } declared }
            || TypeKey.SameDefinition(test.Narrowed, declared)
            || lookup.IsAssignableTo(test.Narrowed, declared, method.Method.DeclaringType) == false);

        if (tests.Count == 0)
        {
            return SplitSiblingSubtypeLoads(method, edgeTests, lookup, ref folded);
        }

        var dominators = SemanticDominators.Compute(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var narrowedLoads = 0;
        foreach (var block in method.Blocks)
        {
            var applicable = tests.Where(test => dominators.Dominates(test.Entry, block.Id)).ToList();
            if (applicable.Count == 0)
            {
                continue;
            }

            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var currentIndex = index;
                var currentStmt = statements[index];
                if (currentStmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown" or "store.compound",
                        Arguments: [var storeVal, var storeBasis, var storeDisp]
                    } storeIntrinsic
                    && SemanticConstants.TryInt64(storeDisp, out var storeOffset)
                    && storeBasis.Type is TypeConstraint.ManagedReference { Type: { } storeDeclared }
                    && InstanceOffsetFields.Resolve(storeDeclared, storeOffset, storeBasis, lookup, method.Method.DeclaringType, storeIntrinsic.Evidence) is null)
                {
                    foreach (var (entryBlock, afterStatement, subject, narrowed, _) in applicable)
                    {
                        if (entryBlock == block.Id && currentIndex <= afterStatement)
                        {
                            continue;
                        }

                        if (SemanticDefinitions.StructurallyEqual(storeBasis, subject)
                            && InstanceOffsetFields.Resolve(narrowed, storeOffset, storeBasis, lookup, method.Method.DeclaringType, storeIntrinsic.Evidence) is not null)
                        {
                            narrowedLoads++;
                            var cast = new SemanticExpression.Unary("cast", storeBasis, new TypeConstraint.ManagedReference(narrowed, storeBasis.Evidence), storeBasis.Evidence);
                            currentStmt = storeIntrinsic with
                            {
                                Arguments = [storeVal, cast, storeDisp]
                            };
                            break;
                        }
                    }
                }

                var next = SemanticExpressionRewrite.Statement(currentStmt, expression =>
                {
                    SemanticExpression basis;
                    long offset;
                    if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var pairBasis, var displacement] }
                        && SemanticConstants.TryInt64(displacement, out var pairOffset))
                    {
                        (basis, offset) = (pairBasis, pairOffset);
                    }
                    else if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var address] }
                        && UnknownStoreFolding.TryAddress(address, out var root, out var baked))
                    {
                        (basis, offset) = (root, baked);
                    }
                    else
                    {
                        return expression;
                    }

                    if (basis.Type is not TypeConstraint.ManagedReference { Type: { } declared }
                        || InstanceOffsetFields.Resolve(declared, offset, basis, lookup, method.Method.DeclaringType, expression.Evidence) is not null)
                    {
                        return expression;
                    }

                    foreach (var (entryBlock, afterStatement, subject, narrowed, _) in applicable)
                    {
                        if (entryBlock == block.Id && currentIndex <= afterStatement)
                        {
                            continue;
                        }

                        if (SemanticDefinitions.StructurallyEqual(basis, subject)
                            && InstanceOffsetFields.Resolve(narrowed, offset, basis, lookup, method.Method.DeclaringType, expression.Evidence) is not null)
                        {
                            narrowedLoads++;
                            var cast = new SemanticExpression.Unary("cast", basis, new TypeConstraint.ManagedReference(narrowed, basis.Evidence), basis.Evidence);
                            var load = (SemanticExpression.RuntimeIntrinsic)expression;
                            return load with
                            {
                                Arguments = [cast, new SemanticExpression.Constant(offset, new TypeConstraint.Integer(64, Signedness.Unknown, load.Evidence), load.Evidence)]
                            };
                        }
                    }

                    return expression;
                });
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        folded += narrowedLoads;
        var afterDominated = rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        return SplitSiblingSubtypeLoads(afterDominated, edgeTests, lookup, ref folded);
    }

    private static SemanticMethod SplitSiblingSubtypeLoads(
        SemanticMethod method,
        List<(int PredBlock, int TargetBlock, SemanticExpression Subject, TypeKey Narrowed)> edgeTests,
        IInstanceFieldLookup lookup,
        ref int folded)
    {
        if (edgeTests.Count < 2)
        {
            return method;
        }

        var blocksById = method.Blocks.ToDictionary(block => block.Id);
        var incomingEdges = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var succ in SemanticReachability.Successors(block).Distinct())
            {
                if (!incomingEdges.TryGetValue(succ, out var list))
                {
                    incomingEdges[succ] = list = [];
                }

                list.Add(block.Id);
            }
        }

        var edgeLookup = new Dictionary<(int Pred, int Target), List<(SemanticExpression Subject, TypeKey Narrowed)>>();
        foreach (var (pred, target, subject, narrowed) in edgeTests)
        {
            if (!edgeLookup.TryGetValue((pred, target), out var list))
            {
                edgeLookup[(pred, target)] = list = [];
            }

            list.Add((subject, narrowed));
        }

        List<(SemanticExpression Subject, TypeKey Narrowed)>? EdgeSubtypes(int pred, int target)
        {
            var curPred = pred;
            var curTarget = target;
            for (var hop = 0; hop < 4; hop++)
            {
                if (edgeLookup.TryGetValue((curPred, curTarget), out var direct))
                {
                    return direct;
                }

                if (!blocksById.TryGetValue(curPred, out var predBlock)
                    || predBlock.Statements is not [SemanticStatement.Branch { TargetBlock: var next }]
                    || next != curTarget
                    || !incomingEdges.TryGetValue(curPred, out var above)
                    || above.Count != 1)
                {
                    return null;
                }

                curTarget = curPred;
                curPred = above[0];
            }

            return null;
        }

        var nextLocalId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .Where(id => id < SemanticLocalRenumbering.NestedBase)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var nextBlockId = method.Blocks.Select(block => block.Id).DefaultIfEmpty(0).Max() + 1;

        var rewritten = new Dictionary<int, SemanticBlock>();
        var extraBlocks = new List<SemanticBlock>();
        var splitCount = 0;
        var context = method.Method.DeclaringType;

        foreach (var block in method.Blocks)
        {
            if (!incomingEdges.TryGetValue(block.Id, out var preds) || preds.Count < 2)
            {
                continue;
            }

            var currentBlock = rewritten.GetValueOrDefault(block.Id, block);
            var statements = currentBlock.Statements.ToBuilder();
            var blockChanged = false;

            for (var stmtIndex = 0; stmtIndex < statements.Count; stmtIndex++)
            {
                var stmt = statements[stmtIndex];
                SemanticExpression.RuntimeIntrinsic? targetLoad = null;
                SemanticExpression? targetBasis = null;
                long targetOffset = 0;
                List<(int Pred, TypeKey Subtype)>? edgePlans = null;

                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    SemanticExpression basis;
                    long offset;
                    if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var pairBasis, var displacement] } loadPair
                        && SemanticConstants.TryInt64(displacement, out var pairOffset))
                    {
                        (basis, offset, targetLoad) = (pairBasis, pairOffset, loadPair);
                    }
                    else if (node is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var address] } loadBaked
                        && UnknownStoreFolding.TryAddress(address, out var root, out var baked))
                    {
                        (basis, offset, targetLoad) = (root, baked, loadBaked);
                    }
                    else
                    {
                        continue;
                    }

                    if (basis.Type is not TypeConstraint.ManagedReference { Type: { } declared }
                        || InstanceOffsetFields.Resolve(declared, offset, basis, lookup, context, targetLoad.Evidence) is not null)
                    {
                        targetLoad = null;
                        continue;
                    }

                    var subjectBasis = basis;
                    while (subjectBasis is SemanticExpression.Unary { Operator: "cast", Operand: var innerBasis })
                    {
                        subjectBasis = innerBasis;
                    }

                    var matched = new List<(int Pred, TypeKey Subtype)>(preds.Count);
                    var allMatch = true;
                    foreach (var pred in preds)
                    {
                        if (EdgeSubtypes(pred, block.Id) is not { } proven)
                        {
                            allMatch = false;
                            break;
                        }

                        TypeKey? chosenSub = null;
                        foreach (var (subject, narrowed) in proven)
                        {
                            if ((SemanticDefinitions.StructurallyEqual(basis, subject)
                                    || SemanticDefinitions.StructurallyEqual(subjectBasis, subject))
                                && InstanceOffsetFields.Resolve(narrowed, offset, subjectBasis, lookup, context, targetLoad.Evidence) is not null)
                            {
                                chosenSub = narrowed;
                                break;
                            }
                        }

                        if (chosenSub is not { } sub)
                        {
                            allMatch = false;
                            break;
                        }

                        matched.Add((pred, sub));
                    }

                    if (allMatch)
                    {
                        targetBasis = subjectBasis;
                        targetOffset = offset;
                        edgePlans = matched;
                        break;
                    }

                    targetLoad = null;
                }

                if (targetLoad is not null && targetBasis is not null && edgePlans is not null)
                {
                    var freshLocal = new SemanticExpression.Local(nextLocalId++, null, targetLoad.Type, targetLoad.Evidence);
                    foreach (var (predId, subtype) in edgePlans)
                    {
                        var cast = new SemanticExpression.Unary(
                            "cast",
                            targetBasis,
                            new TypeConstraint.ManagedReference(subtype, targetBasis.Evidence),
                            targetBasis.Evidence);
                        var narrowedLoad = targetLoad with
                        {
                            Arguments =
                            [
                                cast,
                                new SemanticExpression.Constant(
                                    targetOffset,
                                    new TypeConstraint.Integer(64, Signedness.Unknown, targetLoad.Evidence),
                                    targetLoad.Evidence)
                            ]
                        };
                        var loadAssign = new SemanticStatement.Assign(freshLocal, narrowedLoad, targetLoad.Evidence);
                        var predBlock = rewritten.GetValueOrDefault(predId, blocksById[predId]);
                        if (predBlock.Statements is [.., SemanticStatement.Branch { TargetBlock: var brTarget } br]
                            && brTarget == block.Id
                            && predBlock.ExceptionSuccessors.IsDefaultOrEmpty)
                        {
                            rewritten[predId] = predBlock with
                            {
                                Statements = [.. predBlock.Statements[..^1], loadAssign, br]
                            };
                        }
                        else if (predBlock.Statements is [.., SemanticStatement.ConditionalBranch cond])
                        {
                            var edgeBlockId = nextBlockId++;
                            extraBlocks.Add(new SemanticBlock(
                                edgeBlockId,
                                [loadAssign, new SemanticStatement.Branch(block.Id, targetLoad.Evidence)],
                                ImmutableArray<int>.Empty));
                            var retargeted = cond with
                            {
                                TrueBlock = cond.TrueBlock == block.Id ? edgeBlockId : cond.TrueBlock,
                                FalseBlock = cond.FalseBlock == block.Id ? edgeBlockId : cond.FalseBlock
                            };
                            rewritten[predId] = predBlock with
                            {
                                Statements = [.. predBlock.Statements[..^1], retargeted]
                            };
                        }
                    }

                    statements[stmtIndex] = SemanticExpressionRewrite.Statement(
                        stmt,
                        expr => ReferenceEquals(expr, targetLoad) ? freshLocal : expr);
                    blockChanged = true;
                    splitCount++;
                    break;
                }

                if (stmt is SemanticStatement.StoreIntrinsic
                    || stmt is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement }
                    || SemanticExpressionWalk.All(stmt).Any(e => e is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                        || e is SemanticExpression.RuntimeIntrinsic { Name: var n } && (n.StartsWith("call.", StringComparison.Ordinal) || n.StartsWith("store.", StringComparison.Ordinal))))
                {
                    break;
                }
            }

            if (blockChanged)
            {
                rewritten[block.Id] = currentBlock with { Statements = statements.ToImmutable() };
            }
        }

        if (splitCount == 0)
        {
            return method;
        }

        folded += splitCount;
        var updatedBlocks = method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)).Concat(extraBlocks);
        return AccessPathFolding.WithBlocks(method, updatedBlocks);
    }

    private static bool IsNullOrZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var value) && value == 0;
}
