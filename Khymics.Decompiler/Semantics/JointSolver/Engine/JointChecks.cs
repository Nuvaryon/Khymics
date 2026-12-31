using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class UnifiedJointSolver
{
    private static void StepChecks(JointDomain domain, IncrementalJointWorklist worklist, JointConvergenceOptions options)
    {
        var hasMultiBlockLambda = domain == JointDomain.ArrayStores
            && worklist.Current.Blocks
                .SelectMany(b => b.Statements)
                .SelectMany(SemanticExpressionWalk.All)
                .Any(e => e is SemanticExpression.Lambda { Graph.Blocks.Count: >= 2 });
        if (worklist.Current.Blocks.Count < 2 && domain != JointDomain.TrivialBranches && !hasMultiBlockLambda) return;
        var offset = (options.Fields as IStaticFieldLookup)?.ClassElementClassDisplacement;
        if (domain == JointDomain.ArrayStores
            && (offset is not > 0 || (!worklist.HasFeature(SemanticFeatureMask.HasArraysOrCollections) && !hasMultiBlockLambda))) return;

        var key = domain switch
        {
            JointDomain.ArrayStores => $"joint.array_stores:{offset}",
            JointDomain.ImplicitChecks => "joint.implicit_checks",
            JointDomain.EmptyBlocks => "joint.empty_blocks",
            JointDomain.StraightLines => "joint.straight_lines",
            JointDomain.TrivialBranches => "joint.trivial_branches",
            _ => throw new ArgumentOutOfRangeException(nameof(domain))
        };
        if (!worklist.TryBeginStep(key, out var window)) return;
        var method = worklist.Current;
        if (domain == JointDomain.EmptyBlocks)
            worklist.Commit(EmptyBranchCollapse.Apply(method, options.JumpTables));
        else if (domain == JointDomain.StraightLines)
            worklist.Commit(StraightLineMerge.Apply(method, options.JumpTables));
        else if (hasMultiBlockLambda || method.Blocks.Any(b => b.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch))
        {
            switch (domain)
            {
                case JointDomain.ArrayStores:
                    var bytes = SemanticLayoutHelper.ResolvePointerSize(method, options.Fields, options.Abi);
                    var stores = ArrayStoreFacts.Solve(method, bytes, offset.GetValueOrDefault(), options.Fields);
                    worklist.Commit(stores.Method, stores.Folded);
                    break;
                case JointDomain.ImplicitChecks:
                    var guards = ImplicitCheckFolding.Apply(method, options.Abi);
                    worklist.Commit(guards.Method, guards.Folded);
                    break;
                case JointDomain.TrivialBranches:
                    var branches = EmptyBranchCollapse.FoldTrivialBranches(method);
                    worklist.Commit(branches.Method, branches.Folded);
                    break;
            }
        }
        worklist.CompleteStep(window);
    }
}
