namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>类型推断与等价类合并各有独立游标。合并产生的新事实会再次唤醒推断。</summary>
internal static class JointLocalTypes
{
    public static int Refine(
        IncrementalJointWorklist worklist, IInstanceFieldLookup? fields,
        bool useCatchFact = false, bool infer = true, bool unify = true)
    {
        var before = worklist.TotalRewrites;
        var key = useCatchFact ? "joint.local.catch" : "joint.local";
        if (infer && worklist.TryBeginStep(key, out var inference))
        {
            var result = UnifiedTypeConstraintSolver.SolveLocalTypes(worklist.Current, fields, useCatchFact);
            worklist.Commit(result.Method, result.Folded);

            worklist.CompleteStep(inference);
        }

        if (unify && worklist.TryBeginStep("joint.local.unify", out var equivalences))
        {
            var result = LocalTypeUnification.Apply(worklist.Current);
            worklist.Commit(result.Method, result.Folded);

            worklist.CompleteStep(equivalences);
        }

        return worklist.TotalRewrites - before;
    }
}
