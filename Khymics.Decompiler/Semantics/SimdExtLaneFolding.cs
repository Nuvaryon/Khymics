using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>ext v1.16b, v0.16b, v0.16b, #8</c> 把 q 寄存器的两半对调再写出去：clang 把相邻字段合成一次 <c>ldr q0</c>、目的端的顺序和来源相反时这样写
/// （KNC.AdsMax.Init：<c>mRvId = max.RewardedAdUnitId; mInterstitialId = max.InterstitialAdUnitId</c> 是一次 <c>ldr q0; ext; stp q0, q1</c>）。
/// 对调之后的值只被写出去时，每次写拆成两路 8 字节，各写原值的一路。写成 <c>load.compound_part</c> 之后，宽读切分和相邻字段那几趟都认得。
/// 别的用法（参与运算、当实参）不动。
/// </summary>
public static class SimdExtLaneFolding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var swaps = new Dictionary<int, SemanticExpression.Local>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "arm64.ext", Arguments: [SemanticExpression.Local low, SemanticExpression.Local high, var shift] }
                }
                && low.Id == high.Id
                && SemanticConstants.TryInt64(shift, out var bytes)
                && bytes == 8)
            {
                swaps[target.Id] = low;
            }
        }

        if (swaps.Count == 0)
        {
            return method;
        }

        // 每次使用都得是一路写。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var lanes = statement is SemanticStatement.StoreIntrinsic store && Lanes(store) is var (values, _, _, width) && width is 16
                ? values.OfType<SemanticExpression.Local>().ToHashSet(ReferenceEqualityComparer.Instance)
                : [];
            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                if (swaps.ContainsKey(local.Id)
                    && !lanes.Contains(local)
                    && !(statement is SemanticStatement.Assign { Target: SemanticExpression.Local written } && ReferenceEquals(written, local)))
                {
                    swaps.Remove(local.Id);
                }
            }
        }

        if (swaps.Count == 0)
        {
            return method;
        }

        return AccessPathFolding.WithBlocks(method, method.Blocks.Select(block =>
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && swaps.ContainsKey(target.Id))
                {
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic store
                    && Lanes(store) is var (values, address, displacement, width)
                    && values.Any(value => value is SemanticExpression.Local { Id: var id } && swaps.ContainsKey(id)))
                {
                    for (var lane = 0; lane < values.Length; lane++)
                    {
                        var at = displacement + lane * width;
                        if (values[lane] is SemanticExpression.Local { Id: var id } && swaps.TryGetValue(id, out var original))
                        {
                            statements.Add(Store(Part(original, 1, store.Evidence), address, at, 8, store.Evidence));
                            statements.Add(Store(Part(original, 0, store.Evidence), address, at + 8, 8, store.Evidence));
                        }
                        else
                        {
                            statements.Add(Store(values[lane], address, at, width, store.Evidence));
                        }
                    }

                    continue;
                }

                statements.Add(statement);
            }

            return block with { Statements = statements.ToImmutable() };
        }));
    }

    private static (ImmutableArray<SemanticExpression> Values, SemanticExpression Address, long Displacement, int Width)? Lanes(SemanticStatement.StoreIntrinsic store)
    {
        if (store.Name is not ("store.unknown" or "store.compound") || store.AccessWidth <= 0 || store.Arguments.Length < 2)
        {
            return null;
        }

        var displacement = 0L;
        var hasDisplacement = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out displacement);
        var values = hasDisplacement ? store.Arguments[..^2] : store.Arguments[..^1];
        return values.Length == 0 || store.AccessWidth % values.Length != 0
            ? null
            : (values, hasDisplacement ? store.Arguments[^2] : store.Arguments[^1], displacement, store.AccessWidth / values.Length);
    }

    private static SemanticExpression Part(SemanticExpression.Local whole, int lane, EvidenceSet evidence) =>
        new SemanticExpression.RuntimeIntrinsic(
            "load.compound_part",
            [whole, new SemanticExpression.Constant((long)lane, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence)],
            new TypeConstraint.Unknown(evidence),
            evidence) { AccessWidth = 8 };

    private static SemanticStatement Store(SemanticExpression value, SemanticExpression address, long displacement, int width, EvidenceSet evidence) =>
        new SemanticStatement.StoreIntrinsic(
            "store.unknown",
            [value, address, new SemanticExpression.Constant(displacement, new TypeConstraint.Integer(64, Signedness.Signed, evidence), evidence)],
            evidence) { AccessWidth = width };
}
