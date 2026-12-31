using System.Collections.Generic;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using static Khymics.Decompiler.Semantics.JointSolver.UnifiedMemoryFacts;

namespace Khymics.Decompiler.Semantics;

public sealed record Vector3MagnitudeFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把内联的三分量平方和开方收回 <c>Vector3.magnitude</c> / <c>Vector3.Distance</c>，
/// 没有开方的同样三路平方和收回 <c>sqrMagnitude</c>。
///
/// Unity 的 <c>Vector3.Distance(a, b)</c> 就是
/// <c>sqrt((ax-bx)² + (ay-by)² + (az-bz)²)</c>，<c>magnitude</c> 少了那次减法。
/// ARM64 上是 <c>arm64.fsqrt</c> 加三次 <c>fmul</c>/<c>fadd</c>；NEON 也常把
/// y²/z² 插进向量再和标量 x² 相加，源码仍写属性。字段名必须是
/// <c>x</c>/<c>y</c>/<c>z</c>——这是 Vector2/3 的布局约定，不是某个游戏的字段。
/// 对不上就只把 <c>fsqrt</c> 收成 <c>MathF.Sqrt</c>。
/// </summary>
public static class Vector3MagnitudeFolding
{
    private readonly record struct MathTypes(TypeKey MathF, TypeKey SystemMath);

    public static Vector3MagnitudeFoldingResult Apply(SemanticMethod method, IMethodDeclarationLookup? methods = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, methods as IInstanceFieldLookup);
        var mathTypes = new MathTypes(
            new TypeKey(coreLib, "System", "MathF"),
            new TypeKey(coreLib, "System", "Math"));
        return ApplyCore(method, methods, mathTypes);
    }

    /// <summary>
    /// <c>Distance(a, b)</c> 本游戏 metadata 里有就写它；没有时（裁剪过的游戏里源码没调过它）它的定义体 <c>(a - b).magnitude</c>
    /// 用到的减法运算符和 magnitude 取值器都有就写那个；都没有就不收。查不了 metadata 时照旧。
    /// </summary>
    private static SemanticExpression.Call? DistanceCall(
        TypeKey owner,
        SemanticExpression left,
        SemanticExpression right,
        EvidenceSet evidence,
        IMethodDeclarationLookup? methods)
    {
        var single = new TypeConstraint.Float(32, evidence);
        if (methods is null || methods.DeclaresMethod(owner, "Distance", true, [null, null]))
        {
            return new SemanticExpression.Call(new MethodKey(owner, "Distance"), "Distance", null, [left, right], CallDispatch.Direct, single, evidence);
        }

        if (!methods.DeclaresMethod(owner, "op_Subtraction", true, [null, null]) || !methods.DeclaresMethod(owner, "get_magnitude", false, []))
        {
            return null;
        }

        var vector = new TypeConstraint.ManagedValue(owner, evidence);
        var difference = new SemanticExpression.Call(
            new MethodKey(owner, "op_Subtraction"), "op_Subtraction", null, [left, right], CallDispatch.Direct, vector, evidence, [vector, vector]);
        return new SemanticExpression.Call(new MethodKey(owner, "get_magnitude"), "get_magnitude", difference, [], CallDispatch.Direct, single, evidence);
    }

    /// <summary>收成属性（magnitude / sqrMagnitude）要本游戏 metadata 里有那个取值器；查不了 metadata 时照旧。</summary>
    private static bool DeclaresGetter(TypeKey owner, string getter, IMethodDeclarationLookup? methods) =>
        methods is null || methods.DeclaresMethod(owner, getter, false, []);

    private static bool ContainsNonPureCallOrAllocation(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node => node switch
        {
            SemanticExpression.Call call => !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsPureValueGetter(call),
            SemanticExpression.NewObject created => !KnownPureCalls.IsPure(created),
            SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.Lambda => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } => name.StartsWith("call.", StringComparison.Ordinal),
            _ => false
        });

    private static Vector3MagnitudeFoldingResult ApplyCore(
        SemanticMethod method,
        IMethodDeclarationLookup? methods,
        MathTypes mathTypes)
    {
        // 绝不穿过含非纯调用/构造的局部定义展开（如 `v = rb.velocity`、`v = GetNextVector()`）：
        // 否则当 `v` 另有其他读取点时，把 `v` 替换成调用会导致副作用或引擎属性被重复求值两次（BallController.velocity 缺陷）。
        // 仅保留无副作用定义与已知纯数学运算（如 `op_Subtraction`）；单用局部留给下游 ExpressionInliningPass 按单用+无干扰规则安全内联。
        var rawDefinitions = SemanticDefinitions.Collect(method);
        var definitions = rawDefinitions
            .Where(pair => !ContainsNonPureCallOrAllocation(pair.Value))
            .ToDictionary(pair => pair.Key, pair => pair.Value);
        // 仍有高 lane（lane != 0 或非常数 lane）`load.compound_part(local, lane)` 读取的打包 SIMD 局部（如 2-lane `fsqrt v0.2s, v0.2s`
        // 及其上游 2-lane 平方和局部）：不可在 lane 拆分前把整颗赋值折成单 lane 的 `.magnitude` / `.sqrMagnitude`，否则会永久丢失其余 lane。
        var highLaneLocals = new HashSet<int>();
        foreach (var expr in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local packedLocal, var laneArg]
                }
                && (!SemanticConstants.TryInt64(laneArg, out var laneIndex) || laneIndex != 0))
            {
                highLaneLocals.Add(packedLocal.Id);
            }
        }

        if (highLaneLocals.Count > 0)
        {
            var queue = new Queue<int>(highLaneLocals);
            while (queue.Count > 0)
            {
                var id = queue.Dequeue();
                if (!definitions.TryGetValue(id, out var def))
                {
                    continue;
                }

                foreach (var childLocal in SemanticExpressionWalk.All(def).OfType<SemanticExpression.Local>())
                {
                    if (highLaneLocals.Add(childLocal.Id))
                    {
                        queue.Enqueue(childLocal.Id);
                    }
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && highLaneLocals.Contains(target.Id))
                {
                    continue;
                }

                var next = Rewrite(statements[index], definitions, methods, mathTypes, ref folded);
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

        return folded == 0
            ? new Vector3MagnitudeFoldingResult(method, 0)
            : new Vector3MagnitudeFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods,
        MathTypes mathTypes,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, methods, mathTypes, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, methods, mathTypes, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, methods, mathTypes, ref folded) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, definitions, methods, mathTypes, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, methods, mathTypes, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, methods, mathTypes, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods,
        MathTypes mathTypes,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, methods, mathTypes, ref folded);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods,
        MathTypes mathTypes,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, methods, mathTypes, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods,
        MathTypes mathTypes,
        ref int folded)
    {
        // x²+y²(+z²+w²) < kEpsilon² 是 Vector2/3/4 的 operator==，
        // 不是距离。两分量平方和本身仍保持展开，只有配上这个阈值才收。
        if (TryFoldVectorEquality(expression, definitions) is { } equality)
        {
            folded++;
            return equality;
        }

        if (TryFoldSqrt(expression, definitions, methods, mathTypes) is { } foldedSqrt)
        {
            folded++;
            return foldedSqrt;
        }

        if (TryFoldPairwiseAdd(expression, definitions) is { } foldedAdd)
        {
            folded++;
            return foldedAdd;
        }

        if (TryFoldSquareSum(expression, definitions, methods) is { } squares)
        {
            folded++;
            return squares;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, methods, mathTypes, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, methods, mathTypes, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, methods, mathTypes, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, methods, mathTypes, ref folded),
                Right = Rewrite(binary.Right, definitions, methods, mathTypes, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, definitions, methods, mathTypes, ref folded) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Rewrite(created.Arguments, definitions, methods, mathTypes, ref folded) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, definitions, methods, mathTypes, ref folded) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, methods, mathTypes, ref folded),
                Index = Rewrite(element.Index, definitions, methods, mathTypes, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, methods, mathTypes, ref folded) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambda(lambda.Body, definitions, methods, mathTypes, ref folded)
            },
            _ => expression
        };
    }

    private static SemanticExpression? TryFoldSqrt(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods,
        MathTypes mathTypes)
    {
        SemanticExpression? argument = null;
        TypeConstraint type;
        EvidenceSet evidence;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.fsqrt",
                Arguments.Length: 1
            } sqrt && !VectorFormatEvidence.IsPackedSqrt(sqrt))
        {
            argument = sqrt.Arguments[0];
            type = sqrt.Type;
            evidence = sqrt.Evidence;
        }
        else if (expression is SemanticExpression.Call
            {
                DisplayName: "Sqrt",
                Arguments.Length: 1
            } math
            && IsSqrtCallee(math))
        {
            argument = math.Arguments[0];
            type = math.Type;
            evidence = math.Evidence;
        }
        else
        {
            return null;
        }

        argument = SemanticDefinitions.Deref(argument, definitions);
        if (type is not TypeConstraint.Float { Width: 32 or 64 })
        {
            type = argument.Type is TypeConstraint.Float { Width: 64 }
                ? new TypeConstraint.Float(64, evidence)
                : new TypeConstraint.Float(32, evidence);
        }
        var addends = new List<SemanticExpression>();
        CollectAddends(argument, addends, definitions);

        if (TryPacked(addends, definitions, methods, out var packed))
        {
            return packed;
        }

        if (TrySquares(addends, definitions, out var terms))
        {
            if (TryVector(terms, definitions, methods, out var recovered))
            {
                return recovered;
            }

            return MathSqrt(Sum(addends, type, evidence), type, evidence, mathTypes);
        }

        if (ContainsPairwiseAdd(argument))
        {
            return MathSqrt(Sum(addends, type, evidence), type, evidence, mathTypes);
        }

        return expression is SemanticExpression.RuntimeIntrinsic
            ? MathSqrt(argument, type, evidence, mathTypes)
            : null;
    }

    private static bool ContainsPairwiseAdd(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.faddp" } => true,
            SemanticExpression.Binary binary =>
                ContainsPairwiseAdd(binary.Left) || ContainsPairwiseAdd(binary.Right),
            SemanticExpression.Unary unary => ContainsPairwiseAdd(unary.Operand),
            SemanticExpression.Call call =>
                (call.Receiver is { } receiver && ContainsPairwiseAdd(receiver))
                || call.Arguments.Any(ContainsPairwiseAdd),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(ContainsPairwiseAdd),
            _ => false
        };

    private static SemanticExpression Sum(
        IReadOnlyList<SemanticExpression> terms,
        TypeConstraint type,
        EvidenceSet evidence)
    {
        var result = terms[0];
        for (var index = 1; index < terms.Count; index++)
        {
            result = new SemanticExpression.Binary(
                "+f",
                result,
                terms[index],
                type,
                evidence);
        }

        return result;
    }

    private static bool IsSqrtCallee(SemanticExpression.Call call)
    {
        var type = call.Method?.DeclaringType.Name;
        return type is null or "MathF" or "Math" or "Mathf";
    }

    private static SemanticExpression MathSqrt(
        SemanticExpression argument,
        TypeConstraint type,
        EvidenceSet evidence,
        MathTypes mathTypes) =>
        new SemanticExpression.Call(
            new MethodKey(
                type is TypeConstraint.Float { Width: 64 }
                    ? mathTypes.SystemMath
                    : mathTypes.MathF,
                "Sqrt"),
            "Sqrt",
            null,
            [argument],
            CallDispatch.Direct,
            type,
            evidence,
            [type]);

    /// <summary>
    /// NEON 把三分量平方打成一次向量乘：<c>v * v</c> 再水平加、开方。源码是
    /// <c>v.magnitude</c> / <c>Vector3.Distance(a, b)</c>，不是分量平方和。
    /// 旁边残留的标量占位（没接到的 HFA 通道）忽略。
    /// </summary>
    private static bool TryPacked(
        IReadOnlyList<SemanticExpression> terms,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods,
        out SemanticExpression recovered)
    {
        recovered = default!;
        SemanticExpression? vector = null;
        TypeKey? vectorType = null;
        SemanticExpression? distanceLeft = null;
        SemanticExpression? distanceRight = null;
        TypeKey? distanceType = null;
        foreach (var term in terms)
        {
            if (TrySquare(term, out var root))
            {
                var peeled = SemanticDefinitions.Deref(root, definitions);
                if (IsSub(peeled, out var left, out var right)
                    && IsVectorValue(left, definitions, out var leftType)
                    && IsVectorValue(right, definitions, out var rightType)
                    && TypeKey.SameDefinition(leftType, rightType))
                {
                    if (distanceLeft is not null
                        && (!Same(distanceLeft, left) || !Same(distanceRight!, right)))
                    {
                        return false;
                    }

                    distanceLeft = left;
                    distanceRight = right;
                    distanceType = leftType;
                    continue;
                }

                if (IsVectorValue(peeled, definitions, out var type))
                {
                    if (vector is not null && !Same(vector, peeled))
                    {
                        return false;
                    }

                    vector = peeled;
                    vectorType = type;
                    continue;
                }

                if (IsPlaceholder(peeled))
                {
                    continue;
                }

                return false;
            }

            if (IsPlaceholder(term))
            {
                continue;
            }

            return false;
        }

        if (vector is not null && distanceLeft is null && vectorType is { } packedType && DeclaresGetter(packedType, "get_magnitude", methods))
        {
            recovered = new SemanticExpression.Call(
                new MethodKey(packedType, "get_magnitude"),
                "get_magnitude",
                vector,
                [],
                CallDispatch.Direct,
                new TypeConstraint.Float(32, vector.Evidence),
                vector.Evidence);
            return true;
        }

        if (distanceLeft is not null
            && vector is null
            && distanceType is { } packedDistance
            && distanceRight is not null
            && DistanceCall(packedDistance, distanceLeft, distanceRight, distanceLeft.Evidence, methods) is { } packedCall)
        {
            recovered = packedCall;
            return true;
        }

        return false;
    }

    private static bool TrySquares(
        IReadOnlyList<SemanticExpression> terms,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out List<SemanticExpression> roots)
    {
        roots = [];
        if (terms.Count is not (2 or 3))
        {
            return false;
        }

        foreach (var term in terms)
        {
            if (TrySquare(term, out var root))
            {
                roots.Add(root);
                continue;
            }

            if (TryPackedAdjacentSquare(term, definitions, out var adjacent))
            {
                roots.Add(adjacent);
                continue;
            }

            return false;
        }

        return true;
    }

    private static void CollectAddends(
        SemanticExpression expression,
        List<SemanticExpression> terms,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int>? expanding = null,
        int depth = 0)
    {
        // v = v + t：Deref 停在加法，左操作数还是 v，再展开就绕回去。
        // RFCluster.ClusterizeRangeShards 这类连通性循环会留下这种环。
        if (depth > 64)
        {
            if (!ContainsSame(terms, expression))
            {
                terms.Add(expression);
            }

            return;
        }

        expanding ??= [];
        if (expression is SemanticExpression.Local local && !expanding.Add(local.Id))
        {
            if (!ContainsSame(terms, expression))
            {
                terms.Add(expression);
            }

            return;
        }

        expression = SemanticDefinitions.Deref(expression, definitions);
        if (expression is SemanticExpression.Unary
            {
                Operator: "float_convert" or "int_convert" or "uint_convert"
                    or "cast" or "as" or "conv"
            } converted)
        {
            CollectAddends(converted.Operand, terms, definitions, expanding, depth + 1);
            return;
        }

        if (IsAdd(expression, out var left, out var right))
        {
            CollectAddends(left, terms, definitions, expanding, depth + 1);
            CollectAddends(right, terms, definitions, expanding, depth + 1);
            return;
        }

        if (TryInsertedLaneValues(expression, out var inserted))
        {
            foreach (var lane in inserted)
            {
                // NEON 常把已经加过的 z² 再插进向量再水平加。源码没有两次 z²。
                if (ContainsSame(terms, lane))
                {
                    continue;
                }

                CollectAddends(lane, terms, definitions, expanding, depth + 1);
            }

            return;
        }

        // 两路平方被收成 new Vector2(x², y²) 之后，fsqrt / faddp 仍是标量：水平相加。
        // 操作数经常是局部，必须先 deref，否则水平加会被收成整颗向量，比较再被收成 .x。
        if (expression is SemanticExpression.NewObject created
            && created.Arguments.Length is 2 or 3 or 4)
        {
            foreach (var argument in created.Arguments)
            {
                CollectAddends(argument, terms, definitions, expanding, depth + 1);
            }

            return;
        }

        // ARM64 把 x² 与 z² 打进同一个 2s 向量，再用 faddp 水平相加。
        // 语义上就是普通加法，拆开才能和标量的 y² 一起收成 magnitude / Distance。
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.faddp"
            } pairwise)
        {
            // 标量形 `faddp s0, v0.2s` 只加第 0、1 两条 lane。那颗向量被 HFA 打包成三 / 四个分量的构造时（`fmul v0.2s` 的积按 lane 0 约定
            // 定成 Vector3，插入链的底座是旧寄存器），后面的分量是没参与运算的残值，不是加数：g3 RFShatterAdvanced.IsCoplanar 的
            // magnitude 成了 `Sqrt(dz·dz + dx·dx + dy·dy + dz)`（错码，六个输入里 22 处）。插入链本身由 TryInsertedLaneValues 只取插进去的 lane。
            if (pairwise.Arguments is [var operand]
                && SemanticDefinitions.Deref(operand, definitions) is SemanticExpression.NewObject { Arguments: [var first, var second, _, ..] })
            {
                CollectAddends(first, terms, definitions, expanding, depth + 1);
                CollectAddends(second, terms, definitions, expanding, depth + 1);
                return;
            }

            foreach (var argument in pairwise.Arguments)
            {
                CollectAddends(argument, terms, definitions, expanding, depth + 1);
            }

            return;
        }

        if (!ContainsSame(terms, expression))
        {
            terms.Add(expression);
        }
    }

    private static bool ContainsSame(
        IReadOnlyList<SemanticExpression> terms,
        SemanticExpression candidate)
    {
        // Default / 占位平方可以出现两次（缺的 y² 和 z²），不能并成一项。
        if (IsPlaceholderTree(candidate))
        {
            return false;
        }

        foreach (var term in terms)
        {
            if (IsPlaceholderTree(term))
            {
                continue;
            }

            if (Same(term, candidate))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsPlaceholderTree(SemanticExpression expression) =>
        IsPlaceholder(expression)
        || expression is SemanticExpression.Binary binary
            && IsPlaceholderTree(binary.Left)
            && IsPlaceholderTree(binary.Right);

    /// <summary>
    /// <c>faddp(insert(insert(v, 0, x²), 1, y²))</c> 就是两路平方相加。
    /// 底座寄存器是旧值，不要算进去。
    /// </summary>
    private static bool TryInsertedLaneValues(
        SemanticExpression expression,
        out List<SemanticExpression> lanes)
    {
        lanes = [];
        var current = expression;
        var found = new SortedDictionary<int, SemanticExpression>();
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part",
                    Arguments: [var aggregate, var lane, var value]
                }
                || !SemanticConstants.TryInt64(lane, out var index)
                || index < 0)
            {
                break;
            }

            found[(int)index] = value;
            current = aggregate;
        }

        if (found.Count == 0)
        {
            return false;
        }

        lanes = [.. found.Values];
        return true;
    }

    private static SemanticExpression? TryFoldPairwiseAdd(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.faddp"
            } pairwise)
        {
            return null;
        }

        var addends = new List<SemanticExpression>();
        CollectAddends(pairwise, addends, definitions);

        var type = pairwise.Type is TypeConstraint.Float
            ? pairwise.Type
            : new TypeConstraint.Float(32, pairwise.Evidence);
        var resultWidth = type is TypeConstraint.Float { Width: var bits } ? bits : 32;
        if (addends.Count == 0
            || addends.Count == 1
                && addends[0] is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "insert.compound_part" or "arm64.faddp"
                }
            || addends.Exists(addend => IsAggregateAddend(addend, resultWidth)))
        {
            return null;
        }

        return addends.Count == 1
            ? addends[0]
            : Sum(addends, type, pairwise.Evidence);
    }

    /// <summary>
    /// Unity 2020–6000 的 <c>Vector2/3/4.operator==</c> 都是分量差的平方和
    /// 小于 <c>kEpsilon * kEpsilon</c>（<c>1e-5f</c> 的平方，约 <c>1e-10</c>）。
    /// 减掉的另一侧是 0 时就是和 <c>Vector*.zero</c> 比较。阈值对不上就保持
    /// 平方和，避免把真正的距离判断收成相等。
    /// </summary>
    private static SemanticExpression? TryFoldVectorEquality(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: "<" or "<=" or ">" or ">="
            } compare)
        {
            return null;
        }

        var sumOnLeft = IsEqualityEpsilon(compare.Right, definitions);
        var epsilonOnLeft = IsEqualityEpsilon(compare.Left, definitions);
        if (sumOnLeft == epsilonOnLeft)
        {
            return null;
        }

        var sum = sumOnLeft ? compare.Left : compare.Right;
        var less = compare.Operator is "<" or "<=";
        if (!sumOnLeft)
        {
            less = !less;
        }

        if (!TryEqualityVectors(sum, definitions, out var left, out var right))
        {
            return null;
        }

        return new SemanticExpression.Binary(
            less ? "==" : "!=",
            left,
            right,
            compare.Type,
            compare.Evidence);
    }

    /// <summary>
    /// <c>kEpsilon</c> 是 <c>1e-5f</c>，平方在 float32 里印出来是
    /// <c>9.9999994E-11</c>。只认这一档，旁边的 <c>1e-6</c> / <c>1e-4</c> 不是相等。
    /// </summary>
    private static bool IsEqualityEpsilon(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        expression = SemanticDefinitions.Deref(expression, definitions);
        while (expression is SemanticExpression.Unary
            {
                Operator: "float_convert" or "int_convert" or "uint_convert"
                    or "cast" or "as" or "conv"
            } converted)
        {
            expression = SemanticDefinitions.Deref(converted.Operand, definitions);
        }

        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        // 要逐位等于 float 上算出的 kEpsilon * kEpsilon：源码里写的 `sqrMagnitude < 1e-10f` 是相邻的另一个 float（1.00000001E-10），
        // 收成 == 就换了阈值。
        const float kEpsilon = 1E-05f;
        var epsilonSquared = (float)(kEpsilon * kEpsilon);
        return raw switch
        {
            float real => real == epsilonSquared,
            double real => real == epsilonSquared,
            _ => false
        };
    }

    private static bool TryEqualityVectors(
        SemanticExpression sum,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        left = default!;
        right = default!;
        if (SemanticDefinitions.Deref(sum, definitions) is SemanticExpression.Call
            {
                DisplayName: "get_sqrMagnitude",
                Receiver: { } receiver
            }
            && receiver.Type is TypeConstraint.ManagedValue { Type: { } squared }
            && ExpectedComponents(squared.Name) is not null)
        {
            // `(a - b).sqrMagnitude` 是 operator== 体里的分量差平方和本身（同一组减法、同一个求和次序）：比的是 a 与 b。
            if (SemanticDefinitions.Deref(receiver, definitions) is SemanticExpression.Call
                {
                    Receiver: null,
                    Method: { Name: "op_Subtraction", DeclaringType: var owner },
                    Arguments: [var minuend, var subtrahend]
                }
                && TypeKey.SameDefinition(owner, squared))
            {
                left = minuend;
                right = subtrahend;
                return true;
            }

            left = receiver;
            right = Zero(squared, receiver.Evidence);
            return true;
        }

        var addends = new List<SemanticExpression>();
        CollectAddends(sum, addends, definitions);
        if (addends.Count is < 2 or > 4)
        {
            return false;
        }

        var parts = new List<(string Name, SemanticExpression Left, SemanticExpression? Right, TypeKey Type)>();
        foreach (var addend in addends)
        {
            if (!TrySquare(SemanticDefinitions.Deref(addend, definitions), out var root)
                || !TryEqualityComponent(
                    SemanticDefinitions.Deref(root, definitions),
                    definitions,
                    out var name,
                    out var componentLeft,
                    out var componentRight,
                    out var type))
            {
                return false;
            }

            parts.Add((name, componentLeft, componentRight, type));
        }

        var declaring = parts[0].Type;
        if (parts.Exists(part => !TypeKey.SameDefinition(part.Type, declaring))
            || ExpectedComponents(declaring.Name) is not { } expected
            || parts.Count != expected.Length
            || parts.Select(part => part.Name).Distinct(StringComparer.Ordinal).Count() != expected.Length
            || expected.Any(name => parts.TrueForAll(part => part.Name != name)))
        {
            return false;
        }

        if (!SameReceiver(parts.Select(part => part.Left), definitions))
        {
            return false;
        }

        var compared = parts.Where(part => part.Right is not null).ToList();
        if (compared.Count != 0
            && (compared.Count != parts.Count
                || !SameReceiver(compared.Select(part => part.Right!), definitions)))
        {
            return false;
        }

        left = parts[0].Left;
        right = compared.Count == 0
            ? Zero(declaring, left.Evidence)
            : compared[0].Right!;
        return true;
    }

    private static bool TryEqualityComponent(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out string name,
        out SemanticExpression left,
        out SemanticExpression? right,
        out TypeKey type)
    {
        name = "";
        left = default!;
        right = null;
        type = default;
        if (expression is SemanticExpression.Field field
            && TryVectorComponent(field, out name, out left, out type))
        {
            return true;
        }

        if (!IsSub(expression, out var subLeft, out var subRight))
        {
            return false;
        }

        subLeft = SemanticDefinitions.Deref(subLeft, definitions);
        subRight = SemanticDefinitions.Deref(subRight, definitions);
        if (IsFloatZero(subRight, definitions)
            && subLeft is SemanticExpression.Field leftField
            && TryVectorComponent(leftField, out name, out left, out type))
        {
            return true;
        }

        if (subLeft is SemanticExpression.Field first
            && subRight is SemanticExpression.Field second
            && TryVectorComponent(first, out name, out left, out type)
            && TryVectorComponent(second, out var otherName, out right, out var otherType)
            && string.Equals(name, otherName, StringComparison.Ordinal)
            && TypeKey.SameDefinition(type, otherType))
        {
            return true;
        }

        return false;
    }

    private static bool TryVectorComponent(
        SemanticExpression.Field field,
        out string name,
        out SemanticExpression receiver,
        out TypeKey type)
    {
        name = field.Key.Name;
        receiver = field.Receiver!;
        type = field.Key.DeclaringType;
        return field.Receiver is not null && name is "x" or "y" or "z" or "w";
    }

    private static string[]? ExpectedComponents(string typeName) => typeName switch
    {
        "Vector2" => ["x", "y"],
        "Vector3" => ["x", "y", "z"],
        "Vector4" => ["x", "y", "z", "w"],
        _ => null
    };

    private static SemanticExpression Zero(TypeKey type, EvidenceSet evidence) =>
        new SemanticExpression.Field(
            new FieldKey(type, "zero"),
            null,
            true,
            new TypeConstraint.ManagedValue(type, evidence),
            evidence);

    private static bool IsFloatZero(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        expression = SemanticDefinitions.Deref(expression, definitions);
        while (expression is SemanticExpression.Unary
            {
                Operator: "float_convert" or "int_convert" or "uint_convert"
                    or "cast" or "as" or "conv" or "+"
            } converted)
        {
            expression = SemanticDefinitions.Deref(converted.Operand, definitions);
        }

        return expression is SemanticExpression.Constant constant && IsNumericZero(constant.Value);
    }

    /// <summary>
    /// 没有 <c>fsqrt</c> 的三分量平方和就是 <c>sqrMagnitude</c>。NEON 常把
    /// y²/z² 插进向量再和标量 x² 相加，源码仍写属性，不是某个脚本的算法。
    /// </summary>
    private static SemanticExpression? TryFoldSquareSum(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods)
    {
        if (!IsAdd(expression, out _, out _))
        {
            return null;
        }

        var addends = new List<SemanticExpression>();
        CollectAddends(expression, addends, definitions);
        if (!TrySquares(addends, definitions, out var terms)
            || !TryMagnitude(terms, definitions, methods, out var magnitude)
            || magnitude is not SemanticExpression.Call call
            || call.DisplayName != "get_magnitude"
            || call.Method is not { } key
            || !DeclaresGetter(key.DeclaringType, "get_sqrMagnitude", methods))
        {
            return null;
        }

        return call with
        {
            Method = key with { Name = "get_sqrMagnitude" },
            DisplayName = "get_sqrMagnitude"
        };
    }

    /// <summary>
    /// 水平加的结果是标量（<c>faddp s0, v0.2s</c> 产出 f32，<c>faddp d0, v0.2d</c> 产出 f64）。
    /// 操作数还停在整颗值类型、构造或更宽的打包向量（如 f128 / f64 传给 faddp s、f128 传给 faddp d）上时，
    /// 不能把 <c>faddp</c> 消成单个操作数——否则会静默丢掉第 1 条 lane 的加法。
    /// </summary>
    private static bool IsAggregateAddend(SemanticExpression expression, int resultWidth = 32) =>
        expression is SemanticExpression.NewObject
            or SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" }
        || expression.Type is TypeConstraint.ManagedValue
        || expression.Type is TypeConstraint.Float { Width: var width } && width > resultWidth;

    private static bool TrySquare(SemanticExpression expression, out SemanticExpression root)
    {
        root = expression;
        while (expression is SemanticExpression.Unary
            {
                Operator: "float_convert" or "int_convert" or "uint_convert"
                    or "cast" or "as" or "conv"
            } converted)
        {
            expression = converted.Operand;
        }

        return IsMul(expression, out var left, out var right) && Same(left, right) && (root = left) is not null;
    }

    private static bool TryVector(
        IReadOnlyList<SemanticExpression> terms,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods,
        out SemanticExpression recovered)
    {
        recovered = default!;
        return TryMagnitude(terms, definitions, methods, out recovered)
            || TryDistance(terms, definitions, methods, out recovered);
    }

    private static bool TryMagnitude(
        IReadOnlyList<SemanticExpression> terms,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods,
        out SemanticExpression recovered)
    {
        recovered = default!;
        var fields = new List<SemanticExpression.Field>();
        var placeholders = 0;
        foreach (var term in terms)
        {
            var current = SemanticDefinitions.Deref(term, definitions);
            if (IsPlaceholder(current))
            {
                placeholders++;
                continue;
            }

            if (current is SemanticExpression.Field field && IsComponent(field.Key.Name))
            {
                fields.Add(field);
                continue;
            }

            if (TryPackedAdjacentSquare(current, definitions, out var adjacent))
            {
                fields.Add(adjacent);
                continue;
            }

            return false;
        }

        if (fields.Count == 0
            || placeholders + fields.Count != terms.Count
            || !TryComponents(fields, definitions, out var receiver, out var type, placeholders)
            || !DeclaresGetter(type, "get_magnitude", methods))
        {
            return false;
        }

        recovered = new SemanticExpression.Call(
            new MethodKey(type, "get_magnitude"),
            "get_magnitude",
            receiver,
            [],
            CallDispatch.Direct,
            fields[0].Type,
            fields[0].Evidence);
        return true;
    }

    private static bool TryDistance(
        IReadOnlyList<SemanticExpression> terms,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IMethodDeclarationLookup? methods,
        out SemanticExpression recovered)
    {
        recovered = default!;
        var parts = new List<(string Name, SemanticExpression Left, SemanticExpression Right)>();
        TypeKey? type = null;
        SemanticExpression? sample = null;
        var placeholders = 0;
        foreach (var term in terms)
        {
            var current = SemanticDefinitions.Deref(term, definitions);
            if (IsPlaceholder(current))
            {
                placeholders++;
                continue;
            }

            if (!IsSub(current, out var left, out var right))
            {
                return false;
            }

            left = SemanticDefinitions.Deref(left, definitions);
            right = SemanticDefinitions.Deref(right, definitions);

            if (left is SemanticExpression.Field leftField
                && right is SemanticExpression.Field rightField
                && IsComponent(leftField.Key.Name)
                && string.Equals(leftField.Key.Name, rightField.Key.Name, StringComparison.Ordinal)
                && leftField.Receiver is not null
                && rightField.Receiver is not null)
            {
                parts.Add((leftField.Key.Name, leftField.Receiver, rightField.Receiver));
                type ??= leftField.Key.DeclaringType;
                sample ??= leftField;
                continue;
            }

            if (IsVectorValue(left, definitions, out var leftType)
                && IsVectorValue(right, definitions, out var rightType)
                && TypeKey.SameDefinition(leftType, rightType))
            {
                parts.Add(("x", left, right));
                type ??= leftType;
                sample ??= left;
                continue;
            }

            return false;
        }

        if (type is null
            || sample is null
            || parts.Count == 0
            || placeholders + parts.Count != terms.Count
            || !SameReceiver(parts.Select(part => part.Left), definitions)
            || !SameReceiver(parts.Select(part => part.Right), definitions)
            || !IsComponentSet(parts.Select(part => part.Name), parts.Count + placeholders))
        {
            return false;
        }

        if (!HasExactlyComponents(type.Value, parts.Count + placeholders)
            || DistanceCall(type.Value, parts[0].Left, parts[0].Right, sample.Evidence, methods) is not { } distance)
        {
            return false;
        }

        recovered = distance;
        return true;
    }

    private static bool IsVectorValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out TypeKey type)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current.Type is TypeConstraint.ManagedValue
            {
                Type.Name: "Vector2" or "Vector3" or "Vector4"
            } managed)
        {
            type = managed.Type;
            return true;
        }

        if (current is SemanticExpression.Call
            {
                DisplayName: "get_position" or "get_localPosition"
            } call)
        {
            type = call.Type is TypeConstraint.ManagedValue { Type: { } declared }
                ? declared
                : new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", "Vector3");
            return true;
        }

        type = default!;
        return false;
    }

    private static bool TryComponents(
        IReadOnlyList<SemanticExpression.Field> fields,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression receiver,
        out TypeKey type,
        int placeholders = 0)
    {
        receiver = NormalizeReceiver(fields[0].Receiver!, definitions);
        type = fields[0].Key.DeclaringType;
        var owner = type;
        return fields[0].Receiver is not null
            && SameReceiver(fields.Select(field => field.Receiver!), definitions)
            && fields.All(field => TypeKey.SameDefinition(field.Key.DeclaringType, owner))
            && IsComponentSet(fields.Select(field => field.Key.Name), fields.Count + placeholders)
            && HasExactlyComponents(owner, fields.Count + placeholders);
    }

    /// <summary>
    /// 平方和的项数就是宿主向量的全部分量：Vector4 / Quaternion 的 x² + y² + z² 不是它的 <c>sqrMagnitude</c>（那个含 w²），
    /// 收成属性再加上 w² 就把 w² 算了两遍（DOTween Vector4Plugin 的 <c>Mathf.Sqrt(v.w * v.w + v.sqrMagnitude)</c>）；别的类型上同名字段没有这些属性。
    /// </summary>
    private static bool HasExactlyComponents(TypeKey owner, int count) =>
        owner.Namespace == "UnityEngine" && ExpectedComponents(owner.Name) is { Length: var arity } && arity == count;

    private static bool IsComponentSet(IEnumerable<string> names, int count)
    {
        var set = names.ToHashSet(StringComparer.Ordinal);
        if (set.Any(name => !IsComponent(name)))
        {
            return false;
        }

        // 只有 {x,z} 是 XZ 平面 hypot（瞄准、地面距离），不是 Vector3.Distance。
        // 两分量 {x,y} 同样保持展开的 x²+y² / Sqrt：源码写 hypot，而且
        // fsqrt 仍在 NEON 寄存器里时收成 Distance 会把标量再当向量拆 lane。
        if (set.Contains("z") && !set.Contains("y"))
        {
            return false;
        }

        return count switch
        {
            3 => set.IsSubsetOf(["x", "y", "z"]) && set.Contains("x"),
            _ => false
        };
    }

    private static bool IsComponent(string name) =>
        name is "x" or "y" or "z";

    /// <summary>
    /// NEON 把相邻两个 float 打进一个 64 位寄存器再一起平方：
    /// <c>load.compound_part(v.y * v.y, 1)</c> 就是 <c>v.z * v.z</c>。
    /// </summary>
    private static bool TryPackedAdjacentSquare(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Field adjacent)
    {
        adjacent = null!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: 2
            } part
            || !SemanticConstants.TryInt64(part.Arguments[1], out var lane)
            || lane != 1)
        {
            return false;
        }

        var inner = SemanticDefinitions.Deref(part.Arguments[0], definitions);
        if (!TrySquare(inner, out var root))
        {
            return false;
        }

        if (SemanticDefinitions.Deref(root, definitions) is not SemanticExpression.Field field
            || !IsComponent(field.Key.Name)
            || NextComponent(field.Key.Name) is not { } next
            || field.Receiver is null)
        {
            return false;
        }

        adjacent = field with
        {
            Key = field.Key with { Name = next }
        };
        return true;
    }

    private static string? NextComponent(string name) =>
        name switch
        {
            "x" => "y",
            "y" => "z",
            "z" => "w",
            _ => null
        };

    private static bool SameReceiver(
        IEnumerable<SemanticExpression> receivers,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression? first = null;
        foreach (var receiver in receivers)
        {
            var current = NormalizeReceiver(receiver, definitions);
            if (first is null)
            {
                first = current;
                continue;
            }

            if (!Equivalent(first, current, definitions))
            {
                return false;
            }
        }

        return first is not null;
    }

    private static SemanticExpression NormalizeReceiver(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(receiver, definitions);
        if (current is SemanticExpression.Field { Receiver: { } nested } field)
        {
            return field with { Receiver = NormalizeReceiver(nested, definitions) };
        }

        return current;
    }

    private static bool Equivalent(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (Same(left, right))
        {
            return true;
        }

        left = NormalizeReceiver(left, definitions);
        right = NormalizeReceiver(right, definitions);
        return Same(left, right);
    }

    private static bool Same(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && Same(leftReceiver, rightReceiver))),
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator
                && Same(first.Left, second.Left)
                && Same(first.Right, second.Right),
            (SemanticExpression.RuntimeIntrinsic first, SemanticExpression.RuntimeIntrinsic second) =>
                first.Name == "Default"
                && second.Name == "Default",
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && Same(leftReceiver, rightReceiver))),
            (SemanticExpression.Unknown, SemanticExpression.Unknown) => true,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                IsNumericZero(first.Value) && IsNumericZero(second.Value),
            // 同一个数组的同一格（`points[k].normal.x * points[k].normal.x + …`）：与点积那边认同一颗值的口径一致，平方和先认成模长。
            (SemanticExpression.ArrayElement { Second: null } first, SemanticExpression.ArrayElement { Second: null } second) =>
                Same(first.Array, second.Array)
                && (Same(first.Index, second.Index)
                    || SemanticConstants.TryInt64(first.Index, out var leftIndex) && SemanticConstants.TryInt64(second.Index, out var rightIndex) && leftIndex == rightIndex),
            _ => false
        };

    private static bool IsPlaceholder(SemanticExpression expression)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
            || expression is SemanticExpression.Unknown)
        {
            return true;
        }

        if (expression is SemanticExpression.Constant { Value: { } value })
        {
            return IsNumericZero(value);
        }

        return (IsSub(expression, out var left, out var right)
                || IsAdd(expression, out left, out right))
            && IsPlaceholder(left)
            && IsPlaceholder(right);
    }

    private static bool IsNumericZero(object? value) =>
        value switch
        {
            null => true,
            0 or 0L or 0UL or 0f or 0d or 0u or (short)0 or (ushort)0 or (byte)0 or (sbyte)0 => true,
            float real => real == 0,
            double real => real == 0,
            _ => false
        };

    private static bool IsAdd(
        SemanticExpression expression,
        out SemanticExpression left,
        out SemanticExpression right) =>
        IsBinary(expression, ["+", "add", "fadd", "+f"], out left, out right);

    private static bool IsMul(
        SemanticExpression expression,
        out SemanticExpression left,
        out SemanticExpression right) =>
        IsBinary(expression, ["*", "mul", "fmul", "*f"], out left, out right);

    private static bool IsSub(
        SemanticExpression expression,
        out SemanticExpression left,
        out SemanticExpression right) =>
        IsBinary(expression, ["-", "sub", "fsub", "-f"], out left, out right);

    private static bool IsBinary(
        SemanticExpression expression,
        string[] operators,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        if (expression is SemanticExpression.Binary binary
            && operators.Contains(binary.Operator, StringComparer.Ordinal))
        {
            left = binary.Left;
            right = binary.Right;
            return true;
        }

        left = expression;
        right = expression;
        return false;
    }
}
