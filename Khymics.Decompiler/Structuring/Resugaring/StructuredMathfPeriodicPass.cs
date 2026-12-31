using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 内联掉的 Unity 周期函数写回去（UnityEngine.Mathf，2020–6000 同一实现）：
/// <list type="bullet">
/// <item><c>Repeat(t, length)</c> 的体是 <c>Clamp(t - Floor(t / length) * length, 0f, length)</c>。Clamp 与 Floor 各自已由
/// <see cref="FloatClampFolding"/> / <see cref="StructuredUnityRoundingPass"/> 收回，剩下的就是这个式子；length 是常量时 clang 把
/// <c>- x * c</c> 折成 <c>+ x * -c</c>，2 的幂把 <c>t / c</c> 换成乘倒数，都是同一个值。</item>
/// <item><c>DeltaAngle(current, target)</c> 是 <c>d = Repeat(target - current, 360f); return d &gt; 180f ? d - 360f : d;</c>：
/// 局部 d 只赋这一次、除了这个三元式没有别的用处时，赋值改成 <c>DeltaAngle(current, target)</c>、三元式换成 d（之后的内联把 d 代进去）。</item>
/// <item><c>SmoothDampAngle(current, target, ref v, …)</c> 是 <c>SmoothDamp(current, current + DeltaAngle(current, target), ref v, …)</c>
/// （内联之后才成一条式子，后段再跑一次）。</item>
/// </list>
/// 写回之后 t / length / current / target 各算一次、次序可能不同：都得没有副作用、多算几次看不出差别
/// （<see cref="SemanticSubstitution.CannotThrow"/>），几处写法相同。只认单精度。
/// g2 GameManager.FixedUpdate 的欧拉角、GameCamera 的三个 SmoothDampAngle、CoinParticle 的 DeltaAngle，trench / colordots 的计帧。
/// </summary>
public sealed class StructuredMathfPeriodicPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var methods = context.FieldLookup as IMethodDeclarationLookup;
        body = StructuredExpressionMap.Map(body, node => PowerOfTwo(Repeat(node), methods));
        body = DeltaAngles(body);
        body = StructuredExpressionMap.Map(body, expression => SmoothDampAngle(expression, null, methods));
        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);
        var capturedLocals = new HashSet<int>();
        var capturedParams = new HashSet<int>();
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            foreach (var expr in SemanticExpressionWalk.All(lambda))
            {
                switch (expr)
                {
                    case SemanticExpression.Local l: capturedLocals.Add(l.Id); break;
                    case SemanticExpression.Parameter p: capturedParams.Add(p.Index); break;
                }
            }
        }

        return AdjacentDeltaAngles(body, StructuredExpressionWalk.CountLocals(body), methods, aliasedLocals, aliasedParams, capturedLocals, capturedParams);
    }

    /// <summary>
    /// clang 把整数次幂规范成 <c>ldexp(1, n)</c>（<c>powf(2, (float)n)</c>，LibCallSimplifier）。C# 的 BCL 里对应 ScaleB，但 Unity 的基类库没有它，源码写的就是 Pow。
    /// </summary>
    private static SemanticExpression PowerOfTwo(SemanticExpression expression, IMethodDeclarationLookup? methods)
    {
        if (expression is not SemanticExpression.Call
            {
                Method: { DeclaringType: { Namespace: "System", Name: "MathF" or "Math" } owner, Name: "ScaleB" },
                Receiver: null,
                Arguments: [SemanticExpression.Constant { Value: var one }, var power]
            } call
            || one is not (1f or 1d))
        {
            return expression;
        }

        var single = owner.Name == "MathF";
        var real = new TypeConstraint.Float(single ? 32 : 64, call.Evidence);
        var mathf = new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", "Mathf");
        if (single && methods is not null && !methods.DeclaresMethod(mathf, "Pow", true, [real, real]))
        {
            return expression;
        }

        var method = single
            ? new MethodKey(mathf, "Pow")
            : new MethodKey(owner, "Pow");
        SemanticExpression two = new SemanticExpression.Constant(single ? 2f : 2d, real, call.Evidence);
        return call with
        {
            Method = method,
            DisplayName = "Pow",
            Arguments = [two, new SemanticExpression.Unary("cast", power, real, call.Evidence)],
            ParameterTypes = [real, real]
        };
    }

    private static SemanticExpression Repeat(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" } mathf, Name: "Clamp" },
            Receiver: null,
            Arguments: [var value, SemanticExpression.Constant { Value: float zero }, var length],
            Type: TypeConstraint.Float { Width: 32 }
        } clamp
        && BitConverter.SingleToInt32Bits(zero) == 0
        && Repeated(value, length) is { } t
            ? Mathf(mathf, "Repeat", [t, length], clamp)
            : expression;

    /// <summary><c>t - Mathf.Floor(t / length) * length</c>（及常量 length 的等值写法）里的 t；不是这个形状返回 null。</summary>
    private static SemanticExpression? Repeated(SemanticExpression value, SemanticExpression length)
    {
        if (!SemanticSubstitution.CannotThrow(length)
            || value is not SemanticExpression.Binary { Operator: "-f" or "+f", Right: SemanticExpression.Binary { Operator: "*f" } product } outer)
        {
            return null;
        }

        var (quotient, factor) = Floor(product.Left) is { } left ? (left, product.Right) : (Floor(product.Right), product.Left);
        var t = outer.Left;
        return quotient is not null
            && Scales(factor, length, negated: outer.Operator == "+f")
            && SemanticSubstitution.CannotThrow(t)
            && Quotient(quotient, t, length)
                ? t
                : null;
    }

    /// <summary><c>Mathf.Floor(x)</c> 的 x。</summary>
    private static SemanticExpression? Floor(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" }, Name: "Floor" },
            Receiver: null,
            Arguments: [var argument]
        }
            ? argument
            : null;

    /// <summary>乘的那一项就是 length；外层是加法时它是 -length（只有常量能这样折）。</summary>
    private static bool Scales(SemanticExpression factor, SemanticExpression length, bool negated) =>
        negated
            ? Single(factor) is { } scale && Single(length) is { } span && scale == -span
            : StructuralEquality.Equal(factor, length);

    /// <summary><c>t / length</c>，或 length 是 2 的幂时乘它的倒数（这时两者是同一个值）。</summary>
    private static bool Quotient(SemanticExpression quotient, SemanticExpression t, SemanticExpression length) =>
        quotient switch
        {
            SemanticExpression.Binary { Operator: "/f" } division =>
                StructuralEquality.Equal(division.Left, t) && StructuralEquality.Equal(division.Right, length),
            SemanticExpression.Binary { Operator: "*f" } product =>
                StructuralEquality.Equal(product.Left, t)
                && Single(product.Right) is { } reciprocal
                && Single(length) is { } span
                && (BitConverter.SingleToInt32Bits(span) & 0x7FFFFF) == 0
                && reciprocal == 1f / span,
            _ => false
        };

    /// <summary>
    /// <c>d = Repeat(target - current, 360f)</c> 且 d 别处只出现在一个 <c>d &gt; 180f ? d - 360f : d</c> 里：
    /// 赋值写成 <c>DeltaAngle(current, target)</c>，三元式写成 d。
    /// </summary>
    private static StructuredStatement.Block DeltaAngles(StructuredStatement.Block body)
    {
        var counts = StructuredExpressionWalk.CountLocals(body);
        var wrapped = new Dictionary<int, (SemanticExpression Current, SemanticExpression Target)>();
        Visit(body, statement =>
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Id: var id },
                        Value: SemanticExpression.Call
                        {
                            Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" }, Name: "Repeat" },
                            Arguments: [var difference, SemanticExpression.Constant { Value: 360f }]
                        }
                    }
                }
                && counts.GetValueOrDefault(id) == 4
                && Difference(difference) is { } operands
                && SemanticSubstitution.CannotThrow(operands.Target)
                && SemanticSubstitution.CannotThrow(operands.Current))
            {
                wrapped[id] = operands;
            }
        });
        if (wrapped.Count == 0)
        {
            return body;
        }

        var folded = new HashSet<int>();
        body = StructuredExpressionMap.Map(body, expression =>
            Wrapped(expression) is { } local && wrapped.ContainsKey(local) && folded.Add(local)
                ? SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().First(item => item.Id == local)
                : expression);
        return folded.Count == 0 ? body : Redefine(body, folded, wrapped);
    }

    /// <summary>
    /// <c>target - current</c>；target 是 0 时 clang 写成 <c>-current</c>（两者只差 0 的符号，Repeat 之后一样）。
    /// </summary>
    private static (SemanticExpression Current, SemanticExpression Target)? Difference(SemanticExpression difference) =>
        difference switch
        {
            SemanticExpression.Binary { Operator: "-f", Left: var target, Right: var current } => (current, target),
            SemanticExpression.Unary { Operator: "-", Operand: var current } negated =>
                (current, new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, negated.Evidence), negated.Evidence)),
            _ => null
        };

    private static void Visit(StructuredStatement.Block block, Action<StructuredStatement> action)
    {
        foreach (var statement in block.Statements)
        {
            action(statement);
            StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
            {
                Visit(child, action);
                return child;
            });
        }
    }

    /// <summary>收掉三元式的那几个 d：赋值写成 <c>DeltaAngle(current, target)</c>。</summary>
    private static StructuredStatement.Block Redefine(
        StructuredStatement.Block block,
        HashSet<int> folded,
        Dictionary<int, (SemanticExpression Current, SemanticExpression Target)> wrapped) =>
        StructuredStatementFactory.Block(block.Statements.Select(statement =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Id: var id },
                    Value: SemanticExpression.Call { Method.DeclaringType: var mathf } repeat
                } assign
            } semantic
            && folded.Contains(id)
                ? semantic with
                {
                    Statement = assign with { Value = Mathf(mathf, "DeltaAngle", [wrapped[id].Current, wrapped[id].Target], repeat) }
                }
                : StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Redefine(child, folded, wrapped))));

    /// <summary><c>d &gt; 180f ? d - 360f : d</c>（或 <c>d &lt;= 180f ? d : d - 360f</c>、180 写在左边）里的 d。</summary>
    private static int? Wrapped(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Arguments: [SemanticExpression.Binary test, var whenTrue, var whenFalse] } select
            || !SemanticSubstitution.IsSelect(select.Name))
        {
            return null;
        }

        var (local, over) = (test.Operator, test.Left, test.Right) switch
        {
            (">", SemanticExpression.Local d, var bound) when Is180(bound) => (d.Id, true),
            ("<=", SemanticExpression.Local d, var bound) when Is180(bound) => (d.Id, false),
            ("<", var bound, SemanticExpression.Local d) when Is180(bound) => (d.Id, true),
            (">=", var bound, SemanticExpression.Local d) when Is180(bound) => (d.Id, false),
            _ => (-1, false)
        };
        var (wrappedArm, plainArm) = over ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
        return local >= 0 && plainArm is SemanticExpression.Local { Id: var plain } && plain == local && Minus360(wrappedArm, local) ? local : null;
    }

    private static bool Is180(SemanticExpression expression) => expression is SemanticExpression.Constant { Value: 180f };

    /// <summary><c>d - 360f</c> 或 <c>d + -360f</c>。</summary>
    private static bool Minus360(SemanticExpression expression, int local) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "-f", Left: SemanticExpression.Local { Id: var id }, Right: SemanticExpression.Constant { Value: 360f } } => id == local,
            SemanticExpression.Binary { Operator: "+f", Left: SemanticExpression.Local { Id: var id }, Right: SemanticExpression.Constant { Value: -360f } } => id == local,
            _ => false
        };

    /// <summary>
    /// <c>d = DeltaAngle(c, t);</c> 紧接着的一句里 <c>SmoothDamp(c, c + d, …)</c>、d 别处不出现：两句之间没有别的语句，c、t 读到的还是同一个值，
    /// 收成 <c>SmoothDampAngle(c, t, …)</c>、删掉前一句（DeltaAngle 的三元式到后段才成形，那时内联已经跑过）。
    /// </summary>
    private static StructuredStatement.Block AdjacentDeltaAngles(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, int> counts,
        IMethodDeclarationLookup? methods,
        IReadOnlySet<int> aliasedLocals,
        IReadOnlySet<int> aliasedParams,
        IReadOnlySet<int> capturedLocals,
        IReadOnlySet<int> capturedParams)
    {
        var statements = block.Statements
            .Select(statement => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
                AdjacentDeltaAngles(child, counts, methods, aliasedLocals, aliasedParams, capturedLocals, capturedParams)))
            .ToList();
        for (var index = statements.Count - 2; index >= 0; index--)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Id: var id },
                        Value: SemanticExpression.Call { Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" }, Name: "DeltaAngle" }, Arguments: [var deltaCurrent, var deltaTarget] } delta
                    }
                }
                && counts.GetValueOrDefault(id) == 2
                && !aliasedLocals.Contains(id)
                && !capturedLocals.Contains(id)
                && IsStableForAdjacentMove(deltaCurrent, aliasedLocals, aliasedParams, capturedLocals, capturedParams)
                && IsStableForAdjacentMove(deltaTarget, aliasedLocals, aliasedParams, capturedLocals, capturedParams)
                && statements[index + 1] is StructuredStatement.Semantic next
                && !NextMutatesBeforeId(next.Statement, id))
            {
                var folded = false;
                var rewritten = SemanticExpressionMap.Map(next.Statement, expression =>
                {
                    var result = SmoothDampAngle(expression, (id, delta), methods);
                    folded |= !ReferenceEquals(result, expression);
                    return result;
                });
                if (folded)
                {
                    statements[index + 1] = next with { Statement = rewritten };
                    statements.RemoveAt(index);
                }
            }
        }

        return statements.Count == block.Statements.Length && statements.Zip(block.Statements).All(pair => ReferenceEquals(pair.First, pair.Second))
            ? block
            : StructuredStatementFactory.Block(statements);
    }

    private static bool IsStableForAdjacentMove(
        SemanticExpression expr,
        IReadOnlySet<int> aliasedLocals,
        IReadOnlySet<int> aliasedParams,
        IReadOnlySet<int> capturedLocals,
        IReadOnlySet<int> capturedParams) =>
        SemanticExpressionWalk.All(expr).All(node => node switch
        {
            SemanticExpression.Local l => !aliasedLocals.Contains(l.Id) && !capturedLocals.Contains(l.Id),
            SemanticExpression.Parameter p => !aliasedParams.Contains(p.Index) && !capturedParams.Contains(p.Index),
            SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Lambda or SemanticExpression.Await or SemanticExpression.AddressOf
                or SemanticExpression.Dereference or SemanticExpression.StackAlloc => false,
            SemanticExpression.Unary u when SemanticAliasing.IsMutatingUnary(u) || SemanticAliasing.IsAddressTakenUnary(u) => false,
            _ => true
        });

    private static bool NextMutatesBeforeId(SemanticStatement next, int id)
    {
        if (next is SemanticStatement.Assign assign)
        {
            if (TargetAddressHasMutation(assign.Target))
            {
                return true;
            }

            return ExprMutatesBeforeId(assign.Value, id, out var found) || !found;
        }

        foreach (var root in SemanticExpressionWalk.Roots(next))
        {
            if (ExprMutatesBeforeId(root, id, out var found))
            {
                return true;
            }

            if (found)
            {
                return false;
            }
        }

        return true;

        static bool TargetAddressHasMutation(SemanticExpression target) => target switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => false,
            SemanticExpression.Field f => !f.IsStatic && f.Receiver is { } rec && HasAnySideEffect(rec),
            SemanticExpression.ArrayElement e => HasAnySideEffect(e.Array)
                || HasAnySideEffect(e.Index)
                || (e.Second is { } s && HasAnySideEffect(s))
                || (!e.ExtraIndices.IsDefaultOrEmpty && e.ExtraIndices.Any(HasAnySideEffect)),
            _ => true
        };

        static bool HasAnySideEffect(SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).Any(node => node is
                SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Lambda
                or SemanticExpression.Await
                or SemanticExpression.Dereference
                or SemanticExpression.StackAlloc
                or SemanticExpression.AddressOf
                || (node is SemanticExpression.Unary u && (SemanticAliasing.IsMutatingUnary(u) || SemanticAliasing.IsAddressTakenUnary(u))));

        static bool ExprMutatesBeforeId(SemanticExpression expr, int targetId, out bool found)
        {
            if (expr is SemanticExpression.Local l && l.Id == targetId)
            {
                found = true;
                return false;
            }

            found = false;
            switch (expr)
            {
                case SemanticExpression.Binary b:
                    if (ExprMutatesBeforeId(b.Left, targetId, out found))
                    {
                        return true;
                    }

                    return !found && ExprMutatesBeforeId(b.Right, targetId, out found);
                case SemanticExpression.Unary u:
                    if (SemanticAliasing.IsMutatingUnary(u) || SemanticAliasing.IsAddressTakenUnary(u))
                    {
                        return true;
                    }

                    return ExprMutatesBeforeId(u.Operand, targetId, out found);
                case SemanticExpression.Field f when !f.IsStatic && f.Receiver is { } rec:
                    return ExprMutatesBeforeId(rec, targetId, out found);
                case SemanticExpression.ArrayElement e:
                    if (ExprMutatesBeforeId(e.Array, targetId, out found))
                    {
                        return true;
                    }

                    if (found)
                    {
                        return false;
                    }

                    if (ExprMutatesBeforeId(e.Index, targetId, out found))
                    {
                        return true;
                    }

                    if (found)
                    {
                        return false;
                    }

                    if (e.Second is { } s)
                    {
                        if (ExprMutatesBeforeId(s, targetId, out found))
                        {
                            return true;
                        }

                        if (found)
                        {
                            return false;
                        }
                    }

                    if (!e.ExtraIndices.IsDefaultOrEmpty)
                    {
                        foreach (var extra in e.ExtraIndices)
                        {
                            if (ExprMutatesBeforeId(extra, targetId, out found))
                            {
                                return true;
                            }

                            if (found)
                            {
                                return false;
                            }
                        }
                    }

                    return false;
                case SemanticExpression.Call c:
                    if (c.Receiver is { } cRec)
                    {
                        if (ExprMutatesBeforeId(cRec, targetId, out found))
                        {
                            return true;
                        }

                        if (found)
                        {
                            return false;
                        }
                    }

                    if (!c.Arguments.IsDefaultOrEmpty)
                    {
                        foreach (var arg in c.Arguments)
                        {
                            if (ExprMutatesBeforeId(arg, targetId, out found))
                            {
                                return true;
                            }

                            if (found)
                            {
                                return false;
                            }
                        }
                    }

                    return true;
                case SemanticExpression.NewObject n:
                    if (!n.Arguments.IsDefaultOrEmpty)
                    {
                        foreach (var arg in n.Arguments)
                        {
                            if (ExprMutatesBeforeId(arg, targetId, out found))
                            {
                                return true;
                            }

                            if (found)
                            {
                                return false;
                            }
                        }
                    }

                    return true;
                case SemanticExpression.RuntimeIntrinsic ri:
                    if (!ri.Arguments.IsDefaultOrEmpty)
                    {
                        foreach (var arg in ri.Arguments)
                        {
                            if (ExprMutatesBeforeId(arg, targetId, out found))
                            {
                                return true;
                            }

                            if (found)
                            {
                                return false;
                            }
                        }
                    }

                    return ri.StructureReturn is { } sret && ExprMutatesBeforeId(sret, targetId, out found);
                default:
                    return HasAnySideEffect(expr);
            }
        }
    }

    /// <summary>
    /// <c>SmoothDamp(c, c + DeltaAngle(c, t), …)</c> → <c>SmoothDampAngle(c, t, …)</c>；<paramref name="local"/> 给出时，
    /// 加上去的那一项也可以是赋成那次 DeltaAngle 的局部。
    /// </summary>
    private static SemanticExpression SmoothDampAngle(
        SemanticExpression expression,
        (int Id, SemanticExpression.Call Delta)? local,
        IMethodDeclarationLookup? methods)
    {
        if (expression is not SemanticExpression.Call
            {
                Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" } mathf, Name: "SmoothDamp" },
                Receiver: null,
                Arguments: [var current, SemanticExpression.Binary { Operator: "+f" } sum, ..]
            } damp
            || !SemanticSubstitution.CannotThrow(current))
        {
            return expression;
        }

        if (methods is not null)
        {
            var expectedParams = new TypeConstraint?[damp.Arguments.Length];
            for (var i = 0; i < damp.Arguments.Length; i++)
            {
                expectedParams[i] = !damp.ParameterTypes.IsDefaultOrEmpty && i < damp.ParameterTypes.Length
                    ? damp.ParameterTypes[i]
                    : damp.Arguments[i] is SemanticExpression.AddressOf
                        or SemanticExpression.Unary { Operator: "&" or "addr_of" or "ref" or "out" }
                        || damp.Arguments[i].Type is TypeConstraint.NativePointer
                        ? new TypeConstraint.ManagedByRef(null, damp.Arguments[i].Evidence)
                        : damp.Arguments[i].Type;
            }

            if (!methods.DeclaresMethod(mathf, "SmoothDampAngle", true, expectedParams))
            {
                return expression;
            }
        }

        SemanticExpression Resolve(SemanticExpression term) =>
            local is { } known && term is SemanticExpression.Local { Id: var id } && id == known.Id ? known.Delta : term;
        var (anchor, delta) = Resolve(sum.Right) is SemanticExpression.Call ? (sum.Left, Resolve(sum.Right)) : (sum.Right, Resolve(sum.Left));
        return StructuralEquality.Equal(anchor, current)
            && delta is SemanticExpression.Call
            {
                Method: { DeclaringType: { Namespace: "UnityEngine", Name: "Mathf" }, Name: "DeltaAngle" },
                Arguments: [var from, var target]
            }
            && StructuralEquality.Equal(from, current)
            && SemanticSubstitution.CannotThrow(target)
                ? damp with
                {
                    Method = new MethodKey(mathf, "SmoothDampAngle"),
                    DisplayName = "SmoothDampAngle",
                    Arguments = [current, target, .. damp.Arguments[2..]]
                }
                : expression;
    }

    private static SemanticExpression Mathf(TypeKey mathf, string name, SemanticExpression[] arguments, SemanticExpression original) =>
        new SemanticExpression.Call(
            new MethodKey(mathf, name),
            name,
            null,
            [.. arguments],
            CallDispatch.Direct,
            original.Type,
            original.Evidence,
            [.. arguments.Select(_ => (TypeConstraint)new TypeConstraint.Float(32, original.Evidence))]);

    private static float? Single(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: float value } ? value : null;
}
