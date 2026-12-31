using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 直线路径上已知的整数常量定下的分支：同一串语句里最近一次写是 <c>L = C</c>，其后到某个 if 之间没有再写 L、
/// 也没有标签，这个 if 的条件按这些已知常量算得出真假时，只留走得到的那一臂；参与过判定、之后再也没有读的局部，
/// 连同它的常量写（和声明占位）一起删掉。
///
/// clang 早已把直线上的常量传播干净，输出里还剩这种形状，只能是结构化把汇合处的代码抄进了各个前驱。il2cpp 2022.3 的
/// leave 目标就是这样（<c>IL2CPP_LEAVE</c> / <c>IL2CPP_JUMP_TBL</c>）：各出口先 <c>num = 5</c> / <c>num = 6</c>，再进共用的
/// finally 与按 num 的分派；抄进各出口之后，每份分派都是定的。删掉之后各出口前只剩那份 F，<see cref="TryFinallyPass"/>
/// 才认得出 finally（NewManifestUtilsImpl.AddPermission 的 foreach）。
/// 只用条件求值（<see cref="StructuredConstantConditionPass.Evaluate"/>），不往别处代入。循环体、switch 的各臂、try 的处理块
/// 从空集开始；复合语句之后去掉其中写过的局部，含标签的复合语句之后全部作废；被 ++/--、byref 实参、lambda、
/// 运行时内建引用过的局部不参与。
/// </summary>
public sealed class StructuredStraightConstantBranchPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var walker = new Walker(Excluded(body));
        var rewritten = walker.Block(body, []);
        if (walker.Decided.Count == 0)
        {
            return body;
        }

        var reads = Reads(rewritten);
        var dead = walker.Decided
            .Where(id => reads.GetValueOrDefault(id) == 0 && OnlyConstantWrites(rewritten, id))
            .ToHashSet();
        return dead.Count == 0 ? rewritten : Strip(rewritten, dead);
    }

    private sealed class Walker(HashSet<int> excluded)
    {
        public HashSet<int> Decided { get; } = [];

        public StructuredStatement.Block Block(StructuredStatement.Block block, Dictionary<int, SemanticExpression.Constant> known)
        {
            var output = new List<StructuredStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is StructuredStatement.If conditional
                    && !HasSideEffects(conditional.Condition)
                    && Decide(conditional.Condition, known) is { } truth
                    && !HasLabel(truth ? conditional.Else : conditional.Then))
                {
                    // 走得到的那一臂接着这串直线往下走。
                    if ((truth ? conditional.Then : conditional.Else) is { } taken)
                    {
                        output.AddRange(Block(taken, known).Statements);
                    }

                    changed = true;
                    continue;
                }

                var next = Statement(statement, known);
                changed |= !ReferenceEquals(next, statement);
                output.Add(next);
            }

            return changed ? StructuredStatementFactory.Block(output) : block;
        }

        private StructuredStatement Statement(StructuredStatement statement, Dictionary<int, SemanticExpression.Constant> known)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }:
                    if (value is SemanticExpression.Constant constant && IsInteger(constant) && !excluded.Contains(target.Id))
                    {
                        known[target.Id] = constant;
                    }
                    else if (!IsPlaceholder(value))
                    {
                        known.Remove(target.Id);
                    }

                    return statement;
                case StructuredStatement.Semantic:
                case StructuredStatement.Break:
                case StructuredStatement.Continue:
                case StructuredStatement.Goto:
                    return statement;
                case StructuredStatement.Label:
                    known.Clear();
                    return statement;
                case StructuredStatement.Block nested:
                    return Block(nested, known);
            }

            var rewritten = statement switch
            {
                StructuredStatement.If conditional => Same(
                    conditional,
                    conditional with
                    {
                        Then = Block(conditional.Then, new(known)),
                        Else = conditional.Else is { } otherwise ? Block(otherwise, new(known)) : null
                    }),
                StructuredStatement.Try guarded => Same(
                    guarded,
                    guarded with
                    {
                        Body = Block(guarded.Body, new(known)),
                        Handler = Block(guarded.Handler, []),
                        Catches = guarded.Catches.IsDefaultOrEmpty
                            ? guarded.Catches
                            : [.. guarded.Catches.Select(c => c with { Body = Block(c.Body, []) })],
                        Finally = guarded.Finally is { } fin ? Block(fin, []) : null
                    }),
                StructuredStatement.Using scoped => Same(scoped, scoped with { Body = Block(scoped.Body, WithoutLocal(known, scoped.Resource.Id)) }),
                StructuredStatement.While loop => Same(loop, loop with { Body = Block(loop.Body, []) }),
                StructuredStatement.DoWhile loop => Same(loop, loop with { Body = Block(loop.Body, []) }),
                StructuredStatement.For loop => Same(loop, loop with { Body = Block(loop.Body, []) }),
                StructuredStatement.ForEach loop => Same(loop, loop with { Body = Block(loop.Body, []) }),
                StructuredStatement.Switch selection => Same(
                    selection,
                    selection with
                    {
                        Cases = selection.Cases.Select(item => item with { Body = Block(item.Body, []) }).ToImmutableArray(),
                        Default = Block(selection.Default, [])
                    }),
                _ => statement
            };
            if (HasLabel(statement))
            {
                known.Clear();
            }
            else
            {
                foreach (var id in Assigned(statement))
                {
                    known.Remove(id);
                }
            }

            return rewritten;
        }

        /// <summary>条件里每个读到的已知局部换成它的常量之后的真值；没有已知局部参与、或算不出来时为 null。</summary>
        private bool? Decide(SemanticExpression condition, Dictionary<int, SemanticExpression.Constant> known)
        {
            if (known.Count == 0)
            {
                return null;
            }

            var used = new HashSet<int>();
            var substituted = SemanticExpressionRewrite.Expression(condition, node =>
            {
                if (node is SemanticExpression.Local local
                    && known.TryGetValue(local.Id, out var constant)
                    && NormalizeConstantForType(constant, local.Type) is { } normalized)
                {
                    used.Add(local.Id);
                    return normalized;
                }

                return node;
            });
            if (used.Count == 0 || StructuredConstantConditionPass.Evaluate(substituted) is not { } truth)
            {
                return null;
            }

            Decided.UnionWith(used);
            return truth;
        }
    }

    private static bool HasSideEffects(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node =>
            node is SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.StackAlloc
                or SemanticExpression.Await
                or SemanticExpression.Lambda
            || (node is SemanticExpression.Unary unary && SemanticAliasing.IsMutatingUnary(unary)));

    private static Dictionary<int, SemanticExpression.Constant> WithoutLocal(
        Dictionary<int, SemanticExpression.Constant> known,
        int id)
    {
        var copy = new Dictionary<int, SemanticExpression.Constant>(known);
        copy.Remove(id);
        return copy;
    }

    private static SemanticExpression.Constant? NormalizeConstantForType(
        SemanticExpression.Constant constant,
        TypeConstraint targetType)
    {
        if (targetType is TypeConstraint.Unknown)
        {
            return constant with { Type = targetType };
        }

        if (targetType is not TypeConstraint.Integer integer)
        {
            return null;
        }

        if (!Semantics.SemanticConstants.TryInt64(constant, out var raw))
        {
            return null;
        }

        if (integer.Width == 1)
        {
            return new SemanticExpression.Constant(raw != 0, targetType, constant.Evidence);
        }

        if (integer.Width is <= 0 or > 64)
        {
            return null;
        }

        ulong mask = integer.Width == 64 ? ulong.MaxValue : (1UL << integer.Width) - 1UL;
        ulong masked = (ulong)raw & mask;
        object normalized = integer.Signedness switch
        {
            Signedness.Unsigned => masked,
            Signedness.Signed when integer.Width < 64 && (masked & (1UL << (integer.Width - 1))) != 0 =>
                unchecked((long)(masked | ~mask)),
            Signedness.Signed => unchecked((long)masked),
            _ => masked == (ulong)raw ? raw : unchecked((long)masked)
        };
        return new SemanticExpression.Constant(normalized, targetType, constant.Evidence);
    }

    private static T Same<T>(T original, T rewritten)
        where T : StructuredStatement =>
        ChildBlocks(original).Zip(ChildBlocks(rewritten)).All(pair => ReferenceEquals(pair.First, pair.Second))
            ? original
            : rewritten;

    private static IEnumerable<StructuredStatement.Block?> ChildBlocks(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.If conditional => conditional.Else is null ? [conditional.Then] : [conditional.Then, conditional.Else],
            StructuredStatement.Try guarded => StructuredBlocks.Children(guarded),
            StructuredStatement.Using scoped => [scoped.Body],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Switch selection => [.. selection.Cases.Select(item => item.Body), selection.Default],
            _ => []
        };

    private static bool IsInteger(SemanticExpression.Constant constant) =>
        constant.Type is TypeConstraint.Integer or TypeConstraint.Unknown
        && constant.Value is long or ulong or int or uint or short or ushort or byte or sbyte or bool;

    /// <summary>声明占位（发射成不带初值的声明）不算写。</summary>
    private static bool IsPlaceholder(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.Length: 0 };

    private static bool HasLabel(StructuredStatement? statement)
    {
        if (statement is null)
        {
            return false;
        }

        var labels = new List<string>();
        StructuredLabels.CollectLabels(statement, labels);
        return labels.Count > 0;
    }

    /// <summary>不按直线写序推断的局部：被 ++/--、byref 实参、lambda 体、运行时内建的实参引用过的（可能经别的途径改写）。</summary>
    private static HashSet<int> Excluded(StructuredStatement.Block body)
    {
        var excluded = new HashSet<int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            switch (node)
            {
                case SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec", Operand: SemanticExpression.Local operand }:
                    excluded.Add(operand.Id);
                    break;
                case SemanticExpression.AddressOf { Target: var addrTarget }:
                    foreach (var l in SemanticExpressionWalk.All(addrTarget).OfType<SemanticExpression.Local>())
                    {
                        excluded.Add(l.Id);
                    }

                    break;
                case SemanticExpression.Call call:
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        var isByRefOrUnknown = !call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length
                            ? call.ParameterTypes[index] is TypeConstraint.ManagedByRef
                            : call.Arguments[index].Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef;
                        if (isByRefOrUnknown && call.Arguments[index] is SemanticExpression.Local byRef)
                        {
                            excluded.Add(byRef.Id);
                        }
                    }

                    break;
                case SemanticExpression.NewObject created:
                    for (var index = 0; index < created.Arguments.Length; index++)
                    {
                        var isByRefOrUnknown = !created.ParameterTypes.IsDefaultOrEmpty && index < created.ParameterTypes.Length
                            ? created.ParameterTypes[index] is TypeConstraint.ManagedByRef
                            : created.Arguments[index].Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef;
                        if (isByRefOrUnknown && created.Arguments[index] is SemanticExpression.Local byRef)
                        {
                            excluded.Add(byRef.Id);
                        }
                    }

                    break;
                case SemanticExpression.Lambda lambda:
                    excluded.UnionWith(lambda.BodyStatements.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id));
                    if (lambda.StructuredBody is { } structuredLambda)
                    {
                        excluded.UnionWith(StructuredExpressionWalk.All(structuredLambda).OfType<SemanticExpression.Local>().Select(local => local.Id));
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    excluded.UnionWith(intrinsic.Arguments.OfType<SemanticExpression.Local>().Select(local => local.Id));
                    break;
            }
        }

        return excluded;
    }

    /// <summary>语句（任意深处）里被赋值的局部：赋值目标、for 的初值 / 步进、foreach 的循环变量、using 的资源、catch 的异常变量。</summary>
    private static IEnumerable<int> Assigned(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } } => [target.Id],
            StructuredStatement.For loop => (loop.Initializer.Target is SemanticExpression.Local start ? [start.Id] : Array.Empty<int>())
                .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.Select(e => e.Target).OfType<SemanticExpression.Local>().Select(l => l.Id))
                .Concat(loop.Iterator.Target is SemanticExpression.Local step ? [step.Id] : [])
                .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.Select(e => e.Target).OfType<SemanticExpression.Local>().Select(l => l.Id))
                .Concat(Assigned(loop.Body)),
            StructuredStatement.ForEach loop => (loop.Item is { } item ? [item.Id] : Array.Empty<int>()).Concat(Assigned(loop.Body)),
            StructuredStatement.Using scoped => new[] { scoped.Resource.Id }.Concat(Assigned(scoped.Body)),
            StructuredStatement.Try guarded => (guarded.Exception is { } caught ? [caught.Id] : Array.Empty<int>())
                .Concat(guarded.Catches.IsDefaultOrEmpty ? [] : guarded.Catches.Where(c => c.Exception is not null).Select(c => c.Exception!.Id))
                .Concat(StructuredBlocks.Children(guarded).SelectMany(Assigned)),
            StructuredStatement.Block block => block.Statements.SelectMany(Assigned),
            _ => ChildBlocks(statement).OfType<StructuredStatement.Block>().SelectMany(Assigned)
        };

    /// <summary>每个局部被读的次数：赋值目标那一处不算。</summary>
    private static Dictionary<int, int> Reads(StructuredStatement.Block body)
    {
        var counts = StructuredExpressionWalk.CountLocals(body);
        foreach (var target in Targets(body))
        {
            counts[target] = counts.GetValueOrDefault(target) - 1;
        }

        return counts;
    }

    private static IEnumerable<int> Targets(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } } => [target.Id],
            StructuredStatement.Block block => block.Statements.SelectMany(Targets),
            _ => ChildBlocks(statement).OfType<StructuredStatement.Block>().SelectMany(Targets)
                .Concat(statement is StructuredStatement.For loop
                    ? new[] { loop.Initializer.Target, loop.Iterator.Target }
                        .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.Select(e => e.Target))
                        .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.Select(e => e.Target))
                        .OfType<SemanticExpression.Local>()
                        .Select(local => local.Id)
                    : [])
        };

    private static bool OnlyConstantWrites(StructuredStatement.Block body, int id) =>
        Writes(body, id).All(value => value is SemanticExpression.Constant || IsPlaceholder(value))
        && !Assigned(body).Except(Targets(body)).Contains(id);

    private static IEnumerable<SemanticExpression> Writes(StructuredStatement statement, int id) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                when target.Id == id => [value],
            StructuredStatement.Block block => block.Statements.SelectMany(item => Writes(item, id)),
            StructuredStatement.For loop => new[] { loop.Initializer, loop.Iterator }
                .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers)
                .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators)
                .Where(assign => assign.Target is SemanticExpression.Local local && local.Id == id)
                .Select(assign => assign.Value)
                .Concat(Writes(loop.Body, id)),
            _ => ChildBlocks(statement).OfType<StructuredStatement.Block>().SelectMany(item => Writes(item, id))
        };

    private static StructuredStatement.Block Strip(StructuredStatement.Block block, HashSet<int> dead) =>
        StructuredStatementFactory.Block(
            block.Statements
                .Where(statement => !IsDeadWrite(statement, dead))
                .Select(statement => statement is StructuredStatement.Block nested
                    ? Strip(nested, dead)
                    : StructuredRewrite.MapBlocks(statement, inner => Strip(inner, dead))));

    private static bool IsDeadWrite(StructuredStatement statement, HashSet<int> dead) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } }
        && dead.Contains(target.Id);
}
