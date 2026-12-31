using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 委托构造的方法在运行时才选定：clang 把各分支末尾一样的 <c>X(new D(this, M))</c> 合并成一份，方法指针成了分支里各赋一次的局部
/// （MainMenu.InitializeMainMenu：<c>if (mix) x2 = LoadMixLevels; else if (lock) x2 = LoadLockLevels; …; mode.InitializeUI(new UnityAction(this, x2));</c>），
/// 或者成了一次选择（GameUI.Initialize：<c>new UnityAction(this, isChallengeMode ? GoForDirectHomeScreen : OnNextClick)</c>）。
/// C# 没有「方法指针」值：发射出来是 <c>object x2 = …; new UnityAction(this, (long)x2)</c>，编不过（CS0428 / CS0149 / CS8917）。
/// <para>
/// 把委托构造分到每一个方法上：局部的每次赋值改成 <c>x2 = new D(this, M)</c>（局部随之定成委托类型，唯一的那次构造换成 x2）；
/// 选择改成两颗委托的选择。委托构造没有副作用，目标只求一次（选择只走一臂；局部各赋值处的目标与构造处是同一个值：this、
/// 静态方法的空目标、没被改写过的形参），换个位置看不出差别。
/// 判据只看 IR：方法实参是 <c>metadata.method</c> 用法（只有委托构造才拿方法指针当实参），局部的其余赋值只能是 Uninitialized / Default 占位。
/// </para>
/// </summary>
public sealed class StructuredDelegateMethodChoicePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var choices = Choices(body);
        if (choices.Count == 0 && !StructuredExpressionWalk.All(body).Any(IsSelectedDelegate))
        {
            return body;
        }

        var mapped = StructuredExpressionMap.Map(body, expression => expression switch
        {
            SemanticExpression.NewObject creation when IsSelectedDelegate(creation) => SplitSelect(creation),
            SemanticExpression.NewObject { Arguments: [_, SemanticExpression.Local local] } creation when choices.ContainsKey(local.Id) =>
                local with { Type = creation.Type },
            SemanticExpression.Local local when choices.TryGetValue(local.Id, out var creation) => local with { Type = creation.Type },
            _ => expression
        });
        return choices.Count == 0
            ? mapped
            : MapAssignments(mapped, assign => assign is { Target: SemanticExpression.Local target, Value: var value }
                && choices.TryGetValue(target.Id, out var creation)
                && (IsMethodUsage(value) || IsSelectedMethod(value))
                    ? assign with
                    {
                        Value = IsMethodUsage(value)
                            ? creation with { Arguments = [creation.Arguments[0], value] }
                            : SplitSelect(creation with { Arguments = [creation.Arguments[0], value] })
                    }
                    : assign);
    }

    /// <summary>
    /// 每次赋值都是方法用法（至少一次）、方法用法的选择或占位，所有的读都是同一种委托、同一目标的构造的方法实参（两个分支各自构造好几颗、只有方法不同，
    /// clang 合成一份，方法选一次）、构造的目标稳定的局部 → 那次构造。构造好几次的共用一颗委托：委托按目标和方法比较，看不出差别。
    /// </summary>
    private static Dictionary<int, SemanticExpression.NewObject> Choices(StructuredStatement.Block body)
    {
        var assignments = Assignments(body).ToList();
        var fits = new Dictionary<int, bool>();
        var usages = new HashSet<int>();
        foreach (var assign in assignments)
        {
            if (assign.Target is not SemanticExpression.Local local)
            {
                continue;
            }

            var usage = IsMethodUsage(assign.Value) || IsSelectedMethod(assign.Value);
            if (usage)
            {
                usages.Add(local.Id);
            }

            fits[local.Id] = fits.GetValueOrDefault(local.Id, true) && (usage || IsPlaceholder(assign.Value));
        }

        var mutated = MutatedParametersOf(body);
        var unsafeLocals = CollectUnsafeLocals(body);
        var definitions = assignments
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .ToDictionary(group => group.Key, group => group.Count());
        var counts = StructuredExpressionWalk.CountLocals(body);
        var choices = new Dictionary<int, SemanticExpression.NewObject>();
        foreach (var group in StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.NewObject>()
            .Where(creation => creation is { Arguments: [_, SemanticExpression.Local], Members.IsDefault: true })
            .GroupBy(creation => ((SemanticExpression.Local)creation.Arguments[1]).Id))
        {
            var first = group.First();
            if (!unsafeLocals.Contains(group.Key)
                && fits.GetValueOrDefault(group.Key)
                && usages.Contains(group.Key)
                && counts.GetValueOrDefault(group.Key) == definitions.GetValueOrDefault(group.Key) + group.Count()
                && IsStableTarget(first.Arguments[0], mutated)
                && group.All(creation => creation.ObjectType == first.ObjectType && StructuralEquality.Equal(creation.Arguments[0], first.Arguments[0])))
            {
                choices[group.Key] = first;
            }
        }

        return choices;
    }

    private static (HashSet<int> Locals, HashSet<int> Parameters, bool Anything) MutatedParametersOf(StructuredStatement root)
    {
        var locals = new HashSet<int>();
        var parameters = new HashSet<int>();
        var anything = false;
        void AddSemantic(SemanticStatement statement)
        {
            if (statement is SemanticStatement.Assign { Target: var target })
            {
                if (target is SemanticExpression.Local l)
                {
                    locals.Add(l.Id);
                }
                else if (target is SemanticExpression.Parameter p)
                {
                    parameters.Add(p.Index);
                }
            }
            else if (statement is SemanticStatement.StoreIntrinsic)
            {
                anything = true;
            }

            foreach (var rootExpr in SemanticExpressionWalk.Roots(statement))
            {
                ScanExpr(rootExpr);
            }
        }

        void ScanExpr(SemanticExpression? expression)
        {
            if (expression is null)
            {
                return;
            }

            foreach (var node in SemanticExpressionWalk.All(expression))
            {
                switch (node)
                {
                    case SemanticExpression.Unary unary when SemanticAliasing.IsMutatingUnary(unary) || SemanticAliasing.IsAddressTakenUnary(unary):
                        if (unary.Operand is SemanticExpression.Local ul)
                        {
                            locals.Add(ul.Id);
                        }
                        else if (unary.Operand is SemanticExpression.Parameter up)
                        {
                            parameters.Add(up.Index);
                        }

                        break;
                    case SemanticExpression.AddressOf addr:
                        if (addr.Target is SemanticExpression.Local al)
                        {
                            locals.Add(al.Id);
                        }
                        else if (addr.Target is SemanticExpression.Parameter ap)
                        {
                            parameters.Add(ap.Index);
                        }

                        break;
                    case SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty:
                        for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef && call.Arguments[i] is SemanticExpression.Parameter cp)
                            {
                                parameters.Add(cp.Index);
                            }
                        }

                        break;
                    case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                        for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                        {
                            if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef && created.Arguments[i] is SemanticExpression.Parameter np)
                            {
                                parameters.Add(np.Index);
                            }
                        }

                        break;
                }
            }
        }

        void Visit(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic sem:
                    AddSemantic(sem.Statement);
                    break;
                case StructuredStatement.Block block:
                    foreach (var s in block.Statements)
                    {
                        Visit(s);
                    }

                    break;
                case StructuredStatement.If branch:
                    ScanExpr(branch.Condition);
                    Visit(branch.Then);
                    if (branch.Else is { } els)
                    {
                        Visit(els);
                    }

                    break;
                case StructuredStatement.While loop:
                    ScanExpr(loop.Condition);
                    Visit(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Visit(loop.Body);
                    ScanExpr(loop.Condition);
                    break;
                case StructuredStatement.For loop:
                    AddSemantic(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var e in loop.ExtraInitializers)
                        {
                            AddSemantic(e);
                        }
                    }

                    ScanExpr(loop.Condition);
                    AddSemantic(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var e in loop.ExtraIterators)
                        {
                            AddSemantic(e);
                        }
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    ScanExpr(loop.Collection);
                    if (loop.Item is { } item)
                    {
                        locals.Add(item.Id);
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    ScanExpr(scope.Initializer);
                    locals.Add(scope.Resource.Id);
                    Visit(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    ScanExpr(selection.Selector);
                    foreach (var caseItem in selection.Cases)
                    {
                        if (!caseItem.Matches.IsDefaultOrEmpty)
                        {
                            foreach (var m in caseItem.Matches)
                            {
                                ScanExpr(m);
                            }
                        }

                        Visit(caseItem.Body);
                    }

                    Visit(selection.Default);
                    break;
                case StructuredStatement.GotoCase gotoCase:
                    ScanExpr(gotoCase.CaseValue);
                    break;
                case StructuredStatement.Try guarded:
                    Visit(guarded.Body);
                    if (guarded.Exception is { } ex)
                    {
                        locals.Add(ex.Id);
                    }

                    Visit(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var c in guarded.Catches)
                        {
                            ScanExpr(c.Filter);
                            if (c.Exception is { } cx)
                            {
                                locals.Add(cx.Id);
                            }

                            Visit(c.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Visit(fin);
                    }

                    break;
            }
        }

        Visit(root);
        return (locals, parameters, anything);
    }

    private static HashSet<int> CollectUnsafeLocals(StructuredStatement.Block body)
    {
        var unsafeLocals = new HashSet<int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is SemanticExpression.Lambda lambda)
            {
                foreach (var local in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                {
                    unsafeLocals.Add(local.Id);
                }
            }
            else if (node is SemanticExpression.AddressOf addr
                     && StructuredLocalWrites.AnyLocalRoot(addr.Target) is SemanticExpression.Local escaped)
            {
                unsafeLocals.Add(escaped.Id);
            }
            else if (node is SemanticExpression.Unary
                     {
                         Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                             or "&" or "ref" or "out" or "byref" or "address_of" or "addressof"
                     } unary
                     && StructuredLocalWrites.AnyLocalRoot(unary.Operand) is SemanticExpression.Local mutated)
            {
                unsafeLocals.Add(mutated.Id);
            }
            else if (node is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } byRef)
            {
                unsafeLocals.Add(byRef.Id);
            }
        }

        return unsafeLocals;
    }

    /// <summary>赋给局部的一次选择，两臂都是方法用法。</summary>
    private static bool IsSelectedMethod(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Arguments: [_, var whenTrue, var whenFalse], Name: var name }
        && SemanticSubstitution.IsSelect(name)
        && IsMethodUsage(whenTrue)
        && IsMethodUsage(whenFalse);

    /// <summary>委托的目标在各赋值处与构造处是同一个值：this / 没被改写过的形参，或常量（静态方法的空目标）。</summary>
    private static bool IsStableTarget(
        SemanticExpression target,
        (HashSet<int> Locals, HashSet<int> Parameters, bool Anything) mutated) =>
        !mutated.Anything
        && target switch
        {
            SemanticExpression.Parameter parameter => !mutated.Parameters.Contains(parameter.Index),
            SemanticExpression.Constant => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => IsStableTarget(receiver, mutated),
            _ => false
        };

    /// <summary><c>new D(t, c ? M1 : M2)</c>：两臂都是方法用法（目标求一次：选择只走一臂）。</summary>
    private static bool IsSelectedDelegate(SemanticExpression expression) =>
        expression is SemanticExpression.NewObject
        {
            Arguments: [var target, SemanticExpression.RuntimeIntrinsic { Arguments: [var condition, var whenTrue, var whenFalse] } select],
            Members.IsDefault: true
        }
        && SemanticSubstitution.IsSelect(select.Name)
        && IsMethodUsage(whenTrue)
        && IsMethodUsage(whenFalse)
        && CanSafelyReorderTarget(target, condition);

    private static bool CanSafelyReorderTarget(SemanticExpression target, SemanticExpression condition)
    {
        if (!IsReorderableCondition(condition) || !IsReorderableTarget(target))
        {
            return false;
        }

        var condStmt = new SemanticStatement.Expression(condition, condition.Evidence);
        var mutated = StructuredLocalWrites.MutatedVariablesOf(condStmt);
        if (mutated.Anything)
        {
            return false;
        }

        foreach (var node in SemanticExpressionWalk.All(target))
        {
            switch (node)
            {
                case SemanticExpression.Local loc when mutated.Locals.Contains(loc.Id):
                case SemanticExpression.Parameter param when mutated.Parameters.Contains(param.Index):
                    return false;
            }
        }

        return true;
    }

    private static bool IsReorderableTarget(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
            SemanticExpression.Field field => field.Receiver is null || IsReorderableTarget(field.Receiver),
            _ => false
        };

    private static bool IsReorderableCondition(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
            SemanticExpression.Field field => field.Receiver is null || IsReorderableCondition(field.Receiver),
            SemanticExpression.Unary unary => ConditionEvaluation.IsRegisterOperator(unary) && IsReorderableCondition(unary.Operand),
            SemanticExpression.Binary
            {
                Operator: "/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un",
                Type: not TypeConstraint.Float
            } => false,
            SemanticExpression.Binary binary => IsReorderableCondition(binary.Left) && IsReorderableCondition(binary.Right),
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Arguments.IsEmpty: true } call =>
                call.Receiver is null || IsReorderableCondition(call.Receiver),
            SemanticExpression.RuntimeIntrinsic select when SemanticSubstitution.IsSelect(select.Name) =>
                select.Arguments.All(IsReorderableCondition),
            SemanticExpression.RuntimeIntrinsic intrinsic
                when intrinsic.Name is "compare" or "compare.f"
                    || intrinsic.Name.StartsWith("arm64.condition.", StringComparison.Ordinal) =>
                intrinsic.Arguments.All(IsReorderableCondition),
            _ => false
        };

    private static SemanticExpression SplitSelect(SemanticExpression.NewObject creation)
    {
        var select = (SemanticExpression.RuntimeIntrinsic)creation.Arguments[1];
        return select with
        {
            Arguments =
            [
                select.Arguments[0],
                creation with { Arguments = [creation.Arguments[0], select.Arguments[1]] },
                creation with { Arguments = [creation.Arguments[0], select.Arguments[2]] }
            ],
            Type = creation.Type
        };
    }

    internal static (SemanticMethod Method, int Split) SplitSelectedDelegates(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var split = 0;
        var rewritten = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.NewObject creation && IsSelectedDelegate(creation))
            {
                split++;
                return SplitSelect(creation);
            }

            return expression;
        });
        return split == 0 ? (method, 0) : (rewritten, split);
    }

    internal static bool IsMethodUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: false, Name: var name }
        && name.StartsWith("metadata.method:", StringComparison.Ordinal);

    private static bool IsPlaceholder(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.Length: 0 };

    private static IEnumerable<SemanticStatement.Assign> Assignments(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } => [assign],
            StructuredStatement.Block block => block.Statements.SelectMany(Assignments),
            StructuredStatement.For loop => [
                loop.Initializer,
                loop.Iterator,
                .. (loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.OfType<SemanticStatement.Assign>()),
                .. (loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.OfType<SemanticStatement.Assign>()),
                .. Assignments(loop.Body)
            ],
            _ => Children(statement).SelectMany(Assignments)
        };

    private static IEnumerable<StructuredStatement> Children(StructuredStatement statement)
    {
        var children = new List<StructuredStatement>();
        StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
        {
            children.Add(child);
            return child;
        });
        return children;
    }

    private static StructuredStatement.Block MapAssignments(StructuredStatement.Block block, Func<SemanticStatement.Assign, SemanticStatement.Assign> map) =>
        StructuredStatementFactory.Block([.. block.Statements.Select(statement => statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } semantic => semantic with { Statement = map(assign) },
            StructuredStatement.For loop => loop with
            {
                Initializer = map(loop.Initializer),
                Iterator = map(loop.Iterator),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(extra => extra is SemanticStatement.Assign a ? map(a) : extra)],
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(extra => extra is SemanticStatement.Assign a ? map(a) : extra)],
                Body = MapAssignments(loop.Body, map)
            },
            _ => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => MapAssignments(child, map))
        })]);
}
