using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// <c>res = expr; try { B } finally { [if (res != null)] res.Dispose(); }</c> → <c>using (T res = expr) { B }</c>。
/// C# 编译器把 using 降成正是这个形状（引用类型带 null 检查，值类型 / 已知非空不带），il2cpp 原样保留。
/// 资源局部在 try 之后不能再被读到（using 出了作用域），体里也不能再给它赋值。
/// 放在 foreach 之后：两者互不嵌套时各收各的，嵌套时 foreach 已经先把内层收好。
/// </summary>
public sealed class StructuredUsingPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var liveness = new StructuredLiveness(body);
        var aliasedLocals = CollectAliasedLocals(body);
        return RewriteBlock(body, liveness, aliasedLocals);
    }

    private static HashSet<int> CollectAliasedLocals(StructuredStatement root)
    {
        var aliased = new HashSet<int>();
        void PinRoot(SemanticExpression? expr)
        {
            if (SemanticAliasing.UnwrapAddressRoot(expr) is SemanticExpression.Local local)
            {
                aliased.Add(local.Id);
            }
            else if (expr is SemanticExpression.Local direct)
            {
                aliased.Add(direct.Id);
            }
        }

        foreach (var statement in StructuredExpressionWalk.Semantics(root))
        {
            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                foreach (var arg in store.Arguments)
                {
                    PinRoot(arg);
                }
            }
        }

        foreach (var node in StructuredExpressionWalk.Evaluated(root))
        {
            switch (node)
            {
                case SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } byRef:
                    aliased.Add(byRef.Id);
                    break;
                case SemanticExpression.AddressOf address:
                    PinRoot(address.Target);
                    break;
                case SemanticExpression.Unary unary
                    when SemanticAliasing.IsAddressTakenUnary(unary) || SemanticAliasing.IsMutatingUnary(unary):
                    PinRoot(unary.Operand);
                    break;
                case SemanticExpression.Call call:
                    if (call.StructureReturn is { } callSret)
                    {
                        PinRoot(callSret);
                    }

                    if (call.Receiver is { Type: TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue } receiver
                        && call.InlinedAccessor != InlinedAccessorKind.Getter)
                    {
                        PinRoot(receiver);
                    }

                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        if (call.Arguments[i].Type is TypeConstraint.ManagedByRef
                            || (!call.ParameterTypes.IsDefault
                                && i < call.ParameterTypes.Length
                                && call.ParameterTypes[i] is TypeConstraint.ManagedByRef))
                        {
                            PinRoot(call.Arguments[i]);
                        }
                    }

                    break;
                case SemanticExpression.NewObject created:
                    for (var i = 0; i < created.Arguments.Length; i++)
                    {
                        if (created.Arguments[i].Type is TypeConstraint.ManagedByRef
                            || (!created.ParameterTypes.IsDefault
                                && i < created.ParameterTypes.Length
                                && created.ParameterTypes[i] is TypeConstraint.ManagedByRef))
                        {
                            PinRoot(created.Arguments[i]);
                        }
                    }

                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    if (intrinsic.StructureReturn is { } sret)
                    {
                        PinRoot(sret);
                    }

                    if (SemanticAliasing.IsCallIntrinsic(intrinsic) || !SemanticAliasing.IsPureIntrinsicForAliasing(intrinsic))
                    {
                        foreach (var arg in intrinsic.Arguments)
                        {
                            PinRoot(arg);
                        }
                    }

                    break;
            }
        }

        return aliased;
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        StructuredLiveness liveness,
        HashSet<int> aliasedLocals)
    {
        var statements = block.Statements.Select(item => RewriteNested(item, liveness, aliasedLocals)).ToList();
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local resource, Value: var initializer }
                } acquire
                && resource.Type is not TypeConstraint.ManagedByRef
                && NextGuarded(
                    statements,
                    index + 1,
                    resource.Id,
                    initializer,
                    aliasedLocals,
                    liveness,
                    block.Statements[index],
                    acquire) is var at and > 0
                && statements[at] is StructuredStatement.Try { IsFinally: true, IsFault: false, Finally: null } guarded
                && guarded.Catches.IsDefaultOrEmpty
                && IsDisposeOf(guarded.Handler, resource, initializer)
                && !StructuredLocalWrites.Writes(guarded.Body, resource.Id)
                && !ReadAfter(statements, at + 1, resource.Id)
                && block.Statements[Math.Min(at, block.Statements.Length - 1)] is var originalGuarded
                && !liveness.LiveAfter(originalGuarded, resource.Id)
                && !EscapesToLiveRead(guarded.Body, originalGuarded, statements, at, resource.Id, liveness))
            {
                // 夹在中间的只是别的局部的声明（作用域提升留下的 `x = default`）：挪到 using 前面。
                for (var between = index + 1; between < at; between++)
                {
                    output.Add(statements[between]);
                }

                output.Add(new StructuredStatement.Using(resource, initializer, guarded.Body, acquire.Evidence.Union(guarded.Evidence)));
                index = at;
                continue;
            }

            output.Add(statements[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    /// <summary>
    /// 资源赋值之后的那个 try：中间只许有不碰资源且不覆写初始化式读到的局部的声明（<c>x = default</c> / 常量），
    /// 且当获取表达式可能抛异常时，被提走的声明局部在外围处理器/闭包中不能先被读到；返回 try 的下标，没有返回 0。
    /// </summary>
    private static int NextGuarded(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        int resourceId,
        SemanticExpression initializer,
        HashSet<int> aliasedLocals,
        StructuredLiveness liveness,
        StructuredStatement originalAcquire,
        StructuredStatement acquire)
    {
        var initializerLocals = SemanticExpressionWalk.All(initializer)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var acquireMayThrow = StructuredTryScope.MayThrow(acquire);
        for (var index = start; index < statements.Count; index++)
        {
            switch (statements[index])
            {
                case StructuredStatement.Try:
                    return index;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                    when target.Id != resourceId
                        && !initializerLocals.Contains(target.Id)
                        && target.Type is not TypeConstraint.ManagedByRef
                        && !aliasedLocals.Contains(target.Id)
                        && value is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                        && (!acquireMayThrow || !liveness.LiveAfter(originalAcquire, target.Id)):
                    continue;
                case var other when StructuredContinuation.IsInvisible(other):
                    continue;
                default:
                    return 0;
            }
        }

        return 0;
    }

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        StructuredLiveness liveness,
        HashSet<int> aliasedLocals) =>
        StructuredRewrite.MapBlocks(statement, nested => RewriteBlock(nested, liveness, aliasedLocals));

    /// <summary>finally 里只有 <c>res.Dispose()</c>（值类型或非字面 null 初始化式），或 <c>if (res != null) res.Dispose()</c>。</summary>
    private static bool IsDisposeOf(StructuredStatement.Block handler, SemanticExpression.Local resource, SemanticExpression initializer)
    {
        var visible = handler.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray();
        if (visible.Length != 1)
        {
            return false;
        }

        switch (visible[0])
        {
            case StructuredStatement.Semantic { Statement: var statement }:
                // 若初始化式是显式 null/0/default（或可返回 null 的 as 转换），无判空 `res.Dispose()` 会必抛 NRE，
                // 而 `using` 语义会先判空吞掉 NRE；其余场景（值类型、new、非空工厂调用被 clang 消掉空检）允许折叠。
                if (resource.Type is not TypeConstraint.ManagedValue
                    && initializer is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL }
                        or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                        or SemanticExpression.Unary { Operator: "as" })
                {
                    return false;
                }

                return IsDisposeCall(statement, resource.Id);
            case StructuredStatement.If { Else: null } conditional
                when IsNullGuard(conditional.Condition, resource.Id):
                var inner = conditional.Then.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray();
                return inner is [StructuredStatement.Semantic { Statement: var guarded }] && IsDisposeCall(guarded, resource.Id);
            default:
                return false;
        }
    }

    private static bool IsDisposeCall(SemanticStatement statement, int resourceId) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.Call
            {
                Receiver: SemanticExpression.Local receiver,
                Arguments.Length: 0,
                DisplayName: var name
            }
        }
        && receiver.Id == resourceId
        && (name == "Dispose" || name.EndsWith(".Dispose", StringComparison.Ordinal));

    private static bool IsNullGuard(SemanticExpression condition, int resourceId) =>
        condition is SemanticExpression.Binary
        {
            Operator: "!=",
            Left: SemanticExpression.Local { Id: var leftId },
            Right: SemanticExpression.Constant { Value: 0L or 0UL or 0 or null }
        } && leftId == resourceId
        || condition is SemanticExpression.Binary
        {
            Operator: "!=",
            Left: SemanticExpression.Constant { Value: 0L or 0UL or 0 or null },
            Right: SemanticExpression.Local { Id: var rightId }
        } && rightId == resourceId;

    /// <summary>try 之后、资源被重新赋值之前还有人读它就不是 using（出了作用域读不到）。</summary>
    private static bool ReadAfter(IReadOnlyList<StructuredStatement> statements, int start, int localId)
    {
        for (var index = start; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                }
                && target.Id == localId)
            {
                return SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(local => local.Id == localId);
            }

            if (StructuredLiveness.Mentions(statements[index], localId))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>try</c> 体里若有跳出体外的 <c>goto</c> / <c>break</c> / <c>continue</c>，可能会绕过紧接在 <c>try</c> 后面的资源重赋值直达后续读点；
    /// 检查这些出体跳转目标处资源局部是否仍可能先被读到。
    /// </summary>
    private static bool EscapesToLiveRead(
        StructuredStatement.Block guardedBody,
        StructuredStatement originalGuarded,
        IReadOnlyList<StructuredStatement> statements,
        int tryIndex,
        int resourceId,
        StructuredLiveness liveness)
    {
        if (originalGuarded is StructuredStatement.Try originalTry
            && liveness.LiveOnArmExit(originalTry.Body, originalTry, resourceId))
        {
            return true;
        }

        var gotos = new Dictionary<string, int>(StringComparer.Ordinal);
        StructuredLabels.CountGotos(guardedBody, gotos);
        if (gotos.Count == 0)
        {
            return false;
        }

        var innerLabels = new List<string>();
        StructuredLabels.CollectLabels(guardedBody, innerLabels);
        var innerSet = innerLabels.Count > 0 ? new HashSet<string>(innerLabels, StringComparer.Ordinal) : null;

        foreach (var target in gotos.Keys)
        {
            if (innerSet is not null && innerSet.Contains(target))
            {
                continue;
            }

            if (liveness.LiveAtLabel(target, resourceId))
            {
                return true;
            }

            for (var index = tryIndex + 1; index < statements.Count; index++)
            {
                if (statements[index] is StructuredStatement.Label { Name: var name }
                    && string.Equals(name, target, StringComparison.Ordinal)
                    && ReadAfter(statements, index + 1, resourceId))
                {
                    return true;
                }
            }
        }

        return false;
    }
}
