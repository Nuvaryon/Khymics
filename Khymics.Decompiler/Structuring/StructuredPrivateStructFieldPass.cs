using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 在 <see cref="StructuredWholeValueCopyPass"/> 与 <see cref="StructuredInlinedValueMethodPass"/> 收完所有整颗结构体拷贝和内联值方法之后，
/// 对真正残留的外部非托管值类型私有字段读（如 <c>decimal.flags</c>/<c>hi</c>/<c>lo</c>/<c>mid</c>、<c>DateTime._dateData</c> 按位读）
/// 统一改写为 <c>Unsafe.As&lt;T, F&gt;(ref …)</c> / <c>Unsafe.Add(…)</c>，同时保持整颗结构体赋值不被打散，
/// 且静态/只读字段先抄进临时局部再取 ref（杜绝 CS0122 / CS0199 / CS1510）。
/// </summary>
public sealed class StructuredPrivateStructFieldPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not { } lookup)
        {
            return body;
        }

        var accessibility = lookup as IDeclaredFieldAccessibility;
        var policy = lookup as IInlinedAccessorPolicy;
        var declaring = context.Semantic.Method.DeclaringType;
        var returnType = context.Semantic.ReturnType;
        var nextLocal = NextLocalId(body);
        var changed = false;
        var readonlyLocals = new HashSet<int>();
        var initializedLocals = new HashSet<int>();
        var result = RewriteBlock(body, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
        return changed ? result : body;
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility? accessibility,
        IInlinedAccessorPolicy? policy,
        TypeKey declaring,
        TypeConstraint returnType,
        HashSet<int> readonlyLocals,
        HashSet<int> initializedLocals,
        ref int nextLocal,
        ref bool changed)
    {
        var output = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        var blockChanged = false;
        var scopedInit = new HashSet<int>(initializedLocals);

        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Label)
            {
                // 跳转目标之后无法保证此前的初始化一定执行过。
                scopedInit.Clear();
            }

            var prefix = new List<SemanticStatement>();
            var rewritten = RewriteStatement(statement, lookup, accessibility, policy, declaring, returnType, readonlyLocals, scopedInit, prefix, ref nextLocal, ref blockChanged);
            if (prefix.Count > 0)
            {
                blockChanged = true;
                foreach (var p in prefix)
                {
                    output.Add(new StructuredStatement.Semantic(p, p.Evidence));
                }
            }

            output.Add(rewritten);
            RecordInitializedLocals(rewritten, scopedInit);
        }

        if (blockChanged)
        {
            changed = true;
            return block with { Statements = output.ToImmutable() };
        }

        return block;
    }

    private static void RecordInitializedLocals(StructuredStatement statement, HashSet<int> initializedLocals)
    {
        if (statement is not StructuredStatement.Semantic { Statement: var sem })
        {
            return;
        }

        if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local loc })
        {
            initializedLocals.Add(loc.Id);
        }

        foreach (var node in SemanticExpressionWalk.All(sem))
        {
            if (node is SemanticExpression.Call call && !call.ParameterTypes.IsDefaultOrEmpty)
            {
                for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                {
                    if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out }
                        && call.Arguments[i] is SemanticExpression.Local outLoc)
                    {
                        initializedLocals.Add(outLoc.Id);
                    }
                }
            }
        }
    }

    private static StructuredStatement RewriteStatement(
        StructuredStatement statement,
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility? accessibility,
        IInlinedAccessorPolicy? policy,
        TypeKey declaring,
        TypeConstraint returnType,
        HashSet<int> readonlyLocals,
        HashSet<int> initializedLocals,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        ref bool changed)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic plain:
            {
                if (RawValueReinterpretationFolding.TryCollapseSoleFieldCopy(plain.Statement, lookup, declaring) is { } collapsed)
                {
                    changed = true;
                    return plain with { Statement = collapsed };
                }

                var localId = nextLocal;
                SemanticStatement updated;
                if (plain.Statement is SemanticStatement.Assign assign)
                {
                    var rhs = RawValueReinterpretationFolding.TryUnwrapSoleFieldForType(assign.Value, assign.Target.Type, lookup, declaring) ?? assign.Value;
                    var newValue = RewriteExpr(rhs, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                    // 在结构化内联值方法折叠（如 Vector3.normalized）完成后，若目标仍是外部不可访问私有字段（如 Ray.m_Direction = Vector3.down.normalized），
                    // 优先与被调类型已验证的纯变换 setter 模板（如 Ray.set_direction: m_Direction = value.normalized）合一还原为属性 setter 调用。
                    if (assign.Target is SemanticExpression.Field { Key: { } targetFieldKey } targetField
                        && (targetField.IsStatic ? targetField.Receiver is null : targetField.Receiver is not null)
                        && policy is not null
                        && TryFoldStructuredTransformingSetter(assign, targetField, newValue, policy, declaring) is { } setterCall)
                    {
                        nextLocal = localId;
                        changed = true;
                        return plain with { Statement = setterCall };
                    }

                    // 对已确定初始化的可写左值（非只读已初始化局部 / 形参 / 数组元素）上的外部非托管值类型私有字段写对称改写为 Unsafe.As/Add 引用写；
                    // 未初始化局部的私有字段目标保持不动（避免触发 CS0165）。
                    var newTarget = assign.Target is SemanticExpression.Field { IsStatic: false }
                        ? RawValueReinterpretationFolding.TryRewriteStructuredTarget(assign.Target, lookup, accessibility, policy, declaring, initializedLocals, readonlyLocals) ?? assign.Target
                        : RewriteExpr(assign.Target, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                    updated = ReferenceEquals(newValue, assign.Value) && ReferenceEquals(newTarget, assign.Target)
                        ? assign
                        : assign with { Target = newTarget, Value = newValue };
                }
                else if (plain.Statement is SemanticStatement.Return { Value: { } retVal } ret)
                {
                    var unwrapped = RawValueReinterpretationFolding.TryUnwrapSoleFieldForType(retVal, returnType, lookup, declaring) ?? retVal;
                    var newRet = RewriteExpr(unwrapped, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                    updated = ReferenceEquals(newRet, retVal) ? ret : ret with { Value = newRet };
                }
                else if (plain.Statement is SemanticStatement.Expression exprStmt)
                {
                    var newExpr = RewriteExpr(exprStmt.Value, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                    updated = ReferenceEquals(newExpr, exprStmt.Value) ? exprStmt : exprStmt with { Value = newExpr };
                }
                else if (plain.Statement is SemanticStatement.Throw throwStmt)
                {
                    var newExpr = RewriteExpr(throwStmt.Value, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                    updated = ReferenceEquals(newExpr, throwStmt.Value) ? throwStmt : throwStmt with { Value = newExpr };
                }
                else if (plain.Statement is SemanticStatement.StoreIntrinsic store)
                {
                    var argsChanged = false;
                    var builder = ImmutableArray.CreateBuilder<SemanticExpression>(store.Arguments.Length);
                    foreach (var arg in store.Arguments)
                    {
                        var rewrittenArg = RewriteExpr(arg, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                        argsChanged |= !ReferenceEquals(rewrittenArg, arg);
                        builder.Add(rewrittenArg);
                    }

                    updated = argsChanged ? store with { Arguments = builder.ToImmutable() } : store;
                }
                else if (plain.Statement is SemanticStatement.ConditionalBranch branch)
                {
                    var newCond = RewriteExpr(branch.Condition, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                    updated = ReferenceEquals(newCond, branch.Condition) ? branch : branch with { Condition = newCond };
                }
                else if (plain.Statement is SemanticStatement.IndirectBranch indirect)
                {
                    var newTarget = RewriteExpr(indirect.Target, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                    updated = ReferenceEquals(newTarget, indirect.Target) ? indirect : indirect with { Target = newTarget };
                }
                else
                {
                    updated = plain.Statement;
                }

                nextLocal = localId;
                if (!ReferenceEquals(updated, plain.Statement))
                {
                    changed = true;
                    return plain with { Statement = updated };
                }

                return plain;
            }

            case StructuredStatement.Block innerBlock:
                return RewriteBlock(innerBlock, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);

            case StructuredStatement.If conditional:
            {
                var localId = nextLocal;
                var newCond = RewriteExpr(conditional.Condition, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                nextLocal = localId;
                var newThen = RewriteBlock(conditional.Then, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                var newElse = conditional.Else is { } otherwise
                    ? RewriteBlock(otherwise, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed)
                    : null;
                if (!ReferenceEquals(newCond, conditional.Condition) || !ReferenceEquals(newThen, conditional.Then) || !ReferenceEquals(newElse, conditional.Else))
                {
                    changed = true;
                    return conditional with { Condition = newCond, Then = newThen, Else = newElse };
                }

                return conditional;
            }

            case StructuredStatement.While loop:
            {
                // 循环条件每次迭代重算，不能把前缀提成一次性临时局部到循环外；仅重写循环体。
                var newBody = RewriteBlock(loop.Body, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                return ReferenceEquals(newBody, loop.Body) ? loop : loop with { Body = newBody };
            }

            case StructuredStatement.DoWhile loop:
            {
                var newBody = RewriteBlock(loop.Body, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                return ReferenceEquals(newBody, loop.Body) ? loop : loop with { Body = newBody };
            }

            case StructuredStatement.For loop:
            {
                var newBody = RewriteBlock(loop.Body, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                return ReferenceEquals(newBody, loop.Body) ? loop : loop with { Body = newBody };
            }

            case StructuredStatement.ForEach loop:
            {
                var added = loop.Item is { } iter && readonlyLocals.Add(iter.Id);
                var newBody = RewriteBlock(loop.Body, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                if (added)
                {
                    readonlyLocals.Remove(loop.Item!.Id);
                }

                return ReferenceEquals(newBody, loop.Body) ? loop : loop with { Body = newBody };
            }

            case StructuredStatement.Using scope:
            {
                var added = readonlyLocals.Add(scope.Resource.Id);
                var newBody = RewriteBlock(scope.Body, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                if (added)
                {
                    readonlyLocals.Remove(scope.Resource.Id);
                }

                return ReferenceEquals(newBody, scope.Body) ? scope : scope with { Body = newBody };
            }

            case StructuredStatement.Switch selection:
            {
                var localId = nextLocal;
                var newSel = RewriteExpr(selection.Selector, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId);
                nextLocal = localId;
                var newCases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>(selection.Cases.Length);
                var anyChanged = !ReferenceEquals(newSel, selection.Selector);
                foreach (var arm in selection.Cases)
                {
                    var newArmBody = RewriteBlock(arm.Body, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                    anyChanged |= !ReferenceEquals(newArmBody, arm.Body);
                    newCases.Add(ReferenceEquals(newArmBody, arm.Body) ? arm : arm with { Body = newArmBody });
                }

                var newDef = RewriteBlock(selection.Default, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                anyChanged |= !ReferenceEquals(newDef, selection.Default);
                if (anyChanged)
                {
                    changed = true;
                    return selection with { Selector = newSel, Cases = newCases.ToImmutable(), Default = newDef };
                }

                return selection;
            }

            case StructuredStatement.Try guarded:
            {
                var newBody = RewriteBlock(guarded.Body, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                var newHandler = RewriteBlock(guarded.Handler, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                var anyChanged = !ReferenceEquals(newBody, guarded.Body) || !ReferenceEquals(newHandler, guarded.Handler);
                var newCatches = guarded.Catches;
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    var builder = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                    foreach (var clause in guarded.Catches)
                    {
                        var cb = RewriteBlock(clause.Body, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed);
                        anyChanged |= !ReferenceEquals(cb, clause.Body);
                        builder.Add(ReferenceEquals(cb, clause.Body) ? clause : clause with { Body = cb });
                    }

                    newCatches = builder.ToImmutable();
                }

                var newFinally = guarded.Finally is { } fin
                    ? RewriteBlock(fin, lookup, accessibility, policy, declaring, returnType, readonlyLocals, initializedLocals, ref nextLocal, ref changed)
                    : null;
                anyChanged |= !ReferenceEquals(newFinally, guarded.Finally);
                return anyChanged
                    ? guarded with { Body = newBody, Handler = newHandler, Catches = newCatches, Finally = newFinally }
                    : guarded;
            }

            default:
                return statement;
        }
    }

    private static SemanticExpression RewriteExpr(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility? accessibility,
        IInlinedAccessorPolicy? policy,
        TypeKey declaring,
        IReadOnlySet<int> readonlyLocals,
        List<SemanticStatement> prefix,
        ref int nextLocal)
    {
        // 先自顶向下折掉单字段值类型的整颗拷贝与实参/初始化器传递（如 `EnsureDateTime(dt._dateData, …)` → `EnsureDateTime(dt, …)`），
        // 避免自底向上先把内层 `dt._dateData` 改写为 Unsafe.As 导致漏折。
        var preCollapsed = PreCollapseSoleFieldNewObjects(expression, lookup, declaring);
        return RewriteExprCore(preCollapsed, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist: true);
    }

    /// <summary>
    /// 自底向上改写表达式，但在短路（<c>&amp;&amp;</c>/<c>||</c> 右侧）、条件分支（<c>?:</c> 两臂）或 <c>Lambda</c> 内部禁用前置临时拷贝提升，
    /// 避免把条件保护下的空引用读取（如 <c>obj != null &amp;&amp; obj.readonlyDecimal &gt; 0</c>）无条件提到语句前导致 NRE。
    /// </summary>
    private static SemanticExpression RewriteExprCore(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility? accessibility,
        IInlinedAccessorPolicy? policy,
        TypeKey declaring,
        IReadOnlySet<int> readonlyLocals,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        bool allowHoist)
    {
        ImmutableArray<SemanticExpression> RewriteList(ImmutableArray<SemanticExpression> items, ref int localId, bool hoist)
        {
            if (items.IsDefaultOrEmpty)
            {
                return items;
            }

            var builder = ImmutableArray.CreateBuilder<SemanticExpression>(items.Length);
            var listChanged = false;
            foreach (var item in items)
            {
                var next = RewriteExprCore(item, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref localId, hoist);
                listChanged |= !ReferenceEquals(next, item);
                builder.Add(next);
            }

            return listChanged ? builder.ToImmutable() : items;
        }

        SemanticExpression rewritten = expression switch
        {
            SemanticExpression.Binary { Operator: "&&" or "||" } logic => logic with
            {
                Left = RewriteExprCore(logic.Left, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist),
                Right = RewriteExprCore(logic.Right, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist: false)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteExprCore(binary.Left, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist),
                Right = RewriteExprCore(binary.Right, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteExprCore(unary.Operand, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist)
            },
            SemanticExpression.Field { Receiver: { } r } field => field with
            {
                Receiver = RewriteExprCore(r, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteExprCore(element.Array, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist),
                Index = RewriteExprCore(element.Index, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist),
                Second = element.Second is { } s ? RewriteExprCore(s, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist) : null,
                ExtraIndices = RewriteList(element.ExtraIndices, ref nextLocal, allowHoist)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } r ? RewriteExprCore(r, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist) : null,
                Arguments = RewriteList(call.Arguments, ref nextLocal, allowHoist)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteList(created.Arguments, ref nextLocal, allowHoist)
            },
            SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [var cond, var yes, var no] } select => select with
            {
                Arguments =
                [
                    RewriteExprCore(cond, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist),
                    RewriteExprCore(yes, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist: false),
                    RewriteExprCore(no, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist: false)
                ]
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteList(intrinsic.Arguments, ref nextLocal, allowHoist)
            },
            SemanticExpression.Await awaited => awaited with
            {
                Expression = RewriteExprCore(awaited.Expression, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist)
            },
            SemanticExpression.AddressOf addr => addr with
            {
                Target = RewriteExprCore(addr.Target, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist)
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = RewriteExprCore(deref.Pointer, lookup, accessibility, policy, declaring, readonlyLocals, prefix, ref nextLocal, allowHoist)
            },
            SemanticExpression.Lambda => expression,
            _ => expression
        };

        if (allowHoist)
        {
            var localId = nextLocal;
            var mapped = RawValueReinterpretationFolding.TryRewriteStructuredExpr(rewritten, lookup, accessibility, policy, declaring, prefix, ref localId, readonlyLocals);
            nextLocal = localId;
            return mapped ?? rewritten;
        }
        else
        {
            var scratch = new List<SemanticStatement>();
            var scratchId = nextLocal;
            var mapped = RawValueReinterpretationFolding.TryRewriteStructuredExpr(rewritten, lookup, accessibility, policy, declaring, scratch, ref scratchId, readonlyLocals);
            return mapped is not null && scratch.Count == 0 ? mapped : rewritten;
        }
    }

    private static SemanticExpression PreCollapseSoleFieldNewObjects(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey declaring)
    {
        var current = RawValueReinterpretationFolding.TryCollapseSoleFieldExpression(expression, lookup, declaring) ?? expression;
        return SemanticExpressionRewrite.Expression(current, expr =>
            RawValueReinterpretationFolding.TryCollapseSoleFieldExpression(expr, lookup, declaring) ?? expr);
    }

    private static readonly TypeKey VoidType = new("mscorlib.dll", "System", "Void");

    private static SemanticStatement? TryFoldStructuredTransformingSetter(
        SemanticStatement.Assign assign,
        SemanticExpression.Field field,
        SemanticExpression value,
        IInlinedAccessorPolicy policy,
        TypeKey declaring)
    {
        if (TypeKey.SameDefinition(field.Key.DeclaringType, declaring))
        {
            return null;
        }

        foreach (var candidate in policy.FindTransformingSetters(field.Key, field.IsStatic, declaring))
        {
            if (InlinedAccessorBodies.TryUnifyParameterTemplate(candidate.ValueTemplate, value, out var matchedArg))
            {
                return new SemanticStatement.Expression(
                    new SemanticExpression.Call(
                        candidate.Method,
                        candidate.Method.Name,
                        field.Receiver,
                        [matchedArg],
                        CallDispatch.Direct,
                        new TypeConstraint.ManagedValue(VoidType, assign.Evidence),
                        assign.Evidence,
                        [candidate.ParameterType])
                    {
                        InlinedAccessor = InlinedAccessorKind.Setter,
                        InlinedField = field.Key
                    },
                    assign.Evidence);
            }
        }

        return null;
    }

    private static int NextLocalId(StructuredStatement.Block body)
    {
        var max = 1;
        foreach (var id in StructuredExpressionWalk.CountLocals(body).Keys)
        {
            if (id < SemanticLocalRenumbering.NestedBase && id >= max)
            {
                max = id + 1;
            }
        }

        return max;
    }
}
