using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 写值类型属性的成员（内联的 setter 只留下 <c>x.m_Settings.radius = 0.3f</c>，取值器折回之后是 <c>x.settings.radius = 0.3f</c>）：C# 不许改属性返回的副本（CS1612），
/// 源码就是读出来、改成员、写回去。连着写同一个属性的几句收在一起。没有可访问的 setter 就不动。
/// </summary>
public sealed class StructuredValuePropertyWritePass : IStructuredResugaringPass
{
    private static readonly TypeKey VoidType = new("mscorlib.dll", "System", "Void");

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.Callees is not { } facts
            || !StructuredExpressionWalk.All(body).Any(expression =>
                expression is SemanticExpression.Field { Receiver: SemanticExpression.Call or SemanticExpression.Field }
                    or SemanticExpression.ArrayElement { Array: SemanticExpression.Field }))
        {
            return body;
        }

        var next = StructuredLocalNumbering.NextOuterId(
            StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>().Select(local => local.Id)
                .Concat(SemanticLocalCollector.Collect(context.Semantic)));
        return Block(body, context.Semantic.Method, facts, context.FieldLookup, ref next);
    }

    private static StructuredStatement.Block Block(
        StructuredStatement.Block block,
        MethodKey caller,
        ICalleeOutliningFacts facts,
        IInstanceFieldLookup? fieldLookup,
        ref int next)
    {
        var output = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        var changed = false;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = Nested(block.Statements[index], caller, facts, fieldLookup, ref next);
            changed |= !ReferenceEquals(statement, block.Statements[index]);
            // 值类型只读属性的字段上写索引器（如 Unity `particles.positions.x[i] = v`，positions 返回含 NativeArray<float> 字段的句柄结构体且无 setter）：
            // C# 禁止在非变量值类型成员上调索引器写（CS1612）；把属性读提到临时局部 `var pos = particles.positions; pos.x[i] = v;` 等价且合法。
            if (IndexerOnValueProperty(statement) is { } readonlyGetter
                && Setter(readonlyGetter, caller, facts, fieldLookup) is null)
            {
                var roEvidence = readonlyGetter.Evidence;
                var roCopy = new SemanticExpression.Local(next++, null, readonlyGetter.Type, roEvidence);
                output.Add(new StructuredStatement.Semantic(new SemanticStatement.Assign(roCopy, readonlyGetter, roEvidence), roEvidence));
                var roLast = index;
                var canMergeMore = IsPureReceiver(readonlyGetter.Receiver) && !HasImpureNode(statement);
                for (var cursor = index; cursor < block.Statements.Length; cursor++)
                {
                    var current = cursor == index ? statement : block.Statements[cursor];
                    if (cursor > index && (!canMergeMore || HasImpureNode(current)))
                    {
                        break;
                    }

                    if (IndexerOnValueProperty(current) is not { } same
                        || !StructuralEquality.Equal(same, readonlyGetter))
                    {
                        break;
                    }

                    output.Add(ReplaceIndexerGetter(current, readonlyGetter, roCopy));
                    roLast = cursor;
                }

                index = roLast;
                changed = true;
                continue;
            }

            if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target, Value: var firstValue } }
                || HasImpureNode(firstValue)
                || Property(target) is not { } getter
                || Setter(getter, caller, facts, fieldLookup) is not { } setter)
            {
                output.Add(statement);
                continue;
            }

            var evidence = getter.Evidence;
            var receiverPure = IsPureReceiver(getter.Receiver);
            SemanticExpression? tempReceiver = null;
            var effectiveGetter = getter;
            if (!receiverPure && getter.Receiver is { } impureRec)
            {
                var recLocal = new SemanticExpression.Local(next++, null, impureRec.Type, evidence);
                output.Add(new StructuredStatement.Semantic(new SemanticStatement.Assign(recLocal, impureRec, evidence), evidence));
                tempReceiver = recLocal;
                effectiveGetter = getter with { Receiver = recLocal };
            }

            var copy = new SemanticExpression.Local(next++, null, getter.Type, evidence);
            output.Add(new StructuredStatement.Semantic(new SemanticStatement.Assign(copy, effectiveGetter, evidence), evidence));
            var last = index;
            var canMergeNext = receiverPure && !HasImpureNode(firstValue);
            for (var cursor = index; cursor < block.Statements.Length; cursor++)
            {
                if (block.Statements[cursor] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var written, Value: var value } assign } semantic
                    || HasImpureNode(value)
                    || (cursor > index && !canMergeNext)
                    || Property(written) is not { } same
                    || !StructuralEquality.Equal(same, getter)
                    || SemanticExpressionWalk.All(value).Any(node => StructuralEquality.Equal(node, getter)))
                {
                    break;
                }

                output.Add(semantic with
                {
                    Statement = assign with { Target = SemanticExpressionMap.Map(written, node => node is SemanticExpression.Call && StructuralEquality.Equal(node, getter) ? copy : node) }
                });
                last = cursor;
            }

            // 取值器是折回的字段读时，写回也是同一个字段的一次写（内联的 setter）：后面的趟按字段写看它，不当成会改任何内存的调用。
            output.Add(new StructuredStatement.Semantic(
                new SemanticStatement.Expression(
                    new SemanticExpression.Call(
                        setter,
                        setter.Name,
                        tempReceiver ?? getter.Receiver,
                        [copy],
                        getter.Dispatch,
                        new TypeConstraint.ManagedValue(VoidType, evidence),
                        evidence,
                        [getter.Type])
                    {
                        InlinedAccessor = getter is { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: not null } ? InlinedAccessorKind.Setter : InlinedAccessorKind.None,
                        InlinedField = getter is { InlinedAccessor: InlinedAccessorKind.Getter } ? getter.InlinedField : null
                    },
                    evidence),
                evidence));
            index = last;
            changed = true;
        }

        return changed ? block with { Statements = output.ToImmutable() } : block;
    }

    /// <summary>写的目标沿值类型字段往里走到的取值器调用。</summary>
    private static SemanticExpression.Call? Property(SemanticExpression target)
    {
        if (target is not SemanticExpression.Field { Receiver: { } current })
        {
            return null;
        }

        while (current is SemanticExpression.Field { Receiver: { } inner, Type: TypeConstraint.ManagedValue })
        {
            current = inner;
        }

        return current is SemanticExpression.Call { Method.Name: var name, Type: TypeConstraint.ManagedValue } call
            && call.Arguments.IsDefaultOrEmpty
            && name.StartsWith("get_", StringComparison.Ordinal)
                ? call
                : null;
    }

    private static SemanticExpression.Call? IndexerOnValueProperty(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: "set_Item", Receiver: { } recv } } } =>
                Property(recv),
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.ArrayElement { Array: { } arr } } } =>
                Property(arr),
            _ => null
        };

    private static StructuredStatement ReplaceIndexerGetter(
        StructuredStatement statement,
        SemanticExpression.Call getter,
        SemanticExpression.Local copy) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call { Receiver: { } recv } call } exprStmt } sem =>
                sem with
                {
                    Statement = exprStmt with
                    {
                        Value = call with
                        {
                            Receiver = SemanticExpressionMap.Map(recv, node => node is SemanticExpression.Call && StructuralEquality.Equal(node, getter) ? copy : node)
                        }
                    }
                },
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.ArrayElement { Array: { } arr } elem } assign } sem =>
                sem with
                {
                    Statement = assign with
                    {
                        Target = elem with
                        {
                            Array = SemanticExpressionMap.Map(arr, node => node is SemanticExpression.Call && StructuralEquality.Equal(node, getter) ? copy : node)
                        }
                    }
                },
            _ => statement
        };

    private static MethodKey? Setter(
        SemanticExpression.Call getter,
        MethodKey caller,
        ICalleeOutliningFacts facts,
        IInstanceFieldLookup? fieldLookup)
    {
        if (getter.Method is not { } method)
        {
            return null;
        }

        var setter = new MethodKey(method.DeclaringType, "set_" + method.Name[4..]);
        if (facts.ResolveMethod(setter) is not { } member || facts.IsAccessible(caller, member) != true)
        {
            return null;
        }

        var expectedTypeName = Emit.CSharpTypeRenderer.RenderName(getter.Type);
        if (fieldLookup is IMethodReturnTypeLookup returns
            && returns.MethodParameterTypes(setter) is { } paramTypes)
        {
            if (paramTypes.Length != 1 || Emit.CSharpTypeRenderer.RenderName(paramTypes[0]) != expectedTypeName)
            {
                return null;
            }
        }

        if (facts.MemberBody(member) is { } setterBody)
        {
            var setterParams = setterBody.Parameters.Where(p => p.Index >= 0).ToArray();
            if (setterBody.IsStatic != (getter.Receiver is null)
                || setterParams.Length != 1
                || Emit.CSharpTypeRenderer.RenderName(setterParams[0].Type) != expectedTypeName)
            {
                return null;
            }
        }

        return setter;
    }

    private static bool IsPureReceiver(SemanticExpression? receiver) =>
        receiver is null
        || receiver is SemanticExpression.Local or SemanticExpression.Parameter
        || (receiver is SemanticExpression.Field field && IsPureReceiver(field.Receiver))
        || (receiver is SemanticExpression.Call call && InlinedAccessorPurity.IsPureLoad(call) && IsPureReceiver(call.Receiver));

    private static bool HasImpureNode(StructuredStatement statement) =>
        StructuredExpressionWalk.All(statement).Any(IsImpureExpr);

    private static bool HasImpureNode(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(IsImpureExpr);

    private static bool IsImpureExpr(SemanticExpression node) =>
        (node is SemanticExpression.Call call && !KnownPureCalls.IsPure(call) && !InlinedAccessorPurity.IsPureLoad(call))
        || node is SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.StackAlloc or SemanticExpression.Await
        || (node is SemanticExpression.Unary unary && SemanticAliasing.IsMutatingUnary(unary));

    private static StructuredStatement Nested(
        StructuredStatement statement,
        MethodKey caller,
        ICalleeOutliningFacts facts,
        IInstanceFieldLookup? fieldLookup,
        ref int next)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Block(nested, caller, facts, fieldLookup, ref next);
            case StructuredStatement.If conditional:
            {
                var then = Block(conditional.Then, caller, facts, fieldLookup, ref next);
                var otherwise = conditional.Else is { } other ? Block(other, caller, facts, fieldLookup, ref next) : null;
                return conditional with { Then = then, Else = otherwise };
            }

            case StructuredStatement.While loop:
                return loop with { Body = Block(loop.Body, caller, facts, fieldLookup, ref next) };
            case StructuredStatement.DoWhile loop:
                return loop with { Body = Block(loop.Body, caller, facts, fieldLookup, ref next) };
            case StructuredStatement.For loop:
                return loop with { Body = Block(loop.Body, caller, facts, fieldLookup, ref next) };
            case StructuredStatement.ForEach loop:
                return loop with { Body = Block(loop.Body, caller, facts, fieldLookup, ref next) };
            case StructuredStatement.Using scope:
                return scope with { Body = Block(scope.Body, caller, facts, fieldLookup, ref next) };
            case StructuredStatement.Switch selection:
            {
                var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>(selection.Cases.Length);
                foreach (var item in selection.Cases)
                {
                    cases.Add(item with { Body = Block(item.Body, caller, facts, fieldLookup, ref next) });
                }

                return selection with { Cases = cases.ToImmutable(), Default = Block(selection.Default, caller, facts, fieldLookup, ref next) };
            }

            case StructuredStatement.Try guarded:
            {
                var body = Block(guarded.Body, caller, facts, fieldLookup, ref next);
                var handler = Block(guarded.Handler, caller, facts, fieldLookup, ref next);
                var catches = guarded.Catches;
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    var rebuilt = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                    foreach (var clause in guarded.Catches)
                    {
                        rebuilt.Add(clause with { Body = Block(clause.Body, caller, facts, fieldLookup, ref next) });
                    }

                    catches = rebuilt.MoveToImmutable();
                }

                var fin = guarded.Finally is { } f ? Block(f, caller, facts, fieldLookup, ref next) : null;
                return guarded with { Body = body, Handler = handler, Catches = catches, Finally = fin };
            }

            default:
                return statement;
        }
    }
}
