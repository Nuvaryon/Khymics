using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>单值 <c>str q</c>（compound 单值形式）一次写的字节数。</summary>
    private const int QuadWidth = 16;

    /// <summary>
    /// 值类型逐段拷贝：<c>str q, [dst + off(f)]</c> 写的是 <c>src.f</c> 起的 16 字节，dst 与 src 同类型、同偏移。
    /// 这 16 字节可能跨好几个字段（ObscuredDouble 的 currentCryptoKey + hiddenValue），只按 f 收会丢掉后面的字段。
    /// 按 metadata 布局把区间里的每个字段都发成 <c>dst.g = src.g</c>；区间中途落进字段、或有字段跨出区间就拒绝。
    /// 字段在写的时刻读，所以 src 必须写一次、其余出现只做字段读的接收者（没有字段写、没有作为调用 this / 实参）。
    /// </summary>
    private static IReadOnlyList<SemanticStatement>? TryFieldSpanCopy(
        SemanticStatement statement,
        SemanticMethod method,
        AccessPathFacts facts,
        AddressEvaluator evaluator,
        AccessPathResolver resolver)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.compound" } store)
        {
            return null;
        }

        long offset = 0;
        switch (store.Arguments.Length)
        {
            case 2:
                break;
            case 3 when AccessPathFacts.TryInteger(store.Arguments[2], out offset)
                && !AccessPathFacts.TryInteger(store.Arguments[1], out _):
                break;
            default:
                return null;
        }

        var value = store.Arguments[0];
        if (value is SemanticExpression.Local carrier && facts.SingleDefinition(carrier.Id) is { } carried)
        {
            value = carried;
        }

        var copyWidth = store.AccessWidth > 0 ? store.AccessWidth : QuadWidth;
        if (value is not SemanticExpression.Field
            {
                Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var structType } } source,
                Key: var sourceField
            } read
            || !IsReadOnlySource(method, facts, source.Id)
            || evaluator.Evaluate(store.Arguments[1], offset, out _) is not { } address
            || resolver.Resolve(address, read.Type, store.Evidence, out _)
                is not SemanticExpression.Field { Receiver: { } destination, Key: var destinationField }
            || SemanticDefinitions.StructurallyEqual(destination, source)
            || destinationField.Name != sourceField.Name
            || !AccessPathFacts.SameType(destinationField.DeclaringType, sourceField.DeclaringType)
            || resolver.OffsetOf(structType, sourceField.Name) is not { } start
            || resolver.FieldsInSpan(structType, start, copyWidth) is not { } fields)
        {
            return null;
        }

        return [.. fields.Select(field => (SemanticStatement)new SemanticStatement.Assign(
            new SemanticExpression.Field(field.Key, destination, false, field.Type, store.Evidence),
            new SemanticExpression.Field(field.Key, source, false, field.Type, store.Evidence),
            store.Evidence))];
    }

    /// <summary>局部只写一次，且每次出现要么是那次定义，要么是字段读的接收者。</summary>
    private static bool IsReadOnlySource(SemanticMethod method, AccessPathFacts facts, int local)
    {
        if (facts.AssignCount(local) != 1)
        {
            return false;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: var target, Value: var assigned })
            {
                if (target is not SemanticExpression.Local
                    && SemanticExpressionWalk.All(target).Any(item => item is SemanticExpression.Local { Id: var id } && id == local))
                {
                    return false;
                }

                // 整颗值拷出去（dst = src）只是读，不改 src。
                if (assigned is SemanticExpression.Local { Id: var copied } && copied == local)
                {
                    continue;
                }

                if (!OnlyFieldReceiver(assigned, local))
                {
                    return false;
                }

                continue;
            }

            if (SemanticExpressionWalk.Roots(statement).Any(root => !OnlyFieldReceiver(root, local)))
            {
                return false;
            }
        }

        return true;
    }

    private static bool OnlyFieldReceiver(SemanticExpression expression, int local)
    {
        var receivers = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        var all = SemanticExpressionWalk.All(expression).ToList();
        foreach (var item in all)
        {
            if (item is SemanticExpression.Field { Receiver: SemanticExpression.Local { Id: var id } receiver } && id == local)
            {
                receivers.Add(receiver);
            }
        }

        return all.All(item => item is not SemanticExpression.Local { Id: var id } || id != local || receivers.Contains(item));
    }
}
