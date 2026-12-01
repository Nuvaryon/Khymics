using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record DiscardedConversionStoreFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 值类型数组初始化里，下一次 <c>op_Implicit(常量)</c> 常常排在上一次元素存储之前，
/// 结果没人读，存储却还拿着第一次构造出来的那颗值。
/// 紧挨着的数组元素赋值改用这次转换。丢掉的 <c>GetLength</c> 是寻址时留下的第二维长度，
/// 结果没用到。
/// <c>new T[,]</c> 赋给被收成 <c>System.Array</c> 的局部时，把局部改回数组类型，
/// 否则发射只能写成 <c>array.set</c>。
/// </summary>
public static class DiscardedConversionStoreFolding
{
    public static DiscardedConversionStoreFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var retyped = RetypeNewArrayLocals(method);
        var working = retyped.Method;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = retyped.Folded;
        foreach (var block in working.Blocks)
        {
            var statements = block.Statements.ToList();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is not SemanticStatement.Expression { Value: SemanticExpression.Call call }
                    || !IsDiscardedConversion(call))
                {
                    continue;
                }

                var store = index + 1;
                while (store < statements.Count && IsDiscardedLengthQuery(statements[store]))
                {
                    store++;
                }

                if (store >= statements.Count
                    || statements[store] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.ArrayElement element,
                        Value: var value
                    } assign
                    || !IsStaleStoreValue(value)
                    || !ConversionFeeds(call, element))
                {
                    continue;
                }

                statements[store] = assign with { Value = call };
                statements.RemoveAt(index);
                changed = true;
                folded++;
                index--;
            }

            for (var index = statements.Count - 1; index >= 0; index--)
            {
                if (!IsDiscardedLengthQuery(statements[index]))
                {
                    continue;
                }

                statements.RemoveAt(index);
                changed = true;
                folded++;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutableArray(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new DiscardedConversionStoreFoldingResult(working, 0)
            : new DiscardedConversionStoreFoldingResult(
                rewritten.Count == 0
                    ? working
                    : SemanticReachability.KeepReachable(working, rewritten),
                folded);
    }

    private static DiscardedConversionStoreFoldingResult RetypeNewArrayLocals(SemanticMethod method)
    {
        var types = new Dictionary<int, TypeConstraint>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.NewArray created
                }
                || ManagedArrayType.IsArray(local.Type)
                || ArrayTypeOf(created) is not { } arrayType)
            {
                continue;
            }

            types[local.Id] = arrayType;
        }

        if (types.Count == 0)
        {
            return new DiscardedConversionStoreFoldingResult(method, 0);
        }

        var retyped = SemanticExpressionMap.Map(
            method,
            expression => expression is SemanticExpression.Local local && types.TryGetValue(local.Id, out var type)
                ? local with { Type = type }
                : expression);
        return new DiscardedConversionStoreFoldingResult(retyped, types.Count);
    }

    private static TypeConstraint? ArrayTypeOf(SemanticExpression.NewArray created)
    {
        if (ManagedArrayType.IsArray(created.Type))
        {
            return created.Type;
        }

        var element = created.ElementType.Name.Length == 0
            ? null
            : new TypeConstraint.ManagedReference(created.ElementType, created.Evidence);
        if (element is null
            || !ManagedArrayType.TryCreate(element, created.Rank, out var key))
        {
            return null;
        }

        return new TypeConstraint.ManagedReference(key, created.Evidence);
    }

    private static bool IsDiscardedConversion(SemanticExpression.Call call) =>
        call.DisplayName is "op_Implicit" or "op_Explicit"
        && call.Type is TypeConstraint.ManagedValue;

    private static bool IsDiscardedLengthQuery(SemanticStatement statement) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.Call { DisplayName: "GetLength" or "GetUpperBound" or "GetLowerBound" }
        };

    private static bool IsStaleStoreValue(SemanticExpression value) =>
        value is SemanticExpression.Local or SemanticExpression.ArrayElement;

    private static bool ConversionFeeds(
        SemanticExpression.Call call,
        SemanticExpression.ArrayElement element) =>
        call.Type is not TypeConstraint.ManagedValue { Type: { } produced }
        || element.Type is not TypeConstraint.ManagedValue { Type: { } stored }
        || TypeKey.SameDefinition(produced, stored);
}
