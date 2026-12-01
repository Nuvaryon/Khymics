using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ArraySetCallFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 引用数组的 <c>stelem</c> 在 il2cpp 里经常是一次没绑上名字的调用：
/// <c>call.unknown(array, index, value)</c>，结果丢掉。源码就是
/// <c>array[index] = value</c>。2020–6000 的写屏障辅助函数都是这个三元形状，
/// 返回值没人读。读出来的调用、或者实参对不上元素类型的，保持原样。
/// </summary>
public static class ArraySetCallFolding
{
    public static ArraySetCallFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Expression { Value: { } value }
                    && TryElementStore(value, out var store))
                {
                    folded++;
                    changed = true;
                    statements.Add(store);
                    continue;
                }

                statements.Add(statement);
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
            ? new ArraySetCallFoldingResult(method, 0)
            : new ArraySetCallFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static bool TryElementStore(
        SemanticExpression expression,
        out SemanticStatement store)
    {
        store = null!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments: [var array, var index, var value]
            }
            || array.Type is not TypeConstraint.ManagedReference { Type: { } arrayType }
            || !ManagedArrayType.IsArray(arrayType)
            || !IsIndex(index)
            || !ElementAccepts(arrayType, value))
        {
            return false;
        }

        var elementType = value.Type;
        store = new SemanticStatement.Assign(
            new SemanticExpression.ArrayElement(array, index, elementType, expression.Evidence),
            value,
            expression.Evidence);
        return true;
    }

    private static bool IsIndex(SemanticExpression index) =>
        index.Type is TypeConstraint.Integer
        || SemanticConstants.TryInt64(index, out _);

    private static bool ElementAccepts(TypeKey arrayType, SemanticExpression value)
    {
        var name = arrayType.Name;
        var bracket = name.IndexOf('[');
        if (bracket <= 0)
        {
            return false;
        }

        var element = name[..bracket];
        if (element is "Object")
        {
            return true;
        }

        return value.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } =>
                key.Name == element || key.Name == "Object",
            TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum =>
                element is "Boolean" or "Byte" or "SByte" or "Char" or "Int16" or "UInt16"
                    or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double"
                    or "IntPtr" or "UIntPtr",
            TypeConstraint.Unknown or TypeConstraint.Conflict => true,
            _ => false
        };
    }
}
