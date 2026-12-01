using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ValueTypeAddressReceiverFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 值类型实例方法的 <c>this</c> 在 il2cpp 里是指向值的地址，不是值本身。
/// 2020–6000 的 ARM64 都这样：<c>Char.ToString</c> 入口先 <c>ldrh [x0]</c>。
/// script.json 把形参写成 <c>uint16_t __this</c>，调用点若把数组元素指针
/// 直接放进 x0，按值解释就会把指针当成字符。
/// 接收者已经是窄标量（寄存器里的 char / int）时不动。
/// </summary>
public static class ValueTypeAddressReceiverFolding
{
    public static ValueTypeAddressReceiverFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var cursors = ArrayAddressing.CollectByteCursors(method);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = SemanticExpressionRewrite.Statement(
                    statements[index],
                    expression => Rewrite(expression, lookup, cursors, ref folded));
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
            ? new ValueTypeAddressReceiverFoldingResult(method, 0)
            : new ValueTypeAddressReceiverFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors,
        ref int folded)
    {
        if (expression is not SemanticExpression.Call call
            || call.Receiver is not { } receiver
            || call.Method?.DeclaringType is not { } declaring
            || !PassesThisByAddress(declaring, lookup))
        {
            return expression;
        }

        var address = PeelAddress(receiver);
        if (IsLoadedScalar(address, cursors))
        {
            return expression;
        }

        if (RuntimeStructureQueries.TryScalarCursorElement(address, call.Evidence, cursors) is not { } element)
        {
            return expression;
        }

        folded++;
        return call with { Receiver = element };
    }

    /// <summary>已经是值本身：窄整数、浮点、常量、字段、数组元素。游标局部是地址。</summary>
    private static bool IsLoadedScalar(
        SemanticExpression expression,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors)
    {
        if (expression is SemanticExpression.Local local && cursors.ContainsKey(local.Id))
        {
            return false;
        }

        return expression is SemanticExpression.Constant
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            or SemanticExpression.Parameter
            || expression.Type is TypeConstraint.Integer { Width: <= 32 }
            || expression.Type is TypeConstraint.Float { Width: <= 64 }
            || expression.Type is TypeConstraint.Enum;
    }

    private static SemanticExpression PeelAddress(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4
            && expression is SemanticExpression.Unary { Operator: "cast" or "(char)" or "(int)" } unary;
            depth++)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static bool PassesThisByAddress(TypeKey type, IInstanceFieldLookup? lookup)
    {
        if (lookup?.IsValueType(type) == true)
        {
            return true;
        }

        if (lookup?.IsValueType(type) == false)
        {
            return false;
        }

        return type.Namespace is "System" or ""
            && type.Name is "Boolean"
                or "Byte"
                or "SByte"
                or "Char"
                or "Int16"
                or "UInt16"
                or "Int32"
                or "UInt32"
                or "Int64"
                or "UInt64"
                or "Single"
                or "Double"
                or "IntPtr"
                or "UIntPtr";
    }
}
