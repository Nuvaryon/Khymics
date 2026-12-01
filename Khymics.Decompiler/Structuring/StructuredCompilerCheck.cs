using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化阶段认出「编译器插入的检查」时共用的形状：空 else、物化赋值、
/// 宽度转换。不绑脚本、不绑类型名。
/// </summary>
internal static class StructuredCompilerCheck
{
    public static bool IsEmpty(StructuredStatement.Block? block)
    {
        if (block is null)
        {
            return true;
        }

        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Block nested && IsEmpty(nested))
            {
                continue;
            }

            return false;
        }

        return true;
    }

    /// <summary>
    /// codegen 在真正的下标 / 调用前常先把 0、Length、live-in 抄进寄存器。
    /// 这些句子没有用户可见的副作用，找「第一处访问」时跳过。
    /// 用户自己的调用、下标、字段写不跳。
    /// </summary>
    public static bool IsMaterialization(StructuredStatement statement)
    {
        if (statement is StructuredStatement.Label
            || StructuredContinuation.IsInvisible(statement))
        {
            return true;
        }

        if (statement is not StructuredStatement.Semantic semantic)
        {
            return false;
        }

        return semantic.Statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } =>
                IsTrivialValue(value),
            SemanticStatement.Expression { Value: SemanticExpression.Call call } =>
                IsTrivialCall(call),
            _ => false
        };
    }

    public static StructuredStatement? FirstUse(StructuredStatement.Block block)
    {
        var current = block;
        for (var depth = 0; depth < 4; depth++)
        {
            StructuredStatement? found = null;
            foreach (var statement in current.Statements)
            {
                if (IsMaterialization(statement))
                {
                    continue;
                }

                found = statement;
                break;
            }

            if (found is StructuredStatement.Block nested)
            {
                current = nested;
                continue;
            }

            return found;
        }

        return null;
    }

    public static SemanticExpression PeelConversion(SemanticExpression expression)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            switch (expression)
            {
                case SemanticExpression.Unary unary:
                    expression = unary.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "float_convert" or "int_convert" or "uint_convert" or "cast",
                    Arguments: [var inner]
                }:
                    expression = inner;
                    continue;
                default:
                    return expression;
            }
        }

        return expression;
    }

    public static SemanticExpression UnwrapNot(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "!" } unary
            ? StructuredStatementFactory.Negate(unary.Operand)
            : expression;

    public static bool Same(SemanticExpression left, SemanticExpression right) =>
        SemanticDefinitions.StructurallyEqual(left, right)
        || SemanticConstants.TryInt64(left, out var first)
            && SemanticConstants.TryInt64(right, out var second)
            && first == second;

    /// <summary>
    /// 同一接收者：局部 / 字段对得上，或都是某类型的静态 Instance /
    /// <c>get_Instance</c>（codegen 两种写法会并存在条件和调用上）。
    /// </summary>
    public static bool SameReceiver(SemanticExpression left, SemanticExpression right)
    {
        left = PeelConversion(left);
        right = PeelConversion(right);
        if (Same(left, right))
        {
            return true;
        }

        if (left is SemanticExpression.Call first
            && right is SemanticExpression.Call second
            && first.DisplayName == second.DisplayName
            && Equals(first.Method, second.Method))
        {
            if (first.Receiver is null && second.Receiver is null)
            {
                return true;
            }

            return first.Receiver is { } leftReceiver
                && second.Receiver is { } rightReceiver
                && SameReceiver(leftReceiver, rightReceiver);
        }

        return TrySingletonType(left, out var leftType)
            && TrySingletonType(right, out var rightType)
            && TypeKey.SameDefinition(leftType, rightType);
    }

    private static bool TrySingletonType(SemanticExpression expression, out TypeKey type)
    {
        if (expression is SemanticExpression.Field { IsStatic: true } field
            && field.Key.Name is "Instance" or "<Instance>k__BackingField")
        {
            type = field.Key.DeclaringType;
            return true;
        }

        if (expression is SemanticExpression.Call
            {
                Receiver: null,
                DisplayName: "get_Instance" or "get_instance",
                Method: { } method
            })
        {
            type = method.DeclaringType;
            return true;
        }

        type = default;
        return false;
    }

    public static bool IsZero(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;

    public static bool IsOne(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 1;

    public static SemanticExpression Zero(SemanticExpression template) =>
        new SemanticExpression.Constant(0L, template.Type, template.Evidence);

    public static bool IsNullLike(SemanticExpression expression) =>
        IsZero(expression)
        || expression is SemanticExpression.Constant { Value: null };

    /// <summary>
    /// 编译器插入的检查失败边：throw helper，或 throw 丢掉之后只剩
    /// <c>call.unknown</c> / <c>CallUnknown</c>。
    /// </summary>
    public static bool IsCompilerFailPath(StructuredStatement.Block? block) =>
        IsThrowFailPath(block) || IsLeftoverInvokeFailPath(block);

    /// <summary>
    /// 失败边还留着 throw helper（外加 spill）。只有 spill、没有 throw 的
    /// else 可能是用户 <c>else { y = 1; }</c>，不能当成检查失败边。
    /// </summary>
    public static bool IsThrowFailPath(StructuredStatement.Block? block)
    {
        if (block is null)
        {
            return false;
        }

        var sawThrow = false;
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Label)
            {
                continue;
            }

            // 合成 noreturn 对相邻判断是不可见的，但正是失败边的终结符。
            // 先跳过的话 else 只剩 spill，会被误判成用户分支。
            if (statement is StructuredStatement.Semantic semantic
                && SyntheticNoreturn.IsTerminator(semantic.Statement))
            {
                sawThrow = true;
                continue;
            }

            if (StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Block nested)
            {
                if (!IsThrowFailPath(nested) && !IsEmpty(nested))
                {
                    return false;
                }

                sawThrow |= !IsEmpty(nested);
                continue;
            }

            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Throw thrown
                })
            {
                if (!IsCheckThrow(thrown))
                {
                    return false;
                }

                sawThrow = true;
                continue;
            }

            // 失败边上的赋值只是 caller-saved / TypeInfo spill，值里出现
            // get_Instance 也不是用户工作。有 throw 就够了。
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                })
            {
                continue;
            }

            return false;
        }

        return sawThrow;
    }

    /// <summary>
    /// codegen 的空引用检查（<c>NullCheck</c>）失败时抛的只会是运行时自己造的 <c>NullReferenceException</c>
    /// （<c>il2cpp_codegen_raise_null_reference_exception</c>），helper 没解出来时是未知值。
    /// 源码里的 <c>throw</c> 也走 Raise helper，但异常对象是代码自己 new 的（进了局部、带实参、或别的异常类型）：
    /// <c>if (value == null) throw new ArgumentNullException("value");</c> 后面紧跟 <c>value.Foo()</c> 时，
    /// 把它当检查删掉就成了抛 NullReferenceException（Newtonsoft <c>JToken.EnsureValue</c>）。
    /// </summary>
    private static bool IsCheckThrow(SemanticStatement.Throw thrown) =>
        thrown.Value switch
        {
            SemanticExpression.NewObject { ObjectType: { Namespace: "System", Name: "NullReferenceException" } } => true,
            SemanticExpression.Unknown => true,
            _ => false
        };

    /// <summary>
    /// throw helper 没折成 <c>throw</c> 时，失败边只剩未绑定调用：
    /// <c>CallUnknown(".ctor", …)</c>、<c>call.unknown</c>。
    /// 方法组已经收成局部之后，委托 <c>.ctor</c> 也会掉进这条边。
    /// 有用户调用或属性写的不算。
    /// </summary>
    public static bool IsLeftoverInvokeFailPath(StructuredStatement.Block? block)
    {
        if (block is null)
        {
            return false;
        }

        var sawInvoke = false;
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Label
                || StructuredContinuation.IsInvisible(statement))
            {
                continue;
            }

            if (statement is StructuredStatement.Block nested)
            {
                if (!IsLeftoverInvokeFailPath(nested) && !IsEmpty(nested))
                {
                    return false;
                }

                sawInvoke |= !IsEmpty(nested);
                continue;
            }

            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression { Value: { } invoked }
                } && IsUnresolvedInvoke(invoked))
            {
                sawInvoke = true;
                continue;
            }

            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign assign
                })
            {
                if (IsUnresolvedInvoke(assign.Value))
                {
                    sawInvoke = true;
                    continue;
                }

                if (!HasCallOrElement(assign))
                {
                    continue;
                }
            }

            return false;
        }

        return sawInvoke;
    }

    public static bool IsUnresolvedInvoke(SemanticExpression expression)
    {
        var peeled = PeelConversion(expression);
        return peeled switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect"
            } => true,
            SemanticExpression.Call
            {
                DisplayName: "call.unknown" or "call.indirect" or "CallUnknown"
            } => true,
            SemanticExpression.Call { Method: null } => true,
            SemanticExpression.Call call when IsConstructorName(call) => true,
            _ => false
        };
    }

    /// <summary>
    /// 语句级 <c>.ctor</c> 不是 C#：源码是 <c>new T(…)</c> 或方法组。
    /// 发射层对构造器走 <c>CallUnknown</c>，Method 却常常已经绑上。
    /// </summary>
    private static bool IsConstructorName(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        return name is ".ctor" or ".cctor"
            || name.EndsWith("..ctor", StringComparison.Ordinal)
            || name.EndsWith(".ctor", StringComparison.Ordinal)
            || name.EndsWith("..cctor", StringComparison.Ordinal)
            || name.EndsWith(".cctor", StringComparison.Ordinal);
    }

    public static bool HasCallOrElement(SemanticStatement statement)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Call or SemanticExpression.ArrayElement)
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsTrivialCall(SemanticExpression.Call call) =>
        call.Receiver is null && call.Arguments.All(IsTrivialValue);

    private static bool IsTrivialValue(SemanticExpression expression)
    {
        var current = PeelConversion(expression);
        return current switch
        {
            SemanticExpression.Constant
                or SemanticExpression.Local
                or SemanticExpression.Unknown => true,
            SemanticExpression.Field { IsStatic: false, Key.Name: "Length" } => true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [_, var offset]
            } when SemanticConstants.TryInt64(offset, out var displacement)
                && displacement == ManagedArrayType.LengthOffset => true,
            _ => false
        };
    }
}
