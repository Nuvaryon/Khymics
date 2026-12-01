using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 把 IL2CPP 的字符串构造收成 <c>new string(...)</c>。
///
/// 2020–6000 的 <c>String::RedirectToCreateString</c> 都写明：所有字符串构造函数
/// 都改调 <c>String.CreateString</c>。这个实例方法不使用 <c>this</c>，调用点传的是空指针，
/// 返回值才是新字符串。<c>new string(c, 1)</c> 在 C++ 签名里第一参是 <c>Il2CppChar</c>
/// （<c>uint16_t</c>），源码里就是 <c>char</c>。
/// </summary>
public static class StringConstructorFolding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(statement, ref folded);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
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
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement Rewrite(SemanticStatement statement, ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with { Value = Rewrite(assign.Value, ref folded) },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, ref folded) },
            SemanticStatement.Throw thrown => thrown with { Value = Rewrite(thrown.Value, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, ref folded)
            },
            _ => statement
        };

    private static SemanticExpression Rewrite(SemanticExpression expression, ref int folded)
    {
        var rewritten = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, ref folded)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, ref folded),
                Right = Rewrite(binary.Right, ref folded)
            },
            SemanticExpression.Unary unary => unary with { Operand = Rewrite(unary.Operand, ref folded) },
            SemanticExpression.NewObject nested => nested with
            {
                Arguments = Rewrite(nested.Arguments, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(intrinsic.Arguments, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver ? Rewrite(receiver, ref folded) : null
            },
            _ => expression
        };

        if (rewritten is SemanticExpression.Call foldedCall
            && TryCreate(foldedCall) is { } created)
        {
            folded++;
            return created;
        }

        return rewritten;
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression? TryCreate(SemanticExpression.Call call)
    {
        // System.String.CreateString 是 IL2CPP (2020–6000) 专供 `new string(...)` 重定向的内部入口，从不读取 this。
        // 链接时死实参消除 (DAE) 常省略 `mov x0, xzr`，调用点 x0 会残留其它 string 局部；
        // 对 CreateString 必须无条件折回 `new string(...)`，仅对裸 `.ctor` 才要求 receiver 为空。
        var isCreateString = (call.Method?.Name ?? call.DisplayName) == "CreateString";
        if (!IsStringConstructor(call) || (!isCreateString && !IsNullThis(call.Receiver)))
        {
            return null;
        }

        var arguments = StripMethodInfo(call.Arguments);
        var parameters = call.ParameterTypes;
        if (!parameters.IsDefaultOrEmpty
            && parameters.Length > 0
            && parameters.Length < arguments.Length)
        {
            arguments = arguments[..parameters.Length];
        }

        if (IsCharCount(arguments, parameters))
        {
            arguments = arguments.SetItem(0, AsChar(arguments[0]));
        }

        var type = call.Method?.DeclaringType is { Name: "String", Namespace: "System" } declared
            ? declared
            : new TypeKey("mscorlib.dll", "System", "String");
        return new SemanticExpression.NewObject(
            type,
            arguments,
            call.Type,
            call.Evidence);
    }

    private static bool IsStringConstructor(SemanticExpression.Call call)
    {
        if (call.Method is { } method)
        {
            return method.Name is "CreateString" or ".ctor"
                && method.DeclaringType.Name == "String"
                && method.DeclaringType.Namespace == "System";
        }

        return call.DisplayName is "CreateString" or ".ctor"
            && call.Type is TypeConstraint.ManagedReference { Type: { Name: "String", Namespace: "System" } };
    }

    private static bool IsNullThis(SemanticExpression? receiver) =>
        receiver is SemanticExpression.Constant { Value: null }
        || receiver is not null
            && SemanticConstants.TryInt64(receiver, out var value)
            && value == 0;

    /// <summary>
    /// <c>CreateString(Il2CppChar c, int count)</c>。字符在 2020–6000 都是 16 位无符号，
    /// 元数据或 C++ 签名经常标成 <c>ushort</c>，源码构造函数的形参是 <c>char</c>。
    /// </summary>
    private static bool IsCharCount(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters)
    {
        if (arguments.Length < 2 || IsPointer(arguments[0]))
        {
            return false;
        }

        if (!parameters.IsDefaultOrEmpty && parameters.Length >= 2)
        {
            return IsSixteenBit(parameters[0]) && IsInt32(parameters[1]);
        }

        return IsInt32(arguments[1].Type)
            || arguments[1] is SemanticExpression.Constant
                && SemanticConstants.TryInt64(arguments[1], out _);
    }

    private static SemanticExpression AsChar(SemanticExpression value)
    {
        if (value.Type is TypeConstraint.Integer { IsCharacter: true }
            || value.Type is TypeConstraint.ManagedValue { Type.Name: "Char", Type.Namespace: "System" })
        {
            return value;
        }

        return new SemanticExpression.Unary(
            "cast",
            value,
            new TypeConstraint.Integer(16, Signedness.Unsigned, value.Evidence, IsCharacter: true),
            value.Evidence);
    }

    private static ImmutableArray<SemanticExpression> StripMethodInfo(
        ImmutableArray<SemanticExpression> arguments)
    {
        if (arguments.IsDefaultOrEmpty
            || arguments[^1] is not SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo" })
        {
            return arguments;
        }

        return arguments[..^1];
    }

    private static bool IsPointer(SemanticExpression expression) =>
        expression.Type is TypeConstraint.NativePointer;

    private static bool IsSixteenBit(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 16 }
        || type is TypeConstraint.ManagedValue { Type.Name: "Char" or "UInt16", Type.Namespace: "System" };

    private static bool IsInt32(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 32 }
        || type is TypeConstraint.ManagedValue { Type.Name: "Int32", Type.Namespace: "System" };
}
