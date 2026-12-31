using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 一条语句可能改写的局部 / 形参：直接赋值；按引用交给调用或构造（形参类型不明按是）；作接收者被调用（值类型接收者就地改）；
/// 交给运行时原语（可能是帧变量的地址）。写到说不清哪里（原始存储、未知表达式）时 <see cref="Anything"/> 为真。
/// </summary>
public sealed record SemanticVariableWrites(ImmutableHashSet<int> Locals, ImmutableHashSet<int> Parameters, bool Anything)
{
    public static SemanticVariableWrites Of(SemanticStatement statement)
    {
        ArgumentNullException.ThrowIfNull(statement);
        var nodes = SemanticExpressionWalk.All(statement).ToArray();
        if (statement is SemanticStatement.StoreIntrinsic || nodes.Any(node => node is SemanticExpression.Unknown))
        {
            return new SemanticVariableWrites([], [], true);
        }

        var locals = ImmutableHashSet.CreateBuilder<int>();
        var parameters = ImmutableHashSet.CreateBuilder<int>();
        void Written(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    locals.Add(local.Id);
                    break;
                case SemanticExpression.Parameter parameter:
                    parameters.Add(parameter.Index);
                    break;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }:
                    Written(receiver);
                    break;
                case SemanticExpression.AddressOf { Target: var target }:
                    Written(target);
                    break;
                case SemanticExpression.Dereference { Pointer: var pointer }:
                    Written(pointer);
                    break;
                case SemanticExpression.ArrayElement { Array: var array }:
                    Written(array);
                    break;
                case SemanticExpression.Unary { Operator: "&" or "addr" or "ref" or "out", Operand: var operand }:
                    Written(operand);
                    break;
            }
        }

        if (statement is SemanticStatement.Assign assign)
        {
            Written(assign.Target);
        }

        foreach (var node in nodes)
        {
            switch (node)
            {
                case SemanticExpression.Call call:
                    if (call.Receiver is { } receiver)
                    {
                        Written(receiver);
                    }

                    ByReference(call.Arguments, call.ParameterTypes, Written);
                    break;
                case SemanticExpression.NewObject creation:
                    ByReference(creation.Arguments, creation.ParameterTypes, Written);
                    break;
                case SemanticExpression.RuntimeIntrinsic intrinsic:
                    foreach (var argument in intrinsic.Arguments)
                    {
                        Written(argument);
                    }

                    break;
            }
        }

        return new SemanticVariableWrites(locals.ToImmutable(), parameters.ToImmutable(), false);
    }

    /// <summary><paramref name="expression"/> 读到的局部 / 形参里有被这条语句改写的。</summary>
    public bool Touches(SemanticExpression expression)
    {
        ArgumentNullException.ThrowIfNull(expression);
        return Anything
            || SemanticExpressionWalk.All(expression).Any(node =>
                node is SemanticExpression.Local local && Locals.Contains(local.Id)
                || node is SemanticExpression.Parameter parameter && Parameters.Contains(parameter.Index));
    }

    private static void ByReference(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameterTypes,
        Action<SemanticExpression> written)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            if (parameterTypes.IsDefault || index >= parameterTypes.Length || parameterTypes[index] is TypeConstraint.ManagedByRef)
            {
                written(arguments[index]);
            }
        }
    }
}
