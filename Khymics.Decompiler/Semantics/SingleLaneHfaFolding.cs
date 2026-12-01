using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record SingleLaneHfaFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 只有一个 float / double 字段的值类型是 AAPCS64 的一元 HFA：整颗值就在 s0 / d0 里，返回、按值传参都只是那一个浮点数，
/// 多元 HFA 那套「按 lane 收成构造」管不到它（<see cref="HfaValuePacking"/> 只认两个分量以上）。
/// sa Mirror 生成的 <c>_Read_Mirror.NetworkPingMessage(reader)</c> 尾调 ReadDouble、d0 原样返回，
/// 以前写成 <c>return FromPointer&lt;NetworkPingMessage&gt;((long)ReadDouble(reader))</c>。
/// 浮点值出现在要这种值类型的位置（返回值、带形参类型的调用 / 构造实参、赋值目标）时，写成按那个字段的构造 <c>new T { f = v }</c>。
/// 只认字段表里恰好一个字段、它是同宽的浮点、整颗体积就是它的宽度；对不上就不动。
/// </summary>
public static class SingleLaneHfaFolding
{
    public static SingleLaneHfaFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new SingleLaneHfaFoldingResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = SemanticExpressionRewrite.Statement(
                    statements[index],
                    expression => WrapArguments(expression, lookup, context, ref folded));
                statement = statement switch
                {
                    SemanticStatement.Return { Value: { } value } returned
                        when Wrap(method.ReturnType, value, lookup, context) is { } wrapped =>
                        Count(returned with { Value = wrapped }, ref folded),
                    SemanticStatement.Assign { Target: var target, Value: var value } assign
                        when Wrap(target.Type, value, lookup, context) is { } wrapped =>
                        Count(assign with { Value = wrapped }, ref folded),
                    _ => statement
                };
                if (!ReferenceEquals(statement, statements[index]))
                {
                    statements[index] = statement;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new SingleLaneHfaFoldingResult(method, 0)
            : new SingleLaneHfaFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static SemanticStatement Count(SemanticStatement statement, ref int folded)
    {
        folded++;
        return statement;
    }

    private static SemanticExpression WrapArguments(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context,
        ref int folded)
    {
        // 反方向：这种值类型的值当浮点用在算术 / 比较里（`Time.timeAsDouble - data`），读的就是它唯一的字段。
        if (expression is SemanticExpression.Binary { Left: var left, Right: var right } binary
            && (binary.Type is TypeConstraint.Float || left.Type is TypeConstraint.Float || right.Type is TypeConstraint.Float))
        {
            var projectedLeft = Project(left, lookup, context);
            var projectedRight = Project(right, lookup, context);
            if (projectedLeft is not null || projectedRight is not null)
            {
                folded++;
                return binary with { Left = projectedLeft ?? left, Right = projectedRight ?? right };
            }
        }

        var (arguments, parameterTypes) = expression switch
        {
            SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
            SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
            _ => (ImmutableArray<SemanticExpression>.Empty, default)
        };
        if (parameterTypes.IsDefaultOrEmpty || arguments.Length != parameterTypes.Length)
        {
            return expression;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var position = 0; position < arguments.Length; position++)
        {
            if (Wrap(parameterTypes[position], arguments[position], lookup, context) is not { } wrapped)
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[position] = wrapped;
            folded++;
        }

        if (builder is null)
        {
            return expression;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with { Arguments = builder.MoveToImmutable() },
            SemanticExpression.NewObject created => created with { Arguments = builder.MoveToImmutable() },
            _ => expression
        };
    }

    private static SemanticExpression? Project(SemanticExpression value, IInstanceFieldLookup lookup, TypeKey context) =>
        value.Type is TypeConstraint.ManagedValue { Type: var type }
        && SingleLane(type, lookup, context) is { } field
            ? new SemanticExpression.Field(field.Key, value, false, field.Type, value.Evidence)
            : null;

    /// <summary>
    /// 字段表里恰好一个字段、它是浮点、整颗体积就是它的宽度：那就是一元 HFA，返回那个字段。
    /// float / double 本身（System.Single / System.Double 的字段表里也只有一个 m_value）不算：它们就是那个浮点数。
    /// </summary>
    private static ValueTypeField? SingleLane(TypeKey type, IInstanceFieldLookup lookup, TypeKey context) =>
        !IndirectResultAbi.IsPrimitive(new TypeConstraint.ManagedValue(type, EvidenceSet.Empty))
        && lookup.IsValueType(type, context) == true
        && lookup.ValueTypeInstanceFields(type, context) is [{ Type: TypeConstraint.Float { Width: var width } } field]
        && lookup.UnboxedInstanceSize(type, context) == width / 8
            ? field
            : null;

    private static SemanticExpression? Wrap(
        TypeConstraint? expected,
        SemanticExpression value,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        // 返回位上的 abi.return_cast 只是「转成返回类型」的标记（类型已是返回类型），里面才是那个浮点数。
        if (value is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var cast] })
        {
            value = cast;
        }

        // 调用按被调方法声明的返回类型看（发射端也按它判要不要转换）：降层常把返回位上的调用直接定成方法的返回类型。
        if (value is SemanticExpression.Call { Method: { } callee }
            && lookup is IMethodReturnTypeLookup returns
            && returns.MethodReturnType(callee) is TypeConstraint.Float declared
            && !TypeConstraintShape.Same(declared, value.Type))
        {
            value = value with { Type = declared };
        }

        if (expected is not TypeConstraint.ManagedValue { Type: var type }
            || value.Type is not TypeConstraint.Float { Width: var width }
            || SingleLane(type, lookup, context) is not { Type: TypeConstraint.Float { Width: var fieldWidth } } field
            || fieldWidth != width)
        {
            return null;
        }

        return new SemanticExpression.NewObject(type, [value], expected, value.Evidence, [field.Type])
        {
            Members = [field.Key]
        };
    }
}
