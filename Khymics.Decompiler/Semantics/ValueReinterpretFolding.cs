using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 布局完全相同的两种结构体之间的「整颗搬运」：<c>new SerializableVector3(v.x, v.y, v.z)</c>、<c>new Vector4(q.x, q.y, q.z, q.w)</c> 的构造内联之后，机器码只是一次宽拷贝，
/// 目的和来源的类型对不上。C# 里两个不相关的结构体之间没有转换（CS0030），源码只能是逐字段拿来构造；有用户定义的转换运算符时源码写的是它，不动。
/// 按字段（偏移、类型都对得上）写成 <c>new T(s.a, s.b, …)</c>：T 没有这个元数的构造函数时由 <see cref="FieldwiseValueConstruction"/> 改成对象初始化器。
/// 来源只认一读无副作用的值（局部、形参、字段），字段类型有一个对不上就不动。
/// </summary>
public static class ValueReinterpretFolding
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup, IConstructorSignatureLookup? constructors)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var changed = false;
        SemanticExpression Convert(SemanticExpression value, TypeConstraint expected)
        {
            if (expected is not TypeConstraint.ManagedValue { Type: var to }
                || value.Type is not TypeConstraint.ManagedValue { Type: var from }
                || TypeKey.SameDefinition(from, to)
                || constructors?.HasConversionOperator(from, to) == true
                || lookup.ValueTypeInstanceFields(from, context) is not { IsDefaultOrEmpty: false } source
                || lookup.ValueTypeInstanceFields(to, context) is not { IsDefaultOrEmpty: false } target
                || target.Length != source.Length
                // 两边都是枚举时不是「逐字段构造」：枚举之间 C# 有显式转换，共享实现签名里的 Int32Enum 一族只是占位（就是这颗枚举自己），
                // 写成 <c>new Int32Enum(soundType.value__)</c> 既不是源码也编不过。
                || IsEnumLayout(source) && IsEnumLayout(target)
                || !source.Zip(target).All(pair => pair.First.Offset == pair.Second.Offset && SameStorage(pair.First.Type, pair.Second.Type)))
            {
                return value;
            }

            // 有吃这颗值的构造就是它（不用把取值的式子写几遍）。
            if (constructors?.ConstructorParameterTypes(to, 1) is [TypeConstraint.ManagedValue { Type: var parameter }] && TypeKey.SameDefinition(parameter, from))
            {
                changed = true;
                return new SemanticExpression.NewObject(to, [value], expected, value.Evidence, [value.Type]);
            }

            if (value is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field))
            {
                return value;
            }

            changed = true;
            return new SemanticExpression.NewObject(
                to,
                [.. source.Select(field => (SemanticExpression)new SemanticExpression.Field(field.Key, value, false, field.Type, value.Evidence))],
                expected,
                value.Evidence,
                [.. target.Select(field => field.Type)]);
        }

        ImmutableArray<SemanticExpression> Arguments(ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> types)
        {
            if (types.IsDefaultOrEmpty || types.Length != arguments.Length)
            {
                return arguments;
            }

            var builder = arguments.ToBuilder();
            for (var index = 0; index < builder.Count; index++)
            {
                builder[index] = Convert(builder[index], types[index]);
            }

            return builder.ToImmutable();
        }

        SemanticExpression Expression(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call => call with { Arguments = Arguments(call.Arguments, call.ParameterTypes) },
                SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created => created with { Arguments = Arguments(created.Arguments, created.ParameterTypes) },
                _ => expression
            };

        SemanticStatement Statement(SemanticStatement statement) =>
            statement switch
            {
                SemanticStatement.Assign assign => assign with { Value = Convert(assign.Value, assign.Target.Type) },
                SemanticStatement.Return { Value: { } value } returned => returned with { Value = Convert(value, method.ReturnType) },
                _ => statement
            };

        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement => Statement(SemanticExpressionMap.Map(statement, Expression)))]
        }).ToArray();
        return changed ? AccessPathFolding.WithBlocks(method, blocks) : method;
    }

    /// <summary>枚举的布局：唯一的实例字段是 <c>value__</c>（ECMA-335 II.14.3）。</summary>
    private static bool IsEnumLayout(ImmutableArray<ValueTypeField> fields) =>
        fields is [{ Key.Name: "value__" }];

    /// <summary>同一种存储：宽度和类别（浮点 / 整数 / 引用 / 同一个值类型）都一样。</summary>
    private static bool SameStorage(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.Float { Width: var a }, TypeConstraint.Float { Width: var b }) => a == b,
            (TypeConstraint.Integer { Width: var a }, TypeConstraint.Integer { Width: var b }) => a == b,
            (TypeConstraint.Enum { Underlying.Width: var a }, TypeConstraint.Enum { Underlying.Width: var b }) => a == b,
            (TypeConstraint.ManagedReference, TypeConstraint.ManagedReference) => true,
            (TypeConstraint.ManagedValue { Type: var a }, TypeConstraint.ManagedValue { Type: var b }) => TypeKey.SameDefinition(a, b),
            _ => false
        };
}
