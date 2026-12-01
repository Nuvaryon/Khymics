using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record FieldwiseValueConstructionResult(SemanticMethod Method, int Folded);

/// <summary>
/// 值类型的按字段打包 <c>new T(a, b, …)</c> 只在 T 真有这个元数的实例构造函数时才是合法 C#。
///
/// 打包趟（HFA 寄存器、rodata 字面量、两寄存器整数实参 / 返回）按布局顺序给出每个字段的值，没有调用任何构造函数。
/// Vector3 / Color / Quaternion 有逐字段的构造，写成位置实参正好对；GrainModel.Settings 这类没有构造函数的结构体写成
/// <c>new Settings(true, 0.5f, 1f, 0.8f)</c> 就编不过（CS1729）。T 没有这个元数的实例构造函数时，这颗值不可能来自构造调用：
/// 改写成对象初始化器 <c>new T { f0 = a, f1 = b, … }</c>（从零开始按布局顺序写字段，与打包的语义相同），0 值成员省掉。
/// 实参类型要与布局里对应字段的类型对得上（宽度、浮点 / 整数 / 引用 / 同一个值类型），对不上的不改——那多半是实参被弄丢的构造调用。
/// </summary>
public static class FieldwiseValueConstruction
{
    public static FieldwiseValueConstructionResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fields,
        IConstructorSignatureLookup? constructors)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (fields is null || constructors is null)
        {
            return new FieldwiseValueConstructionResult(method, 0);
        }

        var folded = 0;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var count = 0;
                var rewritten = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => Rewrite(expression, fields, constructors, ref count));
                if (count > 0 && !ReferenceEquals(rewritten, statement))
                {
                    folded += count;
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = rewritten;
                }
            }

            blocks.Add(statements is null ? block : block with { Statements = statements.ToImmutable() });
        }

        return folded == 0
            ? new FieldwiseValueConstructionResult(method, 0)
            : new FieldwiseValueConstructionResult(AccessPathFolding.WithBlocks(method, blocks), folded);
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IInstanceFieldLookup fields,
        IConstructorSignatureLookup constructors,
        ref int folded)
    {
        if (expression is not SemanticExpression.NewObject
            {
                Members.IsDefault: true,
                Type: TypeConstraint.ManagedValue,
                Arguments.Length: > 0
            } created
            || !ValueImageDecoding.IsAggregate(created.ObjectType, fields)
            || constructors.HasInstanceConstructor(created.ObjectType, created.Arguments.Length) != false
            || fields.ValueTypeInstanceFields(created.ObjectType) is not { } layout
            || layout.Length < created.Arguments.Length)
        {
            return expression;
        }

        for (var index = 0; index < created.Arguments.Length; index++)
        {
            if (!Fits(created.Arguments[index], layout[index].Type))
            {
                return expression;
            }
        }

        var kept = Enumerable.Range(0, created.Arguments.Length)
            .Where(index => !IsZero(created.Arguments[index]))
            .ToArray();
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FIELDWISE") == "1")
        {
            Console.Error.WriteLine($"[fieldwise] {created.ObjectType.Assembly}|{created.ObjectType.Namespace}|{created.ObjectType.Name}<{string.Join(",", created.ObjectType.Arguments.Select(argument => argument.Name))}> 实参 {created.Arguments.Length} 个：没有这个元数的实例构造（{constructors.HasInstanceConstructor(created.ObjectType, created.Arguments.Length)}）→ 按字段 [{string.Join(",", kept.Select(index => layout[index].Key.Name))}]");
        }

        folded++;
        return new SemanticExpression.NewObject(
            created.ObjectType,
            [.. kept.Select(index => created.Arguments[index])],
            created.Type,
            created.Evidence,
            [.. kept.Select(index => layout[index].Type)])
        {
            Members = [.. kept.Select(index => layout[index].Key)]
        };
    }

    /// <summary>实参能不能是这个字段的值：浮点对同宽浮点，整数 / bool / 枚举 / 字符互通，引用对引用或 null，值类型对同一个定义。</summary>
    private static bool Fits(SemanticExpression argument, TypeConstraint field) =>
        (Kind(field), Kind(argument.Type)) switch
        {
            (Shape.Float32, Shape.Float32) or (Shape.Float64, Shape.Float64) => true,
            (Shape.Integral, Shape.Integral) => true,
            (Shape.Reference, Shape.Reference) => true,
            (Shape.Reference, _) => argument is SemanticExpression.Constant { Value: null },
            (Shape.Value, Shape.Value) =>
                field is TypeConstraint.ManagedValue { Type: { } expected }
                && argument.Type is TypeConstraint.ManagedValue { Type: { } actual }
                && TypeKey.SameDefinition(expected, actual),
            _ => false
        };

    private enum Shape
    {
        Other,
        Float32,
        Float64,
        Integral,
        Reference,
        Value
    }

    private static Shape Kind(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Float { Width: 32 } => Shape.Float32,
            TypeConstraint.Float { Width: 64 } => Shape.Float64,
            TypeConstraint.Integer or TypeConstraint.Enum => Shape.Integral,
            TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => Shape.Reference,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", GenericArguments.IsDefaultOrEmpty: true } key } => key.Name switch
            {
                "Single" => Shape.Float32,
                "Double" => Shape.Float64,
                "Boolean" or "Char" or "Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32"
                    or "Int64" or "UInt64" or "IntPtr" or "UIntPtr" => Shape.Integral,
                _ => Shape.Value
            },
            TypeConstraint.ManagedValue => Shape.Value,
            _ => Shape.Other
        };

    private static bool IsZero(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
        || value is SemanticExpression.Constant { Value: null or false }
        || value is SemanticExpression.Constant { Value: float single } && single == 0f && !float.IsNegative(single)
        || value is SemanticExpression.Constant { Value: double wide } && wide == 0.0 && !double.IsNegative(wide)
        || value is SemanticExpression.Constant { Value: not (float or double or string or bool) }
            && SemanticConstants.TryInt64(value, out var bits)
            && bits == 0;
}
