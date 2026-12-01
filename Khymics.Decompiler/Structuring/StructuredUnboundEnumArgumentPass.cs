using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「枚举形参上的未绑定 live-in」收成该枚举的默认值 0。
///
/// ARM64 上枚举 0 经常是 <c>wzr</c>，调用一过 SSA 就变成
/// <c>unknown(未绑定的 SSA live-in)</c>。C# 里会变成未声明的 <c>x23</c>。
/// 形参类型必须来自调用点已有的 <c>ParameterTypes</c>，或 metadata 里
/// 唯一匹配 arity 的实例 <c>.ctor</c>（il2cpp 2020–6000 都不含 this）。
/// 只收 0，不猜非零，不绑成员名或脚本。
/// </summary>
public sealed class StructuredUnboundEnumArgumentPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, context, []);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        StructuredResugaringContext context,
        Dictionary<int, SemanticExpression> parent)
    {
        var reaching = new Dictionary<int, SemanticExpression>(parent);
        var statements = new List<StructuredStatement>();
        foreach (var statement in block.Statements)
        {
            var rewritten = Rewrite(statement, context, reaching);
            statements.Add(rewritten);
            if (rewritten is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: { } value
                    }
                })
            {
                reaching[local.Id] = value;
            }
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static StructuredStatement Rewrite(
        StructuredStatement statement,
        StructuredResugaringContext context,
        Dictionary<int, SemanticExpression> reaching) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = Rewrite(semantic.Statement, context, reaching)
            },
            StructuredStatement.Block nested => RewriteBlock(nested, context, reaching),
            StructuredStatement.If conditional => new StructuredStatement.If(
                Rewrite(conditional.Condition, context, reaching),
                RewriteBlock(conditional.Then, context, Copy(reaching)),
                conditional.Else is { } otherwise
                    ? RewriteBlock(otherwise, context, Copy(reaching))
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = Rewrite(loop.Condition, context, reaching),
                Body = RewriteBlock(loop.Body, context, Copy(reaching))
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = RewriteBlock(loop.Body, context, Copy(reaching)),
                Condition = Rewrite(loop.Condition, context, reaching)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)Rewrite(loop.Initializer, context, reaching),
                Condition = Rewrite(loop.Condition, context, reaching),
                Iterator = (SemanticStatement.Assign)Rewrite(loop.Iterator, context, reaching),
                Body = RewriteBlock(loop.Body, context, Copy(reaching))
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Rewrite(selection.Selector, context, reaching),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = item.Matches
                            .Select(match => Rewrite(match, context, reaching))
                            .ToImmutableArray(),
                        Body = RewriteBlock(item.Body, context, Copy(reaching))
                    })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, context, Copy(reaching))
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, context, Copy(reaching)),
                Handler = RewriteBlock(guarded.Handler, context, Copy(reaching))
            },
            _ => statement
        };

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        StructuredResugaringContext context,
        Dictionary<int, SemanticExpression> reaching) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Rewrite(assign.Target, context, reaching),
                Value = Rewrite(assign.Value, context, reaching)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, context, reaching)
            },
            SemanticStatement.Return returned => returned with
            {
                Value = returned.Value is null
                    ? null
                    : Rewrite(returned.Value, context, reaching)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, context, reaching)
            },
            _ => statement
        };

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        StructuredResugaringContext context,
        Dictionary<int, SemanticExpression> reaching)
    {
        var current = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, context, reaching),
                Right = Rewrite(binary.Right, context, reaching)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, context, reaching)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is null
                    ? null
                    : Rewrite(call.Receiver, context, reaching),
                Arguments = call.Arguments
                    .Select(item => Rewrite(item, context, reaching))
                    .ToImmutableArray()
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments
                    .Select(item => Rewrite(item, context, reaching))
                    .ToImmutableArray()
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null
                    ? null
                    : Rewrite(field.Receiver, context, reaching)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, context, reaching),
                Index = Rewrite(element.Index, context, reaching),
                Second = element.Second is null ? null : Rewrite(element.Second, context, reaching)
            },
            // await / 运行时内建 / 数组长度与初始化器里的调用与构造照样绑形参（OreHandler 的
            // await InstantiateAsync(…, new Vector3(…), …)：不绑签名，按 lane 写出来的是 new Vector3(0L, -100f, 0f)）。
            SemanticExpression.Await awaited => awaited with
            {
                Expression = Rewrite(awaited.Expression, context, reaching)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments
                    .Select(item => Rewrite(item, context, reaching))
                    .ToImmutableArray()
            },
            SemanticExpression.NewArray array => array with
            {
                Length = Rewrite(array.Length, context, reaching),
                ExtraLengths = array.ExtraLengths
                    .Select(item => Rewrite(item, context, reaching))
                    .ToImmutableArray(),
                Elements = array.Elements.IsDefault
                    ? array.Elements
                    : array.Elements
                        .Select(item => Rewrite(item, context, reaching))
                        .ToImmutableArray()
            },
            _ => expression
        };

        return current switch
        {
            SemanticExpression.Call call => BindCall(call, context, reaching),
            SemanticExpression.NewObject created => BindNew(created, context, reaching),
            _ => current
        };
    }

    private static SemanticExpression BindCall(
        SemanticExpression.Call call,
        StructuredResugaringContext context,
        Dictionary<int, SemanticExpression> reaching)
    {
        if (call.ParameterTypes.IsDefaultOrEmpty)
        {
            return call;
        }

        return call with
        {
            Arguments = BindArguments(call.Arguments, call.ParameterTypes, context, reaching)
        };
    }

    private static SemanticExpression BindNew(
        SemanticExpression.NewObject created,
        StructuredResugaringContext context,
        Dictionary<int, SemanticExpression> reaching)
    {
        var types = !created.ParameterTypes.IsDefaultOrEmpty
            ? created.ParameterTypes
            : context.ConstructorLookup?.ConstructorParameterTypes(
                created.ObjectType,
                created.Arguments.Length);
        if (types is not { Length: > 0 } declared
            || declared.Length != created.Arguments.Length)
        {
            return created;
        }

        return created with
        {
            Arguments = BindArguments(created.Arguments, declared, context, reaching),
            ParameterTypes = declared
        };
    }

    private static ImmutableArray<SemanticExpression> BindArguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameterTypes,
        StructuredResugaringContext context,
        Dictionary<int, SemanticExpression> reaching)
    {
        var builder = arguments.ToBuilder();
        var count = Math.Min(builder.Count, parameterTypes.Length);
        for (var index = 0; index < count; index++)
        {
            if (!IsEnumParameter(parameterTypes[index], context)
                || !IsUnbound(builder[index], reaching))
            {
                continue;
            }

            builder[index] = new SemanticExpression.Constant(
                0L,
                AsEnum(parameterTypes[index], arguments[index].Evidence),
                arguments[index].Evidence);
        }

        return builder.ToImmutable();
    }

    private static bool IsUnbound(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> reaching)
    {
        // 局部上的 Default 只是声明占位，真正的值在分支里赋（FighterDataBase.CalcAttackDamage 的 reportType，机器码 mov w1, w20），不是枚举 0。
        // 只有真正没绑定的寄存器才是 wzr 留下的 0。
        var current = expression;
        if (current is SemanticExpression.Local local
            && reaching.TryGetValue(local.Id, out var defined))
        {
            current = defined;
        }

        return SemanticAbi.IsUnboundLiveIn(current)
            || expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "Uninitialized"
            };
    }

    private static bool IsEnumParameter(
        TypeConstraint type,
        StructuredResugaringContext context)
    {
        if (type is TypeConstraint.Enum)
        {
            return true;
        }

        if (TypeKeyOf(type) is not { } key || IsSystemEnum(key))
        {
            return false;
        }

        return context.Enums?.IsEnum(key) == true
            || context.FieldLookup?.FindInstanceFieldByName(key, "value__") is not null;
    }

    private static TypeConstraint AsEnum(TypeConstraint type, EvidenceSet evidence) =>
        type as TypeConstraint.Enum
        ?? new TypeConstraint.Enum(
            TypeKeyOf(type)!.Value,
            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            evidence);

    private static bool IsSystemEnum(TypeKey type) =>
        type.Namespace == "System" && type.Name is "Enum" or "ValueType";

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.Enum enumeration => enumeration.Type,
        TypeConstraint.ManagedValue value => value.Type,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        _ => null
    };

    private static Dictionary<int, SemanticExpression> Copy(
        Dictionary<int, SemanticExpression> reaching) =>
        new(reaching);
}
