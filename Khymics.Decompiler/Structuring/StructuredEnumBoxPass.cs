using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「枚举类型上的多参 <c>new T(…)</c>」收成被装箱的那个枚举值。
///
/// il2cpp（2020–6000）装箱走 <c>il2cpp_value_box(klass, &amp;value)</c>，
/// 枚举的托管布局只有编译器生成的 <c>value__</c>（ECMA-335）。
/// TypeInfo 加载加上调用后残留的 ABI 寄存器，常被收成
/// <c>new SomeEnum(live-in, live-in, Default(), …)</c>——C# 里枚举没有这种构造。
///
/// 只在 metadata / <c>value__</c> 认定这是枚举时改写。普通结构的
/// <c>new Vector3(x, y, z)</c> 不动。不绑成员名、脚本或 Unity 版本。
/// </summary>
public sealed class StructuredEnumBoxPass : IStructuredResugaringPass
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
            Remember(rewritten, reaching);
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static void Remember(
        StructuredStatement statement,
        Dictionary<int, SemanticExpression> reaching)
    {
        if (statement is StructuredStatement.Semantic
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
                Value = returned.Value is null ? null : Rewrite(returned.Value, context, reaching)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, context, reaching)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, context, reaching)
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
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments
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
                Second = element.Second is { } trailing ? Rewrite(trailing, context, reaching) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments
                    .Select(item => Rewrite(item, context, reaching))
                    .ToImmutableArray()
            },
            _ => expression
        };

        return TryBox(current, context, reaching) ?? current;
    }

    private static SemanticExpression? TryBox(
        SemanticExpression expression,
        StructuredResugaringContext context,
        Dictionary<int, SemanticExpression> reaching)
    {
        if (expression is not SemanticExpression.NewObject created
            || !IsEnumType(created, context))
        {
            return null;
        }

        if (!TryPayload(created.Arguments, reaching, out var payload))
        {
            return null;
        }

        var type = new TypeConstraint.Enum(
            created.ObjectType,
            new TypeConstraint.Integer(32, Signedness.Signed, created.Evidence),
            created.Evidence);
        return payload switch
        {
            null => new SemanticExpression.Constant(0L, type, created.Evidence),
            SemanticExpression.Constant constant
                when SemanticConstants.TryInt64(constant, out var bits) =>
                constant with { Value = bits, Type = type },
            _ => payload with
            {
                Type = type,
                Evidence = payload.Evidence.Union(created.Evidence)
            }
        };
    }

    private static bool TryPayload(
        ImmutableArray<SemanticExpression> arguments,
        Dictionary<int, SemanticExpression> reaching,
        out SemanticExpression? payload)
    {
        payload = null;
        foreach (var argument in arguments)
        {
            var current = Resolve(argument, reaching);
            if (IsLeftover(current))
            {
                continue;
            }

            // 多参一定是 TypeInfo + ABI 残留。只有整数字面量才是装箱载荷；
            // 单独一个实参才可能是 `box(e, &local)` 的那个 local。
            if (!SemanticConstants.TryInt64(current, out _) && arguments.Length > 1)
            {
                continue;
            }

            if (payload is not null)
            {
                return false;
            }

            payload = current;
        }

        return true;
    }

    private static SemanticExpression Resolve(
        SemanticExpression expression,
        Dictionary<int, SemanticExpression> reaching)
    {
        var current = Peel(expression);
        if (current is SemanticExpression.Local local
            && reaching.TryGetValue(local.Id, out var defined))
        {
            return Peel(defined);
        }

        return current;
    }

    private static bool IsLeftover(SemanticExpression expression)
    {
        if (SemanticAbi.IsPlaceholder(expression)
            || expression is SemanticExpression.Unknown
            || expression.Type is TypeConstraint.Unknown or TypeConstraint.Conflict
            || expression.Type is TypeConstraint.Float)
        {
            return true;
        }

        return expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        };
    }

    private static bool IsEnumType(
        SemanticExpression.NewObject created,
        StructuredResugaringContext context)
    {
        if (IsSystemEnum(created.ObjectType))
        {
            return false;
        }

        if (created.Type is TypeConstraint.Enum)
        {
            return true;
        }

        if (context.Enums?.IsEnum(created.ObjectType) == true)
        {
            return true;
        }

        return context.FieldLookup?.FindInstanceFieldByName(created.ObjectType, "value__")
            is not null;
    }

    private static bool IsSystemEnum(TypeKey type) =>
        type.Namespace == "System" && type.Name is "Enum" or "ValueType";

    private static SemanticExpression Peel(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Arguments: [var converted]
            } => Peel(converted),
            SemanticExpression.Unary
            {
                Operator: "int_convert" or "uint_convert" or "cast"
                    or "truncate" or "zero_extend" or "sign_extend",
                Operand: { } operand
            } => Peel(operand),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "op_Implicit" or "op_Explicit" or "int_convert"
                    or "uint_convert" or "cast",
                Arguments: [var inner]
            } => Peel(inner),
            _ => expression
        };

    private static Dictionary<int, SemanticExpression> Copy(
        Dictionary<int, SemanticExpression> reaching) =>
        new(reaching);
}
