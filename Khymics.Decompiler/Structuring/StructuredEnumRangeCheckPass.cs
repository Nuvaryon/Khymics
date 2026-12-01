using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「枚举区间检查」里被减掉的立即数收成该枚举的成员。
///
/// C# / il2cpp（2020–6000）把 <c>(uint)(e - E.First) &lt;= span</c> 编成
/// <c>sub; cmp; b.hi</c>。选择子来自同方法里 <c>switch (E)</c> 的汇合局部时，
/// 被减的常量若是这个 switch 的 case 值（或成员表能命名），写成 <c>E.First</c>。
/// 跨度立即数保持整数，不猜成另一个成员。不绑脚本或具体枚举名。
/// </summary>
public sealed class StructuredEnumRangeCheckPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var related = new Dictionary<int, TypeKey>();
        var ambiguous = new HashSet<int>();
        var caseValues = new Dictionary<TypeKey, HashSet<long>>();
        Collect(body, related, ambiguous, caseValues);
        foreach (var id in ambiguous)
        {
            related.Remove(id);
        }

        return related.Count == 0 ? body : Apply(body, related, caseValues, context);
    }

    private static void Collect(
        StructuredStatement statement,
        Dictionary<int, TypeKey> related,
        HashSet<int> ambiguous,
        Dictionary<TypeKey, HashSet<long>> caseValues)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    Collect(child, related, ambiguous, caseValues);
                }

                break;
            case StructuredStatement.If conditional:
                Collect(conditional.Then, related, ambiguous, caseValues);
                if (conditional.Else is { } otherwise)
                {
                    Collect(otherwise, related, ambiguous, caseValues);
                }

                break;
            case StructuredStatement.While loop:
                Collect(loop.Body, related, ambiguous, caseValues);
                break;
            case StructuredStatement.DoWhile loop:
                Collect(loop.Body, related, ambiguous, caseValues);
                break;
            case StructuredStatement.For loop:
                Collect(loop.Body, related, ambiguous, caseValues);
                break;
            case StructuredStatement.Switch selection:
                if (SwitchEnum(selection) is { } key)
                {
                    BindAssigned(selection, key, related, ambiguous);
                    RememberCases(selection, key, caseValues);
                }

                foreach (var item in selection.Cases)
                {
                    Collect(item.Body, related, ambiguous, caseValues);
                }

                Collect(selection.Default, related, ambiguous, caseValues);
                break;
            case StructuredStatement.Try guarded:
                Collect(guarded.Body, related, ambiguous, caseValues);
                Collect(guarded.Handler, related, ambiguous, caseValues);
                break;
        }
    }

    private static TypeKey? SwitchEnum(StructuredStatement.Switch selection)
    {
        if (EnumKey(selection.Selector.Type) is { } fromSelector)
        {
            return fromSelector;
        }

        foreach (var item in selection.Cases)
        {
            foreach (var match in item.Matches)
            {
                if (EnumKey(match.Type) is { } key)
                {
                    return key;
                }
            }
        }

        return null;
    }

    private static void BindAssigned(
        StructuredStatement.Switch selection,
        TypeKey key,
        Dictionary<int, TypeKey> related,
        HashSet<int> ambiguous)
    {
        if (PeelLocal(selection.Selector) is { } selector)
        {
            Bind(selector.Id, key, related, ambiguous);
        }

        foreach (var id in AssignedLocals(selection))
        {
            Bind(id, key, related, ambiguous);
        }
    }

    private static void Bind(
        int id,
        TypeKey key,
        Dictionary<int, TypeKey> related,
        HashSet<int> ambiguous)
    {
        if (ambiguous.Contains(id))
        {
            return;
        }

        if (related.TryGetValue(id, out var existing)
            && !TypeKey.SameDefinition(existing, key))
        {
            related.Remove(id);
            ambiguous.Add(id);
            return;
        }

        related[id] = key;
    }

    private static IEnumerable<int> AssignedLocals(StructuredStatement.Switch selection)
    {
        var ids = new HashSet<int>();
        CollectAssigned(selection.Default, ids);
        foreach (var item in selection.Cases)
        {
            CollectAssigned(item.Body, ids);
        }

        return ids;
    }

    private static void CollectAssigned(StructuredStatement statement, HashSet<int> ids)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                }
            }:
                ids.Add(local.Id);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectAssigned(child, ids);
                }

                break;
            case StructuredStatement.If conditional:
                CollectAssigned(conditional.Then, ids);
                if (conditional.Else is { } otherwise)
                {
                    CollectAssigned(otherwise, ids);
                }

                break;
            case StructuredStatement.Switch nested:
                foreach (var item in nested.Cases)
                {
                    CollectAssigned(item.Body, ids);
                }

                CollectAssigned(nested.Default, ids);
                break;
            case StructuredStatement.While loop:
                CollectAssigned(loop.Body, ids);
                break;
            case StructuredStatement.DoWhile loop:
                CollectAssigned(loop.Body, ids);
                break;
            case StructuredStatement.For loop:
                CollectAssigned(loop.Body, ids);
                break;
            case StructuredStatement.Try guarded:
                CollectAssigned(guarded.Body, ids);
                CollectAssigned(guarded.Handler, ids);
                break;
        }
    }

    private static void RememberCases(
        StructuredStatement.Switch selection,
        TypeKey key,
        Dictionary<TypeKey, HashSet<long>> caseValues)
    {
        if (!caseValues.TryGetValue(key, out var values))
        {
            values = [];
            caseValues[key] = values;
        }

        foreach (var item in selection.Cases)
        {
            foreach (var match in item.Matches)
            {
                if (SemanticConstants.TryInt64(match, out var bits))
                {
                    values.Add(bits);
                }
            }
        }
    }

    private static StructuredStatement.Block Apply(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, TypeKey> related,
        IReadOnlyDictionary<TypeKey, HashSet<long>> caseValues,
        StructuredResugaringContext context) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(item => Apply(item, related, caseValues, context)));

    private static StructuredStatement Apply(
        StructuredStatement statement,
        IReadOnlyDictionary<int, TypeKey> related,
        IReadOnlyDictionary<TypeKey, HashSet<long>> caseValues,
        StructuredResugaringContext context) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = Apply(semantic.Statement, related, caseValues, context)
            },
            StructuredStatement.Block block => Apply(block, related, caseValues, context),
            StructuredStatement.If conditional => new StructuredStatement.If(
                Rewrite(conditional.Condition, related, caseValues, context),
                Apply(conditional.Then, related, caseValues, context),
                conditional.Else is { } otherwise
                    ? Apply(otherwise, related, caseValues, context)
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = Rewrite(loop.Condition, related, caseValues, context),
                Body = Apply(loop.Body, related, caseValues, context)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = Apply(loop.Body, related, caseValues, context),
                Condition = Rewrite(loop.Condition, related, caseValues, context)
            },
            StructuredStatement.For loop => loop with
            {
                Condition = Rewrite(loop.Condition, related, caseValues, context),
                Body = Apply(loop.Body, related, caseValues, context)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Rewrite(selection.Selector, related, caseValues, context),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Body = Apply(item.Body, related, caseValues, context)
                    })
                    .ToImmutableArray(),
                Default = Apply(selection.Default, related, caseValues, context)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Apply(guarded.Body, related, caseValues, context),
                Handler = Apply(guarded.Handler, related, caseValues, context)
            },
            _ => statement
        };

    private static SemanticStatement Apply(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeKey> related,
        IReadOnlyDictionary<TypeKey, HashSet<long>> caseValues,
        StructuredResugaringContext context) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, related, caseValues, context)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, related, caseValues, context)
            },
            SemanticStatement.Return returned => returned with
            {
                Value = returned.Value is null
                    ? null
                    : Rewrite(returned.Value, related, caseValues, context)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, related, caseValues, context)
            },
            _ => statement
        };

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> related,
        IReadOnlyDictionary<TypeKey, HashSet<long>> caseValues,
        StructuredResugaringContext context)
    {
        var current = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, related, caseValues, context),
                Right = Rewrite(binary.Right, related, caseValues, context)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, related, caseValues, context)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is null
                    ? null
                    : Rewrite(call.Receiver, related, caseValues, context),
                Arguments = call.Arguments
                    .Select(item => Rewrite(item, related, caseValues, context))
                    .ToImmutableArray()
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null
                    ? null
                    : Rewrite(field.Receiver, related, caseValues, context)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, related, caseValues, context),
                Index = Rewrite(element.Index, related, caseValues, context),
                Second = element.Second is { } trailing ? Rewrite(trailing, related, caseValues, context) : null
            },
            _ => expression
        };

        return current is SemanticExpression.Binary
        {
            Operator: "<" or "<=" or ">" or ">="
        } compare
            ? compare with
            {
                Left = NameRangeBase(compare.Left, related, caseValues, context),
                Right = NameRangeBase(compare.Right, related, caseValues, context)
            }
            : current;
    }

    private static SemanticExpression NameRangeBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> related,
        IReadOnlyDictionary<TypeKey, HashSet<long>> caseValues,
        StructuredResugaringContext context)
    {
        var peeled = PeelConvert(expression);
        if (peeled is not SemanticExpression.Binary { Operator: "-" } subtract
            || PeelLocal(subtract.Left) is not { } local
            || !related.TryGetValue(local.Id, out var key)
            || !SemanticConstants.TryInt64(subtract.Right, out var bits)
            || bits == 0
            || !IsMember(key, bits, caseValues, context))
        {
            return expression;
        }

        var constant = PeelConvert(subtract.Right) as SemanticExpression.Constant
            ?? new SemanticExpression.Constant(bits, subtract.Right.Type, subtract.Right.Evidence);
        var named = constant with
        {
            Type = new TypeConstraint.Enum(
                key,
                constant.Type as TypeConstraint.Integer
                    ?? new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence),
                constant.Evidence)
        };
        var rewritten = subtract with { Right = named };
        return expression is SemanticExpression.Unary unary
            ? unary with { Operand = rewritten }
            : rewritten;
    }

    private static bool IsMember(
        TypeKey key,
        long bits,
        IReadOnlyDictionary<TypeKey, HashSet<long>> caseValues,
        StructuredResugaringContext context)
    {
        if (caseValues.TryGetValue(key, out var values) && values.Contains(bits))
        {
            return true;
        }

        var unsigned = unchecked((ulong)bits);
        return context.Enums?.IsEnum(key) == true
            && context.Enums.TryName(key, unsigned, out _);
    }

    private static SemanticExpression PeelConvert(SemanticExpression expression) =>
        expression is SemanticExpression.Unary
        {
            Operator: "truncate" or "zero_extend" or "sign_extend"
                or "int_convert" or "uint_convert" or "cast"
        } unary
            ? PeelConvert(unary.Operand)
            : expression;

    private static SemanticExpression.Local? PeelLocal(SemanticExpression expression) =>
        PeelConvert(expression) as SemanticExpression.Local;

    private static TypeKey? EnumKey(TypeConstraint type) =>
        type is TypeConstraint.Enum enumeration ? enumeration.Type : null;
}
