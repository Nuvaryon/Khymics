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
            case StructuredStatement.ForEach loop:
                Collect(loop.Body, related, ambiguous, caseValues);
                break;
            case StructuredStatement.Using scope:
                Collect(scope.Body, related, ambiguous, caseValues);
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
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        Collect(clause.Body, related, ambiguous, caseValues);
                    }
                }

                if (guarded.Finally is { } @finally)
                {
                    Collect(@finally, related, ambiguous, caseValues);
                }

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

        foreach (var id in AssignedLocals(selection, key))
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

    private static IEnumerable<int> AssignedLocals(StructuredStatement.Switch selection, TypeKey key)
    {
        var selectorId = PeelLocal(selection.Selector)?.Id;
        var phiValid = new Dictionary<int, bool>();
        var hasEnumSource = new HashSet<int>();
        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(selection, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams, excludeLambdaOwnParams: false);
        CollectAssigned(selection.Default, key, selectorId, aliasedLocals, phiValid, hasEnumSource);
        foreach (var item in selection.Cases)
        {
            CollectAssigned(item.Body, key, selectorId, aliasedLocals, phiValid, hasEnumSource);
        }

        return phiValid
            .Where(pair => pair.Value && hasEnumSource.Contains(pair.Key) && !aliasedLocals.Contains(pair.Key))
            .Select(pair => pair.Key);
    }

    private static void CollectAssigned(
        StructuredStatement statement,
        TypeKey key,
        int? selectorId,
        HashSet<int> aliased,
        Dictionary<int, bool> phiValid,
        HashSet<int> hasEnumSource)
    {
        void Record(SemanticStatement? semantic)
        {
            if (semantic is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                var isSwitchPhiValue = IsEnumPhiValue(value, key, selectorId, out var isEnumSource);
                phiValid[local.Id] = phiValid.GetValueOrDefault(local.Id, true) && isSwitchPhiValue && !aliased.Contains(local.Id);
                if (isEnumSource)
                {
                    hasEnumSource.Add(local.Id);
                }
            }
        }

        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                Record(semantic.Statement);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectAssigned(child, key, selectorId, aliased, phiValid, hasEnumSource);
                }

                break;
            case StructuredStatement.If conditional:
                CollectAssigned(conditional.Then, key, selectorId, aliased, phiValid, hasEnumSource);
                if (conditional.Else is { } otherwise)
                {
                    CollectAssigned(otherwise, key, selectorId, aliased, phiValid, hasEnumSource);
                }

                break;
            case StructuredStatement.Switch nested:
                foreach (var item in nested.Cases)
                {
                    CollectAssigned(item.Body, key, selectorId, aliased, phiValid, hasEnumSource);
                }

                CollectAssigned(nested.Default, key, selectorId, aliased, phiValid, hasEnumSource);
                break;
            case StructuredStatement.While loop:
                CollectAssigned(loop.Body, key, selectorId, aliased, phiValid, hasEnumSource);
                break;
            case StructuredStatement.DoWhile loop:
                CollectAssigned(loop.Body, key, selectorId, aliased, phiValid, hasEnumSource);
                break;
            case StructuredStatement.For loop:
                Record(loop.Initializer);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        Record(extra);
                    }
                }

                Record(loop.Iterator);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        Record(extra);
                    }
                }

                CollectAssigned(loop.Body, key, selectorId, aliased, phiValid, hasEnumSource);
                break;
            case StructuredStatement.ForEach loop:
                if (loop.Item is { } loopItem)
                {
                    phiValid[loopItem.Id] = false;
                }

                CollectAssigned(loop.Body, key, selectorId, aliased, phiValid, hasEnumSource);
                break;
            case StructuredStatement.Using scope:
                phiValid[scope.Resource.Id] = false;
                CollectAssigned(scope.Body, key, selectorId, aliased, phiValid, hasEnumSource);
                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } ex)
                {
                    phiValid[ex.Id] = false;
                }

                CollectAssigned(guarded.Body, key, selectorId, aliased, phiValid, hasEnumSource);
                CollectAssigned(guarded.Handler, key, selectorId, aliased, phiValid, hasEnumSource);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is { } catchEx)
                        {
                            phiValid[catchEx.Id] = false;
                        }

                        CollectAssigned(clause.Body, key, selectorId, aliased, phiValid, hasEnumSource);
                    }
                }

                if (guarded.Finally is { } @finally)
                {
                    CollectAssigned(@finally, key, selectorId, aliased, phiValid, hasEnumSource);
                }

                break;
        }
    }

    private static bool IsEnumPhiValue(SemanticExpression value, TypeKey key, int? selectorId, out bool isEnumSource)
    {
        isEnumSource = false;
        var peeled = PeelConvert(value);
        if (peeled is SemanticExpression.Constant { Value: not (float or double or string or null or bool) })
        {
            isEnumSource = EnumKey(peeled.Type) is { } constType && TypeKey.SameDefinition(constType, key);
            return true;
        }

        if (peeled is SemanticExpression.Local local && selectorId == local.Id)
        {
            isEnumSource = true;
            return true;
        }

        if (EnumKey(peeled.Type) is { } type && TypeKey.SameDefinition(type, key))
        {
            isEnumSource = true;
            return true;
        }

        return false;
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
                Initializer = (SemanticStatement.Assign)Apply(loop.Initializer, related, caseValues, context),
                ExtraInitializers = loop.ExtraInitializers.IsDefault
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(extra => (SemanticStatement.Assign)Apply(extra, related, caseValues, context))],
                Condition = Rewrite(loop.Condition, related, caseValues, context),
                Iterator = (SemanticStatement.Assign)Apply(loop.Iterator, related, caseValues, context),
                ExtraIterators = loop.ExtraIterators.IsDefault
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(extra => (SemanticStatement.Assign)Apply(extra, related, caseValues, context))],
                Body = Apply(loop.Body, related, caseValues, context)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Collection = Rewrite(loop.Collection, related, caseValues, context),
                Body = Apply(loop.Body, related, caseValues, context)
            },
            StructuredStatement.Using scope => scope with
            {
                Initializer = Rewrite(scope.Initializer, related, caseValues, context),
                Body = Apply(scope.Body, related, caseValues, context)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Rewrite(selection.Selector, related, caseValues, context),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = item.Matches.IsDefault
                            ? item.Matches
                            : [.. item.Matches.Select(match => Rewrite(match, related, caseValues, context))],
                        Body = Apply(item.Body, related, caseValues, context)
                    })
                    .ToImmutableArray(),
                Default = Apply(selection.Default, related, caseValues, context)
            },
            StructuredStatement.GotoCase gotoCase => gotoCase.CaseValue is null
                ? gotoCase
                : gotoCase with { CaseValue = Rewrite(gotoCase.CaseValue, related, caseValues, context) },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Apply(guarded.Body, related, caseValues, context),
                Handler = Apply(guarded.Handler, related, caseValues, context),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Filter = clause.Filter is { } filter ? Rewrite(filter, related, caseValues, context) : null,
                        Body = Apply(clause.Body, related, caseValues, context)
                    })],
                Finally = guarded.Finally is { } @finally ? Apply(@finally, related, caseValues, context) : null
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
                Target = Rewrite(assign.Target, related, caseValues, context),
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
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, related, caseValues, context)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = [.. store.Arguments.Select(arg => Rewrite(arg, related, caseValues, context))]
            },
            _ => statement
        };

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> related,
        IReadOnlyDictionary<TypeKey, HashSet<long>> caseValues,
        StructuredResugaringContext context) =>
        SemanticExpressionMap.Map(
            expression,
            current => current is SemanticExpression.Binary
            {
                Operator: "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u"
            } compare
                ? compare with
                {
                    Left = NameRangeBase(compare.Left, related, caseValues, context),
                    Right = NameRangeBase(compare.Right, related, caseValues, context)
                }
                : current,
            descendIntoLambdas: false);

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
        && !(unary.Operator is "truncate" or "uint_convert" or "int_convert" or "cast"
             && unary.Type is TypeConstraint.Integer target
             && unary.Operand.Type is TypeConstraint.Integer source
             && target.Width < source.Width)
            ? PeelConvert(unary.Operand)
            : expression;

    private static SemanticExpression.Local? PeelLocal(SemanticExpression expression) =>
        PeelConvert(expression) as SemanticExpression.Local;

    private static TypeKey? EnumKey(TypeConstraint type) =>
        type is TypeConstraint.Enum enumeration ? enumeration.Type : null;
}
