using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把「额度还没满就继续」的包着走收成早退。
///
/// il2cpp（2020–6000）把源码
/// <c>if (n &gt; k) { 收尾; return; } 工作; n++;</c>
/// 和后面同一份收尾汇合成
/// <c>if (n &lt;= k) { 工作; n++; } 收尾</c>。
/// 真支里对同一个存储做 +1、后面还有可复制的收尾时，折回早退。
/// 不绑计数器名、脚本或 Unity 版本。
/// </summary>
public sealed class StructuredContinueGuardInvertPass : IControlFlowRewrite
{
    private const int MaxTailStatements = 8;

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var voidTail = StructuredStatementFactory.IsVoid(context.Semantic.ReturnType);
        return RewriteBlock(body, voidTail);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        bool voidTail)
    {
        var statements = block.Statements;
        var items = new List<StructuredStatement>(statements.Length);
        for (var index = 0; index < statements.Length; index++)
        {
            var isTail = voidTail
                && statements.Skip(index + 1).All(next =>
                    StructuredContinuation.IsInvisible(next)
                    || next is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } });
            items.Add(RewriteNested(statements[index], isTail));
        }

        for (var index = 0; index < items.Count; index++)
        {
            if (items[index] is not StructuredStatement.If { Else: null } guard
                || !TryContinueGuard(guard.Condition, out var inverted, out var storage)
                || !Increments(guard.Then, storage)
                || !TryDuplicableTail(items, index + 1, voidTail, out var tail))
            {
                continue;
            }

            var early = new StructuredStatement.If(
                inverted,
                StructuredStatementFactory.Block(
                [
                    .. tail,
                    new StructuredStatement.Semantic(
                        new SemanticStatement.Return(null, guard.Evidence),
                        guard.Evidence)
                ]),
                null,
                guard.Evidence);
            var rebuilt = items.Take(index)
                .Append(early)
                .Concat(guard.Then.Statements)
                .Concat(tail);
            return RewriteBlock(StructuredStatementFactory.Block(rebuilt), voidTail);
        }

        return StructuredStatementFactory.Block(items);
    }

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        bool voidTail) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, voidTail),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then, voidTail),
                conditional.Else is { } otherwise
                    ? RewriteBlock(otherwise, voidTail)
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Body = RewriteBlock(loop.Body, false)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = RewriteBlock(loop.Body, false)
            },
            StructuredStatement.For loop => loop with
            {
                Body = RewriteBlock(loop.Body, false)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Body = RewriteBlock(loop.Body, false)
            },
            StructuredStatement.Using scope => scope with
            {
                Body = RewriteBlock(scope.Body, voidTail)
            },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, false) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, false)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, voidTail),
                Handler = RewriteBlock(guarded.Handler, voidTail && !guarded.IsFinally && !guarded.IsFault),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = RewriteBlock(clause.Body, voidTail) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, false) : null
            },
            _ => statement
        };

    private static bool TryContinueGuard(
        SemanticExpression condition,
        out SemanticExpression inverted,
        out SemanticExpression storage)
    {
        inverted = condition;
        storage = condition;
        if (Peel(condition) is not SemanticExpression.Binary
            {
                Operator: "<" or "<=" or ">" or ">="
            } compare
            || compare.Left.Type is not TypeConstraint.Integer { Signedness: var s1 and (Signedness.Signed or Signedness.Unsigned), Width: > 1, IsCharacter: var c1 }
            || compare.Right.Type is not TypeConstraint.Integer { Signedness: var s2 and (Signedness.Signed or Signedness.Unsigned), Width: > 1, IsCharacter: var c2 }
            || s1 != s2
            || c1 != c2
            || !TryBound(compare, out storage, out var toward))
        {
            return false;
        }

        if (toward is not ("<" or "<="))
        {
            return false;
        }

        inverted = compare with
        {
            Left = storage,
            Operator = toward == "<" ? ">=" : ">",
            Right = toward == compare.Operator ? compare.Right : compare.Left
        };
        return true;
    }

    private static bool TryBound(
        SemanticExpression.Binary compare,
        out SemanticExpression storage,
        out string toward)
    {
        storage = compare.Left;
        toward = compare.Operator;
        if (IsStorage(Peel(compare.Left)) && SemanticConstants.TryInt64(compare.Right, out _))
        {
            storage = Peel(compare.Left);
            toward = compare.Operator;
            return true;
        }

        if (IsStorage(Peel(compare.Right)) && SemanticConstants.TryInt64(compare.Left, out _))
        {
            storage = Peel(compare.Right);
            toward = Flip(compare.Operator);
            return true;
        }

        return false;
    }

    private static string Flip(string op) =>
        op switch
        {
            "<" => ">",
            "<=" => ">=",
            ">" => "<",
            ">=" => "<=",
            _ => op
        };

    private static bool TryDuplicableTail(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        bool voidTail,
        out ImmutableArray<StructuredStatement> tail)
    {
        tail = [];
        if (!voidTail || start >= statements.Count)
        {
            return false;
        }

        var items = statements.Skip(start).ToImmutableArray();
        if (items.Length == 0
            || items.Length > MaxTailStatements
            || items.All(IsBareReturn)
            || items.Any(item => StructuredLabels.ContainsJumpOrLabel(item) || HasNonStraightControlFlow(item)))
        {
            return false;
        }

        tail = items;
        return true;
    }

    private static bool Increments(StructuredStatement.Block body, SemanticExpression storage)
    {
        foreach (var statement in Flatten(body))
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: { } target,
                        Value: { } value
                    }
                }
                && SameStorage(target, storage)
                && IsPlusOne(Peel(value), storage))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsPlusOne(SemanticExpression expression, SemanticExpression storage)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" } binary)
        {
            return false;
        }

        return IsOne(binary.Left) && SameStorage(Peel(binary.Right), storage)
            || IsOne(binary.Right) && SameStorage(Peel(binary.Left), storage);
    }

    private static bool IsOne(SemanticExpression expression) =>
        SemanticConstants.TryInt64(Peel(expression), out var value) && value == 1;

    private static bool IsStorage(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } => true,
            SemanticExpression.Field { Receiver: null or SemanticExpression.Parameter } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsStorage(receiver),
            _ => false
        };

    private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
        (Peel(left), Peel(right)) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                Model.FieldKey.TokenCompatibleEquals(a.Key, b.Key)
                && a.IsStatic == b.IsStatic
                && StructuredEquality.Same(a.Receiver, b.Receiver),
            _ => false
        };

    private static bool IsBareReturn(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Return { Value: null }
        };

    private static bool HasNonStraightControlFlow(StructuredStatement statement) =>
        statement is StructuredStatement.While
            or StructuredStatement.DoWhile
            or StructuredStatement.For
            or StructuredStatement.ForEach
            or StructuredStatement.Using
            or StructuredStatement.Try
            or StructuredStatement.Switch
            or StructuredStatement.Break
            or StructuredStatement.Continue
            or StructuredStatement.GotoCase
        || StructuredBlocks.Children(statement).Any(child => child.Statements.Any(HasNonStraightControlFlow));

    private static IEnumerable<StructuredStatement> Flatten(StructuredStatement statement)
    {
        yield return statement;
        if (statement is StructuredStatement.Block block)
        {
            foreach (var child in block.Statements.SelectMany(Flatten))
            {
                yield return child;
            }

            yield break;
        }

        foreach (var child in StructuredBlocks.Children(statement).SelectMany(Flatten))
        {
            yield return child;
        }
    }

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary
            {
                Operator: "int_convert" or "uint_convert" or "cast" or "sign_extend" or "zero_extend",
                Operand: var inner
            } unary
            && unary.Type is TypeConstraint.Integer { Width: var dw and > 0, Signedness: var ds, IsCharacter: var dc }
            && inner.Type is TypeConstraint.Integer { Width: var sw and > 0, Signedness: var ss, IsCharacter: var sc }
            && ds == ss
            && dc == sc
            && dw >= sw)
        {
            expression = inner;
        }

        return expression;
    }
}
