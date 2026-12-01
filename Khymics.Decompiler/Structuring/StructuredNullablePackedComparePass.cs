using System.Collections.Immutable;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把整字加载的 <c>Nullable&lt;T&gt;</c> 位测试收成源码比较。
///
/// il2cpp（2020–6000，<c>vm/Object.h</c> <c>NullableHasValue</c>）规定
/// hasValue 永远是托管结构的第一个字节。ARM 常把整个可空值装进 32 位寄存器：
/// <c>(x &amp; 255) != 0</c> 就是 <c>x.HasValue</c>。
/// <c>Nullable&lt;bool&gt;</c> 的 value 紧随其后（第二字节），于是
/// <c>x &lt;= 255 &amp;&amp; (x &amp; 255) != 0</c> 是 <c>x == false</c>，
/// <c>x &gt; 255 || (x &amp; 255) == 0</c> 是 <c>x != false</c>。
///
/// 只在操作数的声明类型（字段 Type、或 <see cref="IInstanceFieldLookup"/>）
/// 是 <c>Nullable&lt;T&gt;</c> 时改写。用户的 <c>flags &amp; 255</c> 不动。
/// 不绑字段名、脚本或 Unity 版本。
/// </summary>
public sealed class StructuredNullablePackedComparePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body, context);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        StructuredResugaringContext context) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(item => Rewrite(item, context)));

    private static StructuredStatement Rewrite(
        StructuredStatement statement,
        StructuredResugaringContext context) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = Rewrite(semantic.Statement, context)
            },
            StructuredStatement.Block nested => RewriteBlock(nested, context),
            StructuredStatement.If conditional => new StructuredStatement.If(
                Rewrite(conditional.Condition, context),
                RewriteBlock(conditional.Then, context),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise, context) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = Rewrite(loop.Condition, context),
                Body = RewriteBlock(loop.Body, context)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = RewriteBlock(loop.Body, context),
                Condition = Rewrite(loop.Condition, context)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)Rewrite(loop.Initializer, context),
                Condition = Rewrite(loop.Condition, context),
                Iterator = (SemanticStatement.Assign)Rewrite(loop.Iterator, context),
                Body = RewriteBlock(loop.Body, context)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Rewrite(selection.Selector, context),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = item.Matches.Select(match => Rewrite(match, context)).ToImmutableArray(),
                        Body = RewriteBlock(item.Body, context)
                    })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, context)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, context),
                Handler = RewriteBlock(guarded.Handler, context)
            },
            _ => statement
        };

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        StructuredResugaringContext context) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Rewrite(assign.Target, context),
                Value = Rewrite(assign.Value, context)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, context)
            },
            SemanticStatement.Return returned => returned with
            {
                Value = returned.Value is null ? null : Rewrite(returned.Value, context)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, context)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, context)
            },
            _ => statement
        };

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        StructuredResugaringContext context)
    {
        var current = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, context),
                Right = Rewrite(binary.Right, context)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, context)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is null ? null : Rewrite(call.Receiver, context),
                Arguments = call.Arguments.Select(item => Rewrite(item, context)).ToImmutableArray()
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments.Select(item => Rewrite(item, context)).ToImmutableArray()
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null ? null : Rewrite(field.Receiver, context)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, context),
                Index = Rewrite(element.Index, context),
                Second = element.Second is { } trailing ? Rewrite(trailing, context) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments.Select(item => Rewrite(item, context)).ToImmutableArray()
            },
            _ => expression
        };

        return TryPacked(current, context) ?? current;
    }

    private static SemanticExpression? TryPacked(
        SemanticExpression expression,
        StructuredResugaringContext context)
    {
        // 子节点会先把 (x & 255) != 0 收成 x.HasValue。组合要认
        // `x <= 255 && x.HasValue` / `x > 255 || !x.HasValue`。
        if (expression is SemanticExpression.Binary { Operator: "&&" } and
            && TryBooleanPacked(and.Left, and.Right, below: true, hasValue: true, context, out var equal))
        {
            return EqualFalse(equal.Operand, equal.Nullable, and.Evidence);
        }

        if (expression is SemanticExpression.Binary { Operator: "||" } or
            && TryBooleanPacked(or.Left, or.Right, below: false, hasValue: false, context, out var notEqual))
        {
            return NotEqualFalse(notEqual.Operand, notEqual.Nullable, or.Evidence);
        }

        if (TryMask(expression, out var operand, out var hasValue)
            && TryNullable(operand, context, out var key))
        {
            var access = HasValue(operand, key, expression.Evidence);
            return hasValue
                ? access
                : new SemanticExpression.Unary("!", access, Bool(expression.Evidence), expression.Evidence);
        }

        // Nullable<bool> 的 value 是第二个字节，没有值的 bool? 只能是 default（两个字节都是 0）：value 字节非 0 就是 `== true`，
        // 为 0 就是 `!= true`（null 或 false）。单独出现时（`return d.Authorized > 255`、`x < 256`）就是这两个比较；
        // 与 HasValue 组合的那几种由上面按收好的 `== true` / `!= true` 再收成 `== false` / `!= false`。
        if (TryRelationalBound(expression, out var bounded, out var below)
            && TryNullable(bounded, context, out var boolean)
            && IsBooleanArgument(boolean))
        {
            return new SemanticExpression.Binary(
                below ? "!=" : "==",
                Typed(bounded, boolean, expression.Evidence),
                new SemanticExpression.Constant(true, Bool(expression.Evidence), expression.Evidence),
                Bool(expression.Evidence),
                expression.Evidence);
        }

        return null;
    }

    private static bool TryBooleanPacked(
        SemanticExpression left,
        SemanticExpression right,
        bool below,
        bool hasValue,
        StructuredResugaringContext context,
        out (SemanticExpression Operand, TypeKey Nullable) result)
    {
        result = default;
        if (TryBound(left, out var boundOp, out var leftBelow)
            && leftBelow == below
            && TryHasValue(right, out var maskOp, out var rightHas)
            && rightHas == hasValue
            && SameOperand(boundOp, maskOp)
            && TryNullable(boundOp, context, out var nullable)
            && IsBooleanArgument(nullable))
        {
            result = (boundOp, nullable);
            return true;
        }

        if (TryHasValue(left, out maskOp, out var leftHas)
            && leftHas == hasValue
            && TryBound(right, out boundOp, out var rightBelow)
            && rightBelow == below
            && SameOperand(maskOp, boundOp)
            && TryNullable(maskOp, context, out nullable)
            && IsBooleanArgument(nullable))
        {
            result = (maskOp, nullable);
            return true;
        }

        return false;
    }

    private static bool TryHasValue(
        SemanticExpression expression,
        out SemanticExpression operand,
        out bool hasValue)
    {
        if (expression is SemanticExpression.Unary { Operator: "!", Operand: { } inner })
        {
            if (TryHasValue(inner, out operand, out var innerHas))
            {
                hasValue = !innerHas;
                return true;
            }

            operand = null!;
            hasValue = false;
            return false;
        }

        if (expression is SemanticExpression.Call
            {
                DisplayName: "get_HasValue" or "HasValue",
                Receiver: { } receiver
            })
        {
            operand = Peel(receiver);
            hasValue = true;
            return true;
        }

        return TryMask(expression, out operand, out hasValue);
    }

    /// <summary>value 字节的测试：数值上下界，或者子节点已经收成的 <c>x != true</c>（为 0）/ <c>x == true</c>（非 0）。</summary>
    private static bool TryBound(
        SemanticExpression expression,
        out SemanticExpression operand,
        out bool belowOrEqual)
    {
        if (expression is SemanticExpression.Binary { Operator: "==" or "!=", Right: SemanticExpression.Constant { Value: true } } truth)
        {
            operand = Peel(truth.Left);
            belowOrEqual = truth.Operator == "!=";
            return true;
        }

        return TryRelationalBound(expression, out operand, out belowOrEqual);
    }

    /// <summary>
    /// 整颗像与 255 / 256 比：<c>x &lt;= 255</c>、<c>x &lt; 256</c>（value 字节为 0）、<c>x &gt; 255</c>、<c>x &gt;= 256</c>（非 0），常数在左边的镜像，
    /// 以及它们的无符号形（<c>cmp w8, #0x100; b.lo</c>）——像是零扩展的，有无符号一样。
    /// </summary>
    private static bool TryRelationalBound(
        SemanticExpression expression,
        out SemanticExpression operand,
        out bool belowOrEqual)
    {
        operand = null!;
        belowOrEqual = false;
        if (expression is not SemanticExpression.Binary { Operator: var op } binary
            || Relation(op) is not { } relation)
        {
            return false;
        }

        var (value, constant, oriented) = SemanticConstants.TryInt64(binary.Right, out var right) && !SemanticConstants.TryInt64(binary.Left, out _)
            ? (binary.Left, right, relation)
            : SemanticConstants.TryInt64(binary.Left, out var left) && !SemanticConstants.TryInt64(binary.Right, out _)
                ? (binary.Right, left, Mirror(relation))
                : (null, 0L, relation);
        bool? below = (oriented, constant) switch
        {
            ("<=", 255) or ("<", 256) => true,
            (">", 255) or (">=", 256) => false,
            _ => null
        };
        if (value is null || below is not { } isBelow)
        {
            return false;
        }

        operand = Peel(value);
        belowOrEqual = isBelow;
        return true;
    }

    private static string? Relation(string op) => op switch
    {
        "<=" or "<=u" => "<=",
        "<" or "<u" => "<",
        ">" or ">u" => ">",
        ">=" or ">=u" => ">=",
        _ => null
    };

    private static string Mirror(string relation) => relation switch
    {
        "<=" => ">=",
        "<" => ">",
        ">" => "<",
        _ => "<="
    };

    private static bool TryMask(
        SemanticExpression expression,
        out SemanticExpression operand,
        out bool hasValue)
    {
        operand = null!;
        hasValue = false;
        if (expression is not SemanticExpression.Binary binary
            || binary.Operator is not ("==" or "!=" or ">" or "<"))
        {
            return false;
        }

        if (TryMasked(binary.Left, out operand) && IsZero(binary.Right))
        {
            hasValue = binary.Operator is "!=" or ">";
            return binary.Operator is "==" or "!=" or ">";
        }

        if (TryMasked(binary.Right, out operand) && IsZero(binary.Left))
        {
            hasValue = binary.Operator is "!=" or "<";
            return binary.Operator is "==" or "!=" or "<";
        }

        return false;
    }

    private static bool TryMasked(SemanticExpression expression, out SemanticExpression operand)
    {
        operand = null!;
        if (Peel(expression) is not SemanticExpression.Binary { Operator: "&" } mask)
        {
            return false;
        }

        if (Is255(mask.Right) && !Is255(mask.Left))
        {
            operand = Peel(mask.Left);
            return true;
        }

        if (Is255(mask.Left) && !Is255(mask.Right))
        {
            operand = Peel(mask.Right);
            return true;
        }

        return false;
    }

    private static bool TryNullable(
        SemanticExpression expression,
        StructuredResugaringContext context,
        out TypeKey nullable)
    {
        nullable = default;
        if (TypeKeyOf(expression.Type) is { } written
            && CSharpTypeRenderer.IsNullable(written))
        {
            nullable = written;
            return true;
        }

        if (expression is SemanticExpression.Field field
            && context.FieldLookup?.FindInstanceFieldByName(
                field.Key.DeclaringType,
                field.Key.Name) is { Type: { } declared }
            && TypeKeyOf(declared) is { } looked
            && CSharpTypeRenderer.IsNullable(looked))
        {
            nullable = looked;
            return true;
        }

        return false;
    }

    private static bool IsBooleanArgument(TypeKey nullable)
    {
        if (!TryArgument(nullable, out var argument))
        {
            return false;
        }

        var name = argument.Name;
        var full = argument.FullName;
        return name is "Boolean" or "bool"
            || full is "System.Boolean";
    }

    private static bool TryArgument(TypeKey nullable, out TypeKey argument)
    {
        if (nullable.Arguments.Length == 1)
        {
            argument = nullable.Arguments[0];
            return true;
        }

        // 按构造定型的值（`t = new Nullable<bool>(x)`）键是打印形 `Nullable<bool>`，实参写在名字里。
        if (PrintedGenericTypeKeys.TryParse(nullable, out var constructed) && constructed.Arguments.Length == 1)
        {
            argument = constructed.Arguments[0];
            return true;
        }

        argument = default;
        return false;
    }

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue value => value.Type,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        _ => null
    };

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

    private static bool SameOperand(SemanticExpression left, SemanticExpression right)
    {
        left = Peel(left);
        right = Peel(right);
        return left switch
        {
            SemanticExpression.Field first when right is SemanticExpression.Field second =>
                first.Key == second.Key
                && first.IsStatic == second.IsStatic
                && (first.Receiver is null ? second.Receiver is null : second.Receiver is { } other && SameOperand(first.Receiver, other)),
            SemanticExpression.Local first when right is SemanticExpression.Local second =>
                first.Id == second.Id,
            SemanticExpression.Parameter first when right is SemanticExpression.Parameter second =>
                first.Index == second.Index,
            _ => false
        };
    }

    private static SemanticExpression Typed(
        SemanticExpression operand,
        TypeKey nullable,
        EvidenceSet evidence)
    {
        var type = new TypeConstraint.ManagedValue(nullable, evidence);
        return Peel(operand) switch
        {
            SemanticExpression.Field field => field with { Type = type },
            SemanticExpression.Local local => local with { Type = type },
            SemanticExpression.Parameter parameter => parameter with { Type = type },
            var other => other
        };
    }

    private static SemanticExpression EqualFalse(
        SemanticExpression operand,
        TypeKey nullable,
        EvidenceSet evidence) =>
        new SemanticExpression.Binary(
            "==",
            Typed(operand, nullable, evidence),
            new SemanticExpression.Constant(false, Bool(evidence), evidence),
            Bool(evidence),
            evidence);

    private static SemanticExpression NotEqualFalse(
        SemanticExpression operand,
        TypeKey nullable,
        EvidenceSet evidence) =>
        new SemanticExpression.Binary(
            "!=",
            Typed(operand, nullable, evidence),
            new SemanticExpression.Constant(false, Bool(evidence), evidence),
            Bool(evidence),
            evidence);

    private static SemanticExpression HasValue(
        SemanticExpression operand,
        TypeKey nullable,
        EvidenceSet evidence) =>
        new SemanticExpression.Call(
            new MethodKey(nullable, "get_HasValue"),
            "get_HasValue",
            Typed(operand, nullable, evidence),
            [],
            CallDispatch.Direct,
            Bool(evidence),
            evidence);

    private static TypeConstraint.Integer Bool(EvidenceSet evidence) =>
        new(1, Signedness.Unsigned, evidence);

    private static bool Is255(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 255;

    private static bool IsZero(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;
}
