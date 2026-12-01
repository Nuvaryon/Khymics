using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record IntegerWidthMaskFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 语义层剥掉整宽相与。条件码折叠只能看见当前表达式的类型；
/// <c>get_Chars</c> 的结果先进局部、类型还是 i32 时，必须顺着定义证明
/// 操作数是字符，才能把 <c>65535 &amp; c</c> 收成 <c>c</c>。
/// 不绑脚本、类型名或 Unity 版本。
/// </summary>
public static class IntegerWidthMaskFolding
{
    public static IntegerWidthMaskFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        return ApplyCore(method, lookup);
    }

    /// <summary>
    /// 一颗不超过 4 字节的值类型（<c>bool?</c>、<c>Color32</c>、两个 short 的结构体）在寄存器里传：AAPCS64 说比寄存器窄的复合值，寄存器其余的位
    /// 没有定义，转交之前 clang 用正好它那么宽的全 1 掩码清掉（<c>and x21, x20, #0xffff</c> 交 2 字节的 Nullable&lt;bool&gt;）。对这颗值本身那是空操作：
    /// 结果就是它（以前写成 <c>FromPointer&lt;bool?&gt;((long)ToPointer(value))</c>）。只看体积与掩码宽度。
    /// </summary>
    private static SemanticExpression? WholeValueMask(SemanticExpression expression, IInstanceFieldLookup? lookup)
    {
        if (lookup is null
            || expression is not SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
        {
            return null;
        }

        foreach (var (value, mask) in new[] { (left, right), (right, left) })
        {
            if (value.Type is TypeConstraint.ManagedValue { Type: var type }
                && lookup.UnboxedInstanceSize(type) is int size and (1 or 2 or 4)
                && SemanticConstants.TryInt64(mask, out var bits)
                && unchecked((ulong)bits) == (1UL << (size * 8)) - 1)
            {
                return value;
            }
        }

        return null;
    }

    private static IntegerWidthMaskFoldingResult ApplyCore(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var characters = CharacterLocals(method, definitions);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(statement, definitions, characters, lookup, ref folded);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? new IntegerWidthMaskFoldingResult(method, 0)
            : new IntegerWidthMaskFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static HashSet<int> CharacterLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!assigns.TryGetValue(local.Id, out var values))
            {
                values = [];
                assigns[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var characters = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (id, values) in assigns)
            {
                if (!characters.Add(id))
                {
                    continue;
                }

                if (!values.All(value =>
                        IntegerWidthMasks.IsCharacterLike(value, definitions, characters)))
                {
                    characters.Remove(id);
                    continue;
                }

                changed = true;
            }
        }

        return characters;
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> characters,
        IInstanceFieldLookup? lookup,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, characters, lookup, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, characters, lookup, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, characters, lookup, ref folded) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, definitions, characters, lookup, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, characters, lookup, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, characters, lookup, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticStatement> RewriteLambdaBody(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> characters,
        IInstanceFieldLookup? lookup,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, characters, lookup, ref folded);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> characters,
        IInstanceFieldLookup? lookup,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, characters, lookup, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> characters,
        IInstanceFieldLookup? lookup,
        ref int folded)
    {
        var rewritten = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, characters, lookup, ref folded),
                Right = Rewrite(binary.Right, definitions, characters, lookup, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, definitions, characters, lookup, ref folded)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, characters, lookup, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, characters, lookup, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, characters, lookup, ref folded)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, characters, lookup, ref folded),
                Index = Rewrite(element.Index, definitions, characters, lookup, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, characters, lookup, ref folded) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(created.Arguments, definitions, characters, lookup, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(intrinsic.Arguments, definitions, characters, lookup, ref folded)
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambdaBody(lambda.Body, definitions, characters, lookup, ref folded)
            },
            SemanticExpression.Await awaited => awaited with
            {
                Expression = Rewrite(awaited.Expression, definitions, characters, lookup, ref folded)
            },
            _ => expression
        };

        if (SignExtendedWordSum(rewritten) is { } word)
        {
            folded++;
            return word;
        }

        if (WholeValueMask(rewritten, lookup) is { } whole)
        {
            folded++;
            return whole;
        }

        if (SignedNarrowMask(rewritten) is { } reinterpreted)
        {
            folded++;
            return reinterpreted;
        }

        if (ReinterpretedNarrowEquality(rewritten) is { } equality)
        {
            folded++;
            return equality;
        }

        if (IntegerWidthMasks.TryPeel(
                rewritten,
                operand => IntegerWidthMasks.IsCharacterLike(
                    operand,
                    definitions,
                    characters)) is not { } peeled)
        {
            return rewritten;
        }

        folded++;
        return peeled;
    }

    /// <summary>
    /// <c>x &amp; 0xFFFF</c>，x 是 short / sbyte 一类有符号窄整数、掩码正好是它的宽度：只留下 x 的位型，就是 <c>(ushort)x</c>。
    /// clang 比较两个 short 常把两边都零扩展（<c>cmp w8, w1, uxth</c>），降层照修饰写成相与。中间的整数转换两头都不窄于掩码时低位不变，可以穿过；
    /// 窄于掩码的截断（<c>(sbyte)s &amp; 0xFFFF</c>）不行。
    /// </summary>
    private static SemanticExpression? SignedNarrowMask(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
        {
            return null;
        }

        foreach (var (value, mask) in new[] { (left, right), (right, left) })
        {
            if (mask is not SemanticExpression.Constant { Value: { } raw }
                || IntegerWidthMasks.MaskValue(raw) is not { } bits
                || bits is not (0xFF or 0xFFFF))
            {
                continue;
            }

            var width = bits == 0xFF ? 8 : 16;
            var inner = value;
            while (inner is SemanticExpression.Unary
                {
                    Operator: "cast" or "int_convert" or "uint_convert" or "sign_extend" or "zero_extend" or "truncate",
                    Type: TypeConstraint.Integer { Width: var outer },
                    Operand: { Type: TypeConstraint.Integer { Width: var through } } operand
                } conversion
                && outer >= width
                && through >= width
                && !IntegerWidthMasks.IsSignReinterpretation(conversion))
            {
                inner = operand;
            }

            if (inner is not SemanticExpression.Constant
                && inner.Type is TypeConstraint.Integer { Width: var exact, Signedness: Signedness.Signed, IsCharacter: false }
                && exact == width)
            {
                return new SemanticExpression.Unary(
                    "cast",
                    inner,
                    new TypeConstraint.Integer(width, Signedness.Unsigned, expression.Evidence),
                    expression.Evidence);
            }
        }

        return null;
    }

    /// <summary>
    /// 等不等比较的两边都是同一种窄整数换了有无符号（<c>(ushort)a != (ushort)b</c>，a、b 都是 short）：同宽重解释是双射，等不等与原值一样，写回 <c>a != b</c>。
    /// 一边是常数时把常数按位型换成原类型（<c>(ushort)a == 65535</c> 是 <c>a == -1</c>）；常数超出那个宽度时比较结果恒定，不动。
    /// 有序比较不收：零扩展与符号扩展的大小关系不同。
    /// </summary>
    private static SemanticExpression? ReinterpretedNarrowEquality(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" } comparison)
        {
            return null;
        }

        var left = comparison.Left as SemanticExpression.Unary;
        var right = comparison.Right as SemanticExpression.Unary;
        var leftReinterpreted = left is not null && IntegerWidthMasks.IsSignReinterpretation(left);
        var rightReinterpreted = right is not null && IntegerWidthMasks.IsSignReinterpretation(right);
        if (leftReinterpreted && rightReinterpreted)
        {
            return SameInteger(left!.Type, right!.Type) && SameInteger(left.Operand.Type, right.Operand.Type)
                ? comparison with { Left = left.Operand, Right = right.Operand }
                : null;
        }

        var (cast, other, castOnLeft) = leftReinterpreted
            ? (left!, comparison.Right, true)
            : rightReinterpreted
                ? (right!, comparison.Left, false)
                : (null, null, false);
        if (cast is null
            || other is not SemanticExpression.Constant constant
            || !SemanticConstants.TryInt64(constant, out var number)
            || cast.Type is not TypeConstraint.Integer { Width: var width, Signedness: var castSign }
            || cast.Operand.Type is not TypeConstraint.Integer original)
        {
            return null;
        }

        var (low, high) = castSign == Signedness.Unsigned
            ? (0L, (1L << width) - 1)
            : (-(1L << (width - 1)), (1L << (width - 1)) - 1);
        if (number < low || number > high)
        {
            return null;
        }

        var retyped = new SemanticExpression.Constant(
            SemanticConstants.LowBits(number, width, original.Signedness == Signedness.Signed),
            original,
            constant.Evidence);
        return castOnLeft
            ? comparison with { Left = cast.Operand, Right = retyped }
            : comparison with { Left = retyped, Right = cast.Operand };
    }

    private static bool SameInteger(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Integer a
        && right is TypeConstraint.Integer b
        && a.Width == b.Width
        && a.Signedness == b.Signedness
        && a.IsCharacter == b.IsCharacter;

    /// <summary>
    /// <c>((x &lt;&lt; 32) + (c &lt;&lt; 32)) &gt;&gt; 32</c>（算术右移）：低 32 位里算 <c>x + c</c> 再符号扩展到 64 位——clang 把 32 位下标的加法
    /// 和随后的 sxtw 并成了一次 64 位加法（<c>array[(array.Length &lt;&lt; 32) + -8589934592L &gt;&gt; 32]</c> 就是 <c>array[array.Length - 2]</c>）。
    /// 写回 32 位的 <c>x + c</c>（C# 里 int 加法同样按模 2^32、再隐式加宽是符号扩展，逐位相同）。x 要是 32 位以内的整数。
    /// </summary>
    private static SemanticExpression? SignExtendedWordSum(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: ">>",
                Left: SemanticExpression.Binary { Operator: "+" } sum,
                Right: var shift
            }
            || !SemanticConstants.TryInt64(shift, out var bits)
            || bits != 32)
        {
            return null;
        }

        var (shifted, addend) = (sum.Left, sum.Right) switch
        {
            (SemanticExpression.Binary { Operator: "<<" } left, SemanticExpression.Constant right) => (left, right),
            (SemanticExpression.Constant left, SemanticExpression.Binary { Operator: "<<" } right) => (right, left),
            _ => (null, null)
        };
        if (shifted is not { Left: var word, Right: var by }
            || !SemanticConstants.TryInt64(by, out var up)
            || up != 32
            || word.Type is not TypeConstraint.Integer { Width: <= 32 }
            || !SemanticConstants.TryInt64(addend!, out var high)
            || (high & 0xFFFFFFFFL) != 0)
        {
            return null;
        }

        var int32 = new TypeConstraint.Integer(32, Signedness.Signed, expression.Evidence);
        var low = new SemanticExpression.Constant((int)(high >> 32), int32, addend!.Evidence);
        return new SemanticExpression.Binary("+", word, low, int32, expression.Evidence);
    }
}
