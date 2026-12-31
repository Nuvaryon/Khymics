using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 同一个整数上的两个比较，一个蕴含另一个：<c>n == 0 || n &lt; 1</c> 就是 <c>n &lt; 1</c>（源码里的提前返回和循环的入口守卫走同一个出口，条件并到了一起），
/// <c>n &gt;= 1 &amp;&amp; n != 0</c> 同理。各比较按它允许的取值集合算（<c>!=</c> 是去掉一个点的全集），<c>||</c> 留大的、<c>&amp;&amp;</c> 留小的；
/// 被比较的值要读两遍读一遍都一样。同一对操作数上的两个比较（<c>a &lt; b || a == b</c>）按两数的关系并成一个，见 <see cref="SamePair"/>。
/// </summary>
public sealed class StructuredImpliedComparisonPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return StructuredExpressionWalk.All(body).Any(node => Simplified(node) is not null || Truth(node) is not null || WithConstantOperand(node) is not null)
            ? StructuredExpressionMap.Map(body, node => WithConstantOperand(node) ?? Simplified(node) ?? node)
            : body;
    }

    /// <summary>常数之间的比较（leave 目标分派代完常量剩下的 <c>5 == 5</c>、<c>6 == 5</c>）的真假；不是这种比较为 null。</summary>
    private static bool? Truth(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Constant { Value: bool flag } => flag,
            SemanticExpression.Binary { Operator: "==", Left: SemanticExpression.Constant, Right: SemanticExpression.Constant } same
                when SameSignedness(same.Left.Type, same.Right.Type)
                    && SemanticConstants.TryInt64(same.Left, out var left)
                    && SemanticConstants.TryInt64(same.Right, out var right) => left == right,
            SemanticExpression.Binary { Operator: "!=", Left: SemanticExpression.Constant, Right: SemanticExpression.Constant } differ
                when SameSignedness(differ.Left.Type, differ.Right.Type)
                    && SemanticConstants.TryInt64(differ.Left, out var left)
                    && SemanticConstants.TryInt64(differ.Right, out var right) => left != right,
            SemanticExpression.Unary { Operator: "!", Operand: var operand } => !Truth(operand),
            _ => null
        };

    private static bool SameSignedness(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Integer { Signedness: not Signedness.Unknown } l
        && right is TypeConstraint.Integer { Signedness: not Signedness.Unknown } r
        && l.Signedness == r.Signedness
        && l.IsCharacter == r.IsCharacter
        && (l.Width == 1) == (r.Width == 1);

    private static bool IsPureNonThrowingRead(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } recv } => IsPureNonThrowingRead(recv),
            SemanticExpression.Binary
            {
                Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "srem" or "div.un" or "rem.un")
            } binary => IsPureNonThrowingRead(binary.Left) && IsPureNonThrowingRead(binary.Right),
            SemanticExpression.Unary
            {
                Operator: not ("*" or "deref" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "box")
            } unary when !SemanticAliasing.IsMutatingUnary(unary) && !SemanticAliasing.IsAddressTakenUnary(unary) =>
                IsPureNonThrowingRead(unary.Operand),
            SemanticExpression.RuntimeIntrinsic select when SemanticSubstitution.IsSelect(select.Name) =>
                select.Arguments.All(IsPureNonThrowingRead),
            _ => false
        };

    /// <summary><c>x &amp;&amp; true</c> 是 x，<c>false &amp;&amp; x</c> 是 false，<c>||</c> 同理；常数在右边、左边的 x 有求值的副作用时留着 x。</summary>
    private static SemanticExpression? WithConstantOperand(SemanticExpression node)
    {
        if (node is not SemanticExpression.Binary { Operator: "&&" or "||", Left: var left, Right: var right } both)
        {
            return Truth(node) is { } value && node is not SemanticExpression.Constant
                ? new SemanticExpression.Constant(value, node.Type, node.Evidence)
                : null;
        }

        var absorbing = both.Operator == "||";
        if (Truth(left) is { } first)
        {
            return first == absorbing ? new SemanticExpression.Constant(absorbing, both.Type, both.Evidence) : right;
        }

        if (Truth(right) is { } second && (second != absorbing || IsPureNonThrowingRead(left)))
        {
            return second == absorbing ? new SemanticExpression.Constant(absorbing, both.Type, both.Evidence) : left;
        }

        return null;
    }

    private static SemanticExpression? Simplified(SemanticExpression node)
    {
        if (node is not SemanticExpression.Binary { Operator: "||" or "&&", Left: var left, Right: var right } both)
        {
            return null;
        }

        if (SamePair(both) is { } merged)
        {
            return merged;
        }

        // x != c 是去掉一个点的全集：c 不在另一边的区间 I 里时，交（&&）就是 I、并（||）就是 x != c
        // （g3 ColorModifier.Apply 的 `count != 0 && count >= 1`：源码的 `Count == 0` 提前返回和 for 的入口守卫）。
        if ((Excluded(left) ?? Excluded(right)) is { } excluded
            && Compare(ReferenceEquals(excluded.Node, left) ? right : left) is var (value, low, high)
            && StructuralEquality.Equal(excluded.Value, value)
            && IsPureNonThrowingRead(value)
            && (excluded.Point < low || excluded.Point > high))
        {
            var interval = ReferenceEquals(excluded.Node, left) ? right : left;
            return both.Operator == "&&" ? interval : excluded.Node;
        }

        if (Compare(left) is not var (leftValue, leftLow, leftHigh)
            || Compare(right) is not var (rightValue, rightLow, rightHigh)
            || !StructuralEquality.Equal(leftValue, rightValue)
            || !IsPureNonThrowingRead(leftValue))
        {
            return null;
        }

        var leftInRight = rightLow <= leftLow && leftHigh <= rightHigh;
        var rightInLeft = leftLow <= rightLow && rightHigh <= leftHigh;
        return both.Operator == "||"
            ? leftInRight ? right : rightInLeft ? left : null
            : leftInRight ? left : rightInLeft ? right : null;
    }

    /// <summary>两个数比下来的关系；浮点有一边是 NaN 时哪个都不是，记成「比不出」。</summary>
    [Flags]
    private enum Relation
    {
        None = 0,
        Less = 1,
        Equal = 2,
        Greater = 4,
        Unordered = 8,
        Ordered = Less | Equal | Greater,
        Any = Ordered | Unordered
    }

    /// <summary>
    /// 同一对操作数上的两个比较：各按它成立时两数的关系算，<c>||</c> 取并、<c>&amp;&amp;</c> 取交，结果正好是一个比较（或一个比较的否定）时写成它——
    /// <c>a &lt; b || a == b</c> 是 <c>a &lt;= b</c>，<c>a &gt;= b &amp;&amp; a != b</c> 是 <c>a &gt; b</c>（三路比较 <c>cmp; b.ge; b.ne</c> 结构化之后就是这样的两段）。
    /// 两个比较要按同一种序（有符号 / 无符号；<c>==</c>、<c>!=</c> 不分序）。两边都定成整数时没有「比不出」，否则按浮点算
    /// （<c>a &lt; b || a &gt; b</c> 遇 NaN 为假，不是 <c>a != b</c>）。恒真、恒假不写：那多半是上游认错了，留着看得见。
    /// </summary>
    private static SemanticExpression? SamePair(SemanticExpression.Binary both)
    {
        if (Related(both.Left) is not var (left, right, first, order)
            || Related(both.Right) is not var (otherLeft, otherRight, second, otherOrder)
            || (order is not null && otherOrder is not null && order != otherOrder))
        {
            return null;
        }

        if (StructuralEquality.Equal(otherLeft, right) && StructuralEquality.Equal(otherRight, left))
        {
            second = Mirrored(second);
        }
        else if (!StructuralEquality.Equal(otherLeft, left) || !StructuralEquality.Equal(otherRight, right))
        {
            return null;
        }

        if (!IsPureNonThrowingRead(left)
            || !IsPureNonThrowingRead(right)
            || left.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference or TypeConstraint.Unknown
            || right.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference or TypeConstraint.Unknown)
        {
            return null;
        }

        var possible = left.Type is TypeConstraint.Integer && right.Type is TypeConstraint.Integer ? Relation.Ordered : Relation.Any;
        var joined = (both.Operator == "||" ? first | second : first & second) & possible;
        var suffix = order ?? otherOrder;
        if (Spelled(joined, possible) is { } direct)
        {
            return Written(direct);
        }

        return Spelled(possible & ~joined, possible) is { } negated
            ? new SemanticExpression.Unary("!", Written(negated), both.Type, both.Evidence)
            : null;

        SemanticExpression Written(string compare) =>
            new SemanticExpression.Binary(compare is "==" or "!=" ? compare : compare + suffix, left, right, both.Type, both.Evidence);
    }

    /// <summary>一个比较（或它的否定）：两个操作数、成立时的关系、按哪种序（<c>==</c> / <c>!=</c> 不分序，为 null）。</summary>
    private static (SemanticExpression Left, SemanticExpression Right, Relation Holds, string? Order)? Related(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Unary { Operator: "!", Operand: var operand })
        {
            return Related(operand) is var (left, right, holds, order) ? (left, right, Relation.Any & ~holds, order) : null;
        }

        if (expression is not SemanticExpression.Binary compare)
        {
            return null;
        }

        var unsigned = compare.Operator.EndsWith('u');
        Relation? relation = (unsigned ? compare.Operator[..^1] : compare.Operator) switch
        {
            "<" => Relation.Less,
            "<=" => Relation.Less | Relation.Equal,
            ">" => Relation.Greater,
            ">=" => Relation.Greater | Relation.Equal,
            "==" when !unsigned => Relation.Equal,
            "!=" when !unsigned => Relation.Any & ~Relation.Equal,
            _ => null
        };
        return relation is { } found
            ? (compare.Left, compare.Right, found, compare.Operator is "==" or "!=" ? null : unsigned ? "u" : "")
            : null;
    }

    private static Relation Mirrored(Relation relation) =>
        (relation & (Relation.Equal | Relation.Unordered))
        | (relation.HasFlag(Relation.Less) ? Relation.Greater : Relation.None)
        | (relation.HasFlag(Relation.Greater) ? Relation.Less : Relation.None);

    /// <summary>正好是一个比较的关系集合写成的运算符；写不成一个比较（空集、全集、浮点的「小于或大于」之类）为 null。</summary>
    private static string? Spelled(Relation relation, Relation possible) =>
        relation switch
        {
            Relation.Less => "<",
            Relation.Less | Relation.Equal => "<=",
            Relation.Greater => ">",
            Relation.Greater | Relation.Equal => ">=",
            Relation.Equal => "==",
            _ when relation == (possible & ~Relation.Equal) => "!=",
            _ => null
        };

    /// <summary>有符号整数和常数的 <c>!=</c>：被比较的值与去掉的那个点。</summary>
    private static (SemanticExpression Node, SemanticExpression Value, long Point)? Excluded(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "!=", Left: { Type: TypeConstraint.Integer { Signedness: Signedness.Signed, IsCharacter: false, Width: > 1 } } value, Right: var limit }
        && SemanticConstants.TryInt64(limit, out var point)
            ? (expression, value, point)
            : null;

    /// <summary>有符号整数和常数的比较，给出被比较的值和它允许的闭区间。</summary>
    private static (SemanticExpression Value, long Low, long High)? Compare(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "<" or "<=" or ">" or ">=", Left: { Type: TypeConstraint.Integer { Signedness: Signedness.Signed, IsCharacter: false, Width: > 1 } } value, Right: var limit } compare
            || !SemanticConstants.TryInt64(limit, out var bound)
            || bound is long.MinValue or long.MaxValue)
        {
            return null;
        }

        return compare.Operator switch
        {
            "==" => (value, bound, bound),
            "<" => (value, long.MinValue, bound - 1),
            "<=" => (value, long.MinValue, bound),
            ">" => (value, bound + 1, long.MaxValue),
            _ => (value, bound, long.MaxValue)
        };
    }
}
