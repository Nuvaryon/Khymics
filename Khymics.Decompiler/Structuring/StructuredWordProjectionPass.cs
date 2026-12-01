using System.Numerics;
using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 8 字节以内的结构体在整数寄存器里算：掩码、移位、按位或拼回去，LLVM 把 <c>new Range(r.lower, r.higher)</c>、<c>a + b</c>（Vector2Int）、循环计数器都合进了同一个字（SWAR）。
/// 这里按位算出一段比特是什么：<c>(short)((ulong)(word &amp; 0xFFFFFFFF) &gt;&gt; 16)</c> 是结构体位移 2 处的字段，<c>(int)((a.x + b.x) | ((a + (b &amp; H)) &amp; H))</c> 的低 32 位是 <c>a.x + b.x</c>，高 32 位是 <c>a.y + b.y</c>。
/// 只看位运算和 metadata 布局。整数上下文里写不出结构体（CS0030），这些式子不改写就编不过；读字段和读字必须对得上（字段宽度、位移），对不上的不动。
/// </summary>
public sealed class StructuredWordProjectionPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not { } lookup)
        {
            return body;
        }

        var projector = new Projector(lookup, context.Semantic, DeclaredMemberCollector.LocalTypes(body));
        if (!StructuredExpressionWalk.All(body).Any(node => node is SemanticExpression.Unary or SemanticExpression.Binary && Operands(node).Any(operand => projector.StructOf(operand) is not null)))
        {
            return body;
        }

        return StructuredExpressionMap.Map(
            body,
            projector.Root,
            statement => SemanticExpressionMap.Map(projector.Step(statement), projector.Root));
    }

    private static IEnumerable<SemanticExpression> Operands(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Unary unary => [unary.Operand],
            SemanticExpression.Binary binary => [binary.Left, binary.Right],
            _ => []
        };

    private sealed class Projector(IInstanceFieldLookup lookup, SemanticMethod method, IReadOnlyDictionary<int, TypeConstraint> locals)
    {
        private readonly TypeKey declaring = method.Method.DeclaringType;

        /// <summary>
        /// 写出来时是结构体的值：节点自己定的类型可能已经按用法收窄成整数，发射时局部 / 形参 / 字段按声明写，所以看声明。
        /// </summary>
        public TypeKey? StructOf(SemanticExpression node)
        {
            var declared = node switch
            {
                SemanticExpression.Local { Id: var id } when locals.TryGetValue(id, out var type) => type,
                SemanticExpression.Parameter { Index: var index } => method.Parameters.FirstOrDefault(parameter => parameter.Index == index)?.Type ?? node.Type,
                _ => node.Type
            };
            // 枚举（布局只有 value__）的位运算本来就是源码写法（`(a & WheelAlignment.Front) == 0`），不是结构体当整数用。
            return declared is TypeConstraint.ManagedValue { Type: var key }
                && !(key.Namespace == "System" && key.Name.StartsWith("Nullable", StringComparison.Ordinal))
                && lookup.ValueTypeInstanceFields(key, declaring) is not [{ Key.Name: "value__" }]
                    ? key
                    : null;
        }

        /// <summary>沿算术节点往下，有没有碰到结构体当整数用。</summary>
        private bool MentionsStruct(SemanticExpression node) =>
            StructOf(node) is not null || Operands(node).Any(MentionsStruct);

        public SemanticExpression Root(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.Unary { Operator: "cast" or "truncate" or "int_convert", Operand: var operand, Type: TypeConstraint.Integer { Width: var width } type } when width is 8 or 16 or 32 or 64 && MentionsStruct(operand):
                    return Project(operand, 0, width) is { } low ? Typed(low, type) : node;
                case SemanticExpression.Binary { Operator: ">>u", Left: var word, Right: var amount, Type: var type } when MentionsStruct(word) && SemanticConstants.TryInt64(amount, out var shift) && shift > 0 && shift < WordBits(word):
                    return Project(word, (int)shift, WordBits(word) - (int)shift) is { } high ? Typed(high, type) : node;
                case SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u", Right: var compared } comparison
                    when Masked(Peeled(comparison.Left)) is var (masked, bits)
                         && MentionsStruct(masked)
                         && SemanticConstants.TryInt64(compared, out var value)
                         && Contiguous((ulong)bits) is var (start, length)
                         && ((ulong)value & ~(ulong)bits) == 0
                         && Compared(masked, start, length, (ulong)bits, (ulong)value, compared) is var (subject, against):
                    return comparison with { Left = subject, Right = against };
                case SemanticExpression.Binary { Operator: "&" } maskedNode
                    when Masked(maskedNode) is var (maskedTarget, maskBits)
                         && MentionsStruct(maskedTarget)
                         && Contiguous((ulong)maskBits) is var (maskStart, maskLength)
                         && maskStart == 0
                         && Project(maskedTarget, 0, maskLength) is { } maskedField
                         && maskedField.Type is not TypeConstraint.Integer { Width: 1 }
                         && Bits(maskedField.Type) == maskLength:
                    return maskedField.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned } or TypeConstraint.Integer { IsCharacter: true }
                        ? Typed(maskedField, maskedNode.Type)
                        : maskedNode with
                        {
                            Left = Typed(maskedField, maskedNode.Type),
                            Right = new SemanticExpression.Constant(maskBits, maskedNode.Type, maskedNode.Evidence)
                        };
                default:
                    return node;
            }
        }

        /// <summary>
        /// <c>(word &amp; mask) 比 c</c>：掩码正好是一个字段时比这个字段；掩码落在字段里（<c>x &gt;= 65526</c> 被优化成只看高 15 位）时比字段上那段掩码。
        /// </summary>
        private (SemanticExpression Subject, SemanticExpression Against)? Compared(SemanticExpression masked, int start, int length, ulong mask, ulong value, SemanticExpression compared)
        {
            // 投出来的那一段要正好是掩码那么宽：字段比掩码宽（32 位的字段对 1 位的掩码）时比的是字段上那几位，不能把掩码丢了。
            if (Project(masked, start, length) is { } field && Bits(field.Type) == length)
            {
                return (field, new SemanticExpression.Constant((long)(value >> start), field.Type, compared.Evidence));
            }

            var aligned = start & ~7;
            for (var low = aligned; low >= 0; low -= 8)
            {
                if (StructOf(masked) is not null && Field(masked, low, null) is { } wider && low + Bits(wider.Type) >= start + length)
                {
                    return (
                        new SemanticExpression.Binary("&", wider, new SemanticExpression.Constant((long)(mask >> low), wider.Type, compared.Evidence), wider.Type, compared.Evidence),
                        new SemanticExpression.Constant((long)(value >> low), wider.Type, compared.Evidence));
                }
            }

            return null;
        }

        /// <summary><c>x &amp; 常量</c>，常量在哪边都行。</summary>
        private static (SemanticExpression Value, long Mask)? Masked(SemanticExpression value) =>
            value is SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right }
                ? SemanticConstants.TryInt64(right, out var low)
                    ? (left, low)
                    : SemanticConstants.TryInt64(left, out var high)
                        ? (right, high)
                        : null
                : null;

        private static int WordBits(SemanticExpression word) => word.Type is TypeConstraint.Integer { Width: var width and (32 or 64) } ? width : 64;

        private static SemanticExpression Peeled(SemanticExpression value) =>
            value is SemanticExpression.Unary { Operator: "cast" or "int_convert" or "zero_extend", Operand: var inner } ? Peeled(inner) : value;

        /// <summary>结构体局部当计数器：<c>z = z + 1</c>（<c>add w8, w8, #1</c>，高半字不用）是首字段加一。</summary>
        public SemanticStatement Step(SemanticStatement statement)
        {
            if (statement is SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right } sum } assign
                && StructOf(target) is not null
                && (StructuralEquality.Equal(left, target) && right is SemanticExpression.Constant || StructuralEquality.Equal(right, target) && left is SemanticExpression.Constant)
                && Field(target, 0, null) is { } first)
            {
                return assign with
                {
                    Target = first,
                    Value = sum with
                    {
                        Left = StructuralEquality.Equal(left, target) ? first : left,
                        Right = StructuralEquality.Equal(right, target) ? first : right,
                        Type = first.Type
                    }
                };
            }

            return statement;
        }

        private static SemanticExpression Typed(SemanticExpression value, TypeConstraint type) =>
            Emit.CSharpTypeRenderer.RenderName(value.Type) == Emit.CSharpTypeRenderer.RenderName(type)
                ? value
                : new SemanticExpression.Unary("cast", value, type, value.Evidence);

        private static (int Start, int Length)? Contiguous(ulong mask)
        {
            if (mask == 0)
            {
                return null;
            }

            var start = BitOperations.TrailingZeroCount(mask);
            var length = 64 - BitOperations.LeadingZeroCount(mask) - start;
            return BitOperations.PopCount(mask) == length ? (start, length) : null;
        }

        private static SemanticExpression Zero(SemanticExpression at) =>
            new SemanticExpression.Constant(0L, new TypeConstraint.Integer(64, Signedness.Signed, at.Evidence), at.Evidence);

        private static bool IsZero(SemanticExpression? value) =>
            value is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var bits) && bits == 0;

        /// <summary><paramref name="word"/> 的比特 [offset, offset + width) 是什么；算不出来时 null，确定是 0 时是常量 0。</summary>
        private SemanticExpression? Project(SemanticExpression word, int offset, int width)
        {
            // 32 位运算写的是 w 寄存器，高半一定是 0。
            if (word is SemanticExpression.Binary { Type: TypeConstraint.Integer { Width: 32 } } && offset >= 32)
            {
                return Zero(word);
            }

            switch (word)
            {
                case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits):
                {
                    var shifted = offset >= 64 ? 0UL : (ulong)bits >> offset;
                    var kept = width >= 64 ? shifted : shifted & ((1UL << width) - 1);
                    return kept == 0 ? Zero(word) : constant with { Value = (long)kept };
                }

                case SemanticExpression.Unary { Operator: "cast" or "int_convert" or "zero_extend" or "truncate", Operand: var inner, Type: TypeConstraint.Integer { Width: var narrow } }:
                    if (offset >= narrow)
                    {
                        return Zero(word);
                    }

                    return offset + width <= narrow ? Project(inner, offset, width) : null;
                case SemanticExpression.Unary { Operator: "sign_extend", Operand: { Type: TypeConstraint.Integer { Width: var from } } inner }:
                    return offset + width <= from ? Project(inner, offset, width) : null;
                case SemanticExpression.Binary { Operator: "&" } when Masked(word) is var (masked, bits):
                {
                    var range = (offset + width >= 64 ? ulong.MaxValue : (1UL << (offset + width)) - 1) & (offset >= 64 ? 0UL : ulong.MaxValue << offset);
                    var kept = range & (ulong)bits;
                    if (kept == 0)
                    {
                        return Zero(word);
                    }

                    // 这段的高位被掩成 0：只要算低位那一段（`(w & 0xFFFFFFFF) >> 16` 比特 [16, 64) 其实只有 [16, 32)）。
                    return BitOperations.TrailingZeroCount(kept) == offset && BitOperations.PopCount(kept) == 64 - BitOperations.LeadingZeroCount(kept) - offset
                        ? Project(masked, offset, BitOperations.PopCount(kept))
                        : null;
                }

                case SemanticExpression.Binary { Operator: "|", Left: var left, Right: var right }:
                {
                    var a = Project(left, offset, width);
                    var b = Project(right, offset, width);
                    return IsZero(a) ? b : IsZero(b) ? a : null;
                }

                case SemanticExpression.Binary { Operator: "<<", Left: var value, Right: var amount } when SemanticConstants.TryInt64(amount, out var shift):
                    if (offset + width <= shift)
                    {
                        return Zero(word);
                    }

                    return offset >= shift ? Project(value, offset - (int)shift, width) : null;
                case SemanticExpression.Binary { Operator: ">>u", Left: var value, Right: var amount } when SemanticConstants.TryInt64(amount, out var shift):
                    return Project(value, offset + (int)shift, width);
                case SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right } sum:
                {
                    // 高位的和不受低位进位影响：低半段有一边是 0。
                    if (offset > 0 && !IsZero(Project(left, 0, offset)) && !IsZero(Project(right, 0, offset)))
                    {
                        return null;
                    }

                    var a = Project(left, offset, width);
                    var b = Project(right, offset, width);
                    if (a is null || b is null)
                    {
                        return null;
                    }

                    if (IsZero(b))
                    {
                        return a;
                    }

                    return IsZero(a) && sum.Operator == "+" ? b : sum with { Left = a, Right = b, Type = a.Type is TypeConstraint.Integer ? a.Type : sum.Type };
                }

                case var _ when StructOf(word) is not null:
                    return Field(word, offset, width);
                case { Type: TypeConstraint.Integer { Width: var wide } }:
                    return offset == 0 ? word : offset >= wide ? Zero(word) : null;
                case SemanticExpression.RuntimeIntrinsic or SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.Call:
                    return offset == 0 ? word : null;
                default:
                    return null;
            }
        }

        /// <summary>结构体比特 [offset, offset + width) 上的那个整数字段（嵌套的结构体字段往里走）；<paramref name="width"/> 为空时取偏移 0 处的整数字段。这段只是填充时是 0。</summary>
        private SemanticExpression? Field(SemanticExpression value, int offset, int? width)
        {
            for (var depth = 0; depth < 6; depth++)
            {
                if (StructOf(value) is not { } type
                    || lookup.ValueTypeInstanceFields(type, declaring) is not { Length: > 0 } fields)
                {
                    return null;
                }

                var byteOffset = offset / 8;
                // 显式布局联合（如 Color32：偏移 0 同时声明 int rgba 与 byte r，偏移 2 为 byte b）优先取起点与宽度都完全吻合的成员，
                // 其次取覆盖该字节的嵌套值类型或最窄覆盖字段。
                var covering = fields.FirstOrDefault(field =>
                        field.Offset * 8 == offset
                        && field.Type is TypeConstraint.Integer or TypeConstraint.Enum
                        && (width is null || Bits(field.Type) == width))
                    ?? fields.FirstOrDefault(field =>
                        field.Type is TypeConstraint.ManagedValue
                        && field.Offset <= byteOffset
                        && byteOffset < field.Offset + Bits(field.Type) / 8)
                    ?? fields
                        .Where(field => field.Offset <= byteOffset && byteOffset < field.Offset + Bits(field.Type) / 8)
                        .OrderBy(field => Bits(field.Type))
                        .FirstOrDefault();
                if (covering is null)
                {
                    return width is not null && offset % 8 == 0 ? Zero(value) : null;
                }

                var read = new SemanticExpression.Field(covering.Key, value, false, covering.Type, value.Evidence);
                if (covering.Type is TypeConstraint.ManagedValue)
                {
                    value = read;
                    offset -= covering.Offset * 8;
                    continue;
                }

                return covering.Type is TypeConstraint.Integer or TypeConstraint.Enum
                       && covering.Offset * 8 == offset
                       && (width is null || width <= Bits(covering.Type))
                    ? read
                    : null;
            }

            return null;
        }

        private int Bits(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.Integer { Width: 1 } => 8,
                TypeConstraint.Integer { Width: var width } => width,
                TypeConstraint.Enum { Underlying: var underlying } => Bits(underlying),
                TypeConstraint.Float { Width: var width } => width,
                TypeConstraint.ManagedValue { Type: var nested } => (lookup.UnboxedInstanceSize(nested, declaring) ?? 0) * 8,
                _ => 64
            };
    }
}
