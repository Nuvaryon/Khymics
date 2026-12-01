using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 按位算出来的空操作掩码。LLVM InstCombine 按「已知为 0 的位」和「用得到的位」增删掩码、合并移位，
/// 留下的 <c>(int)(b &amp; -65281L | c &lt;&lt; 8)</c>（<c>bfi</c>，b 是 byte）、<c>(x &amp; 0xFFFFFFFFFFFFFFL) &lt;&lt; 8</c>、
/// <c>(uint)(x &amp; ~(1L &lt;&lt; 32))</c> 源码里都没有那个掩码。掩码清掉的每一位，要么操作数上本来就是 0，要么后面用不到，掩码就可以去掉。
/// <para>
/// 已知为 0 的位：常量；无符号窄类型的高位（有符号窄值的高位是符号扩展，不算）；<c>&amp;</c> / <c>|</c> / 移位 / 选择在它们之上按位算。
/// 局部的类型在降层后常还是寄存器宽，只赋值一次的局部按它那次赋的值的类型算（<c>num3 = reader.ReadBlittable&lt;byte&gt;()</c> 的高位是 0：
/// 掩 <c>&amp; 0xFF</c> 那一步因为值本来就是 byte 已经剥掉了，Mirror Compression.DecompressVarUInt 的 <c>bfi</c> 才写成 <c>num3 | (num2 &lt;&lt; 8)</c>）。
/// 用得到的位：从根往下传。根按自己的类型宽度；窄转换只要低位；<c>x &lt;&lt; k</c> 只要 x 的低 64-k 位；<c>x &gt;&gt;&gt; k</c> 只要 x 的高位；<c>x &amp; m</c> 只要 m 上的位。
/// </para>
/// 操作数比这一层窄时，去掉掩码之后 C# 按窄类型算：所有用得到的位都落在它的宽度里，或者清掉的位都已知为 0（值不变）才去。bool、枚举、结构体的字不动。
/// </summary>
public static class IntegerBitsFolding
{
    private const int MaximumDepth = 12;

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        return SemanticExpressionMap.Map(method, expression => Rewrite(expression, definitions));
    }

    public static SemanticExpression Rewrite(SemanticExpression expression) => Rewrite(expression, null);

    /// <param name="definitions">只赋值一次的局部 → 那次赋的值；只用它的类型判已知为 0 的高位。</param>
    public static SemanticExpression Rewrite(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression>? definitions) =>
        expression is SemanticExpression.Binary { Operator: "&" or "|" or "<<" or ">>u" } or SemanticExpression.Unary { Operator: "cast" or "truncate" or "int_convert" or "uint_convert" }
            ? new Folder(definitions).Simplify(expression, RootDemand(expression.Type), 0)
            : expression;

    private static ulong RootDemand(TypeConstraint type) =>
        Width(type) is { } width and >= 8 ? Low(width) : ulong.MaxValue;

    /// <summary>一次化简：带着只赋值一次的局部的定义（可以为空）。</summary>
    private readonly record struct Folder(IReadOnlyDictionary<int, SemanticExpression>? Definitions)
    {
        public SemanticExpression Simplify(SemanticExpression expression, ulong demanded, int depth)
        {
            if (depth > MaximumDepth)
            {
                return expression;
            }

            switch (expression)
            {
                case SemanticExpression.Binary { Operator: "&" } masked:
                    return SimplifyMask(masked, demanded, depth);
                case SemanticExpression.Binary { Operator: "|" or "^" } either:
                {
                    var left = Simplify(either.Left, demanded, depth + 1);
                    var right = Simplify(either.Right, demanded, depth + 1);
                    // 一侧在用得到的位上全是已知 0：那一侧对结果没有贡献，按位或 / 异或就是另一侧（TextCore 的
                    // `(byte)(((c & 0xFFFFFF) | (a << 24)) >> 8)` 只要第 8–15 位，`a << 24` 在那里全是 0）。另一侧要和这一层一样宽（或用得到的位都落在另一侧宽度里），C# 才按同样的宽度算。
                    if ((demanded & ~KnownZero(right, 0)) == 0
                        && Width(left.Type) is { } leftWidth
                        && (leftWidth >= (Width(either.Type) ?? 64) || (demanded & ~Low(leftWidth)) == 0))
                    {
                        return left;
                    }

                    if ((demanded & ~KnownZero(left, 0)) == 0
                        && Width(right.Type) is { } rightWidth
                        && (rightWidth >= (Width(either.Type) ?? 64) || (demanded & ~Low(rightWidth)) == 0))
                    {
                        return right;
                    }

                    return ReferenceEquals(left, either.Left) && ReferenceEquals(right, either.Right)
                        ? either
                        : either with { Left = left, Right = right };
                }
                case SemanticExpression.Binary { Operator: "<<" } shifted when ShiftAmount(shifted) is { } amount:
                {
                    var left = Simplify(shifted.Left, demanded >> amount, depth + 1);
                    // 窄操作数的左移在 C# 里按它自己的宽度算，移出去的位就没了：操作数要和这一层一样宽。
                    return ReferenceEquals(left, shifted.Left) || Width(left.Type) < Width(shifted.Type) && Width(shifted.Left.Type) >= Width(shifted.Type)
                        ? shifted
                        : shifted with { Left = left };
                }
                case SemanticExpression.Binary { Operator: ">>u" } shifted when ShiftAmount(shifted) is { } amount:
                {
                    var left = Simplify(shifted.Left, demanded << amount, depth + 1);
                    return Unshifted(left, shifted, amount, demanded)
                        ?? (ReferenceEquals(left, shifted.Left) ? shifted : shifted with { Left = left });
                }
                // 算术右移用不到被符号位填上的高 k 位时，和逻辑右移一样只要 x 的第 k 位往上。
                case SemanticExpression.Binary { Operator: ">>" } signed
                    when ShiftAmount(signed) is { } amount && WidthOf(signed) is { } signedWidth && amount < signedWidth && (demanded & ~Low(signedWidth - amount)) == 0:
                {
                    var left = Simplify(signed.Left, demanded << amount, depth + 1);
                    return Unshifted(left, signed, amount, demanded)
                        ?? (ReferenceEquals(left, signed.Left) ? signed : signed with { Left = left });
                }
                // 位域插入 bfi(d, x, lsb, w)（ARM ARM：只写第 lsb 到 lsb+w-1 位，别的位原样是 d 的）：用得到的位都在插入段外就是 d，都在段内就是 x 左移 lsb。
                // TextCore TextGenerator.SaveSpriteVertexInfo 的 `spriteColor.a = …` 编成 `bfi w21, w8, #24, #8`，随后按字节拆开写顶点颜色：
                // 第 0–23 位只能来自 spriteColor（再按小端布局认成 r / g / b），第 24–31 位就是插进去的值。
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [var destination, var source, _, _] } inserted
                    when InsertedField(inserted) is var (lsb, register, _, field) && (demanded & ~Low(register)) == 0:
                {
                    if ((demanded & field) == 0 && (Width(destination.Type) is not { } destinationWidth || destinationWidth <= register))
                    {
                        return Simplify(destination, demanded, depth + 1);
                    }

                    if ((demanded & ~field) == 0 && WidthOf(source) is { } sourceWidth && sourceWidth <= register)
                    {
                        var value = Simplify(source, demanded >> lsb, depth + 1);
                        return lsb == 0
                            ? value
                            : new SemanticExpression.Binary(
                                "<<",
                                value,
                                new SemanticExpression.Constant((long)lsb, new TypeConstraint.Integer(32, Signedness.Signed, inserted.Evidence), inserted.Evidence),
                                new TypeConstraint.Integer(register, Signedness.Signed, inserted.Evidence),
                                inserted.Evidence);
                    }

                    return expression;
                }
                case SemanticExpression.Unary { Operator: "cast" or "truncate" or "int_convert" or "uint_convert", Type: var type } converted
                    when Width(type) is { } width and >= 8 && WidthOf(converted.Operand) is not null:
                {
                    var mask = demanded & Low(width);
                    if ((mask & ~KnownZero(converted.Operand, 0)) == 0
                        && type is TypeConstraint.Integer
                        && IsPure(converted.Operand))
                    {
                        return new SemanticExpression.Constant(0L, type, converted.Evidence);
                    }

                    var operand = Simplify(converted.Operand, mask, depth + 1);
                    if (ReferenceEquals(operand, converted.Operand))
                    {
                        return converted;
                    }

                    // 窄转换里的操作数已收成同宽同号值（如 `(int)((ulong)((uint)s.Length << 32) >> 32)` 收成 `s.Length`）：无需再套 cast。
                    if (Width(operand.Type) == width
                        && operand.Type is TypeConstraint.Integer opInt
                        && type is TypeConstraint.Integer tgtInt
                        && opInt.Signedness == tgtInt.Signedness
                        && opInt.IsCharacter == tgtInt.IsCharacter)
                    {
                        return operand;
                    }

                    return converted with { Operand = operand };
                }
                case SemanticExpression.Local local
                    when demanded != ulong.MaxValue
                         && Definitions?.TryGetValue(local.Id, out var localDef) == true
                         && IsBitwisePackDefinition(localDef)
                         && IsPure(localDef):
                {
                    if ((demanded & ~KnownZero(localDef, 0)) == 0 && local.Type is TypeConstraint.Integer)
                    {
                        return new SemanticExpression.Constant(0L, local.Type, local.Evidence);
                    }

                    var simplified = Simplify(localDef, demanded, depth + 1);
                    return !IsBitwisePackDefinition(simplified)
                        ? simplified
                        : expression;
                }
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] } selected:
                {
                    var yes = Simplify(whenTrue, demanded, depth + 1);
                    var no = Simplify(whenFalse, demanded, depth + 1);
                    return ReferenceEquals(yes, whenTrue) && ReferenceEquals(no, whenFalse)
                        ? selected
                        : selected with { Arguments = [condition, yes, no] };
                }
                default:
                    return expression;
            }
        }

        private SemanticExpression SimplifyMask(SemanticExpression.Binary masked, ulong demanded, int depth)
        {
            var (value, constant, valueOnLeft) = SemanticConstants.TryInt64(masked.Right, out var rightBits)
                ? (masked.Left, rightBits, true)
                : SemanticConstants.TryInt64(masked.Left, out var leftBits)
                    ? (masked.Right, leftBits, false)
                    : (null, 0L, false);
            if (value is null)
            {
                var left = Simplify(masked.Left, demanded, depth + 1);
                var right = Simplify(masked.Right, demanded, depth + 1);
                return ReferenceEquals(left, masked.Left) && ReferenceEquals(right, masked.Right)
                    ? masked
                    : masked with { Left = left, Right = right };
            }

            var bits = unchecked((ulong)constant);
            var inner = Simplify(value, demanded & bits, depth + 1);
            var cleared = ~bits;
            if ((cleared & demanded & ~KnownZero(inner, 0)) == 0
                && Width(inner.Type) is { } width and >= 8
                // 比这一层窄：C# 按窄类型算，用得到的位都要在它的宽度里；清掉的位全部已知为 0 时值不变，也可以。
                && (width >= (Width(masked.Type) ?? 64) || (demanded & ~Low(width)) == 0 || (cleared & ~KnownZero(inner, 0)) == 0))
            {
                return inner;
            }

            if (ReferenceEquals(inner, value))
            {
                return masked;
            }

            return valueOnLeft ? masked with { Left = inner } : masked with { Right = inner };
        }

        /// <summary>64 位寄存器视图上已知为 0 的位。</summary>
        private ulong KnownZero(SemanticExpression expression, int depth)
        {
            if (depth > MaximumDepth)
            {
                return 0;
            }

            switch (expression)
            {
                case SemanticExpression.Constant when SemanticConstants.TryInt64(expression, out var constant):
                    return ~unchecked((ulong)constant);
                case SemanticExpression.Binary { Operator: "&" } both:
                    return KnownZero(both.Left, depth + 1) | KnownZero(both.Right, depth + 1);
                case SemanticExpression.Binary { Operator: "|" or "^" } either:
                    return KnownZero(either.Left, depth + 1) & KnownZero(either.Right, depth + 1);
                case SemanticExpression.Binary { Operator: "<<" } shifted when ShiftAmount(shifted) is { } amount:
                    return (KnownZero(shifted.Left, depth + 1) << amount) | Low(amount);
                case SemanticExpression.Binary { Operator: ">>u" } shifted when ShiftAmount(shifted) is { } amount:
                    return (KnownZero(shifted.Left, depth + 1) >> amount) | ~(ulong.MaxValue >> amount);
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }:
                    return KnownZero(whenTrue, depth + 1) & KnownZero(whenFalse, depth + 1);
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [var destination, var source, _, _] } inserted
                    when InsertedField(inserted) is var (lsb, register, known, field):
                    return (KnownZero(destination, depth + 1) & ~field) | ((KnownZero(source, depth + 1) << lsb) & field) | (known ? ~Low(register) : 0);
                case SemanticExpression.Local local when Definitions?.TryGetValue(local.Id, out var definition) == true:
                {
                    var zero = IsUnsignedNarrow(local.Type, out var localWidth) ? ~Low(localWidth) : 0UL;
                    if (IsUnsignedNarrow(definition.Type, out var defined))
                    {
                        zero |= ~Low(defined);
                    }

                    if (definition is SemanticExpression.Binary { Operator: "&" or "|" or "^" or "<<" or ">>u" } or SemanticExpression.Constant or SemanticExpression.Unary)
                    {
                        zero |= KnownZero(definition, depth + 1);
                    }

                    return zero;
                }
                case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "uint_convert" or "truncate" or "int_convert", Operand: var inner } unary:
                {
                    var zero = IsUnsignedNarrow(unary.Type, out var unaryWidth) ? ~Low(unaryWidth) : 0UL;
                    if (Width(unary.Type) is { } toWidth && Width(inner.Type) is { } fromWidth && toWidth <= fromWidth)
                    {
                        zero |= KnownZero(inner, depth + 1) & Low(toWidth);
                    }
                    else if (unary.Operator is "zero_extend" or "uint_convert"
                        || (unary.Operator == "cast" && IsUnsignedNarrow(inner.Type, out _)))
                    {
                        zero |= KnownZero(inner, depth + 1);
                    }

                    return zero;
                }
                case SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call or SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Unary:
                    return IsUnsignedNarrow(expression.Type, out var width) ? ~Low(width) : 0;
                default:
                    return 0;
            }
        }

        private SemanticExpression? Unshifted(SemanticExpression left, SemanticExpression.Binary shift, int amount, ulong demanded)
        {
            var current = PeelForUnshift(left);
            if (current is not SemanticExpression.Binary { Operator: "<<" } pair
                || ShiftAmount(pair) != amount
                || WidthOf(shift) is not { } width
                || WidthOf(pair) != width
                || amount >= width
                || (demanded & ~Low(width - amount)) != 0)
            {
                return null;
            }

            var inner = pair.Left;
            while (inner is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "uint_convert" or "int_convert", Operand: var unwrapped }
                   && WidthOf(unwrapped) is { } uWidth
                   && uWidth <= width
                   && (demanded & ~Low(uWidth)) == 0)
            {
                inner = unwrapped;
            }

            return WidthOf(inner) is { } innerWidth && innerWidth <= width ? inner : null;
        }

        private int? WidthOf(SemanticExpression expr, int depth = 0)
        {
            if (depth > 6)
            {
                return null;
            }

            if (Width(expr.Type) is { } direct)
            {
                return direct;
            }

            return expr switch
            {
                SemanticExpression.Local local when Definitions?.TryGetValue(local.Id, out var def) == true => WidthOf(def, depth + 1),
                SemanticExpression.Binary { Operator: ">>" or ">>u" or "<<" or "&" or "|" or "^" } bin => WidthOf(bin.Left, depth + 1) ?? WidthOf(bin.Right, depth + 1),
                SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate", Operand: var op } => WidthOf(op, depth + 1),
                SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" } inserted when InsertedField(inserted) is { } field => field.Register,
                _ => null
            };
        }

        private SemanticExpression PeelForUnshift(SemanticExpression expr)
        {
            var current = expr;
            for (var step = 0; step < 6; step++)
            {
                if (current is SemanticExpression.Local local
                    && Definitions?.TryGetValue(local.Id, out var def) == true
                    && IsPure(def))
                {
                    current = def;
                    continue;
                }

                if (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert", Operand: var inner }
                    && Width(current.Type) is { } outerW
                    && Width(inner.Type) is { } innerW
                    && outerW == innerW)
                {
                    current = inner;
                    continue;
                }

                break;
            }

            return current;
        }

        private static bool IsBitwisePackDefinition(SemanticExpression expr)
        {
            var current = expr;
            while (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate", Operand: var inner })
            {
                current = inner;
            }

            return current is SemanticExpression.Binary { Operator: "&" or "|" or "^" or "<<" or ">>u" or ">>" }
                or SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi" };
        }

        private bool IsPure(SemanticExpression expr, int depth = 0)
        {
            if (depth > MaximumDepth)
            {
                return false;
            }

            switch (expr)
            {
                // 读取已求值局部本身无副作用（切忌递归展开它的定义——否则定义是 Call 时会误判为不纯）。
                case SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local:
                    return true;
                case SemanticExpression.Unary unary:
                    return IsPure(unary.Operand, depth + 1);
                case SemanticExpression.Binary binary:
                    return IsPure(binary.Left, depth + 1) && IsPure(binary.Right, depth + 1);
                case SemanticExpression.Field { Receiver: var recv }:
                    return recv is null || IsPure(recv, depth + 1);
                case SemanticExpression.Call { Receiver: var callRecv, Arguments.IsEmpty: true, Method.Name: "get_Length" or "get_Count" }:
                    return callRecv is null || IsPure(callRecv, depth + 1);
                case SemanticExpression.RuntimeIntrinsic { Name: "load.register_lane" or "load.compound_part" or "arm64.bfi", Arguments: var args }:
                    foreach (var arg in args)
                    {
                        if (!IsPure(arg, depth + 1))
                        {
                            return false;
                        }
                    }

                    return true;
                default:
                    return false;
            }
        }
    }

    private static int? ShiftAmount(SemanticExpression.Binary shift) =>
        SemanticConstants.TryInt64(shift.Right, out var amount) && amount is > 0 and < 64 ? (int)amount : null;

    /// <summary>
    /// bfi 的插入段：起始位、寄存器宽度、宽度是否由结果类型定下、段上的位。结果不是 32 / 64 位整数时宽度说不准：段在低 32 位里就按 32 算
    /// （W 和 X 两种指令在低 32 位上一样，只在低 32 位里折），段过了 32 位就是 X 寄存器的指令（同 <see cref="Arm64BitfieldSemantics"/>）。立即数读不出为空。
    /// </summary>
    private static (int Lsb, int Register, bool Known, ulong Field)? InsertedField(SemanticExpression.RuntimeIntrinsic inserted) =>
        inserted.Arguments is [_, _, var lsbArgument, var widthArgument]
        && SemanticConstants.TryInt64(lsbArgument, out var lsb)
        && SemanticConstants.TryInt64(widthArgument, out var bits)
        && lsb >= 0 && bits >= 1 && lsb + bits <= 64
            ? ((int)lsb,
                lsb + bits > 32 ? 64 : inserted.Type is TypeConstraint.Integer { Width: 64 } ? 64 : 32,
                lsb + bits > 32 || inserted.Type is TypeConstraint.Integer { Width: 32 or 64 },
                Low((int)bits) << (int)lsb)
            : null;

    private static ulong Low(int bits) => bits >= 64 ? ulong.MaxValue : (1UL << bits) - 1;

    /// <summary>值是几位的整数；不是普通整数（枚举、结构体、引用）为空。</summary>
    private static int? Width(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: var width } => width,
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: var name } } => name switch
            {
                "Byte" or "SByte" => 8,
                "Int16" or "UInt16" or "Char" => 16,
                "Int32" or "UInt32" => 32,
                "Int64" or "UInt64" => 64,
                _ => null
            },
            _ => null
        };

    private static bool IsUnsignedNarrow(TypeConstraint type, out int width)
    {
        switch (type)
        {
            case TypeConstraint.Integer { Width: < 64 and >= 8, Signedness: Signedness.Unsigned } integer:
                width = integer.Width;
                return true;
            case TypeConstraint.Integer { IsCharacter: true, Width: < 64 and >= 8 } character:
                width = character.Width;
                return true;
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Byte" } }:
                width = 8;
                return true;
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt16" or "Char" } }:
                width = 16;
                return true;
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "UInt32" } }:
                width = 32;
                return true;
            default:
                width = 0;
                return false;
        }
    }
}
