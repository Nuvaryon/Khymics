using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 守卫证明了等于常数的局部，在换类型的位置上写回那个常数。clang 的 GVN 会复用「已知等于常数」的寄存器：
/// TaskCenterManager.AnyTasksReady 的 <c>if (GetTaskItemState(t, i) == TaskState.ready) return true;</c>（ready 是 1）编成
/// <c>if (x0 == 1) return x0;</c>，反编译成 <c>return (taskState) != 0;</c>——返回的是 bool，源码写的是 <c>true</c>。
///
/// <c>if (x == C)</c> 的 then 臂里（<c>if (x != C)</c> 的 else 臂里）、从臂首到第一句可能改写 x 的语句之前，x == C 处处成立，
/// 任何一次读换成 C 都不改值；只换「把 x 当别的类型用」的读——返回值转换（方法返回类型与 x 的类型写法不同）、到别的类型的转换——
/// 那正是复用寄存器的痕迹，同类型的读保留源码的写法。x 只认普通局部（字段可能被调用改写）；可能改写 x 的语句：赋值目标、
/// 取址 / ref / out、lambda 里提到 x。
/// </summary>
public sealed class StructuredGuardConstantPass : IStructuredResugaringPass
{
    private static readonly HashSet<string> Conversions =
        new(StringComparer.Ordinal) { "cast", "zero_extend", "sign_extend", "truncate", "int_convert", "uint_convert" };

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var aliased = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, aliased, new HashSet<int>());
        return new Rewriter(context.Semantic.ReturnType, aliased).Block(body);
    }

    private sealed class Rewriter(TypeConstraint returns, IReadOnlySet<int> aliased)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block) =>
            block with { Statements = [.. block.Statements.Select(Statement)] };

        private StructuredStatement Statement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.If conditional => Guarded(conditional with
                {
                    Then = Block(conditional.Then),
                    Else = conditional.Else is { } otherwise ? Block(otherwise) : null
                }),
                StructuredStatement.Block block => Block(block),
                _ => StructuredRewrite.MapBlocks(statement, Block)
            };

        private StructuredStatement.If Guarded(StructuredStatement.If conditional)
        {
            if (Equality(conditional.Condition) is not { } fact || aliased.Contains(fact.Local.Id))
            {
                return conditional;
            }

            return fact.Holds
                ? conditional with { Then = Substitute(conditional.Then, fact.Local, fact.Value) }
                : conditional.Else is { } otherwise
                    ? conditional with { Else = Substitute(otherwise, fact.Local, fact.Value) }
                    : conditional;
        }

        /// <summary><c>x == C</c> / <c>C == x</c>（then 臂成立）、<c>x != C</c>（else 臂成立）；x 是普通局部、C 是整数常数。</summary>
        private static (SemanticExpression.Local Local, SemanticExpression.Constant Value, bool Holds)? Equality(SemanticExpression condition) =>
            condition switch
            {
                SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Local local, Right: SemanticExpression.Constant { Value: not (float or double or string or null or bool) } constant } binary =>
                    (local, constant, binary.Operator == "=="),
                SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Constant { Value: not (float or double or string or null or bool) } constant, Right: SemanticExpression.Local local } binary =>
                    (local, constant, binary.Operator == "=="),
                _ => null
            };

        /// <summary>从臂首往下，直到第一句可能改写 x 的语句（它本身不动）。</summary>
        private StructuredStatement.Block Substitute(StructuredStatement.Block block, SemanticExpression.Local local, SemanticExpression.Constant value)
        {
            var statements = block.Statements.ToList();
            for (var index = 0; index < statements.Count; index++)
            {
                if (MayWrite(statements[index], local.Id))
                {
                    // `if (x == null) x = new T[x];`：右边还是写之前的 x。
                    if (statements[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local written, Value: var assigned } assign } semantic
                        && written.Id == local.Id
                        && !StructuredLocalWrites.Writes(assigned, local.Id)
                        && !StructuredLabels.ContainsJumpOrLabel(statements[index]))
                    {
                        statements[index] = semantic with { Statement = assign with { Value = SemanticExpressionMap.MapReads(assigned, expression => Replace(expression, local, value)) } };
                    }

                    break;
                }

                statements[index] = StructuredExpressionMap.MapReads(
                    StructuredStatementFactory.Block([statements[index]]),
                    expression => Replace(expression, local, value)).Statements[0];
            }

            return block with { Statements = [.. statements] };
        }

        private SemanticExpression Replace(SemanticExpression expression, SemanticExpression.Local local, SemanticExpression.Constant value)
        {
            // 数组各维的长度不可能是引用：clang 复用已知为 0 的寄存器（`if (x == null) x = new T[x]`）。
            SemanticExpression Length(SemanticExpression length) =>
                length is SemanticExpression.Local read && read.Id == local.Id && read.Type is not TypeConstraint.Integer
                    ? new SemanticExpression.Constant(SemanticConstants.TryInt64(value, out var known) ? known : 0L, new TypeConstraint.Integer(32, Signedness.Signed, value.Evidence), value.Evidence)
                    : length;

            return expression switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Local read] } intrinsic
                    when read.Id == local.Id && !Same(returns, read.Type) =>
                    intrinsic with { Arguments = [value] },
                SemanticExpression.Unary { Operand: SemanticExpression.Local read } unary
                    when read.Id == local.Id && Conversions.Contains(unary.Operator) && !Same(unary.Type, read.Type)
                         && NormalizeConstantForType(value, read.Type) is { } normalized =>
                    unary with { Operand = normalized },
                SemanticExpression.NewArray array when array.Lengths.Any(length => !ReferenceEquals(Length(length), length)) =>
                    array with
                    {
                        Length = Length(array.Length),
                        ExtraLengths = array.ExtraLengths.IsDefaultOrEmpty ? array.ExtraLengths : [.. array.ExtraLengths.Select(Length)]
                    },
                _ => expression
            };
        }

        private static bool Same(TypeConstraint left, TypeConstraint right) =>
            CSharpTypeRenderer.RenderName(left) == CSharpTypeRenderer.RenderName(right);

        private static SemanticExpression.Constant? NormalizeConstantForType(SemanticExpression.Constant value, TypeConstraint targetType)
        {
            if (targetType is not TypeConstraint.Integer { Width: var width, Signedness: var signed, IsCharacter: var isChar })
            {
                return value;
            }

            if (!SemanticConstants.TryInt64(value, out var raw))
            {
                return null;
            }

            if (width == 1)
            {
                return value with { Value = raw != 0, Type = targetType };
            }

            if (isChar || signed == Signedness.Unsigned)
            {
                var masked = width >= 64 ? unchecked((ulong)raw) : unchecked((ulong)raw) & ((1UL << width) - 1);
                object typed = width switch
                {
                    8 => (byte)masked,
                    16 when isChar => (char)masked,
                    16 => (ushort)masked,
                    32 => (uint)masked,
                    _ => masked
                };
                return value with { Value = typed, Type = targetType };
            }

            if (signed == Signedness.Signed)
            {
                var shift = 64 - width;
                var signExtended = width >= 64 ? raw : (raw << shift) >> shift;
                return value with { Value = signExtended, Type = targetType };
            }

            return value;
        }

        private static bool MayWrite(StructuredStatement statement, int id) =>
            StructuredLocalWrites.Writes(statement, id)
            || StructuredLabels.ContainsJumpOrLabel(statement)
            || StructuredExpressionWalk.All(statement)
                .OfType<SemanticExpression.Lambda>()
                .Any(lambda => SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Any(read => read.Id == id));
    }
}
