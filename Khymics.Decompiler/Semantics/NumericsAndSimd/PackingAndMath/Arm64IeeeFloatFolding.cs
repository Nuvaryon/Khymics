using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using static Khymics.Decompiler.Semantics.JointSolver.UnifiedMemoryFacts;

namespace Khymics.Decompiler.Semantics;

public sealed record Arm64IeeeFloatFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 ARM64 的 IEEE 标量 / SIMD 浮点指令收成 <c>MathF</c> / <c>Mathf</c>。
///
/// <c>fmaxnm</c>/<c>fmax</c> 是 <c>Max</c>，<c>fminnm</c>/<c>fmin</c> 是 <c>Min</c>，
/// <c>fabs</c> 是 <c>Abs</c>，<c>fabd</c> 是 <c>Abs(a - b)</c>，<c>fnmul</c> 是 <c>-(a * b)</c>。
/// 向量上的 <c>Mathf.Min/Max/Clamp</c> 经常是 <c>fcmgt</c> 加 <c>bif</c>/<c>bsl</c>/<c>bit</c>
/// （AAPCS64 NEON，2020–6000 同一套），不是某个脚本的算法。
/// <c>fsqrt</c> 由 <see cref="Vector3MagnitudeFolding"/> 优先识别 <c>magnitude</c>，普通标量在这里收成 <c>Sqrt</c>。
/// </summary>
public static class Arm64IeeeFloatFolding
{
    private readonly record struct MathTypes(TypeKey MathF, TypeKey Math, TypeKey Mathf);

    public static Arm64IeeeFloatFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method);
        var unityAssembly = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(e => e is SemanticExpression.Call { Method.DeclaringType.Assembly: "UnityEngine.dll" }
                or SemanticExpression.Field { Key.DeclaringType.Assembly: "UnityEngine.dll" })
            ? "UnityEngine.dll"
            : "UnityEngine.CoreModule.dll";
        var mathTypes = new MathTypes(
            new TypeKey(coreLib, "System", "MathF"),
            new TypeKey(coreLib, "System", "Math"),
            new TypeKey(unityAssembly, "UnityEngine", "Mathf"));
        return ApplyCore(method, mathTypes);
    }

    private static Arm64IeeeFloatFoldingResult ApplyCore(SemanticMethod method, MathTypes mathTypes)
    {
        var definitions = SemanticDefinitions.CollectSeeingThroughCopies(method);
        var components = CollectComponentLocals(method);
        // 掩码 / 被夹值按定义认出来以后会拼进结果；定义里读的内存在两点之间被写过就不是同一个值。
        var stability = new SemanticValueStability(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            // 同一 SSA 名后面还会再赋一次时，全局定义表会把它丢掉。
            // 块内先写后用的那次赋值仍然是这条比较的到达定义。
            var visible = new Dictionary<int, SemanticExpression>(definitions);
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], stability.DefinitionsAt(visible, block.Id, index), components, mathTypes, ref folded);
                if (next is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assigned)
                {
                    // 只赋值一次的局部：改写之后的样子别的块也要看见（`.2s` 上的 Min 在前一块，按位与掩码在后一块）。
                    if (definitions.ContainsKey(local.Id) && !MentionsLocal(assigned.Value, local.Id))
                    {
                        definitions[local.Id] = assigned.Value;
                    }

                    // `i = i + 1` 不能记成定义，否则后面的使用会把递推再展开一层。
                    if (MentionsLocal(assigned.Value, local.Id))
                    {
                        visible.Remove(local.Id);
                    }
                    else
                    {
                        visible[local.Id] = assigned.Value;
                    }
                }

                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new Arm64IeeeFloatFoldingResult(method, 0)
            : new Arm64IeeeFloatFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> components,
        MathTypes mathTypes,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, definitions, components, mathTypes, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, components, mathTypes, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, components, mathTypes, ref folded) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, definitions, components, mathTypes, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, definitions, components, mathTypes, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, components, mathTypes, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> components,
        MathTypes mathTypes,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, components, mathTypes, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> components,
        MathTypes mathTypes,
        ref int folded)
    {
        var rewritten = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, components, mathTypes, ref folded),
                Right = Rewrite(binary.Right, definitions, components, mathTypes, ref folded)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, components, mathTypes, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, components, mathTypes, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(intrinsic.Arguments, definitions, components, mathTypes, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, definitions, components, mathTypes, ref folded) },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, components, mathTypes, ref folded)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, components, mathTypes, ref folded),
                Index = Rewrite(element.Index, definitions, components, mathTypes, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, components, mathTypes, ref folded) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(created.Arguments, definitions, components, mathTypes, ref folded)
            },
            // 各维长度、初始化器元素里同样会有逐 lane 的选择（多维数组的两维被并成一条向量算：jigsaw-puzzle JigsawPuzzle.SetPieces）。
            SemanticExpression.NewArray array => array with
            {
                Length = Rewrite(array.Length, definitions, components, mathTypes, ref folded),
                ExtraLengths = array.ExtraLengths.IsDefaultOrEmpty ? array.ExtraLengths : Rewrite(array.ExtraLengths, definitions, components, mathTypes, ref folded),
                Elements = array.Elements.IsDefaultOrEmpty ? array.Elements : Rewrite(array.Elements, definitions, components, mathTypes, ref folded)
            },
            _ => expression
        };

        // 读一个局部不是这些形状发生的地方：匹配器顺着定义把局部解引用成 select / 位选择，在这里认就把定义那份
        // 在每个使用点抄一遍（RopeVisual.EnsureMeshCapacity 的一次 csel 成了十几份 Math.Max(3, radialSides)）。
        if (rewritten is SemanticExpression.Local
            || TryIeee(rewritten, definitions, components, mathTypes) is not { } mapped)
        {
            return rewritten;
        }

        folded++;
        return mapped;
    }

    private static SemanticExpression? TryIeee(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> components,
        MathTypes mathTypes)
    {
        if (TryHalfSum(expression, definitions) is { } halved)
        {
            return halved;
        }

        if (TryPairLaneNonPositive(expression, definitions, components) is { } pair)
        {
            return pair;
        }

        if (TryMaskBitTest(expression, definitions) is { } truth)
        {
            return truth;
        }

        if (TryFloatToIntSentinel(expression, definitions) is { } converted)
        {
            return converted;
        }

        if (TrySimdBound(expression, definitions, mathTypes) is { } bound)
        {
            return bound;
        }

        if (TryMaskedValue(expression, definitions, mathTypes) is { } masked)
        {
            return masked;
        }

        if (TryInfFlush(expression, definitions) is { } flushed)
        {
            return flushed;
        }

        if (TryBitmaskSelect(expression, definitions) is { } bitmaskSelected)
        {
            return bitmaskSelected;
        }

        if (TryScalarSelect(expression, definitions) is { } selected)
        {
            return selected;
        }

        if (expression is SemanticExpression.Call leftover
            && leftover.Arguments.Length >= 1
            && IsExp2(leftover.DisplayName)
            && IsLibmOwner(leftover))
        {
            return Pow2(leftover.DisplayName, leftover.Arguments[0], leftover.Type, leftover.Evidence, mathTypes);
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return null;
        }

        if (IsExp2(intrinsic.Name) && intrinsic.Arguments.Length >= 1)
        {
            return Pow2(intrinsic.Name, intrinsic.Arguments[0], intrinsic.Type, intrinsic.Evidence, mathTypes);
        }

        if (intrinsic.Name == "arm64.fabd" && intrinsic.Arguments.Length >= 2)
        {
            return Abs(
                new SemanticExpression.Binary(
                    "-f",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    FloatType(intrinsic),
                    intrinsic.Evidence),
                intrinsic,
                mathTypes);
        }

        // fnmul d, n, m 就是 -(n * m)。C# 的 `-t * (t - 2)` 会编成这条。
        if (intrinsic.Name == "arm64.fnmul" && intrinsic.Arguments.Length >= 2)
        {
            var type = FloatType(intrinsic);
            return new SemanticExpression.Unary(
                "-",
                new SemanticExpression.Binary(
                    "*f",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    type,
                    intrinsic.Evidence),
                type,
                intrinsic.Evidence);
        }

        if (TryIntegerMinMax(intrinsic, mathTypes) is { } integerBound)
        {
            return integerBound;
        }

        if (!TryMathName(intrinsic, out var method, out var arity)
            || intrinsic.Arguments.Length < arity)
        {
            return null;
        }

        var width = FloatType(intrinsic);
        SemanticExpression[] operands = [.. intrinsic.Arguments.Take(arity)];
        // 操作数是 FP 寄存器：形参就是同宽浮点。后面按位置定型的趟（位串常量 / 位串局部）靠它认出浮点位置。
        return new SemanticExpression.Call(
            new MethodKey(MathOf(width, mathTypes, operands), method),
            method,
            null,
            [.. operands],
            CallDispatch.Direct,
            width,
            intrinsic.Evidence,
            [.. Enumerable.Repeat(width, arity)]);
    }

    /// <summary>
    /// 双精度运算（ARM ARM：标量 <c>fmaxnm d0, d1, d2</c> 的宽度就是寄存器宽度）对应 <c>Math</c> 的 double 重载，
    /// 写成 <c>MathF.Max(double, double)</c> 编不过（CS1503），Unity 方法里还会被换成 <c>Mathf</c>。只在结果与每个操作数都是 64 位浮点时这么写：
    /// 向量 lane 上认出来的界常带一个按 64 位定型的常数（<c>movi</c> / <c>fmov d</c> 的位型），另一侧是 float，那是 <c>Mathf</c>。
    /// </summary>
    private static TypeKey MathOf(TypeConstraint type, MathTypes mathTypes, params SemanticExpression[] operands) =>
        type is TypeConstraint.Float { Width: 64 } && operands.All(operand => operand.Type is TypeConstraint.Float { Width: 64 })
            ? mathTypes.Math
            : mathTypes.MathF;

    private static bool IsExp2(string name) =>
        name is "call.exp2" or "call.exp2f" or "exp2" or "exp2f" or "arm64.exp2" or "Exp2";

    /// <summary>
    /// libm <c>exp2[f]</c> 就是 <c>2^x</c>。Unity 源码写 <c>Mathf.Pow(2f, x)</c>，
    /// 没有 <c>Exp2</c>。多出来的实参是 AAPCS64 没被吃掉的寄存器，不是用户参数。
    /// </summary>
    private static SemanticExpression Pow2(
        string callName,
        SemanticExpression power,
        TypeConstraint? declared,
        EvidenceSet evidence,
        MathTypes mathTypes)
    {
        var forceSingle = callName.EndsWith("exp2f", StringComparison.Ordinal);
        var type = forceSingle
            ? new TypeConstraint.Float(32, evidence)
            : FloatType(declared, power, evidence);
        var isDouble = type is TypeConstraint.Float { Width: 64 };
        return new SemanticExpression.Call(
            new MethodKey(isDouble ? mathTypes.Math : mathTypes.MathF, "Pow"),
            "Pow",
            null,
            [
                new SemanticExpression.Constant(isDouble ? (object)2.0 : 2f, type, evidence),
                power
            ],
            CallDispatch.Direct,
            type,
            evidence);
    }

    private static SemanticExpression.Call Abs(
        SemanticExpression operand,
        SemanticExpression.RuntimeIntrinsic intrinsic,
        MathTypes mathTypes) =>
        new(
            new MethodKey(MathOf(FloatType(intrinsic), mathTypes, [.. intrinsic.Arguments]), "Abs"),
            "Abs",
            null,
            [operand],
            CallDispatch.Direct,
            FloatType(intrinsic),
            intrinsic.Evidence);

    private static TypeConstraint FloatType(
        TypeConstraint? declared,
        SemanticExpression power,
        EvidenceSet evidence)
    {
        if (power.Type is TypeConstraint.Float { Width: <= 32 })
        {
            return new TypeConstraint.Float(32, evidence);
        }

        if (declared is TypeConstraint.Float { Width: <= 64 } existing)
        {
            return new TypeConstraint.Float(existing.Width, evidence);
        }

        return new TypeConstraint.Float(32, evidence);
    }

    private static TypeConstraint FloatType(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        params SemanticExpression[] operands)
    {
        var sources = operands.Length > 0 ? operands : [.. intrinsic.Arguments];
        var widths = sources
            .Select(item => item.Type)
            .OfType<TypeConstraint.Float>()
            .Select(item => item.Width)
            .ToArray();
        var width = widths.Length > 0 && widths.All(item => item <= 32)
            ? 32
            : widths.Any(item => item == 64) && widths.All(item => item is 32 or 64)
                ? 64
                : intrinsic.Type is TypeConstraint.Float { Width: <= 64 } existing
                    ? existing.Width
                    : 32;
        return new TypeConstraint.Float(width, intrinsic.Evidence);
    }

    /// <summary>
    /// <c>smax</c>/<c>smin</c>/<c>umax</c>/<c>umin</c> 是标量整数的最大/最小。
    /// 宽寄存器上的逐 lane 比较不是 <c>Math.Max(int, int)</c>，留着。
    /// </summary>
    private static SemanticExpression? TryIntegerMinMax(SemanticExpression.RuntimeIntrinsic intrinsic, MathTypes mathTypes)
    {
        var method = intrinsic.Name switch
        {
            "arm64.smax" or "arm64.umax" => "Max",
            "arm64.smin" or "arm64.umin" => "Min",
            _ => null
        };
        if (method is null
            || intrinsic.Arguments.Length < 2)
        {
            return null;
        }

        var leftArg = PeelCastOperand(intrinsic.Arguments[0]);
        var rightArg = PeelCastOperand(intrinsic.Arguments[1]);
        if (!IsScalarIntegerOrZeroFloat(leftArg)
            || !IsScalarIntegerOrZeroFloat(rightArg)
            || (!IsScalarInteger(leftArg) && !IsScalarInteger(rightArg)))
        {
            return null;
        }

        var isUnsigned = intrinsic.Name is "arm64.umax" or "arm64.umin";
        var type = IntegerType(leftArg, rightArg, intrinsic);
        if (isUnsigned && type is TypeConstraint.Integer intType && intType.Signedness != Signedness.Unsigned)
        {
            type = intType with { Signedness = Signedness.Unsigned };
        }

        SemanticExpression CastIfNeeded(SemanticExpression arg)
        {
            var fitted = FitInteger(arg, type);
            return isUnsigned
                && fitted is not SemanticExpression.Constant
                && fitted.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                ? new SemanticExpression.Unary("cast", fitted, type, arg.Evidence)
                : fitted;
        }

        return new SemanticExpression.Call(
            new MethodKey(mathTypes.Math, method),
            method,
            null,
            [
                CastIfNeeded(leftArg),
                CastIfNeeded(rightArg)
            ],
            CallDispatch.Direct,
            type,
            intrinsic.Evidence);
    }

    private static SemanticExpression PeelCastOperand(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "bit_cast" or "cast", Operand: var inner }
            && (IsScalarIntegerOrZeroFloat(inner) || IsScalarInteger(inner))
                ? inner
                : expression;

    /// <summary>
    /// <c>smax w, #1</c> 的立即数经常是 64 位；<c>movi v0, #0</c> 的全零常量在早期被定成 <c>0f</c> / <c>0d</c>。
    /// 按结果整数宽度收回来，否则 <c>Math.Max</c> 会选到 float 重载或因类型不匹配留成残留。
    /// 保留 IEEE-754 `-0.0`（符号位为 1）不被当作全零整数。
    /// </summary>
    private static SemanticExpression FitInteger(SemanticExpression value, TypeConstraint type)
    {
        if (IsPositiveZeroFloat(value)
            && value is SemanticExpression.Constant zeroFloat
            && type is TypeConstraint.Integer integerType)
        {
            object zeroValue = (integerType.Width, integerType.Signedness) switch
            {
                (<= 32, Signedness.Unsigned) => 0u,
                (<= 32, _) => 0,
                (_, Signedness.Unsigned) => 0UL,
                _ => 0L
            };
            return zeroFloat with
            {
                Value = zeroValue,
                Type = type
            };
        }

        if (type is not TypeConstraint.Integer targetInteger
            || value is not SemanticExpression.Constant constant
            || !SemanticConstants.TryInt64(constant, out var number))
        {
            return value;
        }

        if (targetInteger.Signedness == Signedness.Unsigned)
        {
            if (targetInteger.Width <= 32)
            {
                if (number is >= int.MinValue and <= uint.MaxValue)
                {
                    return constant with
                    {
                        Value = unchecked((uint)number),
                        Type = type
                    };
                }

                return value;
            }

            return constant with
            {
                Value = unchecked((ulong)number),
                Type = type
            };
        }

        if (targetInteger.Width <= 32 && number is >= int.MinValue and <= int.MaxValue)
        {
            return constant with
            {
                Value = (int)number,
                Type = type
            };
        }

        return value;
    }

    private static bool IsPositiveZeroFloat(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: float f } && BitConverter.SingleToInt32Bits(f) == 0
        || expression is SemanticExpression.Constant { Value: double d } && BitConverter.DoubleToInt64Bits(d) == 0;

    private static bool IsScalarIntegerOrZeroFloat(SemanticExpression expression) =>
        IsScalarInteger(expression) || IsPositiveZeroFloat(expression);

    private static bool IsScalarInteger(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer
        || expression is SemanticExpression.Constant
        {
            Value: byte or sbyte or short or ushort or int or uint or long or ulong
        };

    private static TypeConstraint IntegerType(
        SemanticExpression left,
        SemanticExpression right,
        SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (NarrowInteger(left, right) is { } narrow)
        {
            return narrow;
        }

        if (intrinsic.Type is TypeConstraint.Integer existing)
        {
            return existing;
        }

        if (left.Type is TypeConstraint.Integer leftInteger
            && right.Type is TypeConstraint.Integer rightInteger)
        {
            return leftInteger.Width >= rightInteger.Width ? leftInteger : rightInteger;
        }

        if (left.Type is TypeConstraint.Integer || right.Type is TypeConstraint.Integer)
        {
            return left.Type is TypeConstraint.Integer ? left.Type : right.Type;
        }

        return new TypeConstraint.Integer(32, Signedness.Signed, intrinsic.Evidence);
    }

    /// <summary>
    /// 一边已经是 32 位整数、另一边是塞得进 int 的立即数时，按 int 收。
    /// 否则 <c>#1</c> 停在 x 寄存器里，<c>Math.Max</c> 会选 long 重载。
    /// </summary>
    private static TypeConstraint? NarrowInteger(SemanticExpression left, SemanticExpression right)
    {
        if (left.Type is TypeConstraint.Integer { Width: <= 32 } narrow
            && FitsInt(right))
        {
            return narrow;
        }

        if (right.Type is TypeConstraint.Integer { Width: <= 32 } other
            && FitsInt(left))
        {
            return other;
        }

        return null;
    }

    private static bool FitsInt(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant
        && SemanticConstants.TryInt64(constant, out var number)
        && number is >= int.MinValue and <= int.MaxValue;

    /// <summary>
    /// <c>sign_extend(x)</c>（x 是 32 位及更窄的整数）在结果按 32 位算时就是 x；<paramref name="type"/> 为空时只看穿扩展、用来量宽度。
    /// </summary>
    private static SemanticExpression Unextended(SemanticExpression value, TypeConstraint? type) =>
        value is SemanticExpression.Unary
        {
            Operator: "sign_extend",
            Operand: { Type: TypeConstraint.Integer { Width: > 1 and <= 32 } } operand
        }
        && type is null or TypeConstraint.Integer { Width: <= 32 }
            ? operand
            : value;

    private static bool TryMathName(SemanticExpression.RuntimeIntrinsic intrinsic, out string method, out int arity)
    {
        switch (intrinsic.Name)
        {
            case "arm64.fmaxnm" or "arm64.fmax":
                method = "Max";
                arity = 2;
                return true;
            case "arm64.fminnm" or "arm64.fmin":
                method = "Min";
                arity = 2;
                return true;
            case "arm64.fabs":
                method = "Abs";
                arity = 1;
                return true;
            case "arm64.fsqrt" when intrinsic.Type is TypeConstraint.Float { Width: 32 or 64 } result
                && intrinsic.Arguments is [{ Type: TypeConstraint.Float source }]
                && result.Width == source.Width
                && !VectorFormatEvidence.IsPackedSqrt(intrinsic):
                method = "Sqrt";
                arity = 1;
                return true;
            default:
                method = "";
                arity = 0;
                return false;
        }
    }

    /// <summary>
    /// NEON <c>fcmgt</c> + <c>bif</c>/<c>bit</c>/<c>bsl</c> 就是逐 lane 的
    /// <c>Min</c>/<c>Max</c>/<c>Clamp</c>。目的寄存器旧值若在升层被丢掉，
    /// 用比较的另一侧补回——那正是被丢掉的那个界。
    /// </summary>
    private static SemanticExpression? TrySimdBound(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MathTypes mathTypes)
    {
        if (TrySelect(expression, definitions, out var mask, out var whenTrue, out var whenFalse)
            && TryBoundSelect(mask, whenTrue, whenFalse, definitions, mathTypes, out var mapped))
        {
            return mapped;
        }

        // 2 参 `arm64.bsl(arg0, Min(val, bound))` 缺少比较掩码验证时绝不能盲折成 Clamp。
        return null;
    }

    /// <summary>
    /// 不是 Min/Max/Clamp、也不是 Inf 冲洗等任何专门形状的选择仍然是选择：掩码来自标量比较，两臂类型相同，
    /// 就写成 condition ? whenTrue : whenFalse。向量掩码和两臂类型对不上的留下。
    /// 这是兜底，排在所有专门识别之后：排在前面会把 <c>bit(x, 0x80000000, fcmeq(x, +Inf))</c> 先收成
    /// <c>x == +Inf ? 0x80000000 : x</c>，Inf 冲洗就再也认不出（源码里只有 x）。
    /// </summary>
    private static SemanticExpression? TryScalarSelect(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (TrySelect(expression, definitions, out var mask, out var whenTrue, out var whenFalse)
            && TryCompare(mask, definitions, out var compareLeft, out var compareOp, out var compareRight)
            && IsScalar(compareLeft)
            && IsScalar(compareRight)
            && SameArm(FloatBits(whenTrue, whenFalse), FloatBits(whenFalse, whenTrue), definitions))
        {
            var evidence = expression.Evidence;
            var condition = new SemanticExpression.Binary(
                compareOp,
                FloatBits(compareLeft, compareRight),
                FloatBits(compareRight, compareLeft),
                new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                evidence);
            var trueValue = FloatBits(whenTrue, whenFalse);
            var armType = trueValue.Type is TypeConstraint.Unknown ? expression.Type : trueValue.Type;
            return new SemanticExpression.RuntimeIntrinsic(
                "cselect",
                [condition, trueValue, FloatBits(whenFalse, whenTrue)],
                armType,
                evidence);
        }

        // 位选择（bsl / bit / bif）的掩码不是一次比较，而是比较掩码的组合或由布尔生成的全 1 / 全 0：真值能说出来时一样是择一
        // （g2 Slingshot.Update：`csetm w8, ne` 再 `dup` 成每条 lane，`bsl` 在 TryGetValue 拿到的颜色与 0 之间选）。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: var selectName } && IsBitSelect(selectName)
            && TrySelect(expression, definitions, out var selector, out var setArm, out var clearArm)
            && MaskTruth(selector, definitions, new TypeConstraint.Integer(1, Signedness.Unsigned, expression.Evidence), 0) is { } truth
            && SameArm(setArm, clearArm, definitions))
        {
            var armType = setArm.Type is TypeConstraint.Unknown ? expression.Type : setArm.Type;
            return new SemanticExpression.RuntimeIntrinsic(
                "cselect",
                [truth, setArm, clearArm],
                armType,
                expression.Evidence);
        }

        return null;
    }

    private static bool IsScalar(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum
        || expression is SemanticExpression.Constant { Value: float or double or int or long or uint or ulong };

    /// <summary>经通用寄存器搬进来的浮点常量（<c>mov w8, #0xcccd; movk …; dup v3.2s, w8</c>）还是整数位型：同一次比较 / 选择的另一边是 float 时，它就是这个 float。</summary>
    private static SemanticExpression FloatBits(SemanticExpression value, SemanticExpression other) =>
        value is SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: 32 } } bits
        && other.Type is TypeConstraint.Float { Width: 32 } single
        && SemanticConstants.TryInt64(bits, out var word)
            ? new SemanticExpression.Constant(BitConverter.UInt32BitsToSingle(unchecked((uint)word)), single, bits.Evidence)
            : value;

    private static bool SameArm(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var a = SemanticDefinitions.Deref(left, definitions);
        var b = SemanticDefinitions.Deref(right, definitions);
        return (a.Type, b.Type) switch
        {
            (TypeConstraint.Float, TypeConstraint.Float) => true,
            (TypeConstraint.Integer, TypeConstraint.Integer) => true,
            (TypeConstraint.ManagedValue { Type: { } leftType }, TypeConstraint.ManagedValue { Type: { } rightType }) =>
                TypeKey.SameDefinition(leftType, rightType),
            _ => false
        };
    }

    private static bool TryBoundSelect(
        SemanticExpression mask,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MathTypes mathTypes,
        out SemanticExpression mapped)
    {
        mapped = null!;
        if (!TryCompare(mask, definitions, out var left, out var op, out var right))
        {
            return false;
        }

        // 另一臂按分量读一颗前面构造的向量（`v1 = new Vector3(Min(a, h), Min(b, h), 0)` 再 `bsl(m, l, v1.x)`）：看的是那个分量。
        var trueArm = DerefComponent(whenTrue, definitions);
        var falseArm = DerefComponent(whenFalse, definitions);
        if (TryMinMaxCall(trueArm, out var nested, out var nestedValue, out var nestedBound)
            || TryMinMaxCall(falseArm, out nested, out nestedValue, out nestedBound))
        {
            var other = Same(trueArm, nestedValue, definitions) || IsMinMaxCall(trueArm)
                ? whenFalse
                : whenTrue;
            // 只有按大小比出来的掩码才是在两个界之间选：判等（`fcmeq(x * 1.5f, +Inf)`）是 IL2CPP 浮点 → 整数转换的 +Inf 哨兵，
            // 两臂恰好是 Max(t, 200) 和常数池里的同一个 200 也不是 Clamp（DOTween TweenManager.IncreaseCapacities 曾写成
            // `Mathf.Clamp(num, 200, 2.8E-43f)`：整数 200 的位按 float 读，静默错码）。
            // 必须同时验证比较的另一侧确实匹配 other（界），防止 `(x > 0f) ? Min(x, 10f) : -1f` 错折成 `Clamp(x, -1f, 10f)`。
            if ((IsGreater(op) || IsLess(op))
                && ((Same(nestedValue, left, definitions) && Same(other, right, definitions))
                    || (Same(nestedValue, right, definitions) && Same(other, left, definitions))))
            {
                var (low, high) = nested == "Min"
                    ? (other, nestedBound)
                    : (nestedBound, other);
                mapped = Clamp(nestedValue, low, high, mask, mathTypes);
                return true;
            }
        }

        if (!IsGreater(op) && !IsLess(op))
        {
            return false;
        }

        SemanticExpression value;
        SemanticExpression bound;
        var takeBoundWhenTrue = false;
        if (Same(whenTrue, right, definitions) && Same(whenFalse, left, definitions))
        {
            value = left;
            bound = right;
            takeBoundWhenTrue = true;
        }
        else if (Same(whenTrue, left, definitions) && Same(whenFalse, right, definitions))
        {
            // csel Rd, a, b, gt 在 cmp a, b 之后是 Max；lt 是 Min。
            // 和「真臂是右操作数」那一支相反，不能再把 takeBound 标成真。
            value = right;
            bound = left;
        }
        else if (Same(whenFalse, right, definitions) && Same(whenTrue, left, definitions))
        {
            value = left;
            bound = right;
        }
        else if (Same(whenFalse, left, definitions) && Same(whenTrue, right, definitions))
        {
            value = right;
            bound = left;
        }
        else
        {
            return false;
        }

        // 上面每一支都是真臂为界、假臂为被限的值。实参按真臂在前排：Min(a, b) = a < b ? a : b 比较不成立（含 NaN）时取 b，
        // 与选择取假臂逐位相同；反过来排，NaN 时就取成了界（ImageSliceWithUV 的 `if (pos.x < min.x) min.x = pos.x;`
        // 写成 Mathf.Min(minX, x)）。被限的值是第几个记在调用上，夹取的合成按它认（见 TryMinMaxCall）。
        // 整数没有 NaN，两种次序逐位相同：照比较本身的操作数次序写（`cmp w0, #6` → `Math.Min(retryAttempt, 6)`、`cmp w8, #1` →
        // `Math.Max(num2 / 4, 1)`）。上面按真假臂分的「被限的值」只是位置上的角色，可能正好是那个常量。
        var chooseBoundWhenBelow = IsLess(op) == takeBoundWhenTrue;
        var integral = !IsFloating(value, definitions) && !IsFloating(bound, definitions);
        mapped = integral
            ? MathCall(chooseBoundWhenBelow ? "Max" : "Min", left, right, mask, mathTypes) with { LimitedArgument = ReferenceEquals(value, left) ? 0 : 1 }
            : MathCall(chooseBoundWhenBelow ? "Max" : "Min", bound, value, mask, mathTypes) with { LimitedArgument = 1 };
        return true;
    }

    private static bool IsFloating(SemanticExpression value, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        value.Type is TypeConstraint.Float
        || SemanticDefinitions.Deref(value, definitions).Type is TypeConstraint.Float
        || value is SemanticExpression.Constant { Value: float or double };

    private static bool TrySelect(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression mask,
        out SemanticExpression whenTrue,
        out SemanticExpression whenFalse)
    {
        mask = whenTrue = whenFalse = null!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments.Length: 3
            } select)
        {
            mask = select.Arguments[0];
            whenTrue = select.Arguments[1];
            whenFalse = select.Arguments[2];
            return true;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !IsBitSelect(intrinsic.Name)
            || intrinsic.Arguments.Length is < 2 or > 3)
        {
            return false;
        }

        if (intrinsic.Arguments.Length == 3)
        {
            return TryThreeArgSelect(intrinsic, out mask, out whenTrue, out whenFalse);
        }

        return TryTwoArgSelect(intrinsic, definitions, out mask, out whenTrue, out whenFalse);
    }

    private static bool TryThreeArgSelect(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        out SemanticExpression mask,
        out SemanticExpression whenTrue,
        out SemanticExpression whenFalse)
    {
        var dest = intrinsic.Arguments[0];
        var first = intrinsic.Arguments[1];
        var second = intrinsic.Arguments[2];
        switch (intrinsic.Name)
        {
            case "arm64.bif":
                mask = second;
                whenTrue = dest;
                whenFalse = first;
                return true;
            case "arm64.bit":
                mask = second;
                whenTrue = first;
                whenFalse = dest;
                return true;
            case "arm64.bsl":
                mask = dest;
                whenTrue = first;
                whenFalse = second;
                return true;
            default:
                mask = whenTrue = whenFalse = null!;
                return false;
        }
    }

    private static bool TryTwoArgSelect(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression mask,
        out SemanticExpression whenTrue,
        out SemanticExpression whenFalse)
    {
        mask = whenTrue = whenFalse = null!;
        var first = intrinsic.Arguments[0];
        var second = intrinsic.Arguments[1];
        if (!TryCompare(second, definitions, out var left, out _, out var right)
            && !TryCompare(first, definitions, out left, out _, out right))
        {
            return false;
        }

        var value = first;
        var compare = second;
        if (TryCompare(first, definitions, out _, out _, out _)
            && !TryCompare(second, definitions, out _, out _, out _))
        {
            value = second;
            compare = first;
        }

        if (!TryCompare(compare, definitions, out left, out _, out right))
        {
            return false;
        }

        var recovered = Same(value, left, definitions)
            ? right
            : Same(value, right, definitions)
                ? left
                : RecoverInfFlushValue(value, left, right, definitions);
        if (recovered is null)
        {
            return false;
        }

        mask = compare;
        switch (intrinsic.Name)
        {
            case "arm64.bif":
                whenTrue = recovered;
                whenFalse = value;
                return true;
            case "arm64.bit":
                whenTrue = value;
                whenFalse = recovered;
                return true;
            case "arm64.bsl":
                whenTrue = value;
                whenFalse = recovered;
                return true;
            default:
                return false;
        }
    }

    private static bool TryCompare(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression left,
        out string op,
        out SemanticExpression right)
    {
        left = right = null!;
        op = "";
        var current = SemanticDefinitions.Deref(expression, definitions);
        // 掩码寄存器拆了 lane：`bit(a.x, b.x, m.x)`，m 是逐 lane 拼的 `new Vector4(fcmgt(a.x, b.x), …)`（ScreenSpaceOutline 的
        // `if (vp.x > maxX) maxX = vp.x;` 被向量化成两路）。那一路就是这条比较。
        if (current is SemanticExpression.Field lane
            && HfaValuePacking.ConstructedLane(lane, definitions) is { } projected)
        {
            current = SemanticDefinitions.Deref(projected, definitions);
        }

        if (current is SemanticExpression.Binary binary
            && binary.Operator is ">" or ">=" or "<" or "<=" or "==")
        {
            left = binary.Left;
            op = binary.Operator;
            right = binary.Right;
            return true;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: { } name
            } compare
            || CompareOperator(name) is not { } mapped
            || compare.Arguments.Length < 1)
        {
            return false;
        }

        var isIntCompare = name.StartsWith("arm64.cm", StringComparison.Ordinal);
        var requiredSignedness = IntCompareSignedness(name);
        left = isIntCompare ? CoerceIntCompareSignedness(NormalizeIntegerOperand(compare.Arguments[0]), requiredSignedness, compare.Evidence) : compare.Arguments[0];
        right = compare.Arguments.Length >= 2
            ? isIntCompare ? CoerceIntCompareSignedness(NormalizeIntegerOperand(compare.Arguments[1]), requiredSignedness, compare.Evidence) : compare.Arguments[1]
            : isIntCompare
                ? CoerceIntCompareSignedness(new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, compare.Evidence), compare.Evidence), requiredSignedness, compare.Evidence)
                : new SemanticExpression.Constant(0f, FloatType(compare), compare.Evidence);
        op = mapped;
        return true;
    }

    /// <summary>
    /// 整数 SIMD 比较与按位运算（<c>and</c> / <c>cmeq</c> / <c>cmtst</c> 等）按位解释向量通道里的 32/64 位整数；
    /// 常量池或打包通道先前误按浮点解码出的字面量（如 <c>0x00000001</c> → <c>1E-45f</c>）必须按 IEEE-754 原始位型还回整数。
    /// </summary>
    private static SemanticExpression NormalizeIntegerOperand(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant { Value: float single } constant =>
                new SemanticExpression.Constant(
                    (long)BitConverter.SingleToInt32Bits(single),
                    new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence),
                    constant.Evidence),
            SemanticExpression.Constant { Value: double dbl } constant =>
                new SemanticExpression.Constant(
                    BitConverter.DoubleToInt64Bits(dbl),
                    new TypeConstraint.Integer(64, Signedness.Signed, constant.Evidence),
                    constant.Evidence),
            SemanticExpression.Binary { Operator: "&" or "|" or "^" or "<<" or ">>" or ">>u" or "+" or "-" or "*" } binary =>
                NormalizeIntegerBinary(binary),
            _ => expression
        };

    private static SemanticExpression NormalizeIntegerBinary(SemanticExpression.Binary binary)
    {
        var left = NormalizeIntegerOperand(binary.Left);
        var right = NormalizeIntegerOperand(binary.Right);
        var type = binary.Type is TypeConstraint.Float { Width: var bits }
            ? new TypeConstraint.Integer(bits, Signedness.Signed, binary.Evidence)
            : binary.Type;
        return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right) && ReferenceEquals(type, binary.Type)
            ? binary
            : binary with { Left = left, Right = right, Type = type };
    }

    /// <summary>
    /// <c>(x * 0.5) + (x * 0.5)</c> 是把半宽再加回去。0.5 是 2 的幂，
    /// 有限正规数上这条加法精确等于 x。il2cpp 用它恢复 <c>size</c>。
    /// </summary>
    private static SemanticExpression? TryHalfSum(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" or "+f" } sum
            || !TryHalf(sum.Left, definitions, out var left)
            || !TryHalf(sum.Right, definitions, out var right)
            || !Same(left, right, definitions))
        {
            return null;
        }

        return left;
    }

    private static bool TryHalf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value)
    {
        value = null!;
        var current = PeelCast(expression, definitions);
        if (current is not SemanticExpression.Binary { Operator: "*" or "*f" } product)
        {
            return false;
        }

        if (IsHalf(product.Right, definitions))
        {
            value = product.Left;
            return product.Left.Type is TypeConstraint.Float
                || product.Right.Type is TypeConstraint.Float;
        }

        if (IsHalf(product.Left, definitions))
        {
            value = product.Right;
            return product.Left.Type is TypeConstraint.Float
                || product.Right.Type is TypeConstraint.Float;
        }

        return false;
    }

    private static bool IsHalf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelCast(expression, definitions);
        return current is SemanticExpression.Constant { Value: { } value }
            && TryDouble(value, out var number)
            && number == 0.5;
    }

    /// <summary>
    /// <c>fadd v.2s, v, v; fcmle v.2s, v, #0; mvn; and lane0, lane1; tbz #0</c>
    /// 是两条 lane 里有一条 <c>&lt;= 0</c>。2020–6000 的 NEON 比较掩码都是全 0 / 全 1。
    /// </summary>
    private static SemanticExpression? TryPairLaneNonPositive(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> components)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" } compare
            || !TryZeroSide(compare, definitions, out var bits, out _))
        {
            return null;
        }

        var polarity = compare.Operator == "==";
        var peeled = PeelLowBit(bits, definitions);
        if (!TryLaneAnd(peeled, definitions, out var mask))
        {
            return null;
        }

        var defined = SemanticDefinitions.Deref(mask, definitions);
        defined = PeelOrZero(defined, definitions);
        if (defined is SemanticExpression.Unary { Operator: "~" } inverted)
        {
            defined = SemanticDefinitions.Deref(inverted.Operand, definitions);
        }
        else
        {
            return null;
        }

        if (!TryCompare(defined, definitions, out var doubled, out var op, out var right)
            || op != "<="
            || !IsZero(right, definitions)
            || !TryDoubledPair(doubled, definitions, out var vector))
        {
            return null;
        }

        var evidence = expression.Evidence;
        var flag = expression.Type is TypeConstraint.Integer { Width: 1 } integer
            ? integer
            : new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
        var lane0 = Component(vector, 0, components, definitions, evidence);
        var lane1 = Component(vector, 1, components, definitions, evidence);
        var zero = new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence);
        var relation = polarity ? "<=" : ">";
        var join = polarity ? "||" : "&&";
        return new SemanticExpression.Binary(
            join,
            new SemanticExpression.Binary(relation, lane0, zero, flag, evidence),
            new SemanticExpression.Binary(relation, lane1, zero, flag, evidence),
            flag,
            evidence);
    }

    /// <summary>
    /// 测 NEON 比较掩码的某一位：<c>fcmge v2.2s, v0.2s, v1.2s; mvn v2.8b, v2.8b; fmov w8, s2; tbz w8, #0</c>。
    /// 每条 lane 的比较结果是全 0 / 全 1（ARM ARM 的 FCMxx），取反、按位与 / 或 / 异或逐位作用后仍是全 0 / 全 1，
    /// 所以 <c>(m &amp; 1&lt;&lt;k) != 0</c> 就是 m 的真值，<c>== 0</c> 是它的否定。取反照写成 <c>!</c>，
    /// 不把 <c>!(a &gt;= b)</c> 改成 <c>a &lt; b</c>——NaN 上两者不同。
    /// </summary>
    private static SemanticExpression? TryMaskBitTest(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // `fmov w8, s0; tbz w8, #0`：测的是掩码那一位，同 `(m & 1) == 0`。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "arm64.tbz" or "arm64.tbnz", Arguments: [var testedMask, var position] } test
            && SemanticConstants.TryInt64(position, out var bitIndex)
            && bitIndex is >= 0 and < 32)
        {
            var testFlag = expression.Type is TypeConstraint.Integer { Width: 1 } testInteger
                ? testInteger
                : new TypeConstraint.Integer(1, Signedness.Unsigned, expression.Evidence);
            return MaskTruth(testedMask, definitions, testFlag, 0) is { } testedTruth
                ? test.Name == "arm64.tbnz" ? testedTruth : Not(testedTruth, testFlag)
                : null;
        }

        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" } compare
            || !TryZeroSide(compare, definitions, out var bits, out _)
            || PeelCast(bits, definitions) is not SemanticExpression.Binary { Operator: "&" } tested)
        {
            return null;
        }

        var mask = IsSingleLaneBit(tested.Right, definitions) ? tested.Left
            : IsSingleLaneBit(tested.Left, definitions) ? tested.Right
            : null;
        var flag = expression.Type is TypeConstraint.Integer { Width: 1 } integer
            ? integer
            : new TypeConstraint.Integer(1, Signedness.Unsigned, expression.Evidence);
        if (mask is null || MaskTruth(mask, definitions, flag, 0) is not { } truth)
        {
            return null;
        }

        return compare.Operator == "!=" ? truth : Not(truth, flag);
    }

    /// <summary>一条 32 位 lane 里的单独一位（<c>1 &lt;&lt; k</c>，k &lt; 32）。</summary>
    private static bool IsSingleLaneBit(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.Constant constant
        && SemanticConstants.TryInt64(constant, out var bit)
        && bit is > 0 and <= 0x80000000L
        && (bit & (bit - 1)) == 0;

    /// <summary>掩码表达式的真值；不是逐 lane 比较掩码拼成的就返回 null。</summary>
    private static SemanticExpression? MaskTruth(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeConstraint.Integer flag,
        int depth)
    {
        if (depth > 8)
        {
            return null;
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        switch (current)
        {
            // 掩码在向量寄存器里按 lane 插拼、再取出某一条（拆 lane 之后的 `mvn` / `and` / `orr` / `fmov w, s`）：取那一条接着算。
            case SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var vector, var laneArgument] }
                when SemanticConstants.TryInt64(laneArgument, out var lane)
                    && InsertedMaskLane(vector, lane, definitions) is { } inserted:
                return MaskTruth(inserted, definitions, flag, depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat", Arguments: [var splatted] }:
                return MaskTruth(splatted, definitions, flag, depth + 1);
            // 掩码按 lane 拼成了一颗构造（`new Vector4(fcmge(a.x, b.x), fcmge(a.y, b.y), 0, 0)`），再按字段取那一路。
            case SemanticExpression.Field lane when HfaValuePacking.ConstructedLane(lane, definitions) is { } projected:
                return MaskTruth(projected, definitions, flag, depth + 1);
            // 全 0 的 lane（拆 lane 时的零底座）是假。
            case SemanticExpression.Constant when IsZero(current, definitions):
                return new SemanticExpression.Constant(false, flag, current.Evidence);
            // 由布尔生成的掩码（`csetm w8, ne`：c ? 全 1 : 0），再按 lane 摊开去做位选择。
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] }
                when IsAllOnes(whenTrue) && IsZero(whenFalse, definitions):
                return condition;
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] }
                when IsZero(whenTrue, definitions) && IsAllOnes(whenFalse):
                return Not(condition, flag);
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.cmtst", Arguments: [var testLeft, var testRight] } testMask:
            {
                var normLeft = NormalizeIntegerOperand(testLeft);
                var normRight = NormalizeIntegerOperand(testRight);
                var intType = normLeft.Type is TypeConstraint.Integer ? normLeft.Type : new TypeConstraint.Integer(32, Signedness.Signed, testMask.Evidence);
                return new SemanticExpression.Binary(
                    "!=",
                    new SemanticExpression.Binary("&", normLeft, normRight, intType, testMask.Evidence),
                    new SemanticExpression.Constant(0L, intType, testMask.Evidence),
                    flag,
                    testMask.Evidence);
            }
            case SemanticExpression.RuntimeIntrinsic { Name: var name } mask
                when CompareOperator(name) is { } op && mask.Arguments.Length is 1 or 2:
            {
                var isIntCompare = name.StartsWith("arm64.cm", StringComparison.Ordinal);
                var argLeft = isIntCompare ? NormalizeIntegerOperand(mask.Arguments[0]) : mask.Arguments[0];
                var argRight = mask.Arguments.Length == 2
                    ? isIntCompare ? NormalizeIntegerOperand(mask.Arguments[1]) : mask.Arguments[1]
                    : isIntCompare
                        ? new SemanticExpression.Constant(0L, new TypeConstraint.Integer(32, Signedness.Signed, mask.Evidence), mask.Evidence)
                        : new SemanticExpression.Constant(0f, FloatType(mask), mask.Evidence);
                return new SemanticExpression.Binary(
                    op,
                    argLeft,
                    argRight,
                    flag,
                    mask.Evidence);
            }
            case SemanticExpression.Unary { Operator: "~" } inverted:
                return MaskTruth(inverted.Operand, definitions, flag, depth + 1) is { } operand
                    ? Not(operand, flag)
                    : null;
            case SemanticExpression.Unary
            {
                Operator: "cast" or "bit_cast" or "int_convert" or "float_convert" or "truncate" or "sign_extend" or "zero_extend"
            } cast:
                return MaskTruth(cast.Operand, definitions, flag, depth + 1);
            case SemanticExpression.Binary { Operator: "&" or "|" or "^" } combined:
                if (IsZero(combined.Left, definitions) || IsZero(combined.Right, definitions))
                {
                    var other = IsZero(combined.Left, definitions) ? combined.Right : combined.Left;
                    return combined.Operator == "&"
                        ? new SemanticExpression.Constant(false, flag, combined.Evidence)
                        : MaskTruth(other, definitions, flag, depth + 1);
                }

                if (MaskTruth(combined.Left, definitions, flag, depth + 1) is not { } left
                    || MaskTruth(combined.Right, definitions, flag, depth + 1) is not { } right)
                {
                    return null;
                }

                // 一侧是假（零 lane）：与得假，或 / 异或得另一侧。
                if (IsFalse(left) || IsFalse(right))
                {
                    var kept = IsFalse(left) ? right : left;
                    return combined.Operator == "&"
                        ? new SemanticExpression.Constant(false, flag, combined.Evidence)
                        : kept;
                }

                return new SemanticExpression.Binary(
                    combined.Operator switch { "&" => "&&", "|" => "||", _ => "!=" },
                    left,
                    right,
                    flag,
                    combined.Evidence);
            default:
                return null;
        }
    }

    private static bool IsFalse(SemanticExpression truth) =>
        truth is SemanticExpression.Constant { Value: false };

    /// <summary>一条 32 / 64 位 lane 全 1（掩码的真）。</summary>
    private static bool IsAllOnes(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: -1 or -1L or 0xFFFFFFFFu or 0xFFFFFFFFL or 0xFFFFFFFFUL or ulong.MaxValue };

    /// <summary>
    /// 向量值 <paramref name="vector"/> 的第 <paramref name="lane"/> 条：沿 <c>insert.compound_part</c> 链往里找写这条 lane 的那一次；
    /// 一路都没写到、底座是全 0 常数时就是 0。说不清时返回 null。
    /// </summary>
    private static SemanticExpression? InsertedMaskLane(
        SemanticExpression vector,
        long lane,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(vector, definitions);
        for (var step = 0; step < 8; step++)
        {
            if (current is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var host, var at, var value] })
            {
                if (!SemanticConstants.TryInt64(at, out var index))
                {
                    return null;
                }

                if (index == lane)
                {
                    return value;
                }

                current = SemanticDefinitions.Deref(host, definitions);
                continue;
            }

            return current is SemanticExpression.Constant && IsZero(current, definitions) ? current : null;
        }

        return null;
    }

    private static SemanticExpression Not(SemanticExpression operand, TypeConstraint flag) =>
        operand is SemanticExpression.Unary { Operator: "!" } negated
            ? negated.Operand
            : new SemanticExpression.Unary("!", operand, flag, operand.Evidence);

    private static bool TryZeroSide(
        SemanticExpression.Binary compare,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression bits,
        out bool zeroOnRight)
    {
        bits = null!;
        zeroOnRight = false;
        if (IsZero(compare.Right, definitions))
        {
            bits = compare.Left;
            zeroOnRight = true;
            return true;
        }

        if (IsZero(compare.Left, definitions))
        {
            bits = compare.Right;
            return true;
        }

        return false;
    }

    private static SemanticExpression PeelLowBit(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelCast(expression, definitions);
        if (current is SemanticExpression.Binary { Operator: "&" } bit
            && (IsOne(bit.Left, definitions) || IsOne(bit.Right, definitions)))
        {
            current = PeelCast(
                IsOne(bit.Left, definitions) ? bit.Right : bit.Left,
                definitions);
        }

        return current;
    }

    private static bool IsOne(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.Constant { Value: 1 or 1L or 1UL or 1u };
    }

    private static bool TryLaneAnd(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression mask)
    {
        mask = null!;
        if (expression is not SemanticExpression.Binary { Operator: "&" } bit)
        {
            return false;
        }

        if (IsLane(bit.Right, bit.Left, 1, definitions))
        {
            mask = bit.Left;
            return true;
        }

        if (IsLane(bit.Left, bit.Right, 1, definitions))
        {
            mask = bit.Right;
            return true;
        }

        if (IsLane(bit.Left, bit.Right, 0, definitions)
            && IsLane(bit.Right, bit.Left, 1, definitions))
        {
            mask = LaneHost(bit.Left);
            return true;
        }

        return false;
    }

    private static bool IsLane(
        SemanticExpression lane,
        SemanticExpression host,
        int index,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(lane, definitions);
        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var value, var part]
            }
            && SemanticConstants.TryInt64(part, out var laneIndex)
            && laneIndex == index
            && Same(value, host, definitions);
    }

    private static SemanticExpression LaneHost(SemanticExpression lane) =>
        lane is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.compound_part",
            Arguments: [var value, _]
        }
            ? value
            : lane;

    private static SemanticExpression PeelOrZero(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Binary { Operator: "|" } orBits
            && (IsZero(orBits.Left, definitions) || IsZero(orBits.Right, definitions)))
        {
            return IsZero(orBits.Left, definitions) ? orBits.Right : orBits.Left;
        }

        return current;
    }

    private static bool TryDoubledPair(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression vector)
    {
        vector = null!;
        var lanes = new Dictionary<long, SemanticExpression>();
        var host = expression;
        while (host is SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.compound_part",
                Arguments: [var aggregate, var index, var value]
            }
            && SemanticConstants.TryInt64(index, out var lane))
        {
            lanes[lane] = value;
            host = aggregate;
        }

        if (!lanes.TryGetValue(0, out var lane0)
            || !lanes.TryGetValue(1, out var lane1)
            || lanes.Count > 2
            || !IsDoubledLane(lane0, host, 0, definitions)
            || !IsDoubledLane(lane1, host, 1, definitions))
        {
            return false;
        }

        vector = host;
        return true;
    }

    private static bool IsDoubledLane(
        SemanticExpression expression,
        SemanticExpression vector,
        int lane,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.Binary { Operator: "+" or "+f" } sum
            && Same(sum.Left, sum.Right, definitions)
            && IsLane(sum.Left, vector, lane, definitions);
    }

    private static SemanticExpression Component(
        SemanticExpression vector,
        int lane,
        IReadOnlyDictionary<int, TypeKey> components,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        EvidenceSet evidence)
    {
        var defined = SemanticDefinitions.Deref(vector, definitions);
        TypeKey? key = defined.Type is TypeConstraint.ManagedValue { Type: { } definedKey }
            ? definedKey
            : vector.Type is TypeConstraint.ManagedValue { Type: { } vectorKey }
                ? vectorKey
                : null;
        if (key is null
            && vector is SemanticExpression.Local local
            && components.TryGetValue(local.Id, out var known))
        {
            key = known;
        }

        if (key is { } owner && ComponentName(owner.Name, lane) is { } name)
        {
            var receiver = vector is SemanticExpression.Local typed
                && typed.Type is not TypeConstraint.ManagedValue
                ? typed with { Type = new TypeConstraint.ManagedValue(owner, evidence) }
                : defined.Type is TypeConstraint.ManagedValue
                    ? defined
                    : vector;
            return new SemanticExpression.Field(
                new FieldKey(owner, name),
                receiver,
                false,
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "load.compound_part",
            [
                vector,
                new SemanticExpression.Constant(
                    (long)lane,
                    new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                    evidence)
            ],
            new TypeConstraint.Float(32, evidence),
            evidence);
    }

    private static Dictionary<int, TypeKey> CollectComponentLocals(SemanticMethod method)
    {
        var found = new Dictionary<int, TypeKey>();
        var conflict = new HashSet<int>();
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.Local
                {
                    Type: TypeConstraint.ManagedValue { Type: { } key }
                } local
                || ComponentName(key.Name, 0) is null
                || conflict.Contains(local.Id))
            {
                continue;
            }

            if (found.TryGetValue(local.Id, out var existing) && !existing.Equals(key))
            {
                found.Remove(local.Id);
                conflict.Add(local.Id);
                continue;
            }

            found[local.Id] = key;
        }

        return found;
    }

    private static bool MentionsLocal(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression)
            .OfType<SemanticExpression.Local>()
            .Any(local => local.Id == id);

    private static string? ComponentName(string typeName, int lane) => (typeName, lane) switch
    {
        ("Vector2", 0) => "x",
        ("Vector2", 1) => "y",
        ("Vector3", 0) => "x",
        ("Vector3", 1) => "y",
        ("Vector3", 2) => "z",
        ("Vector4" or "Quaternion", 0) => "x",
        ("Vector4" or "Quaternion", 1) => "y",
        ("Vector4" or "Quaternion", 2) => "z",
        ("Vector4" or "Quaternion", 3) => "w",
        ("Color", 0) => "r",
        ("Color", 1) => "g",
        ("Color", 2) => "b",
        ("Color", 3) => "a",
        _ => null
    };

    /// <summary>
    /// 比较掩码的每条 lane 全 1 / 全 0（ARM ARM 的 FCMxx）：一个值和它按位与是「成立则留、否则 0」，和它的取反按位与（<c>bic</c>）是
    /// 「成立则 0、否则留」。<c>fcmlt v1, v0, #0.0; bic v0, v0, v1</c> 就是 <c>x &lt; 0 ? 0 : x</c>（向量化的 <c>Mathf.Max(0, x)</c>），
    /// <c>Min(x, hi) &amp; ~fcmlt(x)</c> 是 <c>Clamp(x, 0, hi)</c>。值要是和被比较的操作数同宽的浮点：掩码盖的正是这一条 lane。
    /// 写成选择之后界 / 夹取照常认，认不出的是三元式。
    /// </summary>
    private static SemanticExpression? TryMaskedValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MathTypes mathTypes)
    {
        if (expression is not SemanticExpression.Binary { Operator: "&" } binary)
        {
            return null;
        }

        return Masked(binary.Left, binary.Right) ?? Masked(binary.Right, binary.Left);

        SemanticExpression? Masked(SemanticExpression value, SemanticExpression mask)
        {
            var compare = PeelCast(mask, definitions);
            var inverted = compare is SemanticExpression.Unary { Operator: "~" };
            if (compare is SemanticExpression.Unary { Operator: "~" } not)
            {
                compare = PeelCast(not.Operand, definitions);
            }

            // 只认比较指令的掩码：`a < b` 这样的布尔是 0 / 1，按位与出来不是择一。
            // 另一侧本身也是比较掩码（或它的取反）时，两颗掩码相与是两个条件的「且」，不是「成立则留值」：
            // ComputeComposeRect 的 `bic v0, ~fcmge(min.y, max.y), fcmge(min.x, max.x)` 是 `!(x >= x') && !(y >= y')` 的掩码，
            // 当成择一就写成了 `(x >= x') ? 0f : ~fcmge(…)`，后面按掩码真值认条件的那趟再也认不出。
            if (value.Type is not TypeConstraint.Float { Width: var width } lane
                || IsComparisonMask(value)
                || compare is not SemanticExpression.RuntimeIntrinsic { Name: var name }
                || CompareOperator(name) is null
                || !TryCompare(compare, definitions, out var left, out _, out var right)
                || !IsLane(left)
                || !IsLane(right))
            {
                return null;
            }

            var zero = new SemanticExpression.Constant(width == 64 ? (object)0d : 0f, lane, expression.Evidence);
            var select = new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                inverted ? [compare, zero, value] : [compare, value, zero],
                lane,
                expression.Evidence);
            return TrySimdBound(select, definitions, mathTypes) ?? TryScalarSelect(select, definitions);

            bool IsLane(SemanticExpression operand) =>
                operand.Type is TypeConstraint.Float { Width: var compared } && compared == width;
        }

        bool IsComparisonMask(SemanticExpression operand)
        {
            var peeled = PeelCast(operand, definitions);
            if (peeled is SemanticExpression.Unary { Operator: "~" } not)
            {
                peeled = PeelCast(not.Operand, definitions);
            }

            // 掩码与全 0 / 全 1 的 lane 拼起来（`ins v.s[1], wzr` 降成 `| 0f`）仍是掩码。
            return peeled is SemanticExpression.RuntimeIntrinsic { Name: var maskName } && CompareOperator(maskName) is not null
                || peeled is SemanticExpression.Binary { Operator: "&" or "|" or "^" } logical
                    && (IsComparisonMask(logical.Left) && (IsComparisonMask(logical.Right) || IsUniformBits(logical.Right))
                        || IsComparisonMask(logical.Right) && IsUniformBits(logical.Left));
        }

        bool IsUniformBits(SemanticExpression operand) =>
            PeelCast(operand, definitions) is SemanticExpression.Constant constant
            && (SemanticConstants.TryInt64(constant, out var bits) && bits is 0 or -1
                || constant.Value is float single && BitConverter.SingleToInt32Bits(single) is 0 or -1
                || constant.Value is double wide && BitConverter.DoubleToInt64Bits(wide) is 0 or -1);
    }

    /// <summary>
    /// il2cpp 在 ARM 上把浮点转整数写成 <c>x == +Inf ? INT_MIN : (int)x</c>（让越界结果与 x86 一致），源码只是 <c>(int)x</c>。
    /// 判据全在 <see cref="FloatToIntSentinel"/>：比较常数是 IEEE 特殊值的位型，真臂是 INT_MIN，假臂剥掉转换就是被比较的值。
    /// 要先于通用的「选择写成三元式」：两臂都是整数时那条也收得下它。
    /// </summary>
    private static SemanticExpression? TryFloatToIntSentinel(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: var bitSelect } && IsBitSelect(bitSelect)
            && TrySelect(expression, definitions, out var selectMask, out var selectTrue, out var selectFalse)
            && TryCompare(selectMask, definitions, out var selectLeft, out var selectOp, out var selectRight))
        {
            // 同一守卫逐 lane 拆开后是位选择（`bit v0, INT_MIN, fcmeq(v, +Inf)`），INT_MIN 常是 `movi v2.2s, #0x80, lsl #24`
            // 广播出来的局部：按选择的两臂、顺着定义判。
            var asCondition = new SemanticExpression.Binary(
                selectOp,
                selectLeft,
                selectRight,
                new TypeConstraint.Integer(1, Signedness.Unsigned, selectMask.Evidence),
                selectMask.Evidence);
            return FloatToIntSentinelFold.TryFold(
                asCondition,
                selectTrue,
                selectFalse,
                value => SemanticDefinitions.Deref(value, definitions));
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var mask, var whenTrue, var whenFalse]
            }
            || !TryCompare(mask, definitions, out var left, out var op, out var right)
            || op != "==")
        {
            return FoldedFloatToIntSentinel(expression, definitions);
        }

        var condition = new SemanticExpression.Binary(
            "==",
            left,
            right,
            new TypeConstraint.Integer(1, Signedness.Unsigned, mask.Evidence),
            mask.Evidence);
        var falseArm = SemanticDefinitions.Deref(whenFalse, definitions);
        if (!FloatToIntSentinel.TryUnwrap(condition, SemanticDefinitions.Deref(whenTrue, definitions), falseArm, out var value))
        {
            return FoldedFloatToIntSentinel(expression, definitions);
        }

        TypeConstraint integer = falseArm.Type is TypeConstraint.Integer converted
            ? converted
            : expression.Type is TypeConstraint.Integer selected
                ? selected
                : new TypeConstraint.Integer(32, Signedness.Signed, expression.Evidence);
        return new SemanticExpression.Unary("float_convert", value, integer, expression.Evidence);
    }

    /// <summary>
    /// 一般形：转换结果又经过纯运算，clang 把它提进两臂（<c>x != +Inf ? Math.Max(1, (int)x) : 1</c>），
    /// 或比较的是取整后的值、转换臂是另一个局部（<c>v = frintp(a); t = fcvtps(a); v == +Inf ? INT_MIN : t</c>）。
    /// 判据在 <see cref="FloatToIntSentinelFold"/>，局部顺着定义看；整个选择换成转换那一臂。
    /// </summary>
    private static SemanticExpression? FoldedFloatToIntSentinel(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        FloatToIntSentinelFold.TryFoldSelect(expression, value => SemanticDefinitions.Deref(value, definitions));

    /// <summary>
    /// <c>fcmeq(x, +Inf)</c> 再 <c>bit</c> 进 0 / -0 / 符号位：有限值仍是 x。
    /// GUI 缩放、HFA 广播常带这层 Inf 冲洗，源码里没有。
    /// </summary>
    private static SemanticExpression? TryInfFlush(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!TrySelect(expression, definitions, out var mask, out var whenTrue, out var whenFalse)
            || !TryCompare(mask, definitions, out var left, out var op, out var right)
            || op != "==")
        {
            return null;
        }

        if (IsPositiveInfinity(right, definitions) && IsZeroLike(whenTrue, definitions)
            && IsKeptFinite(whenFalse, left, definitions))
        {
            return whenFalse;
        }

        if (IsPositiveInfinity(left, definitions) && IsZeroLike(whenTrue, definitions)
            && IsKeptFinite(whenFalse, right, definitions))
        {
            return whenFalse;
        }

        // 注意：op == "==" 时 whenTrue 是 x == +Inf 的分支，whenFalse 才是有限值分支；绝不能在 whenFalse 为 0 时返回 whenTrue！
        return null;
    }

    /// <summary>
    /// 留下的有限值就是被比较的那颗，或它的某一 lane。
    /// <c>fcmeq</c> 常比整颗 q，<c>bit</c> 只冲洗 <c>.x</c>，外面再套
    /// <c>float_convert</c> 才是 <c>(int)</c>。2020–6000 都这样拆。
    /// </summary>
    private static bool IsKeptFinite(
        SemanticExpression kept,
        SemanticExpression compared,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (Same(kept, compared, definitions))
        {
            return true;
        }

        var peeled = PeelCast(kept, definitions);
        return peeled is SemanticExpression.Field { Receiver: { } receiver }
            && Same(receiver, compared, definitions);
    }

    private static bool IsPositiveInfinity(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelCast(expression, definitions);
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.dup",
                Arguments: [var splat]
            })
        {
            return IsPositiveInfinity(splat, definitions);
        }

        return current is SemanticExpression.Constant { Value: var value }
            && value switch
            {
                float number => float.IsPositiveInfinity(number),
                double number => double.IsPositiveInfinity(number),
                int bits => bits == 0x7F800000,
                uint bits => bits == 0x7F800000,
                long bits => bits is 0x7F800000 or 0x7FF0000000000000L,
                ulong bits => bits is 0x7F800000 or 0x7FF0000000000000UL,
                _ => false
            };
    }

    /// <summary>
    /// 3 实参位选择 <c>arm64.bsl/bit/bif(mask, a, b)</c> 当掩码来自全 1 / 全 0 的符号位扩展
    /// （<c>((flag &lt;&lt; 31) &gt;&gt; 31)</c>、<c>((cond ? 0x80000000 : 0) &gt;&gt; 31)</c> 或 <c>cond ? -1 : 0</c>）时，
    /// 逐位等价于条件选择 <c>cond ? a : b</c>；结果类型为 float/double 时同步把整型位型常量按 IEEE-754 解码
    /// （如 IL2CPP 浮点转整数的 +Inf 哨兵 <c>0xCF000000 = -2147483648f</c>）。
    /// </summary>
    private static SemanticExpression? TryBitmaskSelect(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Arguments.Length: 3 } intrinsic
            || !IsBitSelect(intrinsic.Name)
            || !TryThreeArgSelect(intrinsic, out var rawMask, out var whenTrue, out var whenFalse)
            || TryExtractAllOnesMaskCondition(rawMask, definitions, intrinsic.Evidence) is not { } condition)
        {
            return null;
        }

        var resultType = intrinsic.Type is not TypeConstraint.Unknown
            ? intrinsic.Type
            : whenFalse.Type is not TypeConstraint.Unknown
                ? whenFalse.Type
                : whenTrue.Type;
        var decodedTrue = DecodeBitSelectArm(whenTrue, resultType);
        var decodedFalse = DecodeBitSelectArm(whenFalse, resultType);
        return new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [condition, decodedTrue, decodedFalse],
            resultType,
            intrinsic.Evidence);
    }

    private static SemanticExpression DecodeBitSelectArm(SemanticExpression arm, TypeConstraint resultType)
    {
        if (arm is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var bits))
        {
            if (resultType is TypeConstraint.Float { Width: 32 } && bits is >= int.MinValue and <= uint.MaxValue)
            {
                return new SemanticExpression.Constant(BitConverter.Int32BitsToSingle(unchecked((int)bits)), resultType, c.Evidence);
            }

            if (resultType is TypeConstraint.Float { Width: 64 })
            {
                return new SemanticExpression.Constant(BitConverter.Int64BitsToDouble(bits), resultType, c.Evidence);
            }
        }

        return arm;
    }

    private static SemanticExpression? TryExtractAllOnesMaskCondition(
        SemanticExpression rawMask,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        EvidenceSet evidence)
    {
        var cur = SemanticDefinitions.Deref(rawMask, definitions);
        for (var depth = 0; depth < 4; depth++)
        {
            if (cur is SemanticExpression.Unary { Operator: "cast" or "truncate" or "sign_extend" or "zero_extend" or "copy", Operand: var inner })
            {
                cur = SemanticDefinitions.Deref(inner, definitions);
                continue;
            }

            break;
        }

        var boolean = new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
        // NEON `cmlt vD, vN, #0` 等价于算术右移广播符号位（负数全 1，非负数全 0）
        if (cur is SemanticExpression.RuntimeIntrinsic { Name: "arm64.cmlt", Arguments: [var cmltArg, .. var cmltRest] }
            && (cmltRest.Length == 0 || IsZero(cmltRest[0], definitions)))
        {
            var signWidth = cmltArg.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.Float { Width: 64 } ? 63L : 31L;
            var normArg = NormalizeIntegerOperand(cmltArg);
            var i64 = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
            cur = new SemanticExpression.Binary(">>", normArg, new SemanticExpression.Constant(signWidth, i64, evidence), normArg.Type, evidence);
        }

        // 情形 1：`((x << 31) >> 31)` 或 `((x << 63) >> 63)`
        if (cur is SemanticExpression.Binary { Operator: ">>", Left: var shiftedLeft, Right: var rAmt }
            && SemanticConstants.TryInt64(rAmt, out var rShift)
            && rShift is 31 or 63)
        {
            var innerLeft = SemanticDefinitions.Deref(shiftedLeft, definitions);
            while (innerLeft is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var u })
            {
                innerLeft = SemanticDefinitions.Deref(u, definitions);
            }

            if (innerLeft is SemanticExpression.Binary { Operator: "<<", Left: var flagExpr, Right: var lAmt }
                && SemanticConstants.TryInt64(lAmt, out var lShift)
                && lShift == rShift)
            {
                return ConditionFromBit0(flagExpr, definitions, boolean, evidence);
            }

            // 情形 2：`((cond ? 0x80000000 : 0) >> 31)`
            if (innerLeft is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var selCond, var selTrue, var selFalse] }
                && SemanticConstants.TryInt64(selTrue, out var tBits)
                && SemanticConstants.TryInt64(selFalse, out var fBits))
            {
                var signBit = rShift == 31 ? 0x80000000UL : 0x8000000000000000UL;
                if ((unchecked((ulong)tBits) & signBit) != 0 && (unchecked((ulong)fBits) & signBit) == 0)
                {
                    return selCond;
                }

                if ((unchecked((ulong)tBits) & signBit) == 0 && (unchecked((ulong)fBits) & signBit) != 0)
                {
                    return new SemanticExpression.Unary("!", selCond, boolean, evidence);
                }
            }
        }

        // 情形 3：`cond ? -1 : 0`（或反号）
        if (cur is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var maskCond, var maskTrue, var maskFalse] }
            && SemanticConstants.TryInt64(maskTrue, out var mt)
            && SemanticConstants.TryInt64(maskFalse, out var mf))
        {
            if (IsAllOnesConst(mt) && mf == 0)
            {
                return maskCond;
            }

            if (mt == 0 && IsAllOnesConst(mf))
            {
                return new SemanticExpression.Unary("!", maskCond, boolean, evidence);
            }
        }

        return null;

        static bool IsAllOnesConst(long v) => v == -1L || unchecked((ulong)v) == 0xFFFFFFFFUL;
    }

    private static SemanticExpression ConditionFromBit0(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeConstraint boolean,
        EvidenceSet evidence)
    {
        var deref = SemanticDefinitions.Deref(expr, definitions);
        if (deref.Type is TypeConstraint.Integer { Width: 1 })
        {
            return deref;
        }

        if (deref is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var t, var f] }
            && SemanticConstants.TryInt64(t, out var tv)
            && SemanticConstants.TryInt64(f, out var fv))
        {
            if ((tv & 1) == 1 && (fv & 1) == 0)
            {
                return cond;
            }

            if ((tv & 1) == 0 && (fv & 1) == 1)
            {
                return new SemanticExpression.Unary("!", cond, boolean, evidence);
            }
        }

        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        return new SemanticExpression.Binary(
            "!=",
            new SemanticExpression.Binary("&", expr, new SemanticExpression.Constant(1, i32, evidence), i32, evidence),
            new SemanticExpression.Constant(0, i32, evidence),
            boolean,
            evidence);
    }

    /// <summary>
    /// 两实参 <c>bit(0x80000000, fcmeq(x, +Inf))</c>：Vd 被收成符号位常量，
    /// 有限值仍是比较的那一侧。2020–6000 的 GUI / 坐标缩放都带这层 Inf 冲洗。
    /// </summary>
    private static SemanticExpression? RecoverInfFlushValue(
        SemanticExpression dest,
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!IsZeroLike(dest, definitions))
        {
            return null;
        }

        if (IsPositiveInfinity(right, definitions))
        {
            return left;
        }

        return IsPositiveInfinity(left, definitions) ? right : null;
    }

    private static bool IsZeroLike(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelCast(expression, definitions);
        return current is SemanticExpression.Constant { Value: var value }
            && value switch
            {
                0 or 0L or 0UL or 0f or 0d => true,
                float number => number == 0f,
                double number => number == 0d,
                int bits => bits is 0 or int.MinValue,
                long bits => bits is 0L or int.MinValue or 2147483648L or unchecked((long)0x80000000u),
                uint bits => bits is 0 or 0x80000000,
                ulong bits => bits is 0 or 0x80000000,
                _ => false
            };
    }

    private static SemanticExpression PeelCast(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = DerefComponent(expression, definitions);
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is not SemanticExpression.Unary
                {
                    Operator: not "~" and not "-" and not "!"
                } unary)
            {
                return current;
            }

            current = DerefComponent(unary.Operand, definitions);
        }

        return current;
    }

    /// <summary>
    /// 顺着定义看，也看穿构造：<c>v.x</c> 的 v 只赋值一次、就是 <c>new Vector3(a, b, c)</c> 时这一路就是 a。
    /// 按 lane 算的中间向量（<c>.2s</c> 上的 Min、取反掩码）打包成值之后第 0 条写成 <c>v.x</c>、其余展开，两种写法要认成一样。
    /// </summary>
    private static SemanticExpression DerefComponent(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        HashSet<int>? visited = null;
        for (var hops = 0; hops < 32; hops++)
        {
            if (current is SemanticExpression.Field { IsStatic: false, Key.Name: var component, Receiver: SemanticExpression.Local owner }
                && (visited ??= []).Add(owner.Id)
                && definitions.TryGetValue(owner.Id, out var constructed)
                && constructed is SemanticExpression.NewObject { ObjectType.Name: var typeName, Arguments: var arguments, Members.IsDefaultOrEmpty: true }
                && Enumerable.Range(0, arguments.Length).FirstOrDefault(lane => ComponentName(typeName, lane) == component, -1) is >= 0 and var at)
            {
                current = SemanticDefinitions.Deref(arguments[at], definitions);
                continue;
            }

            break;
        }

        return current;
    }

    private static bool IsZero(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d };
    }

    private static bool IsLibmOwner(SemanticExpression.Call call) =>
        call.Method is not { } method
        || method.DeclaringType.Name is "MathF" or "Mathf" or "Math";

    internal static string? CompareOperator(string name) => name switch
    {
        "arm64.fcmgt" or "arm64.cmgt" or "arm64.cmhi" => ">",
        "arm64.fcmge" or "arm64.cmge" or "arm64.cmhs" => ">=",
        "arm64.fcmlt" or "arm64.cmlt" => "<",
        "arm64.fcmle" or "arm64.cmle" => "<=",
        "arm64.fcmeq" or "arm64.cmeq" => "==",
        _ => null
    };

    private static bool IsBitSelect(string name) =>
        name is "arm64.bsl" or "arm64.bif" or "arm64.bit";

    private static bool IsGreater(string op) => op is ">" or ">=";

    private static bool IsLess(string op) => op is "<" or "<=";

    private static bool TryMinMaxCall(
        SemanticExpression expression,
        out string name,
        out SemanticExpression value,
        out SemanticExpression bound)
    {
        name = "";
        value = bound = null!;
        if (expression is not SemanticExpression.Call
            {
                DisplayName: "Min" or "Max",
                Arguments.Length: 2
            } call)
        {
            return false;
        }

        name = call.DisplayName;
        var limited = call.LimitedArgument ?? 0;
        value = call.Arguments[limited];
        bound = call.Arguments[1 - limited];
        return true;
    }

    private static bool IsMinMaxCall(SemanticExpression expression) =>
        expression is SemanticExpression.Call { DisplayName: "Min" or "Max", Arguments.Length: 2 };

    private static SemanticExpression.Call MathCall(
        string name,
        SemanticExpression left,
        SemanticExpression right,
        SemanticExpression origin,
        MathTypes mathTypes)
    {
        if (IsScalarInteger(left)
            && IsScalarInteger(right)
            && origin.Type is not TypeConstraint.Float
            && left.Type is not TypeConstraint.Float
            && right.Type is not TypeConstraint.Float)
        {
            var type = IntegerOperandType(left, right, origin.Evidence);
            return new SemanticExpression.Call(
                new MethodKey(mathTypes.Math, name),
                name,
                null,
                [FitInteger(Unextended(left, type), type), FitInteger(Unextended(right, type), type)],
                CallDispatch.Direct,
                type,
                origin.Evidence);
        }

        var width = FloatType(
            origin as SemanticExpression.RuntimeIntrinsic
            ?? new SemanticExpression.RuntimeIntrinsic(
                "arm64.fmin",
                [left, right],
                origin.Type,
                origin.Evidence),
            left,
            right);
        return new SemanticExpression.Call(
            new MethodKey(MathOf(width, mathTypes, left, right), name),
            name,
            null,
            [left, right],
            CallDispatch.Direct,
            width,
            origin.Evidence);
    }

    /// <summary>
    /// 比较本身是 1 位条件，不能拿来当 Min/Max 的结果宽度。int 范围的立即数随另一侧；符号扩展过来的 32 位值按 32 位算——
    /// x 寄存器上比两个符号扩展的 int，选出来的就是那个 int 的符号扩展（<c>Math.Min(11, papersCount)</c>，
    /// 不是 long 重载的 <c>Math.Min(11L, papersCount)</c>）。
    /// </summary>
    private static TypeConstraint IntegerOperandType(
        SemanticExpression left,
        SemanticExpression right,
        EvidenceSet evidence)
    {
        var widths = new[] { left, right }
            .Where(item => !FitsInt(item))
            .Select(item => Unextended(item, null).Type)
            .OfType<TypeConstraint.Integer>()
            .Where(item => item.Width > 1)
            .Select(item => item.Width)
            .ToArray();
        var width = widths.Length == 0
            ? 32
            : widths.All(item => item <= 32) ? 32 : widths.Max();
        return new TypeConstraint.Integer(width, Signedness.Signed, evidence);
    }

    private static SemanticExpression Clamp(
        SemanticExpression value,
        SemanticExpression low,
        SemanticExpression high,
        SemanticExpression origin,
        MathTypes mathTypes)
    {
        var resultType = origin.Type is TypeConstraint.Float or TypeConstraint.ManagedValue
            ? origin.Type
            : value.Type;
        var owner = resultType is TypeConstraint.Float { Width: 64 }
            || value.Type is TypeConstraint.Float { Width: 64 }
            ? mathTypes.Math
            : mathTypes.Mathf;
        return new SemanticExpression.Call(
            new MethodKey(owner, "Clamp"),
            "Clamp",
            null,
            [value, low, high],
            CallDispatch.Direct,
            resultType,
            origin.Evidence);
    }

    private static bool Same(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var a = PeelCast(left, definitions);
        var b = PeelCast(right, definitions);
        if (ReferenceEquals(a, b) || a.Equals(b))
        {
            return true;
        }

        return (a, b) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                first.Value is { } x
                && second.Value is { } y
                && TryDouble(x, out var dx)
                && TryDouble(y, out var dy)
                && !double.IsNaN(dx)
                && !double.IsNaN(dy)
                && BitConverter.DoubleToInt64Bits(dx) == BitConverter.DoubleToInt64Bits(dy),
            // 可交换的运算两边对调也是同一个值：Clamp(i + 1, 0, n) 比较用 `1 + i`，csinc 那一臂算的是 `i + 1`。
            (SemanticExpression.Binary first, SemanticExpression.Binary second) =>
                first.Operator == second.Operator
                && (Same(first.Left, second.Left, definitions) && Same(first.Right, second.Right, definitions)
                    || first.Operator is "+" or "*" or "+f" or "*f"
                    && Same(first.Left, second.Right, definitions)
                    && Same(first.Right, second.Left, definitions)),
            (SemanticExpression.Unary first, SemanticExpression.Unary second) =>
                first.Operator == second.Operator
                && Same(first.Operand, second.Operand, definitions),
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && Same(leftReceiver, rightReceiver, definitions))),
            (SemanticExpression.RuntimeIntrinsic first, SemanticExpression.RuntimeIntrinsic second) =>
                first.Name == second.Name
                && first.Arguments.Length == second.Arguments.Length
                && first.Arguments.Zip(second.Arguments, (l, r) => Same(l, r, definitions))
                    .All(same => same),
            _ => false
        };
    }

    private static bool TryDouble(object value, out double result)
    {
        switch (value)
        {
            case float f:
                result = f;
                return true;
            case double d:
                result = d;
                return true;
            case int i:
                result = i;
                return true;
            case long l:
                result = l;
                return true;
            case uint u:
                result = u;
                return true;
            case ulong ul:
                result = ul;
                return true;
            default:
                result = 0;
                return false;
        }
    }

    /// <summary>
    /// 按 lane 拆开后残余的跨循环掩码选择（<c>m = fcmgt(a, b); … r = bif/bit/bsl(x, y, m)</c>）：
    /// 掩码局部只赋值一次且只被选择读取时，写成布尔局部和 <c>ssa.select</c>。
    /// </summary>
    public static SemanticMethod FoldLeftoverMaskSelects(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var masks = new Dictionary<int, SemanticStatement.Assign>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [_, ..] } } assign
                && CompareOperator(name) is not null)
            {
                masks[target.Id] = assign;
            }
        }

        if (masks.Count == 0)
        {
            return method;
        }

        var selectMasks = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Arguments: [var first, _, var last], Name: var select })
            {
                if (select is "arm64.bif" or "arm64.bit")
                {
                    selectMasks.Add(last);
                }
                else if (select == "arm64.bsl")
                {
                    selectMasks.Add(first);
                }
            }
        }

        var definitions = method.Blocks.SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.Count());
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign ? [assign.Value] : SemanticExpressionWalk.Roots(statement);
            foreach (var read in roots.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                if (masks.ContainsKey(read.Id) && !selectMasks.Contains(read))
                {
                    masks.Remove(read.Id);
                }
            }
        }

        var chosen = masks.Keys.Where(id => definitions[id] == 1).ToHashSet();
        if (chosen.Count == 0 || selectMasks.OfType<SemanticExpression.Local>().All(local => !chosen.Contains(local.Id)))
        {
            return method;
        }

        var boolean = new TypeConstraint.Integer(1, Signedness.Unsigned, method.ReturnType.Evidence);
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement =>
                statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var left, .. var rest] } compare
                } assign
                && chosen.Contains(target.Id)
                && CompareOperator(name) is { } op
                    ? assign with
                    {
                        Value = BuildFoldedCompareBinary(name, op, left, rest, boolean, compare.Evidence)
                    }
                    : statement)]
        }).ToList();
        var rewritten = SemanticReachability.WithBlocks(method, blocks);
        return SemanticExpressionMap.Map(rewritten, expression => expression switch
        {
            SemanticExpression.Local local when chosen.Contains(local.Id) => local with { Type = boolean },
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.bif", Arguments: [var whenTrue, var whenFalse, SemanticExpression.Local mask] } select when chosen.Contains(mask.Id) =>
                select with { Name = "ssa.select", Arguments = [mask with { Type = boolean }, whenTrue, whenFalse] },
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.bit", Arguments: [var whenFalse, var whenTrue, SemanticExpression.Local mask] } select when chosen.Contains(mask.Id) =>
                select with { Name = "ssa.select", Arguments = [mask with { Type = boolean }, whenTrue, whenFalse] },
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.bsl", Arguments: [SemanticExpression.Local mask, var whenTrue, var whenFalse] } select when chosen.Contains(mask.Id) =>
                select with { Name = "ssa.select", Arguments = [mask with { Type = boolean }, whenTrue, whenFalse] },
            _ => expression
        });
    }

    private static Signedness? IntCompareSignedness(string intrinsicName) =>
        intrinsicName switch
        {
            "arm64.cmgt" or "arm64.cmge" or "arm64.cmlt" or "arm64.cmle" => Signedness.Signed,
            "arm64.cmhi" or "arm64.cmhs" => Signedness.Unsigned,
            _ => null
        };

    private static SemanticExpression CoerceIntCompareSignedness(
        SemanticExpression operand,
        Signedness? signedness,
        EvidenceSet evidence)
    {
        if (signedness is not { } targetSignedness)
        {
            return operand;
        }

        var width = operand.Type is TypeConstraint.Integer { Width: 64 } ? 64 : 32;
        var targetType = new TypeConstraint.Integer(width, targetSignedness, evidence);
        if (operand.Type is TypeConstraint.Integer existing
            && existing.Width == width
            && existing.Signedness == targetSignedness)
        {
            return operand;
        }

        if (operand is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var raw))
        {
            object converted = targetSignedness == Signedness.Unsigned
                ? (width == 64 ? unchecked((ulong)raw) : unchecked((uint)raw))
                : (width == 64 ? raw : unchecked((int)raw));
            return c with { Value = converted, Type = targetType };
        }

        return new SemanticExpression.Unary("cast", operand, targetType, evidence);
    }

    private static SemanticExpression BuildFoldedCompareBinary(
        string name,
        string op,
        SemanticExpression left,
        ImmutableArray<SemanticExpression> rest,
        TypeConstraint boolean,
        EvidenceSet evidence)
    {
        if (name.StartsWith("arm64.cm", StringComparison.Ordinal))
        {
            var req = IntCompareSignedness(name);
            var lhs = CoerceIntCompareSignedness(NormalizeIntegerOperand(left), req, evidence);
            var rhsRaw = rest is [var r, ..]
                ? NormalizeIntegerOperand(r)
                : new SemanticExpression.Constant(0, new TypeConstraint.Integer(32, Signedness.Signed, evidence), evidence);
            var rhs = CoerceIntCompareSignedness(rhsRaw, req, evidence);
            return new SemanticExpression.Binary(op, lhs, rhs, boolean, evidence);
        }

        return new SemanticExpression.Binary(
            op,
            left,
            rest is [var right, ..]
                ? right
                : left.Type is TypeConstraint.Float { Width: 64 }
                    ? new SemanticExpression.Constant(0d, new TypeConstraint.Float(64, evidence), evidence)
                    : new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence),
            boolean,
            evidence);
    }
}
