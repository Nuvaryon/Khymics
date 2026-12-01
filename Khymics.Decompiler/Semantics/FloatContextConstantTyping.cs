using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record FloatContextConstantTypingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 浮点位置上的裸整数常量是位串，不是数值。
///
/// C# 的常量转换在编译期做完（<c>ldc.r4</c> / <c>ldc.r8</c>，ECMA-335 III.3.40），il2cpp 照抄成浮点字面量；
/// clang 在 AArch64 上把浮点字面量放进 FP 寄存器只有按位搬运一条路（<c>mov w8, #0x42c80000; fmov s0, w8</c>、
/// <c>dup v0.2s, w8</c>、字面量池 <c>ldr d0</c>），数值转换一定是 <c>scvtf</c> / <c>ucvtf</c>，在 IR 里是
/// <c>float_convert</c> 一元运算，不会是裸常量。常量来自 GPR、签名在降层之后才解出来（晚分派、反内联），
/// 它就一直定成整数，发射端写成 <c>(float)1120403456</c>（应为 <c>100f</c>）、<c>9218868437227405312L</c>（应为
/// <c>double.PositiveInfinity</c>）。
///
/// 浮点位置：赋值目标、调用 / 构造的形参、数组初始化器的元素、方法返回、浮点运算与比较的另一侧、
/// 以及这些位置上 select 的两臂。位宽一致才换（32 位位串也可以放在零扩展的 64 位常量里），值按 IEEE 重解释。
/// 只依据 ISA 语义与 IR 结构，不看值「像不像」浮点。
///
/// 32 位位置上的 double 常量同理：clang 清零 s 寄存器写的是 <c>movi d0, #0</c>（整个 d 寄存器），HFA 拆 lane 也会拆出
/// <c>0.0</c>，降层就把这个 0 定成了 double。写回 float 字段、float 形参、和 float 一起算时，<c>0.0</c> 编不过（CS0664 / CS1503）。
/// 值在 float 里原样放得下才换（换完是同一个数），放不下的不动。运算的宽度看非常量的那一侧：常量自己的浮点类型不是证据。
/// HFA 的逐 lane 乘除（<c>Vector2.up * 0f</c>）里，标量一侧是 HFA 的元素类型。
/// </summary>
public static class FloatContextConstantTyping
{
    public static FloatContextConstantTypingResult Apply(SemanticMethod method, IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var bitLocals = BitPatternLocals(method, abi);
        var folded = bitLocals.Count;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var rewritten = Rewrite(Retyped(statement, bitLocals), method.ReturnType, abi, ref folded);
                if (!ReferenceEquals(rewritten, statement))
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = rewritten;
                }
            }

            blocks.Add(statements is null ? block : block with { Statements = statements.ToImmutable() });
        }

        return folded == 0
            ? new FloatContextConstantTypingResult(method, 0)
            : new FloatContextConstantTypingResult(AccessPathFolding.WithBlocks(method, blocks), folded);
    }

    /// <summary>
    /// 位串局部：整数类型、每次定义都是整数常量、每次读都落在同一宽度的浮点位置上。两臂各给 GPR 装一个浮点字面量的位串、
    /// 汇合之后才 <c>fmov s0, w8</c> / <c>dup v1.2s, w8</c> 按位搬进 FP 寄存器时，常量在定义处，用的地方只是这个局部，
    /// 上面按位置换裸常量的规则管不到（sa Vehicle 车门铰链的 <c>num = 90f / -90f</c> 给 <c>Mathf.Min(num, 0f)</c>，
    /// g3 MenuGameBombsItem 的 <c>new Vector2(180f, y)</c>，Spiral.Generate 的 ±tan(π/8) 乘 tangent 两条 lane——
    /// 以前都写成 int，按数值转换成了 1.1E9 之类）。有一次读不在浮点位置（索引、整数运算、显式数值转换、取址）就不是位串。
    /// 返回局部号 → 浮点宽度；定义处的常量随后按「赋值目标是浮点」换成 IEEE 字面量。
    /// </summary>
    private static Dictionary<int, int> BitPatternLocals(SemanticMethod method, IAbiLayoutClassifier? abi)
    {
        var widths = new Dictionary<int, int>();
        var rejected = new HashSet<int>();
        var definitions = new Dictionary<int, List<SemanticExpression.Constant>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target } assign:
                    if (IsIntegerLocal(target)
                        && assign.Value is SemanticExpression.Constant { Type: TypeConstraint.Integer { IsCharacter: false } } constant)
                    {
                        if (!definitions.TryGetValue(target.Id, out var list))
                        {
                            definitions[target.Id] = list = [];
                        }

                        list.Add(constant);
                    }
                    else
                    {
                        rejected.Add(target.Id);
                    }

                    Uses(assign.Value, FloatWidth(target.Type), widths, rejected, abi);
                    break;
                case SemanticStatement.Assign assign:
                    Uses(assign.Target, null, widths, rejected, abi);
                    Uses(assign.Value, FloatWidth(assign.Target.Type), widths, rejected, abi);
                    break;
                case SemanticStatement.Return { Value: { } returned }:
                    Uses(returned, FloatWidth(method.ReturnType), widths, rejected, abi);
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Uses(root, null, widths, rejected, abi);
                    }

                    break;
            }
        }

        return widths
            .Where(entry => !rejected.Contains(entry.Key)
                && definitions.TryGetValue(entry.Key, out var constants)
                && constants.All(constant => Bits(constant, (TypeConstraint.Integer)constant.Type, entry.Value) is not null))
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

    private static bool IsIntegerLocal(SemanticExpression.Local local) =>
        local.Type is TypeConstraint.Integer { Width: 32 or 64, IsCharacter: false };

    /// <summary>
    /// 记下表达式里每次读整数局部时所处的位置：<paramref name="context"/> 是这个位置要的浮点宽度（不是浮点位置为 null）。
    /// 浮点位置与上面换裸常量的规则一致：浮点形参、浮点数组初始化器的元素、浮点运算与比较的另一侧、这些位置上 select 的两臂。
    /// </summary>
    private static void Uses(
        SemanticExpression? expression,
        int? context,
        Dictionary<int, int> widths,
        HashSet<int> rejected,
        IAbiLayoutClassifier? abi)
    {
        switch (expression)
        {
            case null:
                return;
            case SemanticExpression.Local local when IsIntegerLocal(local):
                if (context is not { } width || widths.TryGetValue(local.Id, out var seen) && seen != width)
                {
                    rejected.Add(local.Id);
                }
                else
                {
                    widths[local.Id] = width;
                }

                return;
            case SemanticExpression.Call call:
                Uses(call.Receiver, null, widths, rejected, abi);
                Uses(call.StructureReturn, null, widths, rejected, abi);
                ArgumentUses(call.Arguments, call.ParameterTypes, widths, rejected, abi);
                return;
            case SemanticExpression.NewObject created:
                ArgumentUses(
                    created.Arguments,
                    created.ParameterTypes.IsDefaultOrEmpty ? HomogeneousParameters(created, abi) : created.ParameterTypes,
                    widths,
                    rejected,
                    abi);
                return;
            case SemanticExpression.NewArray { HasInitializer: true } array when FloatWidth(array.ElementType) is { } elementWidth:
                foreach (var length in array.Lengths)
                {
                    Uses(length, null, widths, rejected, abi);
                }

                foreach (var element in array.Elements)
                {
                    Uses(element, elementWidth, widths, rejected, abi);
                }

                return;
            case SemanticExpression.Binary binary when IsFloatOperation(binary):
            {
                var operation = binary.Operator is "+f" or "-f" or "*f" or "/f" ? FloatWidth(binary.Type) : null;
                Uses(binary.Left, FloatWidth(binary.Right.Type) ?? operation, widths, rejected, abi);
                Uses(binary.Right, FloatWidth(binary.Left.Type) ?? operation, widths, rejected, abi);
                return;
            }

            case SemanticExpression.RuntimeIntrinsic select when IsSelect(select):
                Uses(select.Arguments[0], null, widths, rejected, abi);
                Uses(select.Arguments[1], context ?? FloatWidth(select.Type), widths, rejected, abi);
                Uses(select.Arguments[2], context ?? FloatWidth(select.Type), widths, rejected, abi);
                return;
            default:
                foreach (var child in SemanticExpressionWalk.Children(expression))
                {
                    Uses(child, null, widths, rejected, abi);
                }

                return;
        }
    }

    private static void ArgumentUses(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters,
        Dictionary<int, int> widths,
        HashSet<int> rejected,
        IAbiLayoutClassifier? abi)
    {
        for (var index = 0; index < arguments.Length; index++)
        {
            Uses(
                arguments[index],
                parameters.IsDefaultOrEmpty || index >= parameters.Length ? null : FloatWidth(parameters[index]),
                widths,
                rejected,
                abi);
        }
    }

    /// <summary>
    /// HFA 的按分量构造（<see cref="HfaValuePacking"/> 由 FP 寄存器的各条 lane 拼成，不带形参类型）：每个分量都是元素类型的浮点
    /// （g3 MenuGameBombsItem.SyncBomb 的 <c>new Vector2(180f, y)</c>）。对象初始化器、元数对不上 HFA 的不算。
    /// </summary>
    private static ImmutableArray<TypeConstraint> HomogeneousParameters(SemanticExpression.NewObject created, IAbiLayoutClassifier? abi) =>
        created.Members.IsDefaultOrEmpty
        && created.Arguments.Length > 1
        && HfaValuePacking.HomogeneousCount(created.Type, abi) == created.Arguments.Length
            ? [.. Enumerable.Repeat(HfaValuePacking.ElementType(created.Type, abi, created.Evidence), created.Arguments.Length)]
            : default;

    /// <summary>把位串局部的每次出现（定义与读）定成同宽浮点。</summary>
    private static SemanticStatement Retyped(SemanticStatement statement, Dictionary<int, int> bitLocals) =>
        bitLocals.Count == 0
            ? statement
            : SemanticExpressionMap.Map(
                statement,
                expression => expression is SemanticExpression.Local local && bitLocals.TryGetValue(local.Id, out var width)
                    ? local with { Type = new TypeConstraint.Float(width, local.Evidence) }
                    : expression);

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        TypeConstraint returnType,
        IAbiLayoutClassifier? abi,
        ref int folded)
    {
        var count = 0;
        var rewritten = SemanticExpressionRewrite.Statement(statement, expression => Expression(expression, abi, ref count));
        switch (rewritten)
        {
            case SemanticStatement.Assign assign
                when FloatWidth(assign.Target.Type) is { } width
                     && InContext(assign.Value, assign.Target.Type, width, ref count) is { } value:
                rewritten = assign with { Value = value };
                break;
            case SemanticStatement.Return { Value: { } returned } ret
                when FloatWidth(returnType) is { } width
                     && InContext(returned, returnType, width, ref count) is { } value:
                rewritten = ret with { Value = value };
                break;
        }

        folded += count;
        return rewritten;
    }

    private static SemanticExpression Expression(SemanticExpression expression, IAbiLayoutClassifier? abi, ref int folded)
    {
        switch (expression)
        {
            case SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call
                when Arguments(call.Arguments, call.ParameterTypes, ref folded) is { } arguments:
                return call with { Arguments = arguments };

            case SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created
                when Arguments(created.Arguments, created.ParameterTypes, ref folded) is { } arguments:
                return created with { Arguments = arguments };

            // HFA 的按分量构造不带形参类型，每个分量是一条 FP lane：裸整数常量同样是位串。以前只有位串局部认这种构造，
            // 常量直接落在分量上（调用绑得晚、fmov 进来的只读段常量没经过局部）时原样写成整数——
            // AnyRPG QuestGiverComponent.SetIndicatorText 的 `new Color(1f, 1064037356, …)`（应为 0.92156863f，静默错码）。
            case SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: true } created
                when HomogeneousParameters(created, abi) is { IsDefaultOrEmpty: false } lanes
                     && Arguments(created.Arguments, lanes, ref folded) is { } arguments:
                return created with { Arguments = arguments };

            case SemanticExpression.NewArray { HasInitializer: true } array
                when FloatWidth(array.ElementType) is { } width:
            {
                var elementType = new TypeConstraint.Float(width, array.Evidence);
                var elements = Arguments(
                    array.Elements,
                    ImmutableArray.CreateRange(Enumerable.Repeat<TypeConstraint>(elementType, array.Elements.Length)),
                    ref folded);
                return elements is null ? expression : array with { Elements = elements.Value };
            }

            case SemanticExpression.Binary binary when LaneScalar(binary, abi, ref folded) is { } scaled:
                return scaled;

            case SemanticExpression.Binary binary when IsFloatOperation(binary):
                return Operands(binary, ref folded);

            case SemanticExpression.RuntimeIntrinsic select
                when IsSelect(select)
                     && (FloatWidth(select.Type) is not null
                         || FloatWidth(select.Arguments[1].Type) is not null
                         || FloatWidth(select.Arguments[2].Type) is not null):
            {
                var type = FloatWidth(select.Type) is not null ? select.Type
                    : FloatWidth(select.Arguments[1].Type) is not null ? select.Arguments[1].Type
                    : select.Arguments[2].Type;
                return InContext(select, type, FloatWidth(type)!.Value, ref folded) ?? expression;
            }

            default:
                return expression;
        }
    }

    /// <summary>
    /// 一侧已是浮点的运算 / 比较：另一侧的裸整数常量就是同宽浮点的位串。<c>+f</c> 这类浮点专用运算两侧都没定型时按结果类型。
    /// </summary>
    private static SemanticExpression Operands(SemanticExpression.Binary binary, ref int folded)
    {
        var leftWidth = FloatWidth(binary.Left.Type);
        var rightWidth = FloatWidth(binary.Right.Type);
        // 常量自带的浮点类型（d 寄存器清零定成的 double）不说明运算的宽度：另一侧不是常量、是浮点时由它定。
        if (binary.Left is SemanticExpression.Constant && binary.Right is not SemanticExpression.Constant && rightWidth is not null)
        {
            leftWidth = null;
        }
        else if (binary.Right is SemanticExpression.Constant && binary.Left is not SemanticExpression.Constant && leftWidth is not null)
        {
            rightWidth = null;
        }

        if (leftWidth is null && rightWidth is null)
        {
            if (binary.Operator is not ("+f" or "-f" or "*f" or "/f") || FloatWidth(binary.Type) is not { } width)
            {
                return binary;
            }

            var left = InContext(binary.Left, binary.Type, width, ref folded);
            var right = InContext(binary.Right, binary.Type, width, ref folded);
            return left is null && right is null
                ? binary
                : binary with { Left = left ?? binary.Left, Right = right ?? binary.Right };
        }

        if (leftWidth is { } fromLeft && rightWidth is null
            && InContext(binary.Right, binary.Left.Type, fromLeft, ref folded) is { } retypedRight)
        {
            return binary with { Right = retypedRight };
        }

        if (rightWidth is { } fromRight && leftWidth is null
            && InContext(binary.Left, binary.Right.Type, fromRight, ref folded) is { } retypedLeft)
        {
            return binary with { Left = retypedLeft };
        }

        return binary;
    }

    /// <summary>
    /// HFA 值与标量的逐 lane 乘除（<c>fmul v0.2s, v1.2s, v2.s[0]</c> 收成的 <c>Vector2.up * c</c>）：标量常量是 HFA 元素类型的值。
    /// 不是这个形状、没有可换的常量时返回 null。
    /// </summary>
    private static SemanticExpression? LaneScalar(SemanticExpression.Binary binary, IAbiLayoutClassifier? abi, ref int folded)
    {
        if (binary.Operator is not ("*f" or "/f"))
        {
            return null;
        }

        (SemanticExpression? aggregate, SemanticExpression.Constant? scalar) = (binary.Left, binary.Right) switch
        {
            (var left, SemanticExpression.Constant right) when HfaValuePacking.HomogeneousCount(left.Type, abi) > 1 => (left, right),
            (SemanticExpression.Constant left, var right) when HfaValuePacking.HomogeneousCount(right.Type, abi) > 1 => (right, left),
            _ => ((SemanticExpression?)null, (SemanticExpression.Constant?)null)
        };
        if (aggregate is null || scalar is null)
        {
            return null;
        }

        var element = HfaValuePacking.ElementType(aggregate.Type, abi, scalar.Evidence);
        if (InContext(scalar, element, FloatWidth(element)!.Value, ref folded) is not { } typed)
        {
            return null;
        }

        return ReferenceEquals(scalar, binary.Right)
            ? binary with { Right = typed }
            : binary with { Left = typed };
    }

    private static ImmutableArray<SemanticExpression>? Arguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters,
        ref int folded)
    {
        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length && index < parameters.Length; index++)
        {
            if (FloatWidth(parameters[index]) is not { } width
                || InContext(arguments[index], parameters[index], width, ref folded) is not { } value)
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = value;
        }

        return builder?.ToImmutable();
    }

    /// <summary>
    /// 浮点位置上的值：裸整数常量换成同一位串的浮点常量；select 两臂各自按这个位置换，select 本身随之定成浮点。
    /// 没有可换的返回 null。
    /// </summary>
    private static SemanticExpression? InContext(SemanticExpression value, TypeConstraint target, int width, ref int folded)
    {
        switch (value)
        {
            case SemanticExpression.Constant { Type: TypeConstraint.Integer { IsCharacter: false } integer } constant
                when Bits(constant, integer, width) is { } bits:
                folded++;
                return constant with
                {
                    // 两臂分别装箱：`c ? float : double` 会先把 float 提升成 double。
                    Value = width == 32
                        ? (object)BitConverter.Int32BitsToSingle(unchecked((int)(uint)bits))
                        : BitConverter.Int64BitsToDouble(unchecked((long)bits)),
                    Type = target
                };

            case SemanticExpression.Constant constant
                when width == 32 && ExactSingle(constant) is { } single:
                folded++;
                return constant with { Value = single, Type = target };

            case SemanticExpression.RuntimeIntrinsic select when IsSelect(select):
            {
                var whenTrue = InContext(select.Arguments[1], target, width, ref folded);
                var whenFalse = InContext(select.Arguments[2], target, width, ref folded);
                if (whenTrue is null && whenFalse is null)
                {
                    return null;
                }

                var arguments = select.Arguments.ToBuilder();
                arguments[1] = whenTrue ?? select.Arguments[1];
                arguments[2] = whenFalse ?? select.Arguments[2];
                return select with
                {
                    Arguments = arguments.ToImmutable(),
                    Type = FloatWidth(select.Type) is not null ? select.Type : target
                };
            }

            default:
                return null;
        }
    }

    /// <summary>
    /// 整数常量在 <paramref name="width"/> 位浮点位置上的位串：32 / 64 位常量（32 位位串也可以装在零扩展的 64 位常量里），
    /// 或任何宽度的 0。位宽对不上返回 null。
    /// </summary>
    private static ulong? Bits(SemanticExpression.Constant constant, TypeConstraint.Integer integer, int width)
    {
        if (constant.Value is not (byte or sbyte or short or ushort or int or uint or long or ulong)
            || !SemanticConstants.TryInt64(constant.Value, out var signed))
        {
            return null;
        }

        var raw = unchecked((ulong)signed);
        if (raw == 0)
        {
            return integer.Width >= 8 ? 0UL : null;
        }

        return (width, integer.Width) switch
        {
            (32, 32) when raw <= uint.MaxValue || signed is >= int.MinValue and < 0 => raw & uint.MaxValue,
            (32, 64) when raw <= uint.MaxValue => raw,
            (64, 64) => raw,
            _ => null
        };
    }

    /// <summary>
    /// double 常量（值是 double，或 64 位浮点类型上的位串）在 float 里原样放得下时的 float 值；放不下、不是 double 返回 null。
    /// 更宽的浮点类型（q 寄存器）上只认 0。
    /// </summary>
    private static float? ExactSingle(SemanticExpression.Constant constant)
    {
        double? wide = constant switch
        {
            { Value: double value } => value,
            { Value: long or ulong, Type: TypeConstraint.Float { Width: >= 64 } floating }
                when SemanticConstants.TryInt64(constant.Value, out var bits) && (floating.Width == 64 || bits == 0) =>
                BitConverter.Int64BitsToDouble(bits),
            _ => null
        };
        return wide is { } number && (double)(float)number == number ? (float)number : null;
    }

    private static bool IsSelect(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic is { Name: "ssa.select" or "cselect", Arguments.Length: 3 };

    /// <summary>
    /// 浮点算术与比较：降层写成 <c>+f</c> / <c>compare.f</c>，条件码折叠之后是 <c>==</c> / <c>&lt;</c> 等。
    /// <c>+</c> 这类整数运算只有结果本身是浮点（折叠趟拼出来的浮点和）才算——结果是整数时那是 GPR 上的整数运算，
    /// 定成浮点的那一侧是错定的，另一侧的常数是整数。位运算不算。
    /// </summary>
    private static bool IsFloatOperation(SemanticExpression.Binary binary) =>
        binary.Operator is "+f" or "-f" or "*f" or "/f" or "compare.f"
            or "==" or "!=" or "<" or "<=" or ">" or ">="
        || binary.Operator is "+" or "-" or "*" or "/" && FloatWidth(binary.Type) is not null;

    /// <summary>浮点类型的位宽：<c>float</c> 32、<c>double</c> 64；不是浮点返回 null。</summary>
    private static int? FloatWidth(TypeConstraint? type) =>
        type switch
        {
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width,
            TypeConstraint.ManagedValue { Type: var key } => FloatWidth(key),
            _ => null
        };

    private static int? FloatWidth(Model.TypeKey type) =>
        type is { Namespace: "System", GenericArguments.IsDefaultOrEmpty: true }
            ? type.Name switch
            {
                "Single" => 32,
                "Double" => 64,
                _ => null
            }
            : null;
}
