using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ValueContextConstantTypingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 值类型位置上的裸整数常量是那颗值的字节像（<see cref="ValueImageDecoding"/>）。
///
/// 不超过 8 字节的复合类型经一个通用寄存器返回、按值传参（AAPCS64 §6.8.2 C.12、§6.9），寄存器里就是它从起点开始的字节：
/// clang 把 <c>return new FxaaSettings { preset = FxaaPreset.Default }</c> 写成 <c>mov w0, #2; ret</c>，降层之后是 <c>return 2</c>，
/// 发射端把 int 赋给结构体（CS0029），读的人也看不出是哪个字段取了什么值。
///
/// 位置：方法返回、调用 / 构造的按值形参、值类型局部的赋值，以及这些位置上 select 的两臂。值的体积不能超过常量有定义的字节
/// （32 位常量是 W 寄存器的写，高半按 ISA 清零）。字段写在降层就按写宽解了；这里不知道写宽，不碰字段目标。
/// </summary>
public static class ValueContextConstantTyping
{
    public static ValueContextConstantTypingResult Apply(SemanticMethod method, IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (fields is null)
        {
            return new ValueContextConstantTypingResult(method, 0);
        }

        var folded = 0;
        var bodyReturn = AsyncStateMachineFolding.BodyReturnType(method, fields);
        method = TypeRegisterValueLocals(method, fields, bodyReturn, ref folded);
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var rewritten = Rewrite(statement, bodyReturn, fields, ref folded);
                if (!ReferenceEquals(rewritten, statement))
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = rewritten;
                }
            }

            blocks.Add(statements is null ? block : block with { Statements = statements.ToImmutable() });
        }

        return folded == 0
            ? new ValueContextConstantTypingResult(method, 0)
            : new ValueContextConstantTypingResult(AccessPathFolding.WithBlocks(method, blocks), folded);
    }

    /// <summary>
    /// 寄存器里的小值类型（不超过 8 字节的复合类型经一个通用寄存器传递 / 返回，AAPCS64 C.12）：各路给寄存器一个值
    /// （<c>x8 = 0</c> / <c>x8 = new float?(v)</c>）再汇到一处用，降层按寄存器把这个 φ 定成 64 位整数（<c>long num … return (float?)num</c>、
    /// <c>string.Format("{0}%", num)</c>）。寄存器里就是那颗值：每次赋值要么已是这个类型、要么是全零（default），而且只用在值的位置——
    /// <c>return abi.return_cast(x)</c>（返回类型就是它）或抄进同类型的局部——它就是那颗值本身。定成那个类型，返回不再经寄存器重解释；
    /// 零由下面「值类型局部的赋值」那条按字节像解成 default。用在别处（比较、算术、取 lane）的不动。
    /// </summary>
    private static SemanticMethod TypeRegisterValueLocals(SemanticMethod method, IInstanceFieldLookup fields, TypeConstraint? bodyReturn, ref int folded)
    {
        TypeKey? Small(TypeConstraint type) =>
            type is TypeConstraint.ManagedValue { Type: { } key }
            && ValueImageDecoding.IsAggregate(key, fields)
            && fields.UnboxedInstanceSize(key) is > 0 and <= 8
                ? key
                : null;
        var returnKey = bodyReturn is null ? null : Small(bodyReturn);
        var types = new Dictionary<int, TypeConstraint>();
        var rejected = new HashSet<int>();
        var statements = method.Blocks.SelectMany(block => block.Statements).ToArray();
        foreach (var statement in statements)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            if (target.Type is not (TypeConstraint.Integer or TypeConstraint.Unknown))
            {
                rejected.Add(target.Id);
            }
            else if (value is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant, out var bits) && bits == 0
                || value is SemanticExpression.RuntimeIntrinsic { Name: "Default" })
            {
                continue;
            }
            else if (Small(value.Type) is { } key
                && (!types.TryGetValue(target.Id, out var known) || Small(known) is { } previous && TypeKey.SameDefinition(previous, key)))
            {
                types.TryAdd(target.Id, value.Type);
            }
            else
            {
                rejected.Add(target.Id);
            }
        }

        // 返回寄存器：声明的返回类型就是这颗值的类型（闭合实例以它为准）；只有零赋值的也按它定。
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Return
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Local local] }
                })
            {
                if (returnKey is not { } declared
                    || types.TryGetValue(local.Id, out var known) && !(Small(known) is { } held && TypeKey.SameDefinition(held, declared)))
                {
                    rejected.Add(local.Id);
                }
                else
                {
                    types[local.Id] = method.ReturnType;
                }
            }
        }

        foreach (var statement in statements)
        {
            IEnumerable<SemanticExpression> reads;
            switch (statement)
            {
                case SemanticStatement.Return
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Local] }
                }:
                    continue;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } copyKey } },
                    Value: SemanticExpression.Local copied
                }:
                    if (types.TryGetValue(copied.Id, out var held) && !(Small(held) is { } heldKey && TypeKey.SameDefinition(heldKey, copyKey)))
                    {
                        rejected.Add(copied.Id);
                    }

                    continue;
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }:
                    reads = SemanticExpressionWalk.All(value);
                    break;
                default:
                    reads = SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All);
                    break;
            }

            foreach (var read in reads)
            {
                if (read is SemanticExpression.Local local)
                {
                    rejected.Add(local.Id);
                }
            }
        }

        var candidates = types.Where(entry => !rejected.Contains(entry.Key)).ToDictionary(entry => entry.Key, entry => entry.Value);
        if (candidates.Count == 0)
        {
            return method;
        }

        var retyped = 0;
        SemanticExpression Retype(SemanticExpression expression)
        {
            if (expression is SemanticExpression.Local local && candidates.TryGetValue(local.Id, out var type))
            {
                retyped++;
                return local with { Type = type };
            }

            return expression;
        }

        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement =>
                statement is SemanticStatement.Return
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Local local] }
                } ret
                && candidates.TryGetValue(local.Id, out var type)
                    ? ret with { Value = local with { Type = type } }
                    : SemanticExpressionRewrite.Statement(statement, Retype))]
        }).ToList();
        folded += Math.Max(retyped, 1);
        return AccessPathFolding.WithBlocks(method, blocks);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        TypeConstraint? returnType,
        IInstanceFieldLookup fields,
        ref int folded)
    {
        var count = 0;
        var rewritten = SemanticExpressionRewrite.Statement(statement, expression => Expression(expression, fields, ref count));
        switch (rewritten)
        {
            case SemanticStatement.Assign { Target: SemanticExpression.Local local } assign
                when InContext(assign.Value, local.Type, fields, ref count) is { } value:
                rewritten = assign with { Value = value };
                break;
            // 值类型数组的整格写（`str d0, [uv, i, lsl #3]`，d0 是 `fmov` 出来的 8 字节立即数）：元素类型就是这颗值的类型，常量有定义的字节盖得住整个元素才解。
            // x-racer ImageEffects.Quads.GetMesh 的 `uv[i] = new Vector2(0f, 1f)` 曾写成 `FromPointer<Vector2>((long)0.0078125)`。
            case SemanticStatement.Assign { Target: SemanticExpression.ArrayElement { Second: null } element } assign
                when ElementType(element, fields) is { } slot
                     && InContext(assign.Value, slot, fields, ref count) is { } value:
                rewritten = assign with { Target = element with { Type = slot }, Value = value };
                break;
            case SemanticStatement.Return { Value: { } returned } ret
                when returnType is not null && InContext(returned, returnType, fields, ref count) is { } value:
                rewritten = ret with { Value = value };
                break;
        }

        folded += count;
        return rewritten;
    }

    private static byte[] Repeat(ulong bits, int elementBytes, int size)
    {
        var image = new byte[size];
        for (var offset = 0; offset < size; offset++)
        {
            image[offset] = (byte)(bits >> ((offset % elementBytes) * 8));
        }

        return image;
    }

    /// <summary>
    /// 值类型数组元素的类型：元素节点自己带着就用它，否则按数组的类型取（节点上常是 Unknown；数组类型给的非基元元素先按引用，是不是值类型问 metadata）。
    /// </summary>
    private static TypeConstraint? ElementType(SemanticExpression.ArrayElement element, IInstanceFieldLookup fields) =>
        element.Type is TypeConstraint.ManagedValue
            ? element.Type
            : ManagedArrayType.TryElement(element.Array.Type, out var declared)
              && declared is TypeConstraint.ManagedReference { Type: { } key }
              && fields.IsValueType(key) == true
                ? new TypeConstraint.ManagedValue(key, declared.Evidence)
                : null;

    private static SemanticExpression Expression(SemanticExpression expression, IInstanceFieldLookup fields, ref int folded)
    {
        switch (expression)
        {
            case SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call
                when Arguments(call.Arguments, call.ParameterTypes, fields, ref folded) is { } arguments:
                return call with { Arguments = arguments };

            case SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created
                when Arguments(created.Arguments, created.ParameterTypes, fields, ref folded) is { } arguments:
                return created with { Arguments = arguments };

            default:
                return expression;
        }
    }

    private static ImmutableArray<SemanticExpression>? Arguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameters,
        IInstanceFieldLookup fields,
        ref int folded)
    {
        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var index = 0; index < arguments.Length && index < parameters.Length; index++)
        {
            if (InContext(arguments[index], parameters[index], fields, ref folded) is not { } value)
            {
                continue;
            }

            builder ??= arguments.ToBuilder();
            builder[index] = value;
        }

        return builder?.ToImmutable();
    }

    /// <summary>
    /// 值类型位置上的值：裸整数常量解成 <c>new T { … }</c>；select 两臂各自按这个位置解。没有可解的返回 null。
    /// 引用位置（类、接口、数组、字符串）上的裸整数 0 是空引用（<c>mov x1, xzr</c>）：尾部复制进两条路之后，
    /// <c>"…" + objectType?.ToString()</c> 的空臂（φ 的那一路 <c>x1 = 0</c>）原来写成 <c>"…" + 0L</c>（XmlNodeConverter.ReadJson）。
    /// </summary>
    private static SemanticExpression? InContext(
        SemanticExpression value,
        TypeConstraint target,
        IInstanceFieldLookup fields,
        ref int folded)
    {
        if (target is TypeConstraint.ManagedReference { Type: { } referenced }
            && fields.IsValueType(referenced) is false)
        {
            return NullInContext(value, target, ref folded);
        }

        if (target is not TypeConstraint.ManagedValue { Type: { } type }
            || !ValueImageDecoding.IsAggregate(type, fields)
            || fields.UnboxedInstanceSize(type) is not int size)
        {
            return null;
        }

        switch (value)
        {
            case SemanticExpression.Constant constant
                when ValueImageDecoding.TryImage(constant, out var image, out var defined)
                     && size <= defined
                     && ValueImageDecoding.Whole(type, image.AsSpan(0, size), fields, null, constant.Evidence) is { } whole:
                folded++;
                return whole;

            // 常量广播（`fmov v0.2s, #1.0` / `movi`）写进不超过 8 字节的值：广播至少两条 lane、8 个字节，前 8 个字节就是元素位型一遍遍铺开，
            // 和几条 lane 无关（x-racer ImageEffects.Quads.GetMesh 的 `uv[i] = new Vector2(1f, 1f)`）。更宽的值要看写的是 d 还是 q，不在这里解。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat", Arguments: [SemanticExpression.Constant element], AccessWidth: var elementBytes } splat
                when size <= 8
                     && elementBytes is 1 or 2 or 4 or 8
                     && size % elementBytes == 0
                     && ValueImageDecoding.SplatElementBits(element, elementBytes) is { } bits
                     && ValueImageDecoding.Whole(type, Repeat(bits, elementBytes, size), fields, null, splat.Evidence) is { } splatted:
                folded++;
                return splatted;

            // 降层把返回寄存器按签名重解释成 abi.return_cast(x0)：解出整颗值之后这层重解释就不需要了。
            case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var register] }
                when InContext(register, target, fields, ref folded) is { } decoded:
                return decoded;

            // 寄存器里超出值体积的那些位没有定义（AAPCS64 C.12）：clang 把 4 字节的 Color32 再返回出去之前
            // `and x0, x0, #0xffffffff` 清掉它们。掩码恰好盖住这颗值的全部字节、另一侧已经是这个类型时，就是这颗值本身。
            case SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right }
                when size < 8
                     && (SemanticConstants.TryInt64(left, out var mask) ? right : SemanticConstants.TryInt64(right, out mask) ? left : null) is { } masked
                     && unchecked((ulong)mask) == (1UL << (size * 8)) - 1
                     && masked.Type is TypeConstraint.ManagedValue { Type: { } maskedType }
                     && TypeKey.SameDefinition(maskedType, type):
                folded++;
                return masked;

            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments.Length: 3 } select:
            {
                var whenTrue = InContext(select.Arguments[1], target, fields, ref folded);
                var whenFalse = InContext(select.Arguments[2], target, fields, ref folded);
                if (whenTrue is null && whenFalse is null)
                {
                    return null;
                }

                var arguments = select.Arguments.ToBuilder();
                arguments[1] = whenTrue ?? select.Arguments[1];
                arguments[2] = whenFalse ?? select.Arguments[2];
                return select with { Arguments = arguments.ToImmutable(), Type = target };
            }

            default:
                return null;
        }
    }

    private static SemanticExpression? NullInContext(SemanticExpression value, TypeConstraint target, ref int folded)
    {
        switch (value)
        {
            case SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Unknown } zero
                when SemanticConstants.TryInt64(zero, out var bits) && bits == 0:
                folded++;
                return zero with { Type = target };

            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments.Length: 3 } select:
            {
                var whenTrue = NullInContext(select.Arguments[1], target, ref folded);
                var whenFalse = NullInContext(select.Arguments[2], target, ref folded);
                if (whenTrue is null && whenFalse is null)
                {
                    return null;
                }

                var arguments = select.Arguments.ToBuilder();
                arguments[1] = whenTrue ?? select.Arguments[1];
                arguments[2] = whenFalse ?? select.Arguments[2];
                return select with { Arguments = arguments.ToImmutable() };
            }

            default:
                return null;
        }
    }
}
