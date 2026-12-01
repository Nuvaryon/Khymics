using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// q 寄存器里按 lane 拼出来的向量写进一颗 4 字节浮点字段组成的值：<c>ins v2.s[3], v0.s[0]; str q2, [arr, x9]</c>，
/// 底是 <c>pop.position</c>（Vector3，寄存器里占前 3 条 lane），写到的是 Vector4 元素，源码 <c>new Vector4(p.x, p.y, p.z, pop.radius)</c>。
/// 寄存器的定型跟着底走（<c>val Vector3</c>），写到的地方才说明这是几条 lane 的什么值。按目标的字段顺序逐条 lane 取：插入过的取插入的值，
/// 其余取底的同序号字段（底是 <c>new U(…)</c> 时取实参）。少一条说不清就不动。
/// </summary>
public static class LaneInsertedValueFolding
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var assignments = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .ToLookup(assign => ((SemanticExpression.Local)assign.Target).Id, assign => assign.Value);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign { Value: var value } assign
                    || ValueTarget(assign.Target) is not { } owner)
                {
                    continue;
                }

                var rebuilt = SemanticDefinitions.Deref(value, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" } packed
                    ? Rebuilt(packed, owner, assign.Evidence, lookup, context)
                    : value.Type is TypeConstraint.Float { Width: 128 } && SplatLane(value, assignments, 0) is { } lane
                        ? Broadcast(lane, owner, assign.Evidence, lookup, context)
                        : null;
                if (rebuilt is not null)
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = assign with { Value = rebuilt };
                }
            }

            if (statements is not null)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>写到的地方是哪个值类型：字段 / 局部看自己的类型，数组元素的类型常还没定好，看数组。</summary>
    private static TypeKey? ValueTarget(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.ArrayElement { Array.Type: var array } when ManagedArrayType.TryElement(array, out var element) =>
                ManagedArrayType.KeyOf(element),
            { Type: TypeConstraint.ManagedValue { Type: var type } } => type,
            _ => null
        };

    /// <summary>
    /// 寄存器广播（<c>fmov v4.4s, #1.0</c>）经栈格和循环的 φ 拷贝才写到目标：这颗 q 值每条路上都是同一次广播时，给出那条 lane。
    /// </summary>
    private static SemanticExpression? SplatLane(SemanticExpression value, ILookup<int, SemanticExpression> assignments, int depth)
    {
        if (depth > 8)
        {
            return null;
        }

        if (value is SemanticExpression.RuntimeIntrinsic { Name: "arm64.lane_splat" or "arm64.dup", Arguments: [SemanticExpression.Constant lane, ..] })
        {
            return lane;
        }

        if (value is not SemanticExpression.Local local)
        {
            return null;
        }

        var sources = assignments[local.Id].Where(source => !(source is SemanticExpression.Local copy && copy.Id == local.Id)).ToList();
        return sources is [var only] ? SplatLane(only, assignments, depth + 1) : null;
    }

    /// <summary>目标是几个 4 字节浮点字段拼成的值：每个字段都是那条 lane（<c>new Color(1f, 1f, 1f, 1f)</c>）。</summary>
    private static SemanticExpression? Broadcast(SemanticExpression lane, TypeKey owner, Evidence.EvidenceSet evidence, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (lookup.UnboxedInstanceSize(owner, context) != 16
            || Enumerable.Range(0, 4).Any(position => lookup.FindInstanceField(owner, position * 4, context) is not { Type: TypeConstraint.Float { Width: 32 } }))
        {
            return null;
        }

        var f32 = new TypeConstraint.Float(32, evidence);
        return new SemanticExpression.NewObject(owner, [lane, lane, lane, lane], new TypeConstraint.ManagedValue(owner, evidence), evidence, [f32, f32, f32, f32]);
    }

    private static SemanticExpression? Rebuilt(
        SemanticExpression.RuntimeIntrinsic packed,
        TypeKey owner,
        Evidence.EvidenceSet evidence,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (lookup.UnboxedInstanceSize(owner, context) is not (> 0 and var size) || size % 4 != 0)
        {
            return null;
        }

        var inserted = new Dictionary<long, SemanticExpression>();
        SemanticExpression current = packed;
        while (current is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part", Arguments: [var basis, var at, var lane] })
        {
            if (!SemanticConstants.TryInt64(at, out var position) || lane.Type is not TypeConstraint.Float { Width: 32 })
            {
                return null;
            }

            inserted.TryAdd(position, lane);
            current = basis;
        }

        var arguments = ImmutableArray.CreateBuilder<SemanticExpression>();
        for (var position = 0L; position < size / 4; position++)
        {
            if (lookup.FindInstanceField(owner, position * 4, context) is not { Type: TypeConstraint.Float { Width: 32 } })
            {
                return null;
            }

            if (inserted.TryGetValue(position, out var lane))
            {
                arguments.Add(lane);
                continue;
            }

            if (FromBase(current, position, lookup, context) is not { } kept)
            {
                return null;
            }

            arguments.Add(kept);
        }

        var f32 = new TypeConstraint.Float(32, evidence);
        return new SemanticExpression.NewObject(owner, arguments.ToImmutable(), new TypeConstraint.ManagedValue(owner, evidence), evidence, [.. Enumerable.Repeat<TypeConstraint>(f32, arguments.Count)]);
    }

    private static SemanticExpression? FromBase(SemanticExpression basis, long position, IInstanceFieldLookup lookup, TypeKey context) =>
        basis switch
        {
            SemanticExpression.NewObject { Arguments: var arguments, Members.IsDefaultOrEmpty: true } when position < arguments.Length => arguments[(int)position],
            { Type: TypeConstraint.ManagedValue { Type: var type } } when lookup.FindInstanceField(type, position * 4, context) is { Type: TypeConstraint.Float { Width: 32 } } field =>
                new SemanticExpression.Field(field.Key, basis, false, field.Type, basis.Evidence),
            _ => null
        };
}

/// <summary>
/// 两条 lane 的 NEON 运算（<c>fadd v1.2s, …</c>）写 d 寄存器，上半清零。这颗值打包成 <c>new Vector2(…)</c> 之后，
/// 按 3 分量打包时尾巴读的 lane 2 落在值外面（<c>new Vector3(a, b, load.compound_part(v, 2))</c>）：读到的就是 0。
/// 几条路各打包一次的局部（<c>Vector2 v;</c>，定义不止一处）同样：值类型只有两个 float，第 2 条 lane 就在值外面。
/// 局部的类型只是按读的起点给字段起的名：哪一处定义是比值宽的读（<c>ldr q1, [x0, #0x40]</c> 一次读进 meshBoundsMin 与 meshBoundsMax，
/// 局部定成 Vector2），上面那几条 lane 就是内存里紧跟着的字段，不是 0（spine MeshGenerator.ScaleVertexData 的
/// <c>meshBoundsMax *= scale</c> 以前写成 <c>new Vector2(scale * 0f, scale * 0f)</c>，静默错码）。
/// </summary>
public static class LaneBeyondValueFolding
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var assignments = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .ToLookup(assign => ((SemanticExpression.Local)assign.Target).Id, assign => assign.Value);

        // 哪一处定义（顺着局部拷贝）是一次比 size 宽的读：读宽记在降层的证据里。
        bool DefinedByWiderRead(SemanticExpression.Local local, int size, HashSet<int> seen) =>
            seen.Add(local.Id)
            && assignments[local.Id].Any(source => source is SemanticExpression.Local copy
                ? DefinedByWiderRead(copy, size, seen)
                : WideAccessEvidence.Read(source.Evidence) is { Width: var width } && width > size
                    || source is SemanticExpression.RuntimeIntrinsic { AccessWidth: var accessWidth } && accessWidth > size);

        bool Beyond(SemanticExpression value, long position)
        {
            if (SemanticDefinitions.Deref(value, definitions) is SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, Arguments: var arguments })
            {
                return position >= arguments.Length && arguments.All(argument => argument.Type is TypeConstraint.Float { Width: 32 });
            }

            return value is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var type } } local
                && lookup?.ValueTypeInstanceFields(type, context) is { Length: > 0 } fields
                && position >= fields.Length
                && fields.All(field => field.Type is TypeConstraint.Float { Width: 32 })
                && !DefinedByWiderRead(local, fields.Length * 4, []);
        }

        return SemanticExpressionMap.Map(method, expression =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var value, var lane] } read
            && SemanticConstants.TryInt64(lane, out var position)
            && Beyond(value, position)
                ? new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, read.Evidence), read.Evidence)
                : expression);
    }
}

/// <summary>
/// 移位的结果类型跟着左操作数定成了 bool（<c>hash * 31 + flag</c> 编成 <c>add w12, w12, w21, lsl #5</c>，w21 是 bool 字段）：
/// 移位算的是 0 / 1 这个整数，结果不是 bool，C# 里 bool 也没有移位。
/// </summary>
public static class BooleanShiftTyping
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        return SemanticExpressionMap.Map(method, expression =>
            expression is SemanticExpression.Binary { Operator: "<<", Type: TypeConstraint.Integer { Width: 1 } } shift
                ? shift with { Type = new TypeConstraint.Integer(32, Signedness.Signed, shift.Evidence) }
                : expression);
    }
}

/// <summary>
/// 按位与一个 bool（值只有 0、1）：掩码盖住最低位就是它自己（<c>and w0, w8, #0xff</c> 规范化 bool 实参，写出来是 <c>(bool)((flag ? 1 : 0) &amp; 255)</c>）；
/// 没盖住就是 0（<c>ldr w9, [x8, #0xf0]; and w9, w9, #0xffffff00; str w9, [x8, #0xf0]</c>：清 bool 字段时连后面的填充一起读写，写出来是 <c>((b ? 1 : 0) &amp; -256) != 0</c>）。
/// </summary>
public static class BooleanMaskFolding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = BitZeroLocals(method);
        var definitions = SemanticDefinitions.Collect(method);

        // 寄存器局部可能还按读宽定成 i32（`x9:i32 = o.flag`），定义才说明它是 bool。
        bool IsBoolean(SemanticExpression value) =>
            value.Type is TypeConstraint.Integer { Width: 1 }
            || value is SemanticExpression.Local local
                && definitions.TryGetValue(local.Id, out var definition)
                && definition.Type is TypeConstraint.Integer { Width: 1 };

        var changed = false;
        var mapped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Binary { Operator: "&" } mask)
            {
                return expression;
            }

            var (value, bits) = IsBoolean(mask.Left) && SemanticConstants.TryInt64(mask.Right, out var right)
                ? (mask.Left, right)
                : IsBoolean(mask.Right) && SemanticConstants.TryInt64(mask.Left, out var left)
                    ? (mask.Right, left)
                    : (null, 0L);
            if (value is null
                && (SemanticConstants.TryInt64(mask.Right, out var lowBit) && IsBitOperation(mask.Left)
                    || SemanticConstants.TryInt64(mask.Left, out lowBit) && IsBitOperation(mask.Right))
                && lowBit == 1)
            {
                // 只取最低位的按位运算式（`((x == 0) | ~flag) & 1`）：布尔值拼成的就是那个布尔式，见 BitZero。
                var operand = IsBitOperation(mask.Left) ? mask.Left : mask.Right;
                if (BitZero(operand) is { } logical)
                {
                    changed = true;
                    return logical;
                }
            }

            if (value is null || value is SemanticExpression.Constant)
            {
                return expression;
            }

            if ((bits & 1) != 0)
            {
                changed = true;

                // (~x) & 1 取反的是最低位：布尔上就是 !x。按位取反可能在前一句（`mvn w8, w0; and w1, w8, #1`），此时 x 得是这一句还能读到的值。
                var complement = value is SemanticExpression.Local complemented && definitions.TryGetValue(complemented.Id, out var defined) ? defined : value;
                return complement is SemanticExpression.Unary { Operator: "~", Operand: var flipped }
                    && (ReferenceEquals(complement, value) || flipped is SemanticExpression.Parameter || flipped is SemanticExpression.Local { Id: var flippedId } && definitions.ContainsKey(flippedId))
                    ? new SemanticExpression.Unary("!", flipped, value.Type, mask.Evidence)
                    : value;
            }

            if (!SemanticExpressionWalk.All(value).All(item => item is SemanticExpression.Field or SemanticExpression.Local or SemanticExpression.Parameter))
            {
                return expression;
            }

            changed = true;
            return new SemanticExpression.Constant(0, new TypeConstraint.Integer(1, Signedness.Unsigned, mask.Evidence), mask.Evidence);
        });
        return changed ? mapped : method;
    }

    private static bool IsBitOperation(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "~" } or SemanticExpression.Binary { Operator: "|" or "&" or "^" };

    /// <summary>
    /// 只读最低位的整数局部（每次读都是 <c>t &amp; 1</c>）：定义由布尔值经 <c>~ | &amp; ^</c> 拼成时，最低位就是对应的布尔式（<c>~</c> 是 <c>!</c>）。
    /// SeasonViewSlot.Refresh：<c>orn w9, w9, w8</c> 之后 <c>tst w9, #1</c>，即 <c>x9 = (state.reached == 0) | ~paidTrack; … (x9 &amp; 1) != 0</c>，
    /// 以前留成 <c>Il2CppIntrinsics.Unary&lt;bool&gt;("~", paidTrack)</c>。布尔值只有 0 / 1，按位运算在第 0 位上与逻辑运算一致，高位没人读。
    /// 改写定义、把每次 <c>t &amp; 1</c> 换成 t，不挪动任何式子。
    /// </summary>
    private static SemanticMethod BitZeroLocals(SemanticMethod method)
    {
        var assignments = new Dictionary<int, List<SemanticStatement.Assign>>();
        var reads = new Dictionary<int, int>();
        var masked = new Dictionary<int, int>();
        void Count(SemanticExpression expression)
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
                    break;
                case SemanticExpression.Binary { Operator: "&" } masking when MaskedLocal(masking) is { } maskedLocal:
                    masked[maskedLocal.Id] = masked.GetValueOrDefault(maskedLocal.Id) + 1;
                    break;
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                if (!assignments.TryGetValue(target.Id, out var list))
                {
                    assignments[target.Id] = list = [];
                }

                list.Add(assign);
                foreach (var expression in SemanticExpressionWalk.All(assign.Value))
                {
                    Count(expression);
                }

                continue;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                Count(expression);
            }
        }

        var rewritten = new Dictionary<int, SemanticExpression>();
        foreach (var (id, count) in masked)
        {
            if (reads.GetValueOrDefault(id) == count
                && assignments.TryGetValue(id, out var list)
                && list is [var only]
                && IsBitOperation(only.Value)
                && BitZero(only.Value) is { } logical)
            {
                rewritten[id] = logical;
            }
        }

        if (rewritten.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.Select(block =>
        {
            var statements = block.Statements.Select(statement =>
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && rewritten.TryGetValue(target.Id, out var logical))
                {
                    return assign with { Target = target with { Type = logical.Type }, Value = logical };
                }

                return SemanticExpressionMap.Map(statement, expression =>
                    expression is SemanticExpression.Binary { Operator: "&" } masking
                    && MaskedLocal(masking) is { } read
                    && rewritten.TryGetValue(read.Id, out var value)
                        ? read with { Type = value.Type }
                        : expression);
            }).ToImmutableArray();
            return block with { Statements = statements };
        });
        return AccessPathFolding.WithBlocks(method, blocks);
    }

    /// <summary><c>t &amp; 1</c> 里的 t。</summary>
    private static SemanticExpression.Local? MaskedLocal(SemanticExpression.Binary masking) =>
        (masking.Left, masking.Right) switch
        {
            (SemanticExpression.Local local, SemanticExpression.Constant one) when SemanticConstants.TryInt64(one, out var bit) && bit == 1 => local,
            (SemanticExpression.Constant one, SemanticExpression.Local local) when SemanticConstants.TryInt64(one, out var bit) && bit == 1 => local,
            _ => null
        };

    /// <summary>
    /// 第 0 位：布尔叶子（宽 1 的值、关系运算、<c>!</c>）是它自己，<c>~x</c> 是 <c>!x</c>，<c>| &amp; ^</c> 是同名的逻辑运算（C# 的 bool 有不短路的 | &amp; ^），
    /// 常数取最低位。别的（宽整数的叶子）说不清，返回 null。
    /// </summary>
    private static SemanticExpression? BitZero(SemanticExpression expression)
    {
        var boolean = new TypeConstraint.Integer(1, Signedness.Unsigned, expression.Evidence);
        switch (expression)
        {
            case SemanticExpression.Unary { Operator: "~", Operand: var operand }:
                return BitZero(operand) is { } inner ? Negated(inner, boolean) : null;
            case SemanticExpression.Binary { Operator: "|" or "&" or "^" } logical:
                return BitZero(logical.Left) is { } left && BitZero(logical.Right) is { } right
                    ? new SemanticExpression.Binary(logical.Operator, left, right, boolean, logical.Evidence)
                    : null;
            case SemanticExpression.Constant constant when SemanticConstants.TryInt64(constant, out var bits):
                return new SemanticExpression.Constant((bits & 1) != 0, boolean, constant.Evidence);
            case SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" }:
            case SemanticExpression.Unary { Operator: "!" }:
                return expression;
            case { Type: TypeConstraint.Integer { Width: 1 } }:
            case { Type: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } } }:
                return expression is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.Call
                    ? expression
                    : null;
            default:
                return null;
        }
    }

    private static SemanticExpression Negated(SemanticExpression value, TypeConstraint boolean) =>
        value is SemanticExpression.Unary { Operator: "!", Operand: var inner }
            ? inner
            : new SemanticExpression.Unary("!", value, boolean, value.Evidence);
}
