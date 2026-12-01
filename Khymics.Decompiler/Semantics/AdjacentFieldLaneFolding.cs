using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record AdjacentFieldLaneFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 一条宽读（<c>ldr q</c> / <c>ldp</c>）一次读了几个相邻字段：clang 把 <c>a = s.F; b = s.G; c = s.H;</c> 并成一次 16 字节读，
/// 令牌已经落在第一个字段 F 上时，超出 F 体积的第 k 条 lane 就是同一宿主上偏移 <c>F + k × lane 宽</c> 处、宽度相同的字段
/// （实例字段沿同一个接收者，静态字段在同一个类上）。lane 落在 F 自己里面的不归这里（那是 F 的分量）。
/// 判据只用 metadata 布局与 lane 宽度，不看类型名。
/// </summary>
public static class AdjacentFieldLaneFolding
{
    public static AdjacentFieldLaneFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new AdjacentFieldLaneFoldingResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        var consumerTypes = CollectLocalConsumerTypes(method, lookup, context);
        var stability = new Lazy<SemanticValueStability>(() => new SemanticValueStability(method));
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statementIndex = index;
                var statement = block.Statements[index];
                var topExpectedType = statement switch
                {
                    SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal }
                        when consumerTypes.TryGetValue(targetLocal.Id, out var consumed) => consumed,
                    SemanticStatement.Assign { Target: not SemanticExpression.Local and var nonLocalTarget } => nonLocalTarget.Type,
                    _ => null
                };
                var topValue = statement is SemanticStatement.Assign assign ? assign.Value : null;
                var count = 0;
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => Rewrite(
                        expression,
                        lookup,
                        context,
                        definitions,
                        stability,
                        block.Id,
                        statementIndex,
                        ReferenceEquals(expression, topValue) ? topExpectedType : null,
                        ref count));
                if (count == 0)
                {
                    continue;
                }

                statements ??= block.Statements.ToBuilder();
                statements[index] = next;
                folded += count;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return folded == 0
            ? new AdjacentFieldLaneFoldingResult(method, 0)
            : new AdjacentFieldLaneFoldingResult(AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block))), folded);
    }

    /// <summary>
    /// 仅当某局部的全部读取都是直接赋给同一种类的目标（如 <c>t = load.compound_part(...); obj.field = t;</c>）时，
    /// 记录该消费端类型；用于区分 SIMD 原始位搬运与真正的浮点值消费。
    /// </summary>
    private static Dictionary<int, TypeConstraint> CollectLocalConsumerTypes(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var result = new Dictionary<int, TypeConstraint>();
        var poisoned = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local and var target, Value: SemanticExpression.Local rhs })
            {
                if (Kind(target.Type, lookup, context) == ValueKind.Unclear)
                {
                    poisoned.Add(rhs.Id);
                }
                else if (result.TryGetValue(rhs.Id, out var existing))
                {
                    if (!SameKind(existing, target.Type, lookup, context))
                    {
                        poisoned.Add(rhs.Id);
                    }
                }
                else
                {
                    result[rhs.Id] = target.Type;
                }

                // Target 里的子表达式若读到局部仍算非纯赋值使用。
                foreach (var loc in SemanticExpressionWalk.All(target).OfType<SemanticExpression.Local>())
                {
                    poisoned.Add(loc.Id);
                }

                continue;
            }

            var reads = statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                ? SemanticExpressionWalk.All(value)
                : SemanticExpressionWalk.All(statement);
            foreach (var loc in reads.OfType<SemanticExpression.Local>())
            {
                poisoned.Add(loc.Id);
            }
        }

        foreach (var id in poisoned)
        {
            result.Remove(id);
        }

        return result;
    }

    /// <summary>按需沿定义链解引用局部，仅当到达该局部的每条路径上定义式所读状态均未变时才展开。</summary>
    private static SemanticExpression StableDeref(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Lazy<SemanticValueStability> stability,
        int blockId,
        int statementIndex)
    {
        var current = expression;
        HashSet<int>? visited = null;
        while (current is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined)
            && (visited ??= []).Add(local.Id)
            && stability.Value.IsStableAt(local.Id, defined, blockId, statementIndex))
        {
            current = defined;
        }

        return current;
    }

    /// <param name="definitions">
    /// 宽读的结果先存进局部、局部又已收成第一个字段（<c>load_result = LTGUI.RECT_LEVELS; … compound_part(load_result, 1)</c>，
    /// <c>ldp w9, w8, [static_fields]</c>）：照定义看到那个字段，局部本身不换。
    /// </param>
    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Lazy<SemanticValueStability> stability,
        int blockId,
        int statementIndex,
        TypeConstraint? expectedType,
        ref int folded)
    {
        if (TryHorizontalAdd(expression, lookup, context, definitions, stability, blockId, statementIndex, ref folded) is { } summed)
        {
            return summed;
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var token, var index]
            } part
            || StableDeref(token, definitions, stability, blockId, statementIndex) is not SemanticExpression.Field first
            || !SemanticConstants.TryInt64(index, out var lane)
            || lane < 1
            || Bytes(part.Type, lookup, context) is not (> 0 and <= 8 and var laneBytes)
            || Bytes(first.Type, lookup, context) is not (> 0 and var fieldBytes)
            || lane * laneBytes < fieldBytes
            || Offset(first, lookup) is not { } start
            || Adjacent(first, start + lane * laneBytes, lookup, context) is not { } next
            || Bytes(next.Type, lookup, context) != laneBytes
            || !(SameKind(part.Type, next.Type, lookup, context)
                || expectedType is not null
                    && part.Type is TypeConstraint.Float
                    && SameKind(expectedType, next.Type, lookup, context)
                    && SameKind(first.Type, next.Type, lookup, context)
                    && Bytes(first.Type, lookup, context) == laneBytes))
        {
            return expression;
        }

        folded++;
        return new SemanticExpression.Field(next.Key, first.Receiver, first.IsStatic, next.Type, part.Evidence);
    }

    /// <summary>
    /// <c>ldr q0, [obj, #off]; addv s0, v0.4s</c>：clang 把连续 4 个相邻整数字段的加法并成一次 128 位读加横向求和
    /// （如 <c>weaponPower + shieldPower + enginePower + armorPower</c>）。按指令的向量排布证据（<see cref="VectorFormatEvidence"/>）
    /// 与 metadata 布局逐个校验相邻同宽整数字段后还原为连加。
    /// </summary>
    private static SemanticExpression? TryHorizontalAdd(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Lazy<SemanticValueStability> stability,
        int blockId,
        int statementIndex,
        ref int folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "arm64.addv", Arguments: [var operand] } addv
            || VectorFormatEvidence.Read(addv.Evidence) is not var (elementBytes, count)
            || elementBytes is not (1 or 2 or 4)
            || count is < 2 or > 16
            || StableDeref(operand, definitions, stability, blockId, statementIndex) is not SemanticExpression.Field first
            || Bytes(first.Type, lookup, context) != elementBytes
            || Kind(first.Type, lookup, context) != ValueKind.Integral
            || Offset(first, lookup) is not { } start)
        {
            return null;
        }

        var fields = new SemanticExpression[count];
        fields[0] = first;
        for (var index = 1; index < count; index++)
        {
            if (Adjacent(first, start + (long)index * elementBytes, lookup, context) is not { } next
                || Bytes(next.Type, lookup, context) != elementBytes
                || Kind(next.Type, lookup, context) != ValueKind.Integral)
            {
                return null;
            }

            fields[index] = new SemanticExpression.Field(next.Key, first.Receiver, first.IsStatic, next.Type, addv.Evidence);
        }

        var sumType = addv.Type is TypeConstraint.Integer ? addv.Type : first.Type;
        var acc = fields[0];
        for (var index = 1; index < count; index++)
        {
            acc = new SemanticExpression.Binary("+", acc, fields[index], sumType, addv.Evidence);
        }

        folded++;
        return acc;
    }
    private static long? Offset(SemanticExpression.Field field, IInstanceFieldLookup lookup) =>
        field.IsStatic
            ? (lookup as IStaticFieldLookup)?.StaticFieldOffset(field.Key)
            : lookup.InstanceFieldOffset(field.Key) ?? ValueFieldOffset(field.Key, lookup);

    /// <summary>值类型的字段：InstanceFieldOffset 只答引用类型（含对象头的位移），这里按未装箱布局找。</summary>
    private static long? ValueFieldOffset(FieldKey key, IInstanceFieldLookup lookup)
    {
        if (lookup.IsValueType(key.DeclaringType) != true || lookup.UnboxedInstanceSize(key.DeclaringType) is not { } size)
        {
            return null;
        }

        for (long offset = 0; offset < size; offset++)
        {
            if (lookup.FindInstanceField(key.DeclaringType, offset) is { } found && found.Key == key)
            {
                return offset;
            }
        }

        return null;
    }

    private static InstanceFieldBinding? Adjacent(SemanticExpression.Field field, long offset, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (field.IsStatic)
        {
            return (lookup as IStaticFieldLookup)?.FindStaticField(field.Key.DeclaringType, offset, context);
        }

        // 接收者的静态类型可能比 F 的声明类型更派生（相邻的下一个字段属于派生类）。
        if (field.Receiver?.Type is TypeConstraint.ManagedReference { Type: { } receiverType }
            && lookup.FindInstanceField(receiverType, offset, context) is { } onReceiver)
        {
            return onReceiver;
        }

        return lookup.FindInstanceField(field.Key.DeclaringType, offset, context);
    }

    /// <summary>
    /// lane 的读法与字段的种类一致：浮点 lane 对浮点字段，整数 lane 对整数 / 枚举字段，引用对引用；lane 种类说不清时不认。
    /// 寄存器 lane 被错记到某个字段读上时（SIMD 的分量），旁边那个字段多半对不上种类。
    /// 枚举有时按值类型记（<c>val AlertIOSButton.Type</c>）：metadata 里只有一个整数 <c>value__</c> 的值类型，算整数。
    /// </summary>
    private static bool SameKind(TypeConstraint lane, TypeConstraint field, IInstanceFieldLookup lookup, TypeKey context) =>
        Kind(lane, lookup, context) is var kind && kind != ValueKind.Unclear && kind == Kind(field, lookup, context);

    private enum ValueKind
    {
        Unclear,
        Floating,
        Integral,
        Reference
    }

    private static ValueKind Kind(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) => type switch
    {
        TypeConstraint.Float => ValueKind.Floating,
        TypeConstraint.Integer or TypeConstraint.Enum => ValueKind.Integral,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => ValueKind.Reference,
        TypeConstraint.ManagedValue { Type: var key }
            when lookup.FindInstanceFieldByName(key, "value__", context) is { Type: TypeConstraint.Integer } => ValueKind.Integral,
        _ => ValueKind.Unclear
    };

    /// <summary>值在内存里占的字节数（基元、枚举、引用；值类型按未装箱体积）。说不清为 0。</summary>
    private static int Bytes(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) => type switch
    {
        TypeConstraint.Integer { Width: > 0 and var width } => Math.Max(1, width / 8),
        TypeConstraint.Float { Width: > 0 and var width } => width / 8,
        TypeConstraint.Enum { Underlying.Width: > 0 and var width } => Math.Max(1, width / 8),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        TypeConstraint.ManagedValue { Type: var key } => lookup.UnboxedInstanceSize(key, context) is { } size ? (int)size : 0,
        _ => 0
    };
}
