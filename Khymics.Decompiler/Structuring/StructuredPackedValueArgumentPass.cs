using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 不超过一个寄存器的值类型按值传参，字段是用移位和按位或拼进 x 寄存器的：<c>new WorldSystem(num | ((long)(n &amp; 65535) &lt;&lt; 32), …)</c>，形参是 <c>WorldSystemParams { uint worldSize; ushort numAreasPerAxis; }</c>。
/// 整数接不到结构体形参上（CS1503）。拼法的各段正好落在字段的位移上时写成对象初始化器，没拼的字段是 0。认不出来（段不对位）就不动。
/// </summary>
public sealed class StructuredPackedValueArgumentPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not { } lookup)
        {
            return body;
        }

        var caller = context.Semantic.Method.DeclaringType;
        ImmutableArray<SemanticExpression> Arguments(ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> types)
        {
            if (types.IsDefaultOrEmpty)
            {
                return arguments;
            }

            var result = arguments;
            for (var index = 0; index < arguments.Length && index < types.Length; index++)
            {
                // 基元类型（System.Int32 的 m_value）的值就是寄存器里的数，不按布局拆。
                if (types[index] is TypeConstraint.ManagedValue { Type: { Namespace: "System" } primitive } && IsPrimitive(primitive.Name))
                {
                    continue;
                }

                if (types[index] is TypeConstraint.ManagedValue { Type: var type } declared
                    && arguments[index] is SemanticExpression.Binary { Operator: "|" or "+" } packed
                    && Built(packed, type, declared, lookup, caller) is { } built)
                {
                    result = result.SetItem(index, built);
                }
                else if (types[index] is TypeConstraint.ManagedValue { Type: var literalType } literalDeclared
                    && arguments[index] is SemanticExpression.Constant { Type: TypeConstraint.Integer } constant
                    && Unpacked(constant, literalType, literalDeclared, lookup, caller) is { } unpacked)
                {
                    result = result.SetItem(index, unpacked);
                }
                else if (types[index] is TypeConstraint.ManagedValue { Type: var wordType }
                    && Whole(arguments[index], wordType, lookup, caller) is { } whole)
                {
                    result = result.SetItem(index, whole);
                }
            }

            return result;
        }

        return StructuredExpressionMap.Map(body, node => node switch
        {
            SemanticExpression.Call call => call with { Arguments = Arguments(call.Arguments, call.ParameterTypes) },
            SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true } created => created with { Arguments = Arguments(created.Arguments, created.ParameterTypes) },
            _ => node
        });
    }

    private static bool IsPrimitive(string name) =>
        name is "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "IntPtr" or "UIntPtr" or "Single" or "Double";

    private static SemanticExpression? Built(SemanticExpression.Binary packed, TypeKey type, TypeConstraint declared, IInstanceFieldLookup lookup, TypeKey caller)
    {
        if (lookup.ValueTypeInstanceFields(type, caller) is not { IsDefaultOrEmpty: false } layout
            || lookup.UnboxedInstanceSize(type, caller) is not (> 0 and <= 8))
        {
            return null;
        }

        var parts = new Dictionary<int, SemanticExpression>();
        if (!Split(packed, 0, parts))
        {
            return null;
        }

        var ordered = layout.OrderBy(field => field.Offset).ToArray();
        if (parts.Keys.Any(shift => shift % 8 != 0 || ordered.All(field => field.Offset * 8 != shift)))
        {
            return null;
        }

        var kept = ordered.Where(field => parts.ContainsKey((int)field.Offset * 8)).ToArray();
        return new SemanticExpression.NewObject(type, [.. kept.Select(field => parts[(int)field.Offset * 8])], declared, packed.Evidence, [.. kept.Select(field => field.Type)])
        {
            Members = [.. kept.Select(field => field.Key)]
        };
    }

    /// <summary>
    /// 一次寄存器字读落在小结构体的首字段上、读宽盖住整颗（<c>ldr x1, [x8, #0x20]</c> 读 8 字节的 <c>DesignReward { int count; BombType type; }</c>）：
    /// 降层按起点解成首字段 <c>array[m].count</c>，读宽记在证据里（<see cref="WideAccessEvidence"/>）。传给这个值类型的形参时搬的是那颗值本身，
    /// 不是首字段——写成首字段既接不上形参（CS1503），后面几个字段也丢了。
    /// </summary>
    private static SemanticExpression? Whole(SemanticExpression argument, TypeKey type, IInstanceFieldLookup lookup, TypeKey caller) =>
        argument is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var holder } } receiver } read
        && TypeKey.SameDefinition(holder, type)
        && WideAccessEvidence.Read(read.Evidence) is { Width: var width }
        && lookup.ValueTypeInstanceFields(type, caller) is { IsDefaultOrEmpty: false } layout
        && layout.Any(field => field.Offset == 0 && FieldKey.SameDefinition(field.Key, read.Key))
        && lookup.UnboxedInstanceSize(type, caller) is > 0 and var size
        && width >= size
            ? receiver
            : null;

    /// <summary>
    /// 常量形式的小结构体（<c>IsColorInRange(c, 65535, …)</c> 的第二个实参是 <c>new Color32(255, 255, 0, 0)</c>）：按布局拆开。同一位移上有几个字段（联合）取最窄的。
    /// </summary>
    private static SemanticExpression? Unpacked(SemanticExpression.Constant constant, TypeKey type, TypeConstraint declared, IInstanceFieldLookup lookup, TypeKey caller)
    {
        // 枚举的常量由发射写成成员。
        if (!SemanticConstants.TryInt64(constant, out var bits)
            || lookup.ValueTypeInstanceFields(type, caller) is not { IsDefaultOrEmpty: false } layout
            || layout.Any(field => field.Key.Name == "value__")
            || lookup.UnboxedInstanceSize(type, caller) is not (> 0 and <= 8))
        {
            return null;
        }

        var narrowest = layout
            .Where(field => field.Type is TypeConstraint.Integer or TypeConstraint.Enum)
            .GroupBy(field => field.Offset)
            .Select(group => group.OrderBy(field => field.Type is TypeConstraint.Integer { Width: var width } ? width : 32).First())
            .OrderBy(field => field.Offset)
            .ToArray();
        if (narrowest.Length != layout.Select(field => field.Offset).Distinct().Count())
        {
            return null;
        }

        var kept = new List<(ValueTypeField Field, long Value)>();
        var covered = 0UL;
        foreach (var field in narrowest)
        {
            var width = field.Type is TypeConstraint.Integer { Width: var declaredWidth } ? (declaredWidth == 1 ? 8 : declaredWidth) : 32;
            var mask = width >= 64 ? ulong.MaxValue : (1UL << width) - 1;
            covered |= mask << (field.Offset * 8);
            var part = ((ulong)bits >> (field.Offset * 8)) & mask;
            if (part != 0)
            {
                kept.Add((field, (long)part));
            }
        }

        if (((ulong)bits & ~covered) != 0)
        {
            return null;
        }

        return kept.Count == 0
            ? new SemanticExpression.RuntimeIntrinsic("Default", [], declared, constant.Evidence)
            : new SemanticExpression.NewObject(
                type,
                [.. kept.Select(item => (SemanticExpression)new SemanticExpression.Constant(item.Value, item.Field.Type, constant.Evidence))],
                declared,
                constant.Evidence)
            {
                Members = [.. kept.Select(item => item.Field.Key)]
            };
    }

    private static bool Split(SemanticExpression value, int shift, Dictionary<int, SemanticExpression> parts)
    {
        switch (value)
        {
            case SemanticExpression.Binary { Operator: "|" or "+", Left: var left, Right: var right }:
                return Split(left, shift, parts) && Split(right, shift, parts);
            case SemanticExpression.Binary { Operator: "<<", Left: var shifted, Right: var amount } when SemanticConstants.TryInt64(amount, out var bits) && bits is > 0 and < 64:
                return Split(shifted, shift + (int)bits, parts);
            case SemanticExpression.Binary { Operator: "&", Left: var masked, Right: var mask } when SemanticConstants.TryInt64(mask, out var low) && low > 0 && (low & (low + 1)) == 0:
                return Split(masked, shift, parts);
            case SemanticExpression.Unary { Operator: "cast" or "int_convert" or "zero_extend" or "sign_extend" or "uint_convert", Operand: var operand, Type: TypeConstraint.Integer { Width: 64 } }:
                return Split(operand, shift, parts);
            default:
                return parts.TryAdd(shift, value);
        }
    }
}
