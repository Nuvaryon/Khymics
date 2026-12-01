using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// Unity 的 <c>NativeArray&lt;T&gt;</c>：<c>m_Buffer</c> 指向 T 的连续存储，它是 internal 的，调用方的代码读写不到——读写它就是内联进来的
/// 下标访问器（<c>UnsafeUtility.ReadArrayElement&lt;T&gt;(m_Buffer, index)</c> / <c>WriteArrayElement</c>，release 下没有越界检查）。
/// 整颗 T 的 <c>load(m_Buffer + k)</c> / <c>store(v, m_Buffer + k)</c>，k 是 T 体积的倍数：写回 <c>a[k / sizeof(T)]</c> / <c>a[k / sizeof(T)] = v</c>。
/// k 是 <c>i * sizeof(T)</c> 时下标就是 i；k 是按体积步进的字节游标（<c>num += 44</c>）时下标写成 <c>num / 44</c>。
/// 只认读写整颗元素：元素里的单个字段（<c>a[i].f = v</c> 对 NativeArray 编不过）不在这里。AnyRPG NameplateManager 的 RaycastCommand 批处理。
/// </summary>
public static class NativeArrayElementFolding
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var changed = false;
        var mapped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var address, .. var rest], Type: TypeConstraint.ManagedValue { Type: var loaded } } load
                && rest.Length <= 1
                && Displacement(rest) is { } displacement
                && Element(address, displacement, lookup, context) is var (array, arrayType, element, index)
                && TypeKey.SameDefinition(element, loaded))
            {
                changed = true;
                return new SemanticExpression.Call(
                    new MethodKey(arrayType, "get_Item"),
                    "get_Item",
                    array,
                    [index],
                    CallDispatch.Direct,
                    load.Type,
                    load.Evidence,
                    [index.Type]);
            }

            return expression;
        });

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in mapped.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var position = 0; position < block.Statements.Length; position++)
            {
                if (block.Statements[position] is not SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [{ Type: TypeConstraint.ManagedValue { Type: var stored } } value, var address, .. var rest] } store
                    || rest.Length > 1
                    || Displacement(rest) is not { } displacement
                    || Element(address, displacement, lookup, context) is not var (array, arrayType, element, index)
                    || !TypeKey.SameDefinition(element, stored))
                {
                    continue;
                }

                statements ??= block.Statements.ToBuilder();
                statements[position] = new SemanticStatement.Expression(
                    new SemanticExpression.Call(
                        new MethodKey(arrayType, "set_Item"),
                        "set_Item",
                        array,
                        [index, value],
                        CallDispatch.Direct,
                        new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "Void"), store.Evidence),
                        store.Evidence,
                        [index.Type, value.Type]),
                    store.Evidence);
            }

            if (statements is not null)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
                changed = true;
            }
        }

        return !changed
            ? method
            : rewritten.Count == 0 ? mapped : SemanticReachability.KeepReachable(mapped, rewritten);
    }

    private static long? Displacement(ImmutableArray<SemanticExpression> rest) =>
        rest.Length == 0 ? 0 : SemanticConstants.TryInt64(rest[0], out var displacement) ? displacement : null;

    /// <summary>地址 = 某个 NativeArray 的 m_Buffer + 偏移，偏移是元素体积的倍数：那个 NativeArray、它的类型、元素类型和下标。</summary>
    private static (SemanticExpression Array, TypeKey ArrayType, TypeKey Element, SemanticExpression Index)? Element(
        SemanticExpression address,
        long displacement,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var terms = new List<SemanticExpression>();
        var constant = displacement;
        if (!Terms(address, terms, ref constant, 0))
        {
            return null;
        }

        var buffers = terms.Where(term => Buffer(term) is not null).ToList();
        if (buffers is not [var buffer]
            || Buffer(buffer) is not var (array, arrayType, element)
            || lookup.UnboxedInstanceSize(element, context) is not int size
            || size <= 0
            || constant % size != 0)
        {
            return null;
        }

        var evidence = address.Evidence;
        var integer = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var others = terms.Where(term => !ReferenceEquals(term, buffer)).ToList();
        SemanticExpression? index = others switch
        {
            [] => new SemanticExpression.Constant(constant / size, integer, evidence),
            [var offset] => Scaled(offset, size, evidence) is { } scaled
                ? Offset(scaled, constant / size, integer, evidence)
                : constant == 0
                    ? new SemanticExpression.Binary("/", offset, new SemanticExpression.Constant((long)size, offset.Type, evidence), offset.Type, evidence)
                    : null,
            _ => null
        };
        return index is null
            ? null
            : (array, arrayType, element, index.Type is TypeConstraint.Integer { Width: 32 } ? index : new SemanticExpression.Unary("cast", index, integer, evidence));
    }

    /// <summary>加法的各项（<c>+</c>、<c>ptr.add</c>，地址上的转换剥掉），常数项并进 <paramref name="constant"/>。</summary>
    private static bool Terms(SemanticExpression expression, List<SemanticExpression> terms, ref long constant, int depth)
    {
        if (depth > 8)
        {
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+" } sum:
                return Terms(sum.Left, terms, ref constant, depth + 1) && Terms(sum.Right, terms, ref constant, depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] }:
                return Terms(left, terms, ref constant, depth + 1) && Terms(right, terms, ref constant, depth + 1);
            case SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert", Operand: var operand }
                when Buffer(operand) is not null:
                terms.Add(operand);
                return true;
            default:
                if (SemanticConstants.TryInt64(expression, out var value))
                {
                    constant += value;
                    return true;
                }

                terms.Add(expression);
                return true;
        }
    }

    /// <summary><c>a.m_Buffer</c>，a 是 <c>Unity.Collections.NativeArray&lt;T&gt;</c>（值、引用或按引用）。</summary>
    private static (SemanticExpression Array, TypeKey ArrayType, TypeKey Element)? Buffer(SemanticExpression expression) =>
        expression is SemanticExpression.Field { IsStatic: false, Key.Name: "m_Buffer", Receiver: { } array }
        && array.Type switch
        {
            TypeConstraint.ManagedValue { Type: var type } => type,
            TypeConstraint.ManagedReference { Type: var type } => type,
            TypeConstraint.ManagedByRef { Type: var type } => type,
            _ => (TypeKey?)null
        } is { Namespace: "Unity.Collections", Name: "NativeArray`1", GenericArguments: [var element] } arrayType
            ? (array, arrayType, element)
            : null;

    /// <summary>偏移是「下标 × 元素体积」：<c>i * s</c>、<c>i &lt;&lt; log2(s)</c>（可以隔着抬宽），返回下标。</summary>
    private static SemanticExpression? Scaled(SemanticExpression offset, int size, EvidenceSet evidence)
    {
        while (offset is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "cast", Operand: var inner })
        {
            offset = inner;
        }

        return offset switch
        {
            SemanticExpression.Binary { Operator: "*", Left: var left, Right: var right } when SemanticConstants.TryInt64(right, out var factor) && factor == size => left,
            SemanticExpression.Binary { Operator: "*", Left: var left, Right: var right } when SemanticConstants.TryInt64(left, out var factor) && factor == size => right,
            SemanticExpression.Binary { Operator: "<<", Left: var left, Right: var right } when SemanticConstants.TryInt64(right, out var shift) && shift is >= 0 and < 31 && 1L << (int)shift == size => left,
            _ => null
        };
    }

    private static SemanticExpression Offset(SemanticExpression index, long added, TypeConstraint integer, EvidenceSet evidence) =>
        added == 0
            ? index
            : new SemanticExpression.Binary("+", index, new SemanticExpression.Constant(added, integer, evidence), index.Type, evidence);
}
