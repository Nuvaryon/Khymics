using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 一颗值类型 S 的值整颗拷进另一种值类型 T 的存储（同样大小的 <c>ldr q0 / str q0</c>，两边各按自己的类型解出来）：
/// Cinemachine CinemachineSmoothPath.UpdateControlPoints 的 <c>m_ControlPoints1[j] = ctrl1[j]</c>（Waypoint ← Vector4），以前写成
/// <c>(Waypoint)ctrl1[j]</c>（CS0030；源码是 <c>new Waypoint { position = ctrl1[j], roll = ctrl1[j].w }</c>）。
/// 两边按叶子（位移 + 标量类型）摊平：T 的每个叶子在 S 里都有同位移、同类型的叶子时，拷贝就是逐叶子赋值——按 T 的字段次序构造
/// （结构体字段递归按位置构造，后面认成 <c>new Vector3(x, y, z)</c> / 对象初始化器）。叶子对不上（同一位移上一边是 int 一边是 float）、
/// 量不出布局、值不是纯的读（局部 / 形参 / 字段 / 数组元素，可以重复取）就不动。只看赋值的两边和调用 / 构造的实参与形参。
/// </summary>
internal static class ValueTypeReinterpretation
{
    public static SemanticMethod Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IMethodDeclarationLookup? methodLookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        SemanticExpression Coerce(SemanticExpression value, TypeConstraint wanted) =>
            wanted is TypeConstraint.ManagedValue { Type: var target }
            && value.Type is TypeConstraint.ManagedValue { Type: var source }
            && !TypeKey.SameDefinition(target, source)
            // 泛型实例的键有打印形（`ValueTuple<object, int, DateTime, object>`，实参只有短名）和 metadata 形两种拼法，同一个类型也可能判成两个：
            // 那就把一次整颗拷贝拆成了按字段重建（UniTask WeakDictionary.ToList 曾写成 `new ValueTuple<…>(…, new DateTime(entry.Value.Item3._dateData), …)`，私有字段 CS0122）。
            // 身份说不准，只对非泛型的值类型做。
            && !IsGeneric(target)
            && !IsGeneric(source)
            && IsPureRead(value)
            && Rebuild(value, target, source, lookup, methodLookup, context) is { } rebuilt
                ? rebuilt
                : value;

        SemanticExpression Arguments(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Call { ParameterTypes: { IsDefaultOrEmpty: false } parameters } call
                    when call.Arguments.Length == parameters.Length =>
                    call.Arguments.Select((argument, index) => Coerce(argument, parameters[index])).ToImmutableArray() is var arguments
                    && !Same(arguments, call.Arguments)
                        ? call with { Arguments = arguments }
                        : expression,
                SemanticExpression.NewObject { ParameterTypes: { IsDefaultOrEmpty: false } parameters } created
                    when created.Arguments.Length == parameters.Length =>
                    created.Arguments.Select((argument, index) => Coerce(argument, parameters[index])).ToImmutableArray() is var arguments
                    && !Same(arguments, created.Arguments)
                        ? created with { Arguments = arguments }
                        : expression,
                _ => expression
            };

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = SemanticExpressionRewrite.Statement(statements[index], Arguments);
                if (statement is SemanticStatement.Assign { Target: var target, Value: var value } assign
                    && Coerce(value, target.Type) is var coerced
                    && !ReferenceEquals(coerced, value))
                {
                    statement = assign with { Value = coerced };
                }

                if (!ReferenceEquals(statement, statements[index]))
                {
                    statements[index] = statement;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool IsGeneric(TypeKey type) =>
        type.IsConstructed || type.Name.Contains('<', StringComparison.Ordinal) || type.Name.Contains('`', StringComparison.Ordinal);

    private static bool Same(ImmutableArray<SemanticExpression> left, ImmutableArray<SemanticExpression> right) =>
        left.Length == right.Length && left.Zip(right).All(pair => ReferenceEquals(pair.First, pair.Second));

    /// <summary>可以重复取的读：局部、形参、它们（和 this）上的字段链、下标是常量或局部的数组元素。</summary>
    private static bool IsPureRead(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsPureRead(receiver),
            SemanticExpression.ArrayElement { Second: null } element =>
                IsPureRead(element.Array) && element.Index is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant,
            _ => false
        };

    /// <summary>按 T 的字段次序、从 S 的同位移同类型叶子构造一颗 T；存在显式重叠联合字段或叶子对不上就是 null。</summary>
    private static SemanticExpression? Rebuild(
        SemanticExpression value,
        TypeKey target,
        TypeKey source,
        IInstanceFieldLookup lookup,
        IMethodDeclarationLookup? methodLookup,
        TypeKey context)
    {
        // 基元与枚举是标量本身（Int64 的 m_value、枚举的 value__ 不是能逐个写的字段），不按字段重建。
        if (FactDbSemanticAdapters.IsPrimitiveValueType(target)
            || FactDbSemanticAdapters.IsPrimitiveValueType(source)
            || lookup.ValueTypeInstanceFields(target, context) is { } targetLayout && (ValueImageDecoding.IsEnumLayout(targetLayout) || HasOverlappingFields(targetLayout, lookup, context))
            || lookup.ValueTypeInstanceFields(source, context) is { } sourceLayout && (ValueImageDecoding.IsEnumLayout(sourceLayout) || HasOverlappingFields(sourceLayout, lookup, context))
            || lookup.UnboxedInstanceSize(target, context) is not { } size
            || lookup.UnboxedInstanceSize(source, context) != size
            || Leaves(source, 0, lookup, context, depth: 0) is not { Count: > 0 } sourceLeaves)
        {
            return null;
        }

        var byOffset = new Dictionary<long, (ImmutableArray<FieldKey> Path, TypeConstraint Type)>();
        foreach (var leaf in sourceLeaves)
        {
            // 若同偏移存在多个叶子（嵌套联合重叠），不能安全重建。
            if (!byOffset.TryAdd(leaf.Offset, (leaf.Path, leaf.Type)))
            {
                return null;
            }
        }

        // 来源里同一位移上就有一颗同种值类型的字段（两边都有 Vector3 position）：整颗取它，不往里拆成 `new Vector3(p.x, p.y, p.z)`——
        // 往里拆还可能拆到私有字段上（DateTime 只有 _dateData）。
        var wholes = new Dictionary<(long Offset, string Type), ImmutableArray<FieldKey>>();
        Nested(source, 0, [], 0);
        void Nested(TypeKey type, long start, ImmutableArray<FieldKey> path, int depth)
        {
            if (depth > 4 || lookup.ValueTypeInstanceFields(type, context) is not { IsDefaultOrEmpty: false } fields)
            {
                return;
            }

            foreach (var field in fields)
            {
                if (field.Type is TypeConstraint.ManagedValue { Type: var nested })
                {
                    var at = start + field.Offset;
                    var nestedPath = path.Add(field.Key);
                    wholes.TryAdd((at, nested.FullName), nestedPath);
                    Nested(nested, at, nestedPath, depth + 1);
                }
            }
        }

        return Build(target, 0, depth: 0);

        SemanticExpression? Build(TypeKey type, long start, int depth)
        {
            if (depth > 4
                || lookup.ValueTypeInstanceFields(type, context) is not { IsDefaultOrEmpty: false } fields
                || HasOverlappingFields(fields, lookup, context))
            {
                return null;
            }

            var ordered = fields.OrderBy(field => field.Offset).ToArray();
            var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(ordered.Length);
            var parameters = ImmutableArray.CreateBuilder<TypeConstraint>(ordered.Length);
            var members = ImmutableArray.CreateBuilder<FieldKey>(ordered.Length);
            foreach (var field in ordered)
            {
                var at = start + field.Offset;
                SemanticExpression? argument = field.Type switch
                {
                    TypeConstraint.ManagedValue { Type: var whole } when wholes.TryGetValue((at, whole.FullName), out var wholePath) =>
                        wholePath.Aggregate(value, (receiver, key) => new SemanticExpression.Field(key, receiver, false, NodeType(key), value.Evidence)),
                    TypeConstraint.ManagedValue { Type: var nested } when lookup.ValueTypeInstanceFields(nested, context) is not [{ Key.Name: "value__" }] =>
                        Build(nested, at, depth + 1),
                    _ => byOffset.TryGetValue(at, out var leaf) && TypeConstraintShape.Same(leaf.Type, field.Type)
                        ? leaf.Path.Aggregate(value, (receiver, key) => new SemanticExpression.Field(key, receiver, false, FieldType(key, leaf), value.Evidence))
                        : null
                };
                if (argument is null)
                {
                    return null;
                }

                arguments.Add(argument);
                parameters.Add(field.Type);
                members.Add(field.Key);
            }

            var constraint = new TypeConstraint.ManagedValue(type, value.Evidence);
            var paramArray = parameters.MoveToImmutable();
            // 仅当元数据确认存在同签名位置构造函数时才发位置构造，否则发成员对象初始化器 `new T { f0 = a0, ... }`，
            // 彻底杜绝构造器缺失或参数顺序与字段偏移顺序不一致造成的静默参数错位。
            var hasMatchingCtor = methodLookup is null
                || methodLookup.DeclaresMethod(type, ".ctor", isStatic: false, paramArray.Cast<TypeConstraint?>().ToArray());
            return hasMatchingCtor
                ? new SemanticExpression.NewObject(type, arguments.MoveToImmutable(), constraint, value.Evidence, paramArray)
                : new SemanticExpression.NewObject(type, arguments.MoveToImmutable(), constraint, value.Evidence, paramArray)
                {
                    Members = members.MoveToImmutable()
                };
        }

        // 整颗取的那一层（值类型字段）：类型按 metadata 查。
        TypeConstraint NodeType(FieldKey key) =>
            lookup.ValueTypeInstanceFields(key.DeclaringType, context)?.FirstOrDefault(field => field.Key.Name == key.Name)?.Type
                ?? new TypeConstraint.Unknown(value.Evidence);

        // 叶子路径上中间几层的类型按 metadata 查；最后一层就是叶子的类型。
        TypeConstraint FieldType(FieldKey key, (ImmutableArray<FieldKey> Path, TypeConstraint Type) leaf) =>
            key.Equals(leaf.Path[^1])
                ? leaf.Type
                : lookup.ValueTypeInstanceFields(key.DeclaringType, context)?.FirstOrDefault(field => field.Key.Name == key.Name)?.Type
                    ?? new TypeConstraint.Unknown(value.Evidence);
    }

    /// <summary>检查值类型是否存在 [StructLayout(Explicit)] 字段区间重叠。</summary>
    private static bool HasOverlappingFields(
        ImmutableArray<ValueTypeField> fields,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (fields.Length <= 1)
        {
            return false;
        }

        var ordered = fields.OrderBy(field => field.Offset).ToArray();
        for (var i = 0; i + 1 < ordered.Length; i++)
        {
            var current = ordered[i];
            var next = ordered[i + 1];
            var currentWidth = FieldSpanBytes(current.Type, lookup, context);
            if (next.Offset < current.Offset + currentWidth)
            {
                return true;
            }
        }

        return false;
    }

    private static int FieldSpanBytes(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer { Width: > 0 } integer => Math.Max(1, integer.Width / 8),
        TypeConstraint.Float { Width: > 0 } floating => Math.Max(1, floating.Width / 8),
        TypeConstraint.Enum enumeration => Math.Max(1, enumeration.Underlying.Width / 8),
        TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => 8,
        TypeConstraint.ManagedValue { Type: var nested } => lookup.UnboxedInstanceSize(nested, context) is > 0 and var size ? size : 1,
        _ => 1
    };

    /// <summary>值类型摊平成叶子（不再是结构体的字段；枚举是叶子）：路径、相对起点的位移、类型。量不出就是 null。</summary>
    private static List<(ImmutableArray<FieldKey> Path, long Offset, TypeConstraint Type)>? Leaves(TypeKey type, long start, IInstanceFieldLookup lookup, TypeKey context, int depth)
    {
        if (depth > 4 || lookup.ValueTypeInstanceFields(type, context) is not { IsDefaultOrEmpty: false } fields)
        {
            return null;
        }

        var leaves = new List<(ImmutableArray<FieldKey>, long, TypeConstraint)>();
        foreach (var field in fields)
        {
            if (field.Type is TypeConstraint.ManagedValue { Type: var nested } && lookup.ValueTypeInstanceFields(nested, context) is not [{ Key.Name: "value__" }])
            {
                if (Leaves(nested, start + field.Offset, lookup, context, depth + 1) is not { } inner)
                {
                    return null;
                }

                leaves.AddRange(inner.Select(leaf => (leaf.Path.Insert(0, field.Key), leaf.Offset, leaf.Type)));
                continue;
            }

            leaves.Add(([field.Key], start + field.Offset, field.Type));
        }

        return leaves;
    }
}
