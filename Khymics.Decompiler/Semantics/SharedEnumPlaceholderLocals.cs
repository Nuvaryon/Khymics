using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 按底层整数共享的枚举实参（il2cpp 的 <c>Int32Enum</c> 一族，见 <see cref="SharedGenericPlaceholders"/>）漏到了局部的定型上：
/// <c>Nullable&lt;Formatting&gt;</c> 的共享实现是 <c>Nullable&lt;Int32Enum&gt;</c>，局部按共享实例定了型，发射成 <c>Int32Enum? x</c>
/// （Newtonsoft JsonSerializer.SerializeInternal 的 <c>Formatting? previousFormatting</c> 一类，CS0122 十九处）。
/// 按这颗局部装进去的值、交出去的位置统一出闭合的枚举 E：
/// <list type="bullet">
/// <item><c>L = new Nullable&lt;P&gt;(e.value__)</c> / <c>new Nullable&lt;P&gt;(e)</c>、<c>L = e</c>：e 是枚举 E；</item>
/// <item><c>L.GetValueOrDefault()</c> / <c>L.get_Value()</c> / L 本身交给定型为 E（或 E?）的形参、写进 E 的存储；</item>
/// <item>互相赋值的占位局部（<c>v = L.GetValueOrDefault()</c>）并成一组，一组说同一个 E。</item>
/// </list>
/// 一组里各处说的 E 都一样、E 的底层与占位同宽同号才换：局部的类型、构造的类型（实参换成 e 本身）、取值调用的声明类型与结果。
/// 一处证据也没有、或证据打架就不动。
/// </summary>
internal static class SharedEnumPlaceholderLocals
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var placeholders = new Dictionary<int, (TypeKey Placeholder, TypeKey? Nullable)>();
        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.Local local && !placeholders.ContainsKey(local.Id) && PlaceholderForm(local.Type) is { } form)
            {
                placeholders[local.Id] = form;
            }
        }

        if (placeholders.Count == 0)
        {
            return method;
        }

        var parent = placeholders.Keys.ToDictionary(id => id, id => id);
        int Find(int id)
        {
            while (parent[id] != id)
            {
                parent[id] = parent[parent[id]];
                id = parent[id];
            }

            return id;
        }

        var witnesses = new Dictionary<int, List<TypeKey>>();
        void Witness(int id, TypeKey? enumType)
        {
            if (enumType is not { } closed)
            {
                return;
            }

            if (!witnesses.TryGetValue(id, out var list))
            {
                witnesses[id] = list = [];
            }

            list.Add(closed);
        }

        // 取出值：L.GetValueOrDefault() / L.get_Value()（可空形式）或 L 本身（直接形式）。
        int? Source(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Local local when placeholders.TryGetValue(local.Id, out var form) && form.Nullable is null => local.Id,
                SemanticExpression.Call { Receiver: SemanticExpression.Local receiver, Method.Name: "GetValueOrDefault" or "get_Value", Arguments.IsDefaultOrEmpty: true }
                    when placeholders.TryGetValue(receiver.Id, out var form) && form.Nullable is not null => receiver.Id,
                // Nullable 的私有字段读（发射时才写成 GetValueOrDefault()）。
                SemanticExpression.Field { IsStatic: false, Key.Name: "value", Receiver: SemanticExpression.Local receiver }
                    when placeholders.TryGetValue(receiver.Id, out var form) && form.Nullable is not null => receiver.Id,
                _ => null
            };

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                && placeholders.TryGetValue(target.Id, out var targetForm))
            {
                if (Source(value) is { } linked && targetForm.Nullable is null)
                {
                    parent[Find(linked)] = Find(target.Id);
                }
                else if (value is SemanticExpression.Local { Id: var other } && placeholders.ContainsKey(other))
                {
                    parent[Find(other)] = Find(target.Id);
                }
                else
                {
                    Witness(target.Id, StoredEnum(value, targetForm, lookup, context));
                }
            }

            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                // 和 E 做按位运算 / 比较：另一侧说的 E（`valueOrDefault | (int)jsonSchemaType`）。
                if (node is SemanticExpression.Binary { Operator: "|" or "&" or "^" or "==" or "!=" } binary)
                {
                    if (Source(binary.Left) is { } leftSide)
                    {
                        Witness(leftSide, ClosedEnum(binary.Right.Type, lookup, context));
                    }

                    if (Source(binary.Right) is { } rightSide)
                    {
                        Witness(rightSide, ClosedEnum(binary.Left.Type, lookup, context));
                    }
                }

                // 交给形参（方法或构造函数的）：形参说的 E（或 E?）。
                var (arguments, parameters) = node switch
                {
                    SemanticExpression.Call call => (call.Arguments, call.ParameterTypes),
                    SemanticExpression.NewObject created => (created.Arguments, created.ParameterTypes),
                    _ => (default(ImmutableArray<SemanticExpression>), default(ImmutableArray<TypeConstraint>))
                };
                if (arguments.IsDefaultOrEmpty || parameters.IsDefaultOrEmpty)
                {
                    continue;
                }

                for (var index = 0; index < arguments.Length && index < parameters.Length; index++)
                {
                    if (Source(arguments[index]) is { } passed)
                    {
                        Witness(passed, ClosedEnum(parameters[index], lookup, context));
                    }
                    else if (arguments[index] is SemanticExpression.Local { Id: var whole } && placeholders.TryGetValue(whole, out var wholeForm) && wholeForm.Nullable is not null)
                    {
                        Witness(whole, NullableArgument(parameters[index]) is { } nullableArgument ? ClosedEnum(nullableArgument, lookup, context) : null);
                    }
                }
            }

            // 写进存储（字段、数组元素、别的局部）：存储的类型说的 E。
            if (statement is SemanticStatement.Assign { Target: var storage, Value: var stored }
                && Source(stored) is { } written
                && storage is not SemanticExpression.Local)
            {
                Witness(written, ClosedEnum(storage.Type, lookup, context));
            }
        }

        var chosen = new Dictionary<int, TypeKey>();
        foreach (var group in placeholders.Keys.GroupBy(Find))
        {
            var said = group.SelectMany(id => witnesses.GetValueOrDefault(id) ?? []).ToList();
            if (said.Count == 0
                || said.Any(other => !TypeKey.SameDefinition(other, said[0]))
                || group.Select(id => placeholders[id].Placeholder).Distinct().Count() != 1
                || !SameUnderlying(said[0], placeholders[group.First()].Placeholder, lookup, context))
            {
                continue;
            }

            foreach (var id in group)
            {
                chosen[id] = said[0];
            }
        }

        if (chosen.Count == 0)
        {
            return method;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ENUMPLACEHOLDER") == "1")
        {
            foreach (var (id, closed) in chosen)
            {
                Console.Error.WriteLine($"[enum-placeholder] {method.Method} 局部 {id}: {placeholders[id].Placeholder.Name} → {closed.FullName}");
            }
        }

        TypeConstraint Retyped(int id, TypeConstraint original) =>
            placeholders[id].Nullable is { } nullable
                ? new TypeConstraint.ManagedValue(nullable with { GenericArguments = [chosen[id]] }, original.Evidence)
                : new TypeConstraint.ManagedValue(chosen[id], original.Evidence);

        SemanticExpression Rewrite(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Local local when chosen.ContainsKey(local.Id) => local with { Type = Retyped(local.Id, local.Type) },
                SemanticExpression.Call { Receiver: SemanticExpression.Local receiver, Method: { } key } call
                    when chosen.TryGetValue(receiver.Id, out var closed) && placeholders[receiver.Id].Nullable is { } nullable
                        && key.Name is "GetValueOrDefault" or "get_Value" or "get_HasValue" =>
                    call with
                    {
                        Method = key with { DeclaringType = nullable with { GenericArguments = [closed] } },
                        Type = key.Name == "get_HasValue" ? call.Type : new TypeConstraint.ManagedValue(closed, call.Type.Evidence)
                    },
                SemanticExpression.Field { IsStatic: false, Key: { Name: "value" or "hasValue" } fieldKey, Receiver: SemanticExpression.Local receiver } field
                    when chosen.TryGetValue(receiver.Id, out var closedField) && placeholders[receiver.Id].Nullable is { } nullableField =>
                    field with
                    {
                        Key = fieldKey with { DeclaringType = nullableField with { GenericArguments = [closedField] } },
                        Type = fieldKey.Name == "value" ? new TypeConstraint.ManagedValue(closedField, field.Type.Evidence) : field.Type
                    },
                _ => expression
            };

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = statements[index];
                // 构造：new Nullable<P>(e.value__) → new Nullable<E>(e)。
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.NewObject { Arguments: [var raw] } created } construct
                    && chosen.TryGetValue(target.Id, out var closedEnum)
                    && placeholders[target.Id].Nullable is { } nullableKey)
                {
                    var closedNullable = nullableKey with { GenericArguments = [closedEnum] };
                    statement = construct with
                    {
                        Value = created with
                        {
                            ObjectType = closedNullable,
                            Arguments = [EnumValue(raw, closedEnum, lookup, context) ?? raw],
                            Type = new TypeConstraint.ManagedValue(closedNullable, created.Type.Evidence),
                            ParameterTypes = created.ParameterTypes.IsDefault ? default : [new TypeConstraint.ManagedValue(closedEnum, created.Type.Evidence)]
                        }
                    };
                }

                // 赋给直接形式的局部的那次取值（接收者不是这里认得的局部）：结果同样是 E。
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local valueTarget, Value: SemanticExpression.Call { Method: { Name: "GetValueOrDefault" or "get_Value" } valueKey, Type: TypeConstraint.ManagedValue { Type: var valueType } } valueCall } valueAssign
                    && chosen.TryGetValue(valueTarget.Id, out var valueEnum)
                    && placeholders[valueTarget.Id].Nullable is null
                    && SharedGenericPlaceholders.EnumUnderlying(valueType) is not null)
                {
                    var declaring = PrintedGenericTypeKeys.Normalize(valueKey.DeclaringType);
                    statement = valueAssign with
                    {
                        Value = valueCall with
                        {
                            Method = declaring is { Arguments: [var shared] } && SharedGenericPlaceholders.EnumUnderlying(shared) is not null
                                ? valueKey with { DeclaringType = declaring with { GenericArguments = [valueEnum] } }
                                : valueKey,
                            Type = new TypeConstraint.ManagedValue(valueEnum, valueCall.Type.Evidence)
                        }
                    };
                }

                var next = SemanticExpressionRewrite.Statement(statement, Rewrite);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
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

    /// <summary>定型里带枚举占位的局部：<c>Nullable&lt;P&gt;</c>（可空形式，记下那把 Nullable 键）或 P 本身。</summary>
    private static (TypeKey Placeholder, TypeKey? Nullable)? PlaceholderForm(TypeConstraint type)
    {
        if (type is not TypeConstraint.ManagedValue { Type: var key })
        {
            return null;
        }

        if (SharedGenericPlaceholders.EnumUnderlying(key) is not null)
        {
            return (key, null);
        }

        var normalized = PrintedGenericTypeKeys.Normalize(key);
        return normalized is { Namespace: "System", Arguments: [var argument] }
            && normalized.Name.StartsWith("Nullable", StringComparison.Ordinal)
            && SharedGenericPlaceholders.EnumUnderlying(argument) is not null
                ? (argument, normalized)
                : null;
    }

    /// <summary>装进局部的值说的枚举：可空形式的构造实参 / Nullable&lt;E&gt; 值 / 直接形式的 E 值。</summary>
    private static TypeKey? StoredEnum(SemanticExpression value, (TypeKey Placeholder, TypeKey? Nullable) form, IInstanceFieldLookup lookup, TypeKey context) =>
        form.Nullable is not null
            ? value switch
            {
                SemanticExpression.NewObject { Arguments: [var raw] } => RawEnum(raw, lookup, context),
                _ => NullableArgument(value.Type) is { } argument ? ClosedEnum(argument, lookup, context) : null
            }
            : RawEnum(value, lookup, context);

    /// <summary>值本身是枚举 E，或枚举 E 的 value__ 字段。</summary>
    private static TypeKey? RawEnum(SemanticExpression value, IInstanceFieldLookup lookup, TypeKey context) =>
        value is SemanticExpression.Field { IsStatic: false, Key.Name: "value__", Receiver: { } receiver }
            ? ClosedEnum(receiver.Type, lookup, context)
            : ClosedEnum(value.Type, lookup, context);

    /// <summary>构造实参写成 E 本身：<c>e.value__</c> 是 e；已经是 E 的照旧。</summary>
    private static SemanticExpression? EnumValue(SemanticExpression raw, TypeKey closed, IInstanceFieldLookup lookup, TypeKey context) =>
        raw is SemanticExpression.Field { IsStatic: false, Key.Name: "value__", Receiver: { } receiver }
            && ClosedEnum(receiver.Type, lookup, context) is { } owner
            && TypeKey.SameDefinition(owner, closed)
                ? receiver
                : null;

    private static TypeConstraint? NullableArgument(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue { Type: var key }
        && PrintedGenericTypeKeys.Normalize(key) is { Namespace: "System", Arguments: [var argument] } normalized
        && normalized.Name.StartsWith("Nullable", StringComparison.Ordinal)
            ? new TypeConstraint.ManagedValue(argument, type.Evidence)
            : null;

    /// <summary>这个类型是一个真的（不是占位的）枚举：metadata 里唯一的实例字段是 value__。</summary>
    private static TypeKey? ClosedEnum(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) =>
        (type switch
        {
            TypeConstraint.ManagedValue { Type: var value } => value,
            TypeConstraint.Enum { Type: var enumeration } => enumeration,
            _ => (TypeKey?)null
        }) is { } key
        && SharedGenericPlaceholders.EnumUnderlying(key) is null
        && lookup.ValueTypeInstanceFields(key, context) is [{ Key.Name: "value__" }]
            ? key
            : null;

    /// <summary>E 的底层整数（value__ 的类型）与占位说的同宽同号。</summary>
    private static bool SameUnderlying(TypeKey closed, TypeKey placeholder, IInstanceFieldLookup lookup, TypeKey context) =>
        SharedGenericPlaceholders.EnumUnderlying(placeholder) is var (width, signedness)
        && lookup.ValueTypeInstanceFields(closed, context) is [{ Type: TypeConstraint.Integer underlying }]
        && underlying.Width == width
        && (underlying.Signedness == signedness || underlying.Signedness == Signedness.Unknown);
}
