using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 给 <c>switch (查找循环的下标)</c> 补上枚举定型。
///
/// 源码是 <c>switch ((E)i)</c>，机器层选择子是整数。il2cpp 把
/// <c>Enum.GetValues(typeof(E)).Length</c> 编进查找循环上界；循环变量
/// 随后就是 jump table 的选择子。把 case 立即数改成 <c>E</c> 的定型，
/// 发射层才能写出成员名，而不是猜「哪个枚举碰巧有这些数」。
///
/// 选择子本身已经是枚举时，同样把 case 字面量收成那个类型。
/// il2cpp 还经常写成 <c>switch (e.value__)</c>；<c>value__</c> 是
/// 底层整数，源码选择子是枚举。
///
/// 稠密 jump table 的选择子经常被收成比较里的整数视图（形参或字段
/// 的 <c>Type</c> 变成了 <c>i32</c>）。声明类型仍在方法形参表 /
/// metadata 字段上，按下标或字段名取回来，不猜枚举名、脚本或 Unity 版本。
/// </summary>
public sealed class StructuredEnumSwitchPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var typeHandles = new Dictionary<int, TypeKey>();
        var enums = new Dictionary<int, TypeKey>();
        CollectTypeHandles(body, typeHandles);
        CollectGetValuesBounds(body, typeHandles, enums, context);
        CollectBoundedIndices(body, typeHandles, enums);
        return Apply(body, enums, context);
    }

    private static void CollectTypeHandles(
        StructuredStatement statement,
        Dictionary<int, TypeKey> types)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
            } when TryTypeHandle(value, types) is { } key
                && !IsSystemEnum(key):
                types.TryAdd(local.Id, key);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectTypeHandles(child, types);
                }

                break;
            case StructuredStatement.If conditional:
                CollectTypeHandles(conditional.Then, types);
                if (conditional.Else is { } otherwise)
                {
                    CollectTypeHandles(otherwise, types);
                }

                break;
            case StructuredStatement.While loop:
                CollectTypeHandles(loop.Body, types);
                break;
            case StructuredStatement.DoWhile loop:
                CollectTypeHandles(loop.Body, types);
                break;
            case StructuredStatement.For loop:
                CollectTypeHandles(loop.Body, types);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectTypeHandles(item.Body, types);
                }

                CollectTypeHandles(selection.Default, types);
                break;
            case StructuredStatement.Try guarded:
                CollectTypeHandles(guarded.Body, types);
                CollectTypeHandles(guarded.Handler, types);
                break;
        }
    }

    private static void CollectGetValuesBounds(
        StructuredStatement statement,
        IReadOnlyDictionary<int, TypeKey> typeHandles,
        Dictionary<int, TypeKey> enums,
        StructuredResugaringContext context)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
            }:
                if (TryGetValuesEnum(value, typeHandles, enums) is { } fromValues)
                {
                    enums[local.Id] = fromValues;
                }
                else if (value is SemanticExpression.Parameter or SemanticExpression.Field
                    && DeclaredEnum(value, context) is { } declared)
                {
                    enums.TryAdd(local.Id, declared);
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectGetValuesBounds(child, typeHandles, enums, context);
                }

                break;
            case StructuredStatement.If conditional:
                CollectGetValuesBounds(conditional.Then, typeHandles, enums, context);
                if (conditional.Else is { } otherwise)
                {
                    CollectGetValuesBounds(otherwise, typeHandles, enums, context);
                }

                break;
            case StructuredStatement.While loop:
                CollectGetValuesBounds(loop.Body, typeHandles, enums, context);
                break;
            case StructuredStatement.DoWhile loop:
                CollectGetValuesBounds(loop.Body, typeHandles, enums, context);
                break;
            case StructuredStatement.For loop:
                CollectGetValuesBounds(loop.Body, typeHandles, enums, context);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectGetValuesBounds(item.Body, typeHandles, enums, context);
                }

                CollectGetValuesBounds(selection.Default, typeHandles, enums, context);
                break;
            case StructuredStatement.Try guarded:
                CollectGetValuesBounds(guarded.Body, typeHandles, enums, context);
                CollectGetValuesBounds(guarded.Handler, typeHandles, enums, context);
                break;
        }
    }

    /// <summary>和 <c>Enum.GetValues(typeof(E)).Length</c> 比较的局部就是 E 的下标：哪种循环、比较写在哪里都一样（for 条件、while (true) 里的 <c>if (i &gt;= n) break;</c>）。</summary>
    private static void CollectBoundedIndices(
        StructuredStatement body,
        IReadOnlyDictionary<int, TypeKey> typeHandles,
        Dictionary<int, TypeKey> enums)
    {
        foreach (var compare in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Binary>().Where(binary => IsComparison(binary.Operator)))
        {
            foreach (var (index, bound) in new[] { (compare.Left, compare.Right), (compare.Right, compare.Left) })
            {
                if (PeelLocal(index) is { } local
                    && !enums.ContainsKey(local.Id)
                    && TryGetValuesEnum(bound, typeHandles, enums) is { } key)
                {
                    enums[local.Id] = key;
                }
            }
        }
    }

    private static bool IsComparison(string op) =>
        op.TrimEnd('u') is "<" or "<=" or ">" or ">=" or "==" or "!=";

    private static StructuredStatement.Block Apply(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, TypeKey> types,
        StructuredResugaringContext context) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(statement => Apply(statement, types, context)));

    private static StructuredStatement Apply(
        StructuredStatement statement,
        IReadOnlyDictionary<int, TypeKey> types,
        StructuredResugaringContext context) =>
        statement switch
        {
            StructuredStatement.Block block => Apply(block, types, context),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                Apply(conditional.Then, types, context),
                conditional.Else is { } otherwise ? Apply(otherwise, types, context) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = Apply(loop.Body, types, context) },
            StructuredStatement.DoWhile loop => loop with { Body = Apply(loop.Body, types, context) },
            StructuredStatement.For loop => loop with { Body = Apply(loop.Body, types, context) },
            StructuredStatement.Switch selection => ApplySwitch(selection, types, context),
            StructuredStatement.Try guarded => guarded with
            {
                Body = Apply(guarded.Body, types, context),
                Handler = Apply(guarded.Handler, types, context)
            },
            _ => statement
        };

    private static StructuredStatement.Switch ApplySwitch(
        StructuredStatement.Switch selection,
        IReadOnlyDictionary<int, TypeKey> types,
        StructuredResugaringContext context)
    {
        var rewritten = selection with
        {
            Cases = selection.Cases
                .Select(item => item with { Body = Apply(item.Body, types, context) })
                .ToImmutableArray(),
            Default = Apply(selection.Default, types, context)
        };
        var selector = PeelEnumValueField(rewritten.Selector, context) ?? rewritten.Selector;
        if (TrySwitchEnum(selector, types, context) is not { } key)
        {
            return rewritten;
        }

        return rewritten with
        {
            Selector = RetypeSelector(selector, key),
            Cases =
            [
                .. rewritten.Cases.Select(item => item with
                {
                    Matches = item.Matches
                        .Select(match => Retype(match, key))
                        .ToImmutableArray()
                })
            ]
        };
    }

    private static TypeKey? TrySwitchEnum(
        SemanticExpression selector,
        IReadOnlyDictionary<int, TypeKey> types,
        StructuredResugaringContext context)
    {
        var current = Peel(selector);
        if (EnumKey(current.Type, context) is { } typed)
        {
            return typed;
        }

        if (DeclaredEnum(current, context) is { } declared)
        {
            return declared;
        }

        return PeelLocal(current) is { } local && types.TryGetValue(local.Id, out var key)
            ? key
            : null;
    }

    /// <summary>
    /// jump table 把选择子收成整数之后，声明类型仍在方法形参或字段上。
    /// 只按下标 / 字段名取，对不上就不猜。
    /// </summary>
    private static TypeKey? DeclaredEnum(
        SemanticExpression selector,
        StructuredResugaringContext context)
    {
        if (selector is SemanticExpression.Parameter parameter)
        {
            foreach (var declared in context.Semantic.Parameters)
            {
                if (declared.Index == parameter.Index
                    && EnumKey(declared.Type, context) is { } key)
                {
                    return key;
                }
            }

            return null;
        }

        if (selector is SemanticExpression.Field { IsStatic: false } field
            && context.FieldLookup?.FindInstanceFieldByName(
                field.Key.DeclaringType,
                field.Key.Name) is { } binding)
        {
            return EnumKey(binding.Type, context);
        }

        return null;
    }

    private static SemanticExpression RetypeSelector(SemanticExpression selector, TypeKey key)
    {
        var current = Peel(selector);
        var evidence = current.Evidence;
        var underlying = current.Type as TypeConstraint.Integer
            ?? new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var enumType = new TypeConstraint.Enum(key, underlying, evidence);
        return current switch
        {
            SemanticExpression.Parameter parameter => parameter with { Type = enumType },
            // 局部别的地方还是整数（查找循环的下标）：源码是 switch ((E)i)，整数局部接不住枚举 case。
            SemanticExpression.Local { Type: TypeConstraint.Integer } local => new SemanticExpression.Unary("cast", local, enumType, evidence),
            SemanticExpression.Local local => local with { Type = enumType },
            SemanticExpression.Field field => field with { Type = enumType },
            _ => selector
        };
    }

    private static TypeKey? EnumKey(
        TypeConstraint type,
        StructuredResugaringContext context) =>
        type switch
        {
            TypeConstraint.Enum enumeration => enumeration.Type,
            TypeConstraint.ManagedValue { Type: { } value } when IsEnum(value, context) => value,
            TypeConstraint.ManagedReference { Type: { } reference } when IsEnum(reference, context) =>
                reference,
            _ => null
        };

    private static bool IsEnum(TypeKey key, StructuredResugaringContext context) =>
        context.Enums?.IsEnum(key) == true
        || context.FieldLookup?.FindInstanceFieldByName(key, "value__") is not null;

    /// <summary>
    /// il2cpp（2020–6000）把 <c>switch (e)</c> 编成读 <c>value__</c>。
    /// 源码选择子就是枚举本身。
    /// </summary>
    private static SemanticExpression? PeelEnumValueField(
        SemanticExpression expression,
        StructuredResugaringContext context)
    {
        if (expression is not SemanticExpression.Field
            {
                Key.Name: "value__",
                IsStatic: false,
                Receiver: { } receiver
            })
        {
            return null;
        }

        return EnumKey(receiver.Type, context) is not null
            || TypeKeyOf(receiver.Type) is { } key && IsEnum(key, context)
                ? receiver
                : null;
    }

    private static TypeKey? TypeKeyOf(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Enum enumeration => enumeration.Type,
            TypeConstraint.ManagedValue managed => managed.Type,
            TypeConstraint.ManagedReference reference => reference.Type,
            _ => null
        };

    private static SemanticExpression Retype(SemanticExpression match, TypeKey key)
    {
        if (match is not SemanticExpression.Constant constant)
        {
            return match;
        }

        var underlying = constant.Type as TypeConstraint.Integer
            ?? new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence);
        return constant with
        {
            Type = new TypeConstraint.Enum(key, underlying, constant.Evidence)
        };
    }

    private static TypeKey? LocalEnum(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> enums) =>
        PeelLocal(expression) is { } local && enums.TryGetValue(local.Id, out var key)
            ? key
            : null;

    private static TypeKey? TryGetValuesEnum(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> typeHandles,
        IReadOnlyDictionary<int, TypeKey> enums)
    {
        var current = Peel(expression);
        if (IsLengthOf(current, out var receiver))
        {
            current = Peel(receiver);
        }

        if (current is SemanticExpression.Call { DisplayName: "GetValues" } values)
        {
            foreach (var argument in values.Arguments)
            {
                if (TryTypeHandle(argument, typeHandles) is { } key && !IsSystemEnum(key))
                {
                    return key;
                }
            }

            if (values.Receiver is { } receiverType
                && TryTypeHandle(receiverType, typeHandles) is { } fromReceiver
                && !IsSystemEnum(fromReceiver))
            {
                return fromReceiver;
            }
        }

        return LocalEnum(current, enums);
    }

    private static bool IsLengthOf(SemanticExpression expression, out SemanticExpression receiver)
    {
        if (expression is SemanticExpression.Call
            {
                DisplayName: "get_Length" or "get_Count" or "Length" or "Count",
                Receiver: { } callReceiver
            })
        {
            receiver = callReceiver;
            return true;
        }

        if (expression is SemanticExpression.Field
            {
                Key.Name: "Length" or "Count" or "_size",
                Receiver: { } fieldReceiver
            })
        {
            receiver = fieldReceiver;
            return true;
        }

        receiver = expression;
        return false;
    }

    private static TypeKey? TryTypeHandle(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> types)
    {
        var current = Peel(expression);
        if (current is SemanticExpression.Local local && types.TryGetValue(local.Id, out var bound))
        {
            return bound;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return null;
        }

        if (FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out var assembly,
                out var fullName))
        {
            return FactDbVirtualDispatchResolver.TypeKeyFromFullName(
                assembly,
                TrimCallSuffix(fullName));
        }

        const string typeofPrefix = "typeof:";
        return intrinsic.Name.StartsWith(typeofPrefix, StringComparison.Ordinal)
            ? FactDbVirtualDispatchResolver.TypeKeyFromFullName(
                "",
                TrimCallSuffix(intrinsic.Name[typeofPrefix.Length..]))
            : null;
    }

    private static string TrimCallSuffix(string name)
    {
        var open = name.IndexOf('(');
        return open < 0 ? name : name[..open];
    }

    private static bool IsSystemEnum(TypeKey key) =>
        key.Name == "Enum"
        && (key.Namespace == "System" || string.IsNullOrEmpty(key.Namespace));

    private static SemanticExpression.Local? PeelLocal(SemanticExpression expression)
    {
        var current = Peel(expression);
        return current as SemanticExpression.Local;
    }

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Unary unary)
        {
            return Peel(unary.Operand);
        }

        if (expression is SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Arguments: [var callInner]
            })
        {
            return Peel(callInner);
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "op_Implicit" or "op_Explicit",
                Arguments: [var intrinsicInner]
            })
        {
            return Peel(intrinsicInner);
        }

        return expression;
    }
}
