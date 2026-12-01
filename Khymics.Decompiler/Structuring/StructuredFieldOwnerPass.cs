using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 局部的声明类型和挂在它上面的字段对不上：同一格栈槽先后放过两种值类型（<c>Ray</c>、<c>Bounds</c>），字段按另一种类型命名（<c>ray.extents</c>）；或者局部按寄存器宽度定成了标量（两条 lane 的 <c>ldr d</c> 定成 double），字段却说它是 Vector3。
/// <list type="bullet">
/// <item>局部声明是值类型 S、字段属于别的值类型 V：V 里的位移就是 S 里的位移，按 S 的布局重新解出字段（<c>ray.m_Direction</c>）。</item>
/// <item>局部声明是标量、有字段读写、赋进来的值都是同一个值类型：局部就是那个值类型。</item>
/// </list>
/// </summary>
public sealed class StructuredFieldOwnerPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not { } lookup)
        {
            return body;
        }

        var declaring = context.Semantic.Method.DeclaringType;
        var locals = DeclaredMemberCollector.LocalTypes(body);

        // 标量局部上的字段 + 赋进来的都是那个值类型。
        var fieldOwners = new Dictionary<int, TypeKey>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local local, Key.DeclaringType: var owner }
                && locals.TryGetValue(local.Id, out var type)
                && type is TypeConstraint.Float or TypeConstraint.Integer
                && lookup.IsValueType(owner, declaring) == true)
            {
                fieldOwners[local.Id] = owner;
            }
        }

        foreach (var (id, owner) in fieldOwners.ToList())
        {
            var values = StructuredExpressionWalk.Semantics(body)
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign.Target is SemanticExpression.Local { Id: var target } && target == id)
                .Select(assign => assign.Value)
                .ToList();
            // 有的赋值右值定型还停在寄存器宽度上（`Vector3.zero` 读成 f128），只要没有别的托管类型。
            if (!values.Any(value => Unwrapped(value).Type is TypeConstraint.ManagedValue { Type: var held } && TypeKey.SameDefinition(held, owner))
                || values.Any(value => Unwrapped(value).Type is TypeConstraint.ManagedReference
                    || Unwrapped(value).Type is TypeConstraint.ManagedValue { Type: var other } && !TypeKey.SameDefinition(other, owner)))
            {
                fieldOwners.Remove(id);
            }
        }

        var retyped = fieldOwners.Count == 0
            ? body
            : StructuredExpressionMap.Map(body, node => node is SemanticExpression.Local { Id: var id } local && fieldOwners.TryGetValue(id, out var owner)
                ? local with { Type = new TypeConstraint.ManagedValue(owner, local.Evidence) }
                : node);
        if (fieldOwners.Count > 0)
        {
            retyped = StructuredExpressionMap.Map(retyped, node => node, statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } target, Value: var value } assign && fieldOwners.ContainsKey(id)
                    ? assign with { Target = target, Value = Unwrapped(value) }
                    : statement);
            locals = DeclaredMemberCollector.LocalTypes(retyped);
        }

        // 局部唯一的定义是一次调用，结果是引用类型 C；局部却定成了与 C 没有继承关系的 D（早先按外层 foreach 的实例定了型，
        // 后来调用的返回类型才按接收者闭合）：以定义为准，挂在 D 上的字段按位移在 C 里重解
        // （g3 ConsentWrapperAndroid：内层 foreach 的 Current 是 TargetingParam，字段读成了外层 SpCampaign 的 campaignType / targetingParams）。
        var definedAs = new Dictionary<int, TypeKey>();
        if (context.Callees is { } hierarchy)
        {
            foreach (var assign in StructuredExpressionWalk.Semantics(retyped).OfType<SemanticStatement.Assign>())
            {
                if (assign is { Target: SemanticExpression.Local { Id: var id, Type: TypeConstraint.ManagedReference { Type: { } declared } }, Value: SemanticExpression.Call { Type: TypeConstraint.ManagedReference { Type: { } result } } }
                    && !TypeKey.SameDefinition(declared, result)
                    && !Related(declared, result, hierarchy)
                    && ScalarizedValueMerge.Writes(retyped, id) == 1)
                {
                    definedAs[id] = result;
                }
            }
        }

        SemanticExpression? Defined(SemanticExpression node)
        {
            var read = node is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } backing, Receiver: SemanticExpression.Local holder, Type: var value, Evidence: var evidence }
                ? new SemanticExpression.Field(backing, holder, false, value, evidence)
                : node;
            return read is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Id: var id } local, Key: var key } field
                   && definedAs.TryGetValue(id, out var result)
                   && !TypeKey.SameDefinition(key.DeclaringType, result)
                   && lookup.InstanceFieldOffset(key) is { } offset
                   && lookup.FindInstanceField(result, offset, declaring) is { } binding
                ? new SemanticExpression.Field(binding.Key, local with { Type = new TypeConstraint.ManagedReference(result, local.Evidence) }, false, binding.Type, field.Evidence)
                : null;
        }

        SemanticExpression Repaired(SemanticExpression node)
        {
            if (definedAs.Count > 0 && Defined(node) is { } defined)
            {
                return defined;
            }

            // 尾合并的字段写/读经分支复制后露出 `(baseExpr + constOffset).field`（如结构体方法里合并 `this.head = h` 与 `this.iteratingHead = h`
            // 后在后一臂代回 `(this + 8).head = h`）：地址加常数偏移再取位移 fOff 的字段，语义上恒等于 `baseExpr.<fOff + constOffset>`。
            if (node is SemanticExpression.Field { IsStatic: false, Receiver: { } shiftedReceiver, Key: var shiftedKey } shiftedField
                && TrySplitBasePlusOffset(shiftedReceiver, out var baseExpr, out var delta)
                && delta > 0
                && ReceiverTypeOf(baseExpr, locals, context.Semantic) is { } baseType
                && TypeKey.SameDefinition(baseType, shiftedKey.DeclaringType)
                && FieldOffsetOf(shiftedKey, baseType, lookup, declaring) is { } baseFieldOffset
                && InstanceOffsetFields.Resolve(baseType, baseFieldOffset + delta, baseExpr, lookup, declaring, shiftedField.Evidence) is { } rebased
                && TypeConstraintShape.Same(rebased.Type, shiftedField.Type))
            {
                return rebased;
            }

            // 字段读落在两臂的选择上，一臂是这个类型、另一臂已经是字段的类型（`(c ? kvp : s).Key`：KeyValuePair 按首字段放在寄存器里，和字符串汇合）：只有前一臂要读字段。
            if (node is SemanticExpression.Field { IsStatic: false, Key: var selected, Receiver: SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var chosen, var whenTrue, var whenFalse] } select } onSelect)
            {
                bool Holds(SemanticExpression arm) => arm.Type is TypeConstraint.ManagedValue { Type: var armType } && TypeKey.SameDefinition(armType, selected.DeclaringType);
                bool Is(SemanticExpression arm) => CSharpTypeRenderer.RenderName(arm.Type) == CSharpTypeRenderer.RenderName(onSelect.Type);
                if (Holds(whenTrue) && !Holds(whenFalse) && Is(whenFalse))
                {
                    return select with { Arguments = [chosen, onSelect with { Receiver = whenTrue }, whenFalse], Type = onSelect.Type };
                }

                if (Holds(whenFalse) && !Holds(whenTrue) && Is(whenTrue))
                {
                    return select with { Arguments = [chosen, whenTrue, onSelect with { Receiver = whenFalse }], Type = onSelect.Type };
                }
            }

            // 折回成内联取值器的字段读（`ray.extents`）一样按它的后备字段算。
            var read = node is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } backing, Receiver: SemanticExpression.Local holder, Type: var value, Evidence: var evidence }
                ? new SemanticExpression.Field(backing, holder, false, value, evidence)
                : node;
            if (read is not SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local local, Key: var key } field
                || !locals.TryGetValue(local.Id, out var type)
                || type is not TypeConstraint.ManagedValue { Type: var held }
                || TypeKey.SameDefinition(held, key.DeclaringType)
                || lookup.IsValueType(key.DeclaringType, declaring) != true
                || lookup.ValueTypeInstanceFields(key.DeclaringType, declaring) is not { } layout
                || layout.FirstOrDefault(item => item.Key.Name == key.Name) is not { } member
                || lookup.ValueTypeInstanceFields(held, declaring) is not { IsDefaultOrEmpty: false } own
                || own.Any(item => item.Key.Name == key.Name))
            {
                return node;
            }

            return InstanceOffsetFields.Resolve(held, member.Offset, local with { Type = type }, lookup, declaring, field.Evidence) is { } resolved
                   && TypeConstraintShape.Same(resolved.Type, field.Type)
                ? resolved
                : node;
        }

        return StructuredExpressionMap.Map(
            retyped,
            Repaired,
            statement =>
            {
                var mapped = SemanticExpressionMap.Map(statement, Repaired);
                if (mapped is SemanticStatement.Assign { Target: var written } assign)
                {
                    return assign with { Target = SemanticExpressionMap.Map(written, Repaired) };
                }

                // 折回成内联设值器的字段写。
                return mapped is SemanticStatement.Expression { Value: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Setter, InlinedField: { } backing, Receiver: SemanticExpression.Local holder, Arguments: [var stored] } } setter
                       && new SemanticExpression.Field(backing, holder, false, stored.Type, setter.Evidence) is var field
                       && Repaired(field) is var repaired
                       && !ReferenceEquals(repaired, field)
                    ? new SemanticStatement.Assign(repaired, stored, setter.Evidence)
                    : mapped;
            });
    }

    private static bool TrySplitBasePlusOffset(SemanticExpression expression, out SemanticExpression basis, out long offset)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+" or "add", Left: var left, Right: var right }:
                if (SemanticConstants.TryInt64(right, out offset))
                {
                    basis = left;
                    return true;
                }

                if (SemanticConstants.TryInt64(left, out offset))
                {
                    basis = right;
                    return true;
                }

                break;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var first, var second] }:
                if (SemanticConstants.TryInt64(second, out offset))
                {
                    basis = first;
                    return true;
                }

                if (SemanticConstants.TryInt64(first, out offset))
                {
                    basis = second;
                    return true;
                }

                break;
        }

        basis = null!;
        offset = 0;
        return false;
    }

    private static TypeKey? ReceiverTypeOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> locals,
        SemanticMethod method)
    {
        var type = expression switch
        {
            SemanticExpression.Local { Id: var id } when locals.TryGetValue(id, out var known) => known,
            SemanticExpression.Parameter { Index: var index } => method.Parameters.FirstOrDefault(p => p.Index == index)?.Type ?? expression.Type,
            _ => expression.Type
        };
        return type switch
        {
            TypeConstraint.ManagedValue { Type: var value } => value,
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedByRef { Type: { } byRef } => byRef,
            _ => null
        };
    }

    private static long? FieldOffsetOf(FieldKey field, TypeKey owner, IInstanceFieldLookup lookup, TypeKey declaring)
    {
        if (lookup.ValueTypeInstanceFields(owner, declaring) is { IsDefaultOrEmpty: false } valueFields
            && valueFields.FirstOrDefault(item => string.Equals(item.Key.Name, field.Name, StringComparison.Ordinal)) is { } match)
        {
            return match.Offset;
        }

        return lookup.InstanceFieldOffset(field);
    }

    /// <summary>两个类型沿基类链能走到对方（派生 / 基类关系，向上转型或向下转型）。</summary>
    private static bool Related(TypeKey left, TypeKey right, ICalleeOutliningFacts hierarchy)
    {
        static bool Reaches(TypeKey from, TypeKey to, ICalleeOutliningFacts hierarchy)
        {
            var current = (TypeKey?)from;
            for (var depth = 0; depth < 16 && current is { } type; depth++)
            {
                if (TypeKey.SameDefinition(type, to))
                {
                    return true;
                }

                current = hierarchy.BaseType(type);
            }

            return false;
        }

        // 接口与说不清基类的类型当成有关系：不动。
        return Reaches(left, right, hierarchy) || Reaches(right, left, hierarchy) || hierarchy.BaseType(left) is null || hierarchy.BaseType(right) is null;
    }

    private static SemanticExpression Unwrapped(SemanticExpression value) =>
        value is SemanticExpression.Unary { Operator: "cast" or "reinterpret", Operand: var inner } ? Unwrapped(inner) : value;
}
