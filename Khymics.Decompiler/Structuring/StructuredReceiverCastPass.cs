using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 接收者写出来的类型放不下成员：寄存器里的值用的时候已经确定是派生类型（判过型、或同一格的另一张网），声明却是基类。
/// <list type="bullet">
/// <item><c>BaseState s = ai.CurrentState; if (s is FollowState) s.LeaderPed</c>：局部按第一次赋值声明，机器码判完型直接按派生类读（CS1061）。</item>
/// <item><c>if (this.c is MeshCollider) this.c.convex = true;</c>：字段声明是基类，判完型直接按派生类写。</item>
/// <item>相同代码折叠把两个取值器并到一个地址（<c>AllPlayersList</c> / <c>AllPlayersEnumerable</c>），调用按其中一个命名，声明返回 <c>IEnumerable&lt;Player&gt;</c>，用的是 List。</item>
/// <item>形参声明成接口，判完型（<c>interactableObject is MonoBehaviour</c>）直接调类上的成员（<c>gameObject</c>，CS1061）。</item>
/// </list>
/// 成员的声明类型是接收者声明类型的派生类（或接收者声明成接口、成员在类上）时写一次转换（语义层的 <see cref="ReceiverDowncastFolding"/> 看不到局部最后怎么声明）。
/// </summary>
public sealed class StructuredReceiverCastPass : IStructuredResugaringPass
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
        var locals = DeclaredMemberCollector.LocalTypes(body);
        var returns = lookup as IMethodReturnTypeLookup;
        // 字段按接收者写出来的类型查：声明在泛型基类上的字段（PostProcessingComponent<T>.model）在派生类里是代换过的类型
        // （AmbientOcclusionComponent 里是 AmbientOcclusionModel），按字段键的定义查只拿到 T 的约束类，会补出多余的向下转换。
        // 形参按签名上的声明类型（结构化后的形参节点常已按用法定成派生类型）。
        var parameters = context.Semantic.Parameters
            .Where(parameter => parameter.Index >= 0)
            .GroupBy(parameter => parameter.Index)
            .ToDictionary(group => group.Key, group => group.First().Type);
        TypeKey? Written(SemanticExpression receiver) =>
            receiver switch
            {
                SemanticExpression.Local local when locals.TryGetValue(local.Id, out var type) && type is TypeConstraint.ManagedReference { Type: { } declared } => declared,
                SemanticExpression.Parameter { Index: >= 0 } parameter when parameters.TryGetValue(parameter.Index, out var type) && type is TypeConstraint.ManagedReference { Type: { } declared } => declared,
                SemanticExpression.Call { Method: { } method } when returns?.MethodReturnType(method) is TypeConstraint.ManagedReference { Type: { } returned } => returned,
                SemanticExpression.Field { IsStatic: false, Key: var key, Receiver: var owner } => lookup.InstanceFieldOffset(key) is { } offset
                    && lookup.FindInstanceField(Holder(owner) ?? key.DeclaringType, offset, caller) is { Type: TypeConstraint.ManagedReference { Type: { } stored } } ? stored : null,
                SemanticExpression.Field { IsStatic: true, Key: var key } staticField =>
                    lookup is IStaticFieldLookup statics
                    && statics.StaticFieldOffset(key) is { } staticOffset
                    && statics.FindStaticField(key.DeclaringType, staticOffset, caller) is { Type: TypeConstraint.ManagedReference { Type: { } staticStored } }
                        ? staticStored
                        : staticField.Type is TypeConstraint.ManagedReference { Type: { } staticType } ? staticType : null,
                _ => null
            };

        // this 按它自己带的类型：lambda 体里结构化时调用方是编译器生成的闭包类，按它的布局会在同一偏移找到别的字段（MoveableSequence 的
        // `_sequences` 曾按闭包类里的 `<>4__this` 补成 `((List<BaseSequence>)_sequences)`）。
        TypeKey? Holder(SemanticExpression? owner) =>
            owner switch
            {
                SemanticExpression.Parameter { Index: -1, Type: TypeConstraint.ManagedReference { Type: { } own } } => OpenInstance(own),
                SemanticExpression.Parameter { Index: -1 } => OpenInstance(caller),
                null => null,
                _ => Written(owner)
            };

        SemanticExpression? Cast(SemanticExpression receiver, TypeKey declaring)
        {
            if (Written(receiver) is not { } held
                || TypeKey.SameDefinition(held, declaring)
                || ManagedArrayType.IsArray(held)
                || lookup.IsAssignableTo(held, declaring, caller) == true)
            {
                return null;
            }

            // 实例按值自己的类型（调用点上写着 List<Player>，方法键上只有定义）。值自己也说是这个类型时不必再问继承关系（泛型实例的关系查不出来）。
            // 声明是接口时，成员在一个类上：从接口到类是显式引用转换（值在运行时就是那个类，机器码直接调它的成员）。
            var stated = receiver.Type is TypeConstraint.ManagedReference { Type: { } own } && TypeKey.SameDefinition(own, declaring);
            if (!stated
                && !(held is { Namespace: "System", Name: "Object" })
                && lookup.IsAssignableTo(declaring, held, caller) == false
                && !(lookup.IsInterface(held, caller) == true && lookup.IsInterface(declaring, caller) == false))
            {
                return null;
            }

            var target = stated ? ((TypeConstraint.ManagedReference)receiver.Type).Type!.Value : declaring;
            // 字段节点按用法常已定成派生类型（判完型直接按 MeshCollider 用）：发射时转换就成了空操作，被省掉。按声明写出被转换的那一边。
            var operand = receiver is SemanticExpression.Field field
                ? field with { Type = new TypeConstraint.ManagedReference(held, field.Evidence) }
                : receiver;
            return new SemanticExpression.Unary("cast", operand, new TypeConstraint.ManagedReference(target, receiver.Evidence), receiver.Evidence);
        }

        TypeConstraint DeclaredTypeOf(SemanticExpression expression) =>
            Written(expression) is { } written
                ? new TypeConstraint.ManagedReference(written, expression.Evidence)
                : expression.Type;

        static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedReference { Type: { } r } => r,
            TypeConstraint.ManagedValue { Type: { } v } => v,
            _ => null
        };

        // 成员访问 / 无参取值器套在两臂类型互不兼容的三元选择上（ECMA-334 §12.18 CS0173 / 寄存器偏移 0 合并）：
        // 1) `(useTags ? listStr : listVec).Count` → `useTags ? listStr.Count : listVec.Count`（两臂均为不同闭合泛型实例，无公共转换）；
        // 2) `(cond ? aggKvp : defaultStr).Key` → `cond ? aggKvp.Key : defaultStr`（仅一臂是声明类型，另一臂已是成员返回类型）。
        SemanticExpression? DistributeOverSelect(
            SemanticExpression receiver,
            TypeKey declaring,
            TypeConstraint resultType,
            Func<SemanticExpression, TypeKey, SemanticExpression> applyToArm)
        {
            if (receiver is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var cond, var whenTrue, var whenFalse]
                } select)
            {
                return null;
            }

            var trueType = DeclaredTypeOf(whenTrue);
            var falseType = DeclaredTypeOf(whenFalse);
            if (TypeKeyOf(trueType) is not { } trueKey || TypeKeyOf(falseType) is not { } falseKey)
            {
                return null;
            }

            var trueName = CSharpTypeRenderer.RenderName(trueType);
            var falseName = CSharpTypeRenderer.RenderName(falseType);
            if (trueName == falseName
                || (!TypeKey.SameDefinition(trueKey, falseKey)
                    && (lookup.IsAssignableTo(trueKey, falseKey, caller) == true
                        || lookup.IsAssignableTo(falseKey, trueKey, caller) == true)))
            {
                return null;
            }

            var trueMatchesDeclaring = TypeKey.SameDefinition(trueKey, declaring)
                || lookup.IsAssignableTo(trueKey, declaring, caller) == true;
            var falseMatchesDeclaring = TypeKey.SameDefinition(falseKey, declaring)
                || lookup.IsAssignableTo(falseKey, declaring, caller) == true;

            if (trueMatchesDeclaring && falseMatchesDeclaring)
            {
                return select with
                {
                    Arguments = [cond, applyToArm(whenTrue, trueKey), applyToArm(whenFalse, falseKey)],
                    Type = resultType
                };
            }

            var resultKey = TypeKeyOf(resultType);
            bool AlreadyResult(TypeConstraint armType, TypeKey armKey) =>
                resultKey is { } rk && (TypeKey.SameDefinition(armKey, rk)
                    || (rk is { Namespace: "System", Name: "Object" } && armType is TypeConstraint.ManagedReference));

            if (trueMatchesDeclaring && !falseMatchesDeclaring && AlreadyResult(falseType, falseKey))
            {
                var selectType = resultKey is { Namespace: "System", Name: "Object" } ? falseType : resultType;
                return select with
                {
                    Arguments = [cond, applyToArm(whenTrue, trueKey), whenFalse],
                    Type = selectType
                };
            }

            if (falseMatchesDeclaring && !trueMatchesDeclaring && AlreadyResult(trueType, trueKey))
            {
                var selectType = resultKey is { Namespace: "System", Name: "Object" } ? trueType : resultType;
                return select with
                {
                    Arguments = [cond, whenTrue, applyToArm(whenFalse, falseKey)],
                    Type = selectType
                };
            }

            return null;
        }

        return StructuredExpressionMap.Map(body, node => node switch
        {
            // 拆箱或向下转换的 `(Derived)field` / `(PathNode)this.parameter`：字段节点按用法常已定成目标类型，发射时转换就成了空操作（CS1061）。
            // 按声明写出被转换的那一边，保留必需的向下转换或拆箱。
            SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Field read } castExpr
                when Written(read) is { } stored
                && CSharpTypeRenderer.RenderName(read.Type) != CSharpTypeRenderer.RenderName(new TypeConstraint.ManagedReference(stored, read.Evidence)) =>
                castExpr with { Operand = read with { Type = new TypeConstraint.ManagedReference(stored, read.Evidence) } },
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.DeclaringType: var declaring } field
                when DistributeOverSelect(receiver, declaring, field.Type, (arm, armKey) => field with { Receiver = arm, Key = field.Key with { DeclaringType = armKey } }) is { } distributedField =>
                distributedField,
            SemanticExpression.Call { Receiver: { } receiver, Arguments.IsEmpty: true, Method: { DeclaringType: var declaring } method, Dispatch: not CallDispatch.Base } call
                when DistributeOverSelect(receiver, declaring, call.Type, (arm, armKey) => call with { Receiver = arm, Method = method with { DeclaringType = armKey } }) is { } distributedCall =>
                distributedCall,
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key.DeclaringType: var declaring } field when Cast(receiver, declaring) is { } cast =>
                field with { Receiver = cast },
            SemanticExpression.Call { Receiver: { } receiver, Method.DeclaringType: var declaring, Method.Name: not ("ToString" or "Equals" or "GetHashCode" or "GetType"), Dispatch: not CallDispatch.Base } call when Cast(receiver, declaring) is { } cast =>
                call with { Receiver = cast },
            _ => node
        });
    }

    /// <summary>
    /// this 写出来的类型：泛型类的方法体按定义打印（<c>class BaseFieldTraits&lt;TValueType, TValueUxmlAttributeType&gt;</c>），
    /// this 是开放的实例类型 <c>C&lt;T, T1…&gt;</c>（ECMA-334 §15.3.2 的 instance type），不论体取自哪份实例（引用共享的 <c>&lt;object, object&gt;</c>、
    /// 值特化的 <c>&lt;Color, …&gt;</c>）。按取体的那份实例查字段，查到的是代换过的实参类型（<c>m_Value</c> 声明是 T1，按 <c>&lt;object, object&gt;</c>
    /// 查成 object），对它调 T1 约束类上的方法就补出 <c>((TypedUxmlAttributeDescription&lt;object&gt;)m_Value).GetValueFromBag(…)</c>——
    /// 实参是值类型描述时运行期转换失败。开放类型的实参按位置写（与 metadata 解出的类型形参键同一拼法，见 FactDbSemanticAdapters.TypeParameterKey）。
    /// </summary>
    internal static TypeKey OpenInstance(TypeKey own)
    {
        var normalized = PrintedGenericTypeKeys.Normalize(own);
        return normalized.IsConstructed
            ? normalized with
            {
                GenericArguments = [.. normalized.Arguments.Select((_, position) => new TypeKey(string.Empty, string.Empty, position == 0 ? "T" : $"T{position}"))]
            }
            : own;
    }
}
