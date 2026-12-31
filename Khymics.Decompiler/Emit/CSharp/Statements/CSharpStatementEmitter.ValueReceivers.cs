using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

internal sealed partial class CSharpStatementEmitter
{
    private IEnumerable<StatementSyntax>? TryRewriteNullableFieldWrite(SemanticStatement statement)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: { } nullableReceiver } field
            } assign
            || !CSharpTypeRenderer.IsNullable(field.Key.DeclaringType)
            || !IsAssignableStorage(nullableReceiver))
        {
            return null;
        }

        if (field.Key.Name is "hasValue" or "has_value")
        {
            if (assign.Value is SemanticExpression.Constant { Value: false }
                || (assign.Value is SemanticExpression.Constant c && SemanticConstants.TryInt64(c, out var bits) && bits == 0))
            {
                return [EmitSemantic(new SemanticStatement.Assign(
                    nullableReceiver,
                    new SemanticExpression.Constant(null, TypeOf(nullableReceiver), assign.Evidence),
                    assign.Evidence))];
            }

            if (assign.Value is SemanticExpression.Constant { Value: true }
                || (assign.Value is SemanticExpression.Constant c1 && SemanticConstants.TryInt64(c1, out var bits1) && bits1 != 0))
            {
                var targetExpr = _expressions.Emit(nullableReceiver);
                var hasValueExpr = SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    targetExpr,
                    SyntaxFactory.IdentifierName("HasValue"));
                var innerType = NullableInnerType(TypeOf(nullableReceiver), field.Key.DeclaringType, assign.Evidence);
                return
                [
                    SyntaxFactory.IfStatement(
                        SyntaxFactory.PrefixUnaryExpression(SyntaxKind.LogicalNotExpression, hasValueExpr),
                        SyntaxFactory.Block(SyntaxFactory.ExpressionStatement(
                            SyntaxFactory.AssignmentExpression(
                                SyntaxKind.SimpleAssignmentExpression,
                                targetExpr,
                                SyntaxFactory.DefaultExpression(CSharpTypeRenderer.RenderStorage(innerType))))))
                ];
            }

            // 动态 bool 赋值 `n.hasValue = flag`: `if (!flag) { n = null; }`
            var condExpr = EmitCondition(assign.Value);
            return
            [
                SyntaxFactory.IfStatement(
                    SyntaxFactory.PrefixUnaryExpression(SyntaxKind.LogicalNotExpression, SyntaxFactory.ParenthesizedExpression(condExpr)),
                    SyntaxFactory.Block(EmitSemantic(new SemanticStatement.Assign(
                        nullableReceiver,
                        new SemanticExpression.Constant(null, TypeOf(nullableReceiver), assign.Evidence),
                        assign.Evidence))))
            ];
        }

        if (field.Key.Name == "value")
        {
            return [EmitSemantic(new SemanticStatement.Assign(nullableReceiver, assign.Value, assign.Evidence))];
        }

        return null;
    }

    private static TypeConstraint NullableInnerType(TypeConstraint nullableType, TypeKey declaring, EvidenceSet evidence)
    {
        var key = nullableType switch
        {
            TypeConstraint.ManagedValue { Type: var v } => v,
            TypeConstraint.ManagedReference { Type: { } r } => r,
            _ => declaring
        };
        if (key.Arguments.Length == 1)
        {
            return ManagedArrayType.ConstraintOf(key.Arguments[0], evidence);
        }

        return new TypeConstraint.Unknown(evidence);
    }

    private static bool IsAssignableStorage(SemanticExpression expression) =>
        expression is SemanticExpression.Local
            or SemanticExpression.Parameter { Index: >= 0 }
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement;

    /// <summary>
    /// 合并同一基本块内被拆开的「对象/值类型分配 + 实例 <c>.ctor</c> 调用」对：
    /// <list type="bullet">
    /// <item><c>x = GetUninitializedObject(typeof(T)); ... T..ctor(x, args)</c>（或基类内联 <c>Base..ctor((Base)x, args)</c> 且 <c>T</c> 具备同元数构造器）→ <c>x = new T(args)</c>；</item>
    /// <item><c>x = new T(); Base..ctor(x)</c>（派生类无参构造内联后遗留的基类无参构造调用）→ 消去冗余 <c>Base..ctor(x)</c>；</item>
    /// <item><c>s = default(S); S..ctor(s, args)</c>（值类型构造前的死清零）→ <c>s = new S(args)</c>。</item>
    /// </list>
    /// </summary>
    private IReadOnlyList<StructuredStatement> CoalesceSplitObjectAndValueConstructors(IReadOnlyList<StructuredStatement> statements)
    {
        List<StructuredStatement>? rewritten = null;
        for (var i = 0; i < (rewritten?.Count ?? statements.Count); i++)
        {
            var current = rewritten ?? (IReadOnlyList<StructuredStatement>)statements;
            if (current[i] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            Method: { Name: ".ctor" } ctorMethod,
                            Receiver: { } rawRecv and not SemanticExpression.Parameter { Index: -1 }
                        } ctorCall
                    }
                })
            {
                continue;
            }

            var recv = PeelCtorReceiverWrappers(rawRecv);
            if (recv is not SemanticExpression.Local recvLocal)
            {
                continue;
            }

            // 在同一块内向前回溯最近的 `recvLocal` 定义，中间语句不得读写 `recvLocal` 或包含控制流/异常转移
            var allocIdx = -1;
            for (var prev = i - 1; prev >= 0; prev--)
            {
                if (current[prev] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local defLoc }
                    }
                    && defLoc.Id == recvLocal.Id)
                {
                    allocIdx = prev;
                    break;
                }

                if (current[prev] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign }
                    || StructuredExpressionWalk.CountLocals(current[prev]).ContainsKey(recvLocal.Id))
                {
                    break;
                }
            }

            if (allocIdx < 0)
            {
                continue;
            }

            var allocAssign = (SemanticStatement.Assign)((StructuredStatement.Semantic)current[allocIdx]).Statement;
            if (ctorCall.Arguments.Any(arg => SemanticExpressionWalk.All(arg).Any(n => n is SemanticExpression.Local l && l.Id == recvLocal.Id)))
            {
                continue;
            }

            // 情形 1：`x = new ConcreteType()` 后跟内联的 `Base..ctor(x)`（无参）或 `ConcreteType..ctor(x, args)`
            if (PeelCtorReceiverWrappers(allocAssign.Value) is SemanticExpression.NewObject
                {
                    ObjectType: var newType,
                    Arguments.IsEmpty: true,
                    Members.IsDefaultOrEmpty: true,
                    CollectionItems.IsDefaultOrEmpty: true
                }
                && CSharpTypeRenderer.IsDirectTypeName(newType))
            {
                if (ctorCall.Arguments.IsEmpty)
                {
                    rewritten ??= [.. statements];
                    rewritten.RemoveAt(i);
                    i--;
                    continue;
                }

                if (CanConstructConcreteTypeWithArguments(newType, ctorMethod.DeclaringType, ctorCall))
                {
                    rewritten ??= [.. statements];
                    var mergedNew = new SemanticExpression.NewObject(
                        newType,
                        ctorCall.Arguments,
                        allocAssign.Value.Type,
                        ctorCall.Evidence,
                        ctorCall.ParameterTypes);
                    rewritten[i] = new StructuredStatement.Semantic(
                        new SemanticStatement.Assign(allocAssign.Target, mergedNew, ctorCall.Evidence),
                        ctorCall.Evidence);
                    rewritten.RemoveAt(allocIdx);
                    i--;
                    continue;
                }
            }

            // 情形 2：`x = (ConcreteType)GetUninitializedObject(typeof(ConcreteType))` 后跟 `ConcreteType..ctor(x, args)` 或内联 `Base..ctor((Base)x, args)`
            if (TryExtractUninitializedConcreteType(allocAssign.Value, out var uninitType)
                && CSharpTypeRenderer.IsDirectTypeName(uninitType)
                && CanConstructConcreteTypeWithArguments(uninitType, ctorMethod.DeclaringType, ctorCall))
            {
                rewritten ??= [.. statements];
                var objConstraint = IsKnownValueType(uninitType)
                    ? (TypeConstraint)new TypeConstraint.ManagedValue(uninitType, ctorCall.Evidence)
                    : new TypeConstraint.ManagedReference(uninitType, ctorCall.Evidence);
                var mergedNew = new SemanticExpression.NewObject(
                    uninitType,
                    ctorCall.Arguments,
                    objConstraint,
                    ctorCall.Evidence,
                    ctorCall.ParameterTypes);
                rewritten[i] = new StructuredStatement.Semantic(
                    new SemanticStatement.Assign(allocAssign.Target, mergedNew, ctorCall.Evidence),
                    ctorCall.Evidence);
                rewritten.RemoveAt(allocIdx);
                i--;
                continue;
            }

            // 情形 3：值类型局部构造前的死 `s = default(S)` 清零
            if (allocAssign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "default" }
                && TryRewriteValueTypeConstructorCall(((StructuredStatement.Semantic)current[i]).Statement) is { } vtAssign)
            {
                rewritten ??= [.. statements];
                rewritten[i] = new StructuredStatement.Semantic(vtAssign, vtAssign.Evidence);
                rewritten.RemoveAt(allocIdx);
                i--;
            }
        }

        return rewritten ?? statements;
    }

    private SemanticStatement.Assign? TryRewriteValueTypeConstructorCall(SemanticStatement statement)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    Method: { Name: ".ctor" } ctorMethod,
                    Receiver: { } rawRecv and not SemanticExpression.Parameter { Index: -1 }
                } ctorCall
            }
            || !CSharpTypeRenderer.IsDirectTypeName(ctorMethod.DeclaringType))
        {
            return null;
        }

        var structType = ctorMethod.DeclaringType;
        var recvType = TypeOf(rawRecv);
        var isValueCtor = recvType switch
        {
            TypeConstraint.ManagedValue { Type: var vt } => TypeKey.SameDefinition(vt, structType),
            TypeConstraint.Enum { Type: var et } => TypeKey.SameDefinition(et, structType),
            TypeConstraint.ManagedByRef { Type: { } rt } => TypeKey.SameDefinition(rt, structType) && IsKnownValueType(structType),
            TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue { Type: var pvt } } => TypeKey.SameDefinition(pvt, structType),
            _ => IsKnownValueType(structType)
        };
        if (!isValueCtor)
        {
            return null;
        }

        SemanticExpression? target = null;
        var unwrapped = rawRecv;
        if (unwrapped is SemanticExpression.AddressOf { Target: var addrInner })
        {
            unwrapped = addrInner;
        }

        if (recvType is TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue { Type: var ptrStruct } }
            && CSharpTypeRenderer.IsPointer(recvType))
        {
            target = new SemanticExpression.Dereference(
                rawRecv,
                new TypeConstraint.ManagedValue(ptrStruct, rawRecv.Evidence),
                rawRecv.Evidence);
        }
        else if (unwrapped is SemanticExpression.Dereference)
        {
            target = unwrapped;
        }
        else if (IsAssignableStorage(unwrapped))
        {
            target = unwrapped;
        }

        if (target is null)
        {
            return null;
        }

        var valueConstraint = new TypeConstraint.ManagedValue(structType, ctorCall.Evidence);
        var newStruct = new SemanticExpression.NewObject(
            structType,
            ctorCall.Arguments,
            valueConstraint,
            ctorCall.Evidence,
            ctorCall.ParameterTypes);
        return new SemanticStatement.Assign(target, newStruct, statement.Evidence);
    }

    private bool IsKnownValueType(TypeKey key) =>
        (_parameterDefaults as IMethodSignatureLookup)?.IsValueType(key) == true
        || CSharpCoercion.IsValueType?.Invoke(key) == true
        || _enums?.IsEnum(key) == true;

    private bool CanConstructConcreteTypeWithArguments(TypeKey concreteType, TypeKey calledCtorOwner, SemanticExpression.Call ctorCall)
    {
        if (TypeKey.SameDefinition(concreteType, calledCtorOwner))
        {
            return true;
        }

        if (_parameterDefaults is IMethodSignatureLookup signatures)
        {
            var concreteCtor = new MethodKey(concreteType, ".ctor");
            var arity = ctorCall.Arguments.Length;
            return signatures.HasOverloadWithArity(concreteCtor, arity, [.. ctorCall.Arguments.Select(TypeOf)])
                || signatures.TryGetReturnType(concreteCtor, arity, out _);
        }

        return false;
    }

    private static bool TryExtractUninitializedConcreteType(SemanticExpression expr, out TypeKey concreteType)
    {
        concreteType = default;
        if (Semantics.JointSolver.ConstructionFacts.UninitializedType(expr) is { } fromCall
            && fromCall.FullName is not "System.Object")
        {
            concreteType = fromCall;
            return true;
        }

        var cur = expr;
        TypeKey? castKey = null;
        while (cur is SemanticExpression.Unary { Operator: "cast" or "as" or "bit_cast", Operand: var inner } unary)
        {
            if (castKey is null && unary.Type is TypeConstraint.ManagedReference { Type: { } rk })
            {
                castKey = rk;
            }

            cur = inner;
        }

        if (cur is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" } uninit)
        {
            if (uninit.Type is TypeConstraint.ManagedReference { Type: { } uk } && uk.FullName is not "System.Object")
            {
                concreteType = uk;
                return true;
            }

            if (castKey is { } ck && ck.FullName is not "System.Object")
            {
                concreteType = ck;
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression PeelCtorReceiverWrappers(SemanticExpression expr)
    {
        var cur = expr;
        while (cur is SemanticExpression.Unary { Operator: "cast" or "as" or "bit_cast", Operand: var inner })
        {
            cur = inner;
        }

        return cur;
    }

    private (StatementSyntax Declaration, SemanticStatement Rewritten, StatementSyntax? Writeback)? TryLiftValueTypeReceiver(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    Receiver: { } setterReceiver,
                    Method: { } setterMethod,
                    Dispatch: not CallDispatch.Base
                } setter
            } exprStmt
            && (CSharpNames.IsSetter(setterMethod.Name)
                || CSharpNames.EventAccessor(setterMethod.Name, setter.Arguments.Length) is not null)
            && IsNonVariableValueType(setterReceiver, setterMethod.DeclaringType))
        {
            var receiverType = TypeOf(setterReceiver);
            if (receiverType is TypeConstraint.Unknown or TypeConstraint.Conflict)
            {
                receiverType = new TypeConstraint.ManagedValue(setterMethod.DeclaringType, setterReceiver.Evidence);
            }

            var temp = _names.AllocateSyntheticLocal(PreferredReceiverTempName(setterReceiver, receiverType), receiverType, setterReceiver.Evidence);
            _expressions.DeclaredLocals.Add(temp.Id);
            var decl = EmitTempDeclaration(temp, receiverType, setterReceiver);
            var writeback = TryBuildWriteback(setterReceiver, temp, exprStmt.Evidence);
            return (decl, exprStmt with { Value = setter with { Receiver = temp } }, writeback);
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: { } fieldReceiver } fieldTarget
            } assignStmt
            && IsNonVariableValueType(fieldReceiver, fieldTarget.Key.DeclaringType))
        {
            var receiverType = TypeOf(fieldReceiver);
            if (receiverType is TypeConstraint.Unknown or TypeConstraint.Conflict)
            {
                receiverType = new TypeConstraint.ManagedValue(fieldTarget.Key.DeclaringType, fieldReceiver.Evidence);
            }

            // 直接修改非变量结构体字段：必须存在合法的写回目标（例如 Nullable<T>.value 写回变量，或可写属性 `obj.Prop` 写回 `obj.Prop = tmp`）。
            // 若无任何写回目标，强行提升成临时局部会把写入静默变成死代码并掩盖上游 byref/lvalue 缺失，因此拒绝静默吞掉。
            if (!HasWritebackTarget(fieldReceiver))
            {
                return null;
            }

            var temp = _names.AllocateSyntheticLocal(PreferredReceiverTempName(fieldReceiver, receiverType), receiverType, fieldReceiver.Evidence);
            _expressions.DeclaredLocals.Add(temp.Id);
            var decl = EmitTempDeclaration(temp, receiverType, fieldReceiver);
            var writeback = TryBuildWriteback(fieldReceiver, temp, assignStmt.Evidence);
            return (decl, assignStmt with { Target = fieldTarget with { Receiver = temp } }, writeback);
        }

        return null;
    }

    private bool HasWritebackTarget(SemanticExpression receiver)
    {
        if (receiver is SemanticExpression.Field { IsStatic: false, Key.Name: "value", Receiver: { } nullableHost } nullableField
            && CSharpTypeRenderer.IsNullable(nullableField.Key.DeclaringType)
            && IsAssignableStorage(nullableHost))
        {
            return true;
        }

        // 值类型自动属性后备字段（`<Prop>k__BackingField`）：发射器渲染为属性 `Prop`，对其子字段赋值（`Prop.f = v`）
        // 在 C# 中会触发 CS1612；但将修改后的临时副本写回 `Prop = tmp` 在构造函数或可写属性上下文中完全合法。
        if (receiver is SemanticExpression.Field { Key.Name: var backingName, Receiver: var backingHost }
            && CSharpNames.BackingProperty(backingName) is not null
            && (backingHost is null || IsPureWritebackHost(backingHost)))
        {
            return true;
        }

        if (receiver is SemanticExpression.Call { Method: { } getter } getterCall
            && getter.Name.StartsWith("get_", StringComparison.Ordinal)
            && getter.Name.Length > 4
            && (getterCall.Receiver is null || IsPureWritebackHost(getterCall.Receiver))
            && (getterCall.Arguments.IsDefaultOrEmpty || getterCall.Arguments.All(IsPureIndex))
            && _parameterDefaults is IMethodSignatureLookup signatures)
        {
            var setterKey = getter with { Name = "set_" + getter.Name[4..] };
            var setterArity = getterCall.Arguments.Length + 1;
            if (signatures.TryGetReturnType(setterKey, setterArity, out _)
                || signatures.HasOverloadWithArity(setterKey, setterArity, [.. getterCall.Arguments.Select(TypeOf), TypeOf(receiver)]))
            {
                return true;
            }
        }

        return false;
    }

    private StatementSyntax? TryBuildWriteback(SemanticExpression receiver, SemanticExpression.Local temp, EvidenceSet evidence)
    {
        if (receiver is SemanticExpression.Field { IsStatic: false, Key.Name: "value", Receiver: { } nullableHost } nullableField
            && CSharpTypeRenderer.IsNullable(nullableField.Key.DeclaringType)
            && IsAssignableStorage(nullableHost))
        {
            return EmitSemantic(new SemanticStatement.Assign(nullableHost, temp, evidence));
        }

        if (receiver is SemanticExpression.Field { Key.Name: var backingName, Receiver: var backingHost } backingField
            && CSharpNames.BackingProperty(backingName) is not null
            && (backingHost is null || IsPureWritebackHost(backingHost)))
        {
            return EmitSemantic(new SemanticStatement.Assign(backingField, temp, evidence));
        }

        if (receiver is SemanticExpression.Call { Method: { } getter } getterCall
            && getter.Name.StartsWith("get_", StringComparison.Ordinal)
            && getter.Name.Length > 4
            && (getterCall.Receiver is null || IsPureWritebackHost(getterCall.Receiver))
            && (getterCall.Arguments.IsDefaultOrEmpty || getterCall.Arguments.All(IsPureIndex))
            && _parameterDefaults is IMethodSignatureLookup signatures)
        {
            var setterKey = getter with { Name = "set_" + getter.Name[4..] };
            var setterArity = getterCall.Arguments.Length + 1;
            if (signatures.TryGetReturnType(setterKey, setterArity, out _)
                || signatures.HasOverloadWithArity(setterKey, setterArity, [.. getterCall.Arguments.Select(TypeOf), TypeOf(receiver)]))
            {
                ImmutableArray<SemanticExpression> setterArgs = getterCall.Arguments.IsDefaultOrEmpty
                    ? [temp]
                    : [.. getterCall.Arguments, temp];
                ImmutableArray<TypeConstraint> setterParamTypes = getterCall.ParameterTypes.IsDefaultOrEmpty
                    ? [.. setterArgs.Select(TypeOf)]
                    : [.. getterCall.ParameterTypes, temp.Type];
                var setterCall = new SemanticExpression.Call(
                    setterKey,
                    setterKey.Name,
                    getterCall.Receiver,
                    setterArgs,
                    getterCall.Dispatch,
                    new TypeConstraint.ManagedValue(new TypeKey("mscorlib.dll", "System", "Void"), evidence),
                    evidence,
                    setterParamTypes);
                return EmitSemantic(new SemanticStatement.Expression(setterCall, evidence));
            }
        }

        return null;
    }

    private static bool IsPureWritebackHost(SemanticExpression host) =>
        host is SemanticExpression.Parameter
            or SemanticExpression.Local
            or SemanticExpression.Field { IsStatic: true }
            || host is SemanticExpression.Field { IsStatic: false, Receiver: { } inner } && IsPureWritebackHost(inner);

    private StatementSyntax EmitTempDeclaration(
        SemanticExpression.Local temp,
        TypeConstraint receiverType,
        SemanticExpression initializer)
    {
        var typeSyntax = receiverType is TypeConstraint.Unknown or TypeConstraint.Conflict
            ? SyntaxFactory.IdentifierName("var")
            : CSharpTypeRenderer.RenderStorage(receiverType);
        return SyntaxFactory.LocalDeclarationStatement(
            SyntaxFactory.VariableDeclaration(typeSyntax)
                .WithVariables(
                    SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.VariableDeclarator(SyntaxFactory.Identifier(_names.Local(temp)))
                            .WithInitializer(SyntaxFactory.EqualsValueClause(_expressions.Emit(initializer))))));
    }

    private bool IsNonVariableValueType(SemanticExpression expression, TypeKey? declaringType)
    {
        var isNonVariable = expression switch
        {
            SemanticExpression.Call call => call.Type is not TypeConstraint.ManagedByRef
                && CSharpExpressionEmitter.TryByRefCallValueType(call) is null,
            SemanticExpression.NewObject => true,
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" } => true,
            SemanticExpression.Field { IsStatic: false, Key.Name: "value" } nullableField
                when CSharpTypeRenderer.IsNullable(nullableField.Key.DeclaringType) => true,
            SemanticExpression.Field { Key.Name: var backingName }
                when CSharpNames.BackingProperty(backingName) is not null => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } inner } => IsNonVariableValueType(inner, declaringType: null),
            _ => false
        };
        if (!isNonVariable)
        {
            return false;
        }

        var receiverType = TypeOf(expression);
        if (receiverType is TypeConstraint.ManagedValue { Type: var valueKey })
        {
            return CSharpCoercion.IsValueType?.Invoke(valueKey) != false && _enums?.IsEnum(valueKey) != true;
        }

        if (receiverType is TypeConstraint.ManagedReference { Type: { } refKey })
        {
            return CSharpCoercion.IsValueType?.Invoke(refKey) == true && _enums?.IsEnum(refKey) != true;
        }

        if (declaringType is { } declared)
        {
            return CSharpCoercion.IsValueType?.Invoke(declared) == true && _enums?.IsEnum(declared) != true;
        }

        return false;
    }

    private static string PreferredReceiverTempName(SemanticExpression receiver, TypeConstraint type)
    {
        if (receiver is SemanticExpression.Call { Method.Name: var methodName })
        {
            if (methodName.StartsWith("get_", StringComparison.Ordinal) && methodName.Length > 4)
            {
                return LowerFirst(methodName[4..]);
            }

            if (methodName.Length > 0)
            {
                return LowerFirst(methodName);
            }
        }

        if (receiver is SemanticExpression.Field { Key.Name: { Length: > 0 } fieldName })
        {
            return LowerFirst(CSharpNames.BackingProperty(fieldName) ?? fieldName);
        }

        if (type is TypeConstraint.ManagedValue { Type.Name: { Length: > 0 } typeName })
        {
            var tick = typeName.IndexOf('`', StringComparison.Ordinal);
            var stem = tick >= 0 ? typeName[..tick] : typeName;
            var plus = stem.LastIndexOf('+');
            if (plus >= 0 && plus + 1 < stem.Length)
            {
                stem = stem[(plus + 1)..];
            }

            return LowerFirst(stem);
        }

        return "value";

        static string LowerFirst(string name) =>
            string.IsNullOrEmpty(name) ? "value" : char.ToLowerInvariant(name[0]) + name[1..];
    }
}
