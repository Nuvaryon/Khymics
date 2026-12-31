using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

internal sealed partial class CSharpExpressionEmitter
{

    private static bool ConstraintMentionsTypeDefinition(TypeConstraint type, TypeKey target) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } r } => TypeKeyMentionsDefinition(r, target),
        TypeConstraint.ManagedValue { Type: var v } => TypeKeyMentionsDefinition(v, target),
        TypeConstraint.ManagedByRef { Type: { } b } => TypeKeyMentionsDefinition(b, target),
        _ => false
    };

    private static bool TypeKeyMentionsDefinition(TypeKey key, TypeKey target) =>
        TypeKey.SameDefinition(key, target)
        || (!key.Arguments.IsDefaultOrEmpty && key.Arguments.Any(arg => TypeKeyMentionsDefinition(arg, target)));

    private ExpressionSyntax EmitNewObject(SemanticExpression.NewObject creation)
    {
        if (TryEmitDelegateMethodGroup(creation) is { } methodGroup)
        {
            return methodGroup;
        }

        if (TryEmitCollectionInitializer(creation) is { } collection)
        {
            return collection;
        }

        // C# 匿名类型（`new <>f__AnonymousTypeN<...>(a, b)`）仅当方法内部局部/lambda 签名未按具名外壳类 `__f__AnonymousTypeN<...>`
        // 引用它时才还原为 `new { prop1 = a, prop2 = b }`；否则（如 LINQ lambda 返回 `Func<..., __f__AnonymousType0<...>>`）
        // 必须按具名外壳构造，避免匿名类型与具名类不兼容导致的 CS0029 / CS1662！
        if (creation.Members.IsDefaultOrEmpty
            && creation.CollectionItems.IsDefaultOrEmpty
            && CSharpNames.IsAnonymousTypeName(creation.ObjectType.Name)
            && !MethodExposesAnonymousType(creation.ObjectType)
            && CSharpNames.AnonymousTypeProperties?.Invoke(creation.ObjectType, creation.Arguments.Length) is { IsDefaultOrEmpty: false } anonProps
            && anonProps.Length == creation.Arguments.Length)
        {
            var declarators = new List<AnonymousObjectMemberDeclaratorSyntax>(anonProps.Length);
            var canUseAnonymous = true;
            for (var i = 0; i < anonProps.Length; i++)
            {
                var propIdent = CSharpNames.Identifier(anonProps[i], $"item{i}");
                var arg = creation.Arguments[i];
                if (arg is SemanticExpression.Lambda)
                {
                    canUseAnonymous = false;
                    break;
                }

                var argExpr = Emit(arg);
                // CS0828：匿名类型属性不允许直接赋无类型 `null`，按构造实参类型补强转 `(T)null`。
                if (argExpr.IsKind(SyntaxKind.NullLiteralExpression))
                {
                    var nullTarget = !creation.ParameterTypes.IsDefault && i < creation.ParameterTypes.Length
                        ? creation.ParameterTypes[i]
                        : !creation.ObjectType.Arguments.IsDefault && i < creation.ObjectType.Arguments.Length
                            ? new TypeConstraint.ManagedReference(creation.ObjectType.Arguments[i], creation.Evidence)
                            : new TypeConstraint.ManagedReference(new TypeKey("mscorlib.dll", "System", "Object"), creation.Evidence);
                    argExpr = SyntaxFactory.CastExpression(CSharpTypeRenderer.RenderStorage(nullTarget), argExpr);
                }

                declarators.Add(SyntaxFactory.AnonymousObjectMemberDeclarator(
                    SyntaxFactory.NameEquals(SyntaxFactory.IdentifierName(propIdent)),
                    argExpr));
            }

            if (canUseAnonymous)
            {
                return SyntaxFactory.AnonymousObjectCreationExpression(SyntaxFactory.SeparatedList(declarators));
            }
        }

        // 枚举对象初始化器 `new EnumType { value__ = k }`（ECMA-335 II.14.3：枚举没有公开字段 `value__`，CS0117）
        // 直接按枚举字面量/强转发射；CLR 基元结构体的单成员 `{ m_value = x }` 同理直接发射载荷 `x`。
        if (!creation.Members.IsDefault
            && creation.Members.Length == 1
            && !creation.Arguments.IsDefault
            && creation.Arguments.Length == 1)
        {
            if (creation.Members[0].Name == "value__" && TryEmitBoxedEnum(creation) is { } enumLiteral)
            {
                return enumLiteral;
            }

            if (creation.Members[0].Name == "m_value" && IsClrPrimitiveStruct(creation.ObjectType))
            {
                return CSharpCoercion.Apply(Emit(creation.Arguments[0]), TypeOf(creation.Arguments[0]), creation.Type);
            }

            // 单字段值类型经 `new S { _privateField = Unsafe.As<S, U>(ref src) }` 位复刻重建自身（例如 `DateTime._dateData`）：
            // 直接发射 `src` 自身，避免访问外部不可见的私有底层字段（CS0117 / CS0122）。
            var peeledSingleArg = creation.Arguments[0];
            while (peeledSingleArg is SemanticExpression.Unary { Operator: "cast" or "deref" or "*" } uSingle)
            {
                peeledSingleArg = uSingle.Operand;
            }

            if (peeledSingleArg is SemanticExpression.Call
                {
                    Method: { DeclaringType: { Namespace: "System.Runtime.CompilerServices", Name: "Unsafe" }, Name: var unsafeName },
                    Arguments.IsDefault: false,
                    Arguments.Length: 1
                } unsafeCall
                && (unsafeName == "As" || unsafeName.StartsWith("As`", StringComparison.Ordinal)))
            {
                var unsafeArg = unsafeCall.Arguments[0];
                var unwrappedSrc = unsafeArg is SemanticExpression.Unary { Operator: "address_of" or "byref" or "&" } addr ? addr.Operand : unsafeArg;
                var srcType = unwrappedSrc.Type is TypeConstraint.ManagedByRef { Type: { } refKey }
                    ? new TypeConstraint.ManagedValue(refKey, unwrappedSrc.Evidence)
                    : unwrappedSrc.Type;
                if (TypeKeyOf(srcType) is { } srcKey
                    && TypeKey.SameDefinition(srcKey, creation.ObjectType))
                {
                    return CSharpCoercion.Apply(Emit(unwrappedSrc), TypeOf(unwrappedSrc), creation.Type);
                }
            }
        }

        // 对象初始化器 new T { a = x, b = y }：按成员类型写字面量。
        if (!creation.Members.IsDefault
            && creation.Members.Length == creation.Arguments.Length
            && CSharpTypeRenderer.IsDirectTypeName(creation.ObjectType))
        {
            var members = creation.Members.Select((member, index) => (ExpressionSyntax)SyntaxFactory.AssignmentExpression(
                SyntaxKind.SimpleAssignmentExpression,
                BackingFieldAccess.Reference(
                    _declaringType,
                    member,
                    TryProjectExternalPrivateField(member.DeclaringType, member.Name)
                    ?? CSharpNames.FieldMember(member.Name, _ownerProperty, member.DeclaringType, isWrite: true)),
                creation.ParameterTypes.IsDefaultOrEmpty || index >= creation.ParameterTypes.Length
                    ? Emit(creation.Arguments[index])
                    : InitializerMember(creation.ParameterTypes[index], creation.Arguments[index], index, creation.ParameterTypes)));
            var created = SyntaxFactory.ObjectCreationExpression(
                CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(creation.ObjectType, creation.Evidence)));
            return creation.Members.Length == 0
                ? created.WithArgumentList(SyntaxFactory.ArgumentList())
                : created.WithInitializer(SyntaxFactory.InitializerExpression(
                    SyntaxKind.ObjectInitializerExpression,
                    SyntaxFactory.SeparatedList(members)));
        }

        // 实参已经是 T 且其余实参均为占位/未知残渣时才是拼包残渣，写那颗实参；
        // 若后续实参含真实表达式（如修改结构体字段后重建 `new CustomMissionPlane(plane.prefabID, loadoutID, plane.level)`），绝不能静默丢弃后续实参。
        if (creation.Type is TypeConstraint.ManagedValue
            && creation.Arguments.Length > 0
            && TypeKeyOf(creation.Arguments[0].Type) is { } actual
            && TypeKey.SameDefinition(actual, creation.ObjectType)
            && creation.Arguments.Skip(1).All(arg => arg is SemanticExpression.Unknown)
            && !(creation.Members.IsDefault
                && !creation.ParameterTypes.IsDefaultOrEmpty
                && TypeKeyOf(creation.ParameterTypes[0]) is { } declared
                && TypeKey.SameDefinition(declared, creation.ObjectType)))
        {
            return Emit(creation.Arguments[0]);
        }

        // new Nullable<T>(x) 在 C# 里就是隐式的 T → T?，源码不会写构造。x 是 cset 出来的 bool、T 是数值 / 枚举时，那层
        // bool → T 本身得写出来（BoolExtensions.ToInt 的 <c>value.Value ? 1 : 0</c>），省掉就成了 bool → int?，编不过。
        if (creation.Arguments.Length == 1 && CSharpTypeRenderer.IsNullable(creation.ObjectType))
        {
            // 可空枚举用整数常量构造（`new TimerStatus?(2)`）：常量按枚举定型写成成员名。int → E? 没有隐式转换，
            // 照原样写成 `2` 编不过（导出只能补成 `(TimerStatus?)2`）。
            // 常量也可能按共享实例的枚举占位定型（被调的是 `Nullable<Int32Enum>..ctor`）：占位只说宽度，值按这里的枚举写。
            if (NullableInner(creation.ObjectType, creation.Evidence) is { } enumeration
                && IsEnumLike(enumeration)
                && creation.Arguments[0] is SemanticExpression.Constant constant
                && (constant.Type is TypeConstraint.Integer || IsSharedEnumPlaceholder(constant.Type)))
            {
                return Emit(constant with { Type = enumeration });
            }

            // 不是常量的整数实参同理（共享实例里按占位枚举算出来的 `num`）：先转成枚举，E → E? 才是隐式的。
            // 这颗构造已经按接它的声明定成闭合实例时外面不会再补 `(E?)`，原样写 `num` 编不过。
            if (NullableInner(creation.ObjectType, creation.Evidence) is { } element && IsEnumLike(element))
            {
                return AsDeclared([element], creation.Arguments[0], 0);
            }

            if (NullableInner(creation.ObjectType, creation.Evidence) is { } inner)
            {
                if (TryEmitBooleanAs(creation.Arguments[0], inner) is { } chosen)
                {
                    return chosen;
                }

                // 实参类型比 T 更宽（如 `new byte?(intVar)`）或不同数值类型（`new double?(5)`）：必须按 T 强制转换，否则 CS0266 或装箱错类型。
                var argType = TypeOf(creation.Arguments[0]);
                var argName = CSharpTypeRenderer.RenderName(argType);
                var innerName = CSharpTypeRenderer.RenderName(inner);
                if (argName != innerName && !CSharpCoercion.IsImplicitNumeric(argName, innerName))
                {
                    return AsDeclared([inner], creation.Arguments[0], 0);
                }
            }

            return Emit(creation.Arguments[0]);
        }

        // 枚举没有用户构造。TypeInfo + ABI 残留被收成 new E(live-in, …)
        // 时，这里按装箱载荷写成员，避免发一句编不过的 new。
        if (TryEmitBoxedEnum(creation) is { } boxed)
        {
            return boxed;
        }

        return !CSharpTypeRenderer.IsDirectTypeName(creation.ObjectType)
            ? EmitGenericIntrinsic(
                creation.Type,
                "Invoke",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal($"object.new:{creation.ObjectType}")),
                    .. creation.Arguments.Select(Emit)
                ])
            : SyntaxFactory.ObjectCreationExpression(
                    CSharpTypeRenderer.Render(
                        new TypeConstraint.ManagedReference(
                            creation.ObjectType,
                            creation.Evidence)))
                .WithArgumentList(
                    !creation.ParameterTypes.IsDefaultOrEmpty && creation.ParameterTypes.Length == creation.Arguments.Length
                        ? ConstructorArguments(creation, ClosedParameters(creation))
                        : Arguments(creation.Arguments));
    }

    private ArgumentListSyntax ConstructorArguments(SemanticExpression.NewObject creation, ImmutableArray<TypeConstraint> parameters)
    {
        var ctorKey = new MethodKey(creation.ObjectType, ".ctor");
        return SyntaxFactory.ArgumentList(
            SyntaxFactory.SeparatedList(
                creation.Arguments.Select((argument, index) =>
                    EmitCallOrCtorArgument(
                        parameters,
                        argument,
                        index,
                        fallbackEmit: () =>
                        {
                            if (_parameterDefaults is IMethodSignatureLookup signatures
                                && signatures.HasOverloadAt(ctorKey, index)
                                && !signatures.IsUniformParameter(ctorKey, index, parameters[index])
                                && ContestedArgument(ctorKey, index, creation.Arguments.Length, argument, parameters[index]) is { } disambiguated)
                            {
                                return SyntaxFactory.Argument(disambiguated);
                            }

                            return SyntaxFactory.Argument(LongLiteralIn(ctorKey, parameters[index], argument, index, creation.Arguments.Length) is { } narrow
                                ? Emit(narrow)
                                : AsDeclared(parameters, argument, index));
                        }))));
    }

    /// <summary>
    /// 构造形参表里光秃的类型形参有两种来历，写法一样：被构造类型自己的占位（T、T1…按位置，要换成这个实例的实参），或者调用点已经按实例
    /// 代换过、落在宿主作用域里的类型形参（共享泛型体里 <c>new ValueTuple&lt;int, T, T1, T2&gt;(2, default, default, result)</c> 的形参表是
    /// <c>(int, T, T1, T2)</c>）。后一种再按位置换一遍就错了位：<c>T</c> 换成了 <c>int</c>，<c>default(T)</c> 写成 <c>0</c>。
    /// 在构造类型上查询声明的形参类型，只在声明不能区分两种作用域时才看实参。
    /// </summary>
    private ImmutableArray<TypeConstraint> ClosedParameters(SemanticExpression.NewObject creation)
    {
        var closed = creation.ParameterTypes
            .Select(parameter => ClosedParameter(parameter, creation.ObjectType, creation.Evidence))
            .ToImmutableArray();
        if (creation.ObjectType.IsConstructed && _parameterDefaults is IMethodSignatureLookup signatures)
        {
            var ctor = new MethodKey(creation.ObjectType, ".ctor");
            var declared = true;
            var instantiated = true;
            for (var i = 0; i < closed.Length; i++)
            {
                if (TypeConstraintShape.Same(creation.ParameterTypes[i], closed[i])) continue;
                var matchesWritten = signatures.IsUniformParameter(ctor, i, creation.ParameterTypes[i]);
                var matchesClosed = signatures.IsUniformParameter(ctor, i, closed[i]);
                if (!matchesWritten && !matchesClosed) continue;
                declared &= matchesWritten;
                instantiated &= matchesClosed;
            }
            if (declared != instantiated) return declared ? creation.ParameterTypes : closed;
        }
        var inScope = false;
        for (var index = 0; index < closed.Length; index++)
        {
            if (TypeKeyOf(creation.ParameterTypes[index]) is not { } written
                || TypeConstraintShape.Same(creation.ParameterTypes[index], closed[index]))
            {
                continue;
            }

            var argType = creation.Arguments[index].Type;
            if (TypeKeyOf(closed[index]) is { } replaced)
            {
                if (TypeKeyOf(argType) is { } actual)
                {
                    if (actual == replaced)
                    {
                        return closed;
                    }

                    inScope |= actual == written;
                }
            }
            else
            {
                // closed[index] 是基元类型（bool / int / float 等，TypeKeyOf 为 null）：
                // 实参本身已与该基元同形时，说明参数表仍是未代换的模板占位；
                // 实参类型就是 written（宿主作用域内的类型形参 T，如 `new ValueTuple<bool, T>(false, result)` 第 2 参），
                // 说明参数表早已按实例代换过，绝不可再按第 0 位替换成 bool（否则 result 被强转成 `result != null`）。
                if (TypeConstraintShape.Same(argType, closed[index]))
                {
                    return closed;
                }

                if (TypeKeyOf(argType) is { } actual && actual == written)
                {
                    inScope = true;
                }
            }
        }

        return inScope ? creation.ParameterTypes : closed;
    }

    private TypeConstraint ClosedParameter(TypeConstraint parameter, TypeKey owner, EvidenceSet evidence)
    {
        if (parameter is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: var shared } }
            && shared.EndsWith("Enum", StringComparison.Ordinal)
            && !owner.Arguments.IsDefaultOrEmpty
            && owner.Arguments.Where(argument => _enums?.IsEnum(argument) == true).ToArray() is [var only])
        {
            return new TypeConstraint.ManagedValue(only, evidence);
        }

        var placeholder = parameter switch
        {
            TypeConstraint.ManagedReference { Type: { Assembly: "" or null, Namespace: "" or null, Name: var name } } => name,
            TypeConstraint.ManagedValue { Type: { Assembly: "" or null, Namespace: "" or null, Name: var name } } => name,
            _ => null
        };
        if (placeholder is null || placeholder.Length == 0 || placeholder[0] != 'T' || owner.Arguments.IsDefaultOrEmpty)
        {
            return parameter;
        }

        var slot = placeholder.Length == 1 ? 0 : int.TryParse(placeholder.AsSpan(1), out var number) ? number : -1;
        return slot >= 0 && slot < owner.Arguments.Length ? ValueOf(owner.Arguments[slot], evidence) : parameter;
    }

    /// <summary>
    /// 集合初始化器 <c>new T(…) { a, { b, c } }</c>（<see cref="SemanticExpression.NewObject.CollectionItems"/>）：构造实参在前，
    /// 各项的实参依次接在后面。构造部分照普通的 new 写（没有构造实参时省掉括号，源码的写法）；每一项照对应那次 Add 调用的实参写，
    /// 一个实参写成元素本身，多个写成 <c>{ k, v }</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitCollectionInitializer(SemanticExpression.NewObject creation)
    {
        if (creation.CollectionItems.IsDefaultOrEmpty
            || creation.CollectionItems.Sum(item => item.Arity) is var itemArguments && itemArguments > creation.Arguments.Length)
        {
            return null;
        }

        var constructorArguments = creation.Arguments.Length - itemArguments;
        var types = creation.ParameterTypes.IsDefault ? [] : creation.ParameterTypes;
        if (EmitNewObject(creation with
            {
                Arguments = creation.Arguments[..constructorArguments],
                ParameterTypes = types.Length >= constructorArguments ? types[..constructorArguments] : default,
                CollectionItems = default
            }) is not ObjectCreationExpressionSyntax created)
        {
            return null;
        }

        var items = new List<ExpressionSyntax>();
        var at = constructorArguments;
        foreach (var item in creation.CollectionItems)
        {
            var add = new SemanticExpression.Call(
                item.Method,
                "Add",
                null,
                creation.Arguments.Slice(at, item.Arity),
                CallDispatch.Virtual,
                new TypeConstraint.Unknown(creation.Evidence),
                creation.Evidence,
                types.Length >= at + item.Arity ? types.Slice(at, item.Arity) : default);
            var values = add.Arguments.Select((argument, index) => EmitArgument(add, argument, index).Expression).ToList();
            items.Add(values.Count == 1
                ? values[0]
                : SyntaxFactory.InitializerExpression(SyntaxKind.ComplexElementInitializerExpression, SyntaxFactory.SeparatedList(values)));
            at += item.Arity;
        }

        return (constructorArguments == 0 ? created.WithArgumentList(null) : created)
            .WithInitializer(SyntaxFactory.InitializerExpression(SyntaxKind.CollectionInitializerExpression, SyntaxFactory.SeparatedList(items)));
    }

    /// <summary>
    /// 构造器形参里按声明类型写实参的那几种：数值、bool、枚举。构造器签名是按 arity 从 metadata 取的
    /// 未代换那一份，引用 / 泛型形参（<c>List&lt;T&gt;(IEnumerable&lt;T&gt;)</c> 擦成 <c>IEnumerable&lt;object&gt;</c>）
    /// 照它强转只会改坏重载，结构体形参也没有可改写的字面量，这些照旧原样写。
    /// </summary>
    private bool IsScalarParameter(TypeConstraint parameter) =>
        parameter is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
        || parameter is TypeConstraint.ManagedValue { Type: { } type } && _enums?.IsEnum(type) == true;

    /// <summary>
    /// 枚举装箱的载荷：唯一整数字面量，或全是占位时的默认 0。
    /// </summary>
    private ExpressionSyntax? TryEmitBoxedEnum(SemanticExpression.NewObject creation)
    {
        if ((_enums?.IsEnum(creation.ObjectType) != true
                && !(!creation.Members.IsDefault && creation.Members.Length == 1 && creation.Members[0].Name == "value__"))
            || creation.ObjectType.Namespace == "System"
                && creation.ObjectType.Name is "Enum" or "ValueType")
        {
            return null;
        }

        SemanticExpression? payload = null;
        foreach (var argument in creation.Arguments)
        {
            if (SemanticAbi.IsPlaceholder(argument)
                || argument is SemanticExpression.Unknown
                || argument.Type is TypeConstraint.Unknown or TypeConstraint.Conflict
                    or TypeConstraint.Float
                || argument is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "Default" or "Uninitialized"
                }
                || !SemanticConstants.TryInt64(argument, out _)
                    && creation.Arguments.Length > 1)
            {
                continue;
            }

            if (payload is not null)
            {
                payload = null;
                break;
            }

            payload = argument;
        }

        var type = new TypeConstraint.Enum(
            creation.ObjectType,
            new TypeConstraint.Integer(32, Signedness.Signed, creation.Evidence),
            creation.Evidence);
        if (payload is null)
        {
            return Emit(new SemanticExpression.Constant(0L, type, creation.Evidence));
        }

        return payload is SemanticExpression.Constant constant
            && CSharpLiteralTyping.Retype(constant, type, _enums) is { } typed
                ? Emit(typed)
                : CSharpCoercion.Apply(Emit(payload), TypeOf(payload), type);
    }

    /// <summary>
    /// <c>new Action(this, metadata.method:Type::OnFoo)</c> 在源码里是方法组
    /// <c>new Action(this.OnFoo)</c>。第二实参按 usage 名还原，不要把 MethodInfo 槽写成 Invoke。
    /// </summary>
    private ExpressionSyntax? TryEmitDelegateMethodGroup(SemanticExpression.NewObject creation)
    {
        // 委托是引用类型：值类型的两参构造（`new Vector2(float.Parse(a), float.Parse(b))`）不是
        // `new D(target, methodPtr)`，第二个实参是普通调用的结果，不是方法组。
        // 对象初始化器（Members 有值）的实参是各成员的值：`new AdNetworkPlatform { certified = c, version = RemoveVersionLastDigit(text) }`
        // 不是 `new D(c, RemoveVersionLastDigit)`。
        // 第二实参是普通的无参调用（不是 metadata.method 用法）时，它也可能真是一次调用：
        // `new AndroidJavaObject("…$Builder", Array.Empty<object>())` 不是 `"…$Builder".Empty`。那种写法只在类型看着是委托时才当方法组。
        if (creation.Type is TypeConstraint.ManagedValue
            || !creation.Members.IsDefault
            || creation.Arguments.Length is not (2 or 3)
            || creation.Arguments.Length == 3 && !IsNullTarget(creation.Arguments[2])
            || !CSharpTypeRenderer.IsDirectTypeName(creation.ObjectType)
            || !TryMethodGroupMember(creation.Arguments[1], out var typeFullName, out var methodName, out var typeArguments)
            || creation.Arguments[1] is SemanticExpression.Call
                && !DelegateTypes.IsDelegate(creation.ObjectType, DelegateFacts))
        {
            return null;
        }

        SimpleNameSyntax method = !typeArguments.IsDefaultOrEmpty
            && typeArguments.All(arg => CSharpTypeRenderer.IsDirectTypeName(arg)
                && !FullySharedGenericAbi.IsFullySharedGenericType(arg))
            ? SyntaxFactory.GenericName(
                SyntaxFactory.Identifier(CSharpNames.Identifier(methodName, "Method")),
                SyntaxFactory.TypeArgumentList(
                    SyntaxFactory.SeparatedList(
                        typeArguments.Select(arg => SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(arg))))))
            : SyntaxFactory.IdentifierName(CSharpNames.Identifier(methodName, "Method"));
        var target = creation.Arguments[0];
        ExpressionSyntax group;
        if (target is SemanticExpression.Parameter { Index: -1 })
        {
            group = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ThisExpression(),
                method);
        }
        else if (IsNullTarget(target))
        {
            group = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseTypeName(CSharpNames.TypeName(typeFullName)),
                method);
        }
        else
        {
            group = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                EmitOperand(target),
                method);
        }

        return group;
    }

    private static bool TryMethodGroupMember(
        SemanticExpression expression,
        out string typeFullName,
        out string methodName,
        out ImmutableArray<TypeKey> typeArguments)
    {
        typeFullName = "";
        methodName = "";
        typeArguments = default;
        if (TryMethodUsage(expression, out typeFullName, out methodName))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { UsageMethod: { } usageMethod })
            {
                if (usageMethod.IsConstructed)
                {
                    typeArguments = usageMethod.Arguments;
                }

                if (usageMethod.DeclaringType.IsConstructed)
                {
                    typeFullName = CSharpTypeRenderer.RenderName(usageMethod.DeclaringType);
                }
            }

            return true;
        }

        // 方法组已经折成命名调用 / 方法指针，不再带 metadata.method: 前缀。方法指针在通用寄存器里，
        // 结果是浮点 / 值类型的调用是真调用（`float.Parse(s)`），不是方法组。
        if (expression is SemanticExpression.Call call
            && call.Type is not (TypeConstraint.Float or TypeConstraint.ManagedValue)
            && (call.Arguments.IsDefaultOrEmpty || call.Arguments.Length <= 1)
            && !string.IsNullOrWhiteSpace(call.Method?.Name ?? Tail(call.DisplayName)))
        {
            var name = call.Method?.Name ?? Tail(call.DisplayName);
            if (name is ".ctor" or "ctor" or "_ctor" or "Invoke" or "BeginInvoke" or "EndInvoke")
            {
                return false;
            }

            methodName = name;
            typeFullName = call.Method is { } key
                ? CSharpTypeRenderer.RenderName(key.DeclaringType)
                : "";
            if (call.Method is { IsConstructed: true } constructed)
            {
                typeArguments = constructed.Arguments;
            }

            return true;
        }

        return false;
    }

    private static bool TryMethodUsage(
        SemanticExpression expression,
        out string typeFullName,
        out string methodName)
    {
        typeFullName = "";
        methodName = "";
        return expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && FactDbVirtualDispatchResolver.TryParseUsageName(
                intrinsic.Name,
                out _,
                out typeFullName,
                out methodName);
    }

    private static bool IsNullTarget(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0U or 0UL };

    private ExpressionSyntax EmitLambda(SemanticExpression.Lambda lambda, bool typed = false)
    {
        var emitted = EmitLambdaCore(lambda, typed);
        return emitted is ParenthesizedLambdaExpressionSyntax parenthesized && ContainsOwnAwait(parenthesized)
            ? parenthesized.WithAsyncKeyword(SyntaxFactory.Token(SyntaxKind.AsyncKeyword))
            : emitted;
    }

    /// <summary>lambda 体里本层的 await（不进嵌套的 lambda / 局部函数）：有就是 async lambda。</summary>
    private static bool ContainsOwnAwait(ParenthesizedLambdaExpressionSyntax lambda) =>
        lambda.Body
            .DescendantNodesAndSelf(node =>
                node == lambda.Body
                || node is not LambdaExpressionSyntax
                    and not AnonymousMethodExpressionSyntax
                    and not LocalFunctionStatementSyntax)
            .OfType<AwaitExpressionSyntax>()
            .Any();

    private ExpressionSyntax EmitLambdaCore(SemanticExpression.Lambda lambda, bool typed)
    {
        // 委托的形参带 ref / out / in 时，lambda 的形参表必须写出类型和同样的修饰符：隐式类型的形参表不能带修饰符，
        // 不带又对不上委托（ECMA-334 §12.19.3；CS1676）——`(ref Vector2Int r, int v) => r.x = v`，不是 `(r, v) => r.x = v`。
        // 形参表要么全写类型要么全不写，所以整张表都写。
        // 先进入参数作用域再构建形参表：避免未命名形参在头部全写成 "arg"（CS0100）、体里写成 "arg0"（CS0103）以及与外层局部重名（CS0136）。
        using var scope = _names.EnterParameters(lambda.Parameters);
        typed |= lambda.Parameters.Any(parameter => parameter.Type is TypeConstraint.ManagedByRef);
        var parameters = SyntaxFactory.ParameterList(
            SyntaxFactory.SeparatedList(
                lambda.Parameters.Select(parameter =>
                {
                    var declared = SyntaxFactory.Parameter(
                        SyntaxFactory.Identifier(_names.Parameter(parameter)));
                    if (typed && parameter.Type is TypeConstraint.ManagedByRef byRef)
                    {
                        TypeConstraint referent = byRef.Type is { } key
                            ? new TypeConstraint.ManagedValue(key, byRef.Evidence)
                            : new TypeConstraint.Unknown(byRef.Evidence);
                        return declared
                            .WithType(CSharpTypeRenderer.RenderStorage(referent))
                            .AddModifiers(SyntaxFactory.Token(ByRefKeyword(byRef.Direction)));
                    }

                    return typed ? declared.WithType(CSharpTypeRenderer.RenderStorage(parameter.Type)) : declared;
                })));
        if (lambda.StructuredBody is { } structured && LambdaBlockEmitter is { } emitBlock)
        {
            // lambda 体是自己的作用域（C#）：体里声明的局部出了体就不可见。同一段 lambda 在多处展开（编译器把外面的分支复制了）时，
            // 每一处都得各自声明；否则第二处只剩赋值，声明在兄弟作用域里，`x = Uninitialized` 也成了一句残留。
            var enclosing = DeclaredLocals.ToHashSet();
            var block = emitBlock(structured, CSharpEmitter.BodyReturnType(lambda), lambda.Graph);
            DeclaredLocals.IntersectWith(enclosing);
            if (block.Statements.Count == 1)
            {
                switch (block.Statements[0])
                {
                    case ExpressionStatementSyntax single:
                        return SyntaxFactory.ParenthesizedLambdaExpression(parameters, single.Expression);
                    case ReturnStatementSyntax { Expression: { } returned }:
                        return SyntaxFactory.ParenthesizedLambdaExpression(parameters, returned);
                }
            }

            return SyntaxFactory.ParenthesizedLambdaExpression(parameters, block);
        }

        if (lambda.Body.Length == 1)
        {
            switch (lambda.Body[0])
            {
                case SemanticStatement.Expression expression:
                    return SyntaxFactory.ParenthesizedLambdaExpression(parameters, Emit(expression.Value));
                case SemanticStatement.Return { Value: { } value }:
                    return SyntaxFactory.ParenthesizedLambdaExpression(parameters, Emit(value));
            }
        }

        // 直线体也是独立作用域：恢复 DeclaredLocals 防止局部泄漏到兄弟 lambda。
        var savedLocals = DeclaredLocals.ToHashSet();
        try
        {
            var bodyStatements = lambda.Body.Select(EmitLambdaStatement).ToArray();
            return SyntaxFactory.ParenthesizedLambdaExpression(
                parameters,
                CSharpEmitter.TrimTrailingReturn(SyntaxFactory.Block(bodyStatements)));
        }
        finally
        {
            DeclaredLocals.IntersectWith(savedLocals);
        }
    }

    private StatementSyntax EmitLambdaStatement(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: var lfName, Arguments: [SemanticExpression.Lambda] }
            }
            && lfName.StartsWith(CSharpStatementEmitter.LocalFunctionPrefix, StringComparison.Ordinal)
            && LambdaBlockEmitter is { } emitBlock)
        {
            var emittedBlock = emitBlock(
                new StructuredStatement.Block([new StructuredStatement.Semantic(statement, statement.Evidence)], statement.Evidence),
                null,
                null);
            if (emittedBlock.Statements.Count == 1)
            {
                return emittedBlock.Statements[0];
            }
        }

        return statement switch
        {
            SemanticStatement.Expression expression =>
                SyntaxFactory.ExpressionStatement(Emit(expression.Value)),
            SemanticStatement.Return { Value: null } => SyntaxFactory.ReturnStatement(),
            SemanticStatement.Return { Value: { } value } =>
                SyntaxFactory.ReturnStatement(Emit(value)),
            // 首次赋值的局部补声明，并按目标定型做强制转换（与方法体赋值一致）。
            SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal } assign when Declares(targetLocal) =>
                SyntaxFactory.LocalDeclarationStatement(
                    SyntaxFactory.VariableDeclaration(
                        CSharpTypeRenderer.RenderStorage(TypeOf(targetLocal)),
                        SyntaxFactory.SingletonSeparatedList(
                            SyntaxFactory.VariableDeclarator(SyntaxFactory.Identifier(_names.Local(targetLocal)))
                                .WithInitializer(SyntaxFactory.EqualsValueClause(Coerced(assign.Value, TypeOf(targetLocal))))))),
            SemanticStatement.Assign assign =>
                SyntaxFactory.ExpressionStatement(
                    SyntaxFactory.AssignmentExpression(
                        SyntaxKind.SimpleAssignmentExpression,
                        EmitStorage(assign.Target),
                        Coerced(assign.Value, TypeOf(assign.Target)))),
            SemanticStatement.Throw thrown => SyntaxFactory.ThrowStatement(Emit(thrown.Value)),
            SemanticStatement.StoreIntrinsic store =>
                SyntaxFactory.ExpressionStatement(EmitInvokeVoid(store.Name, store.Arguments)),
            _ => SyntaxFactory.EmptyStatement()
        };
    }

    private InvocationExpressionSyntax EmitInvokeVoid(
        string name,
        ImmutableArray<SemanticExpression> arguments)
    {
        var target = SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
            SyntaxFactory.IdentifierName("InvokeVoid"));
        var emitted = new[]
        {
            SyntaxFactory.Argument(
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.StringLiteralExpression,
                    SyntaxFactory.Literal(name)))
        }.Concat(arguments.Select(argument => SyntaxFactory.Argument(EmitResidueArgument(argument))));
        return SyntaxFactory.InvocationExpression(
            target,
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(emitted)));
    }

    private static bool TryDimensionExtents(SemanticExpression.NewArray array, out int[] extents)
    {
        var dimensions = new List<int>(array.Rank);
        long product = 1;
        foreach (var dim in array.Lengths)
        {
            if (!SemanticConstants.TryInt64(dim, out var value) || value is <= 0 or > int.MaxValue)
            {
                extents = [];
                return false;
            }

            dimensions.Add((int)value);
            product *= value;
            if (product > array.Elements.Length)
            {
                extents = [];
                return false;
            }
        }

        if (product != array.Elements.Length)
        {
            extents = [];
            return false;
        }

        extents = [.. dimensions];
        return true;
    }

    private InitializerExpressionSyntax BuildMultiDimensionalInitializer(
        ImmutableArray<SemanticExpression> elements,
        TypeKey elementType,
        int[] extents,
        int dimension,
        int offset)
    {
        var count = extents[dimension];
        if (dimension == extents.Length - 1)
        {
            var leaves = new ExpressionSyntax[count];
            for (var i = 0; i < count; i++)
            {
                leaves[i] = InitializerElement(elements[offset + i], elementType);
            }

            return SyntaxFactory.InitializerExpression(
                SyntaxKind.ArrayInitializerExpression,
                SyntaxFactory.SeparatedList(leaves));
        }

        var stride = 1;
        for (var d = dimension + 1; d < extents.Length; d++)
        {
            stride *= extents[d];
        }

        var groups = new ExpressionSyntax[count];
        for (var i = 0; i < count; i++)
        {
            groups[i] = BuildMultiDimensionalInitializer(elements, elementType, extents, dimension + 1, offset + i * stride);
        }

        return SyntaxFactory.InitializerExpression(
            SyntaxKind.ArrayInitializerExpression,
            SyntaxFactory.SeparatedList(groups));
    }

    private ExpressionSyntax EmitNewArray(SemanticExpression.NewArray array)
    {
        if (!CSharpTypeRenderer.IsDirectTypeName(array.ElementType))
        {
            return EmitGenericIntrinsic(
                array.Type,
                "Invoke",
                [
                    SyntaxFactory.LiteralExpression(
                        SyntaxKind.StringLiteralExpression,
                        SyntaxFactory.Literal($"array.new:{array.ElementType}")),
                    Emit(array.Length)
                ]);
        }

        var element = CSharpTypeRenderer.Render(
            new TypeConstraint.ManagedValue(array.ElementType, array.Evidence));
        if (array.HasInitializer)
        {
            // `new T[] { a, b, c }`：长度由初始化器给出，方括号留空；多维（二维及以上）按行主序依各维长度递归嵌套花括号。
            InitializerExpressionSyntax initializer;
            if (!array.RawByteElements.IsDefaultOrEmpty)
            {
                initializer = SyntaxFactory.InitializerExpression(
                    SyntaxKind.ArrayInitializerExpression,
                    SyntaxFactory.SingletonSeparatedList(CSharpRawByteArrays.PackMarker(array.RawByteElements)));
            }
            else if (array.Rank >= 2 && TryDimensionExtents(array, out var extents))
            {
                initializer = BuildMultiDimensionalInitializer(array.Elements, array.ElementType, extents, 0, 0);
            }
            else
            {
                initializer = SyntaxFactory.InitializerExpression(
                    SyntaxKind.ArrayInitializerExpression,
                    SyntaxFactory.SeparatedList(array.Elements.Select(item => InitializerElement(item, array.ElementType))));
            }

            var omitted = Enumerable.Range(0, array.Rank)
                .Select(_ => (ExpressionSyntax)SyntaxFactory.OmittedArraySizeExpression());
            var emptyRank = SyntaxFactory.ArrayRankSpecifier(SyntaxFactory.SeparatedList(omitted));
            var arrayType = element is ArrayTypeSyntax nestedElement
                ? nestedElement.WithRankSpecifiers(nestedElement.RankSpecifiers.Insert(0, emptyRank))
                : SyntaxFactory.ArrayType(element).WithRankSpecifiers(SyntaxFactory.SingletonList(emptyRank));
            return SyntaxFactory.ArrayCreationExpression(arrayType).WithInitializer(initializer);
        }

        // 多维数组的各维长度写在同一对方括号里：`new T[2, 7]`。
        var length = SyntaxFactory.ArrayRankSpecifier(
            SyntaxFactory.SeparatedList(array.Lengths.Select(Emit)));

        // 元素类型自己就是数组时，长度要排在它的方括号之前：`new T[n][]`。反过来写出的
        // `new T[][n]` 头一对方括号是空的，编译不过。
        return SyntaxFactory.ArrayCreationExpression(
            element is ArrayTypeSyntax nested
                ? nested.WithRankSpecifiers(nested.RankSpecifiers.Insert(0, length))
                : SyntaxFactory.ArrayType(element)
                    .WithRankSpecifiers(SyntaxFactory.SingletonList(length)));
    }

    private ExpressionSyntax EmitIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Name == "Default")
        {
            // 数值与 bool 的 default 就是零字面量（<c>0f</c>、<c>0L</c>、<c>false</c>）。带后缀的字面量在实参位置上选到的重载
            // 与 <c>default(T)</c> 相同；没有后缀的窄整数（short / byte / char）、枚举、结构体、引用照旧写 <c>default(T)</c>。
            object? zero = CSharpTypeRenderer.RenderName(intrinsic.Type) switch
            {
                "float" => 0f,
                "double" => 0.0,
                "int" => 0,
                "long" => 0L,
                "uint" => 0U,
                "ulong" => 0UL,
                "bool" => false,
                _ => null
            };
            // metadata 说是类的引用类型，default 就是 null（<c>UpdateView(null)</c>，不写 <c>(BaseEvent)(default(object))</c>）；
            // 类型形参、说不清或其实是值类型（约束定错了：Keyframe）照旧写 default(T)。
            if (zero is null
                && intrinsic.Type is TypeConstraint.ManagedReference { Type: { } reference }
                && !CSharpCoercion.IsUnboundTypeParameter(reference)
                && CSharpCoercion.IsValueType?.Invoke(reference) == false)
            {
                return SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression);
            }

            return zero is null
                ? SyntaxFactory.DefaultExpression(CSharpTypeRenderer.RenderStorage(intrinsic.Type))
                : CSharpExpressionPrimitives.Constant(new SemanticExpression.Constant(zero, intrinsic.Type, intrinsic.Evidence), _enums);
        }

        // Unity 2021.2–6000 kIl2CppMetadataUsageFieldRva（ldsflda HasFieldRVA 静态字段的数据指针）：
        // 发射全限定 System.Runtime.CompilerServices.Unsafe.AsPointer(ref System.Runtime.CompilerServices.Unsafe.AsRef(in DeclaringType.FieldName))。
        if (intrinsic is { Name: "metadata.field_data", UsageField: { } rvaField })
        {
            var fieldExpr = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(rvaField.DeclaringType, intrinsic.Evidence)),
                SyntaxFactory.IdentifierName(CSharpNames.Identifier(rvaField.Name)));
            var unsafeType = SyntaxFactory.ParseName("System.Runtime.CompilerServices.Unsafe");
            var inArg = SyntaxFactory.Argument(fieldExpr)
                .WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.InKeyword));
            var asRefCall = SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    unsafeType,
                    SyntaxFactory.IdentifierName("AsRef")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(inArg)));
            var refArg = SyntaxFactory.Argument(asRefCall)
                .WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.RefKeyword));
            return SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    unsafeType,
                    SyntaxFactory.IdentifierName("AsPointer")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(refArg)));
        }

        // ECMA-335 localloc（字节数 → 元素个数）：localloc 的实参始终是字节数，而 C# `stackalloc T[n]` 接收的是元素个数；
        // 按元素字节宽折算元素个数，折不出整除时退回 `(T*)(stackalloc byte[bytes])`，杜绝多分配 sizeof(T) 倍导致栈溢出！
        if (intrinsic is { Name: "stackalloc", Arguments: [var stackAllocLength] })
        {
            if (intrinsic.Type is TypeConstraint.NativePointer { Pointee: { } pointee })
            {
                var elemSize = PointerElementSize(pointee);
                if (elemSize == 1)
                {
                    var rank = SyntaxFactory.ArrayRankSpecifier(
                        SyntaxFactory.SingletonSeparatedList(EmitArrayIndex(stackAllocLength)));
                    return SyntaxFactory.StackAllocArrayCreationExpression(
                        SyntaxFactory.ArrayType(CSharpTypeRenderer.RenderStorage(pointee), SyntaxFactory.SingletonList(rank)));
                }

                if (elemSize is > 1 and var size && ElementCount(stackAllocLength, size) is { } elementCount)
                {
                    var rank = SyntaxFactory.ArrayRankSpecifier(
                        SyntaxFactory.SingletonSeparatedList(elementCount));
                    return SyntaxFactory.StackAllocArrayCreationExpression(
                        SyntaxFactory.ArrayType(CSharpTypeRenderer.RenderStorage(pointee), SyntaxFactory.SingletonList(rank)));
                }

                var byteRank = SyntaxFactory.ArrayRankSpecifier(
                    SyntaxFactory.SingletonSeparatedList(EmitArrayIndex(stackAllocLength)));
                var rawAlloc = SyntaxFactory.StackAllocArrayCreationExpression(
                    SyntaxFactory.ArrayType(
                        SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ByteKeyword)),
                        SyntaxFactory.SingletonList(byteRank)));
                return SyntaxFactory.CastExpression(
                    CSharpTypeRenderer.RenderStorage(intrinsic.Type),
                    SyntaxFactory.ParenthesizedExpression(rawAlloc));
            }

            var lengthRank = SyntaxFactory.ArrayRankSpecifier(
                SyntaxFactory.SingletonSeparatedList(EmitArrayIndex(stackAllocLength)));
            return SyntaxFactory.StackAllocArrayCreationExpression(
                SyntaxFactory.ArrayType(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ByteKeyword)),
                    SyntaxFactory.SingletonList(lengthRank)));
        }

        // il2cpp 浮点 → 整数转换在 ARM 上的 +Inf 哨兵（ssa.select / cselect 都会是）：整个选择就是转换那一臂。
        if (FloatToIntSentinelFold.TryFoldSelect(intrinsic) is { } sentinelArm)
        {
            return Emit(sentinelArm);
        }

        if (TryEmitSelect(intrinsic) is { } selected)
        {
            return selected;
        }

        if (TryEmitMathRoundIntrinsic(intrinsic) is { } rounded)
        {
            return rounded;
        }

        // 源码里的字符串已经是 System.String。il2cpp 再 ldr 一次会被降成
        // load.unknown(s)，写成 Invoke 只是把 GetLocalizedString("ui_…") 读糊。
        if (TryEmitIdentityLoad(intrinsic) is { } loaded)
        {
            return loaded;
        }

        if (TryEmitCaughtLoad(intrinsic) is { } caught)
        {
            return caught;
        }

        if (TryEmitArm64Operator(intrinsic) is { } arm)
        {
            return arm;
        }

        if (NamedCallIntrinsicFolding.TryBind(
                intrinsic.Name,
                intrinsic.Arguments,
                intrinsic.Type,
                intrinsic.Evidence) is { } named)
        {
            return Emit(named);
        }

        // 返回值定型与方法返回类型不一致时留下的转换。C# 里这就是一次强制转换（bool 那侧是
        // 真值判断），照 intrinsic 写出来只是把一次转换藏进不可读的调用里。
        if (intrinsic is { Name: "abi.return_cast", Arguments: [var returned] })
        {
            return CSharpCoercion.Apply(
                Emit(returned),
                TypeOf(returned),
                intrinsic.Type);
        }

        if (TryEmitTypeof(intrinsic) is { } typeOf)
        {
            return typeOf;
        }

        if (TryEmitSizeof(intrinsic) is { } sizeOf)
        {
            return sizeOf;
        }

        if (TryEmitLeftoverConvert(intrinsic) is { } converted)
        {
            return converted;
        }

        if (TryEmitConstLookup(intrinsic) is { } lookup)
        {
            return lookup;
        }

        if (TryEmitMethodInfo(intrinsic) is { } methodInfo)
        {
            return methodInfo;
        }

        if (TryEmitFieldInfo(intrinsic) is { } fieldInfo)
        {
            return fieldInfo;
        }

        if (StructuredCxxPersonality.IsBeginCatch(intrinsic)
            || StructuredCxxPersonality.IsCaughtWrapper(intrinsic)
            || StructuredCxxPersonality.IsCaughtException(intrinsic))
        {
            return SyntaxFactory.IdentifierName("e");
        }

        if (intrinsic.Name == "cselect" && intrinsic.Arguments.Length == 3)
        {
            // `!c ? a : b` 就是 `c ? b : a`（ssa.select 那边见 TryEmitSelect）：csel 按条件码的哪一面选只是寄存器分配的结果。
            var (test, whenTrue, whenFalse) = intrinsic.Arguments[0] is SemanticExpression.Unary { Operator: "!", Operand: var positive }
                && IsBooleanValued(positive)
                    ? (positive, intrinsic.Arguments[2], intrinsic.Arguments[1])
                    : (intrinsic.Arguments[0], intrinsic.Arguments[1], intrinsic.Arguments[2]);
            // 条件写成 C# 得是 bool：定型是整数的局部（比较结果又当 0 / 1 用、声明成 int 的那种）写 `x != 0`，与 TryEmitSelect 同。
            var condition = Parenthesized(IsBooleanValued(test)
                ? Emit(test)
                : CSharpCoercion.Apply(Emit(test), TypeOf(test), new TypeConstraint.Integer(1, Signedness.Unsigned, test.Evidence)));
            if (UnrelatedIntegerArms(whenTrue, whenFalse, intrinsic) is { } common)
            {
                return SyntaxFactory.ConditionalExpression(condition, Parenthesized(Coerced(whenTrue, common)), Parenthesized(Coerced(whenFalse, common)));
            }

            var cTrueType = TypeOf(whenTrue);
            var cFalseType = TypeOf(whenFalse);
            if (cTrueType is TypeConstraint.ManagedReference { Type: { } ctk }
                && cFalseType is TypeConstraint.ManagedReference { Type: { } cfk }
                && CSharpTypeRenderer.RenderName(cTrueType) != CSharpTypeRenderer.RenderName(cFalseType)
                && (CSharpCoercion.TypeHierarchy is not { } ch || (ch(ctk, cfk) != true && ch(cfk, ctk) != true)))
            {
                var commonRefSyntax = CSharpCoercion.CommonSupertype?.Invoke([ctk, cfk]) is { } cLub
                    && !IsSystemObjectType(cLub)
                    && IsNameableHere(cLub)
                    && CSharpTypeRenderer.IsDirectTypeName(cLub)
                        ? CSharpTypeRenderer.Render(new TypeConstraint.ManagedReference(cLub, intrinsic.Evidence))
                        : SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword));
                var boxedTrue = SyntaxFactory.CastExpression(
                    commonRefSyntax,
                    Parenthesized(Emit(whenTrue)));
                return SyntaxFactory.ConditionalExpression(condition, Parenthesized(boxedTrue), Parenthesized(Emit(whenFalse)));
            }

            return SyntaxFactory.ConditionalExpression(
                condition,
                Parenthesized(EmitSelectArm(whenTrue, whenFalse, TypeOf(intrinsic))),
                Parenthesized(EmitSelectArm(whenFalse, whenTrue, TypeOf(intrinsic))));
        }

        if (TryEmitSpanConstruction(intrinsic) is { } spanConstruction)
        {
            return spanConstruction;
        }

        TraceInvoke(intrinsic.Name, intrinsic.Arguments, intrinsic.Evidence);
        var emitted = EmitGenericIntrinsic(
            intrinsic.Type,
            "Invoke",
            [
                SyntaxFactory.LiteralExpression(
                    SyntaxKind.StringLiteralExpression,
                    SyntaxFactory.Literal(intrinsic.Name)),
                .. intrinsic.Arguments.Select(EmitResidueArgument)
            ]);
        return intrinsic.Name == "call.unknown" && intrinsic.DirectCallSite is { } site
            ? emitted.WithAdditionalAnnotations(UnknownCallCensus.Annotate(site.Target, site.Caller))
            : emitted;
    }

    private ExpressionSyntax? TryEmitSpanConstruction(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Name != "insert.register_lane"
            || !Semantics.ArrayAddressing.IsSpanValue(intrinsic.Type)
            || intrinsic.Type is not TypeConstraint.ManagedValue { Type: var spanKey }
            || spanKey.Arguments.IsDefaultOrEmpty)
        {
            return null;
        }

        SemanticExpression? ptr = null;
        SemanticExpression? len = null;
        SemanticExpression? cur = intrinsic;
        var guard = 0;
        while (cur is SemanticExpression.RuntimeIntrinsic { Name: "insert.register_lane", Arguments.Length: 3 } ins
            && guard++ < 8)
        {
            // 标准 RegisterLanes.Insert 为 [aggregate, laneIndex, value]；兼容旧交换顺序。
            long lane;
            SemanticExpression laneVal;
            if (SemanticConstants.TryInt64(ins.Arguments[1], out var canonicalLane) && canonicalLane is 0 or 1)
            {
                lane = canonicalLane;
                laneVal = ins.Arguments[2];
            }
            else if (SemanticConstants.TryInt64(ins.Arguments[2], out var swappedLane) && swappedLane is 0 or 1)
            {
                lane = swappedLane;
                laneVal = ins.Arguments[1];
            }
            else
            {
                lane = -1L;
                laneVal = ins.Arguments[2];
            }

            if (lane == 0 && ptr is null)
            {
                ptr = laneVal;
            }
            else if (lane == 1 && len is null)
            {
                len = laneVal;
            }

            cur = ins.Arguments[0];
        }

        if (ptr is null || len is null)
        {
            return null;
        }

        var elemKey = spanKey.Arguments[0];
        if (elemKey is { Namespace: "System", Name: "Object" })
        {
            var ptrType = TypeOf(ptr);
            if (ptrType is TypeConstraint.ManagedByRef { Type: { } byRefElem }
                && !(byRefElem is { Namespace: "System", Name: "Object" })
                && !CSharpCoercion.IsUnboundTypeParameter(byRefElem))
            {
                elemKey = byRefElem;
            }
            else if (ptrType is TypeConstraint.ManagedValue
                {
                    Type: { Namespace: "System" or "System.Runtime.CompilerServices", Name: "ByReference`1", Arguments: [var brElem] }
                }
                && !(brElem is { Namespace: "System", Name: "Object" })
                && !CSharpCoercion.IsUnboundTypeParameter(brElem))
            {
                elemKey = brElem;
            }
        }

        var elemTypeSyntax = CSharpTypeRenderer.RenderTypeArgument(
            new TypeConstraint.ManagedReference(elemKey, intrinsic.Evidence));
        var voidPtr = SyntaxFactory.PointerType(SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.VoidKeyword)));
        var ptrArg = SyntaxFactory.CastExpression(
            voidPtr,
            Parenthesized(SyntaxFactory.CastExpression(
                SyntaxFactory.IdentifierName("nint"),
                Parenthesized(EmitResidueArgument(ptr)))));
        var asRefCall = SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseTypeName("System.Runtime.CompilerServices.Unsafe"),
                SyntaxFactory.GenericName(
                    SyntaxFactory.Identifier("AsRef"),
                    SyntaxFactory.TypeArgumentList(SyntaxFactory.SingletonSeparatedList(elemTypeSyntax)))),
            SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(ptrArg))));
        var lenArg = SyntaxFactory.CastExpression(
            SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
            Parenthesized(EmitResidueArgument(len)));
        var helperName = spanKey.Name == "ReadOnlySpan`1" ? "CreateReadOnlySpan" : "CreateSpan";

        return SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseTypeName("System.Runtime.InteropServices.MemoryMarshal"),
                SyntaxFactory.GenericName(
                    SyntaxFactory.Identifier(helperName),
                    SyntaxFactory.TypeArgumentList(SyntaxFactory.SingletonSeparatedList(elemTypeSyntax)))),
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
            [
                SyntaxFactory.Argument(asRefCall).WithRefKindKeyword(SyntaxFactory.Token(SyntaxKind.RefKeyword)),
                SyntaxFactory.Argument(lenArg)
            ])));
    }

    /// <summary>
    /// 留成 <c>Il2CppIntrinsics</c> 调用的实参：那些形参是 object / long，C# 指针（<c>T*</c>）或 ref struct（<c>Span&lt;T&gt;</c>）接不上去（CS1503），
    /// 按地址写成 <c>(long)p</c> 或 <c>Il2CppIntrinsics.ToPointer(span)</c>。
    /// </summary>
    internal ExpressionSyntax EmitResidueArgument(SemanticExpression argument)
    {
        var type = TypeOf(argument);
        if (type is TypeConstraint.NativePointer && IsNullConstant(argument))
        {
            // 形参按整数地址传递，C# 不能把无类型的 null 直接强转为 long。
            return SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(0L));
        }

        if (CSharpTypeRenderer.IsPointer(type))
        {
            return SyntaxFactory.CastExpression(
                SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.LongKeyword)),
                Parenthesized(Emit(argument)));
        }

        if (Semantics.ArrayAddressing.IsSpanValue(type)
            || Semantics.ArrayAddressing.IsSpanValue(argument.Type))
        {
            return SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
                    SyntaxFactory.IdentifierName("ToPointer")),
                SyntaxFactory.ArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.Argument(Emit(argument)))));
        }

        return Emit(argument);
    }

    private ExpressionSyntax EmitAwait(SemanticExpression.Await awaitExpression) =>
        SyntaxFactory.AwaitExpression(EmitOperand(awaitExpression.Expression));

    private ExpressionSyntax? TryEmitArm64Operator(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        // 留到发射的位域指令：按 ARM 手册写成移位与掩码。
        if (Arm64BitfieldSemantics.Lower(intrinsic) is { } bitfield)
        {
            return Emit(bitfield);
        }

        if (intrinsic.Name is "arm64.add" or "ptr.add" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "+",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.sub" or "ptr.subtract" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "-",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.mul" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "*",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.and" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "&",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.orr" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "|",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.eor" && intrinsic.Arguments.Length == 2)
        {
            return Emit(
                new SemanticExpression.Binary(
                    "^",
                    intrinsic.Arguments[0],
                    intrinsic.Arguments[1],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.neg" or "arm64.fneg" && intrinsic.Arguments.Length == 1)
        {
            return Emit(
                new SemanticExpression.Unary(
                    "-",
                    intrinsic.Arguments[0],
                    intrinsic.Type,
                    intrinsic.Evidence));
        }

        if (intrinsic.Name is "arm64.dup" or "arm64.lane_splat" && intrinsic.Arguments.Length == 1)
        {
            return Emit(SplatFloat(intrinsic) ?? intrinsic.Arguments[0]);
        }

        return null;
    }

    /// <summary>
    /// 数组初始化器的一个元素。C# 把每个元素隐式转换到元素类型，结果类型就是元素类型的用户 op_Implicit 是它自己会调的：
    /// <c>new ObscuredInt[] { (ObscuredInt)70, … }</c> 源码写 <c>{ 70, … }</c>（g3 的 ObscuredInt / ObscuredDouble 表上千处）。
    /// 实参按 op_Implicit 的形参类型写：字面量写成那个类型，别的值类型写法须与形参相同——类型正好是那个形参，重载解析选中的就是它。
    /// </summary>
    private ExpressionSyntax InitializerElement(SemanticExpression element, TypeKey elementType) =>
        element is SemanticExpression.Call { DisplayName: "op_Implicit", Arguments: [var operand] } call
        && call.Method is null or { Name: "op_Implicit" }
        && TypeKeyOf(call.Type) is { } produced
        && TypeKey.SameDefinition(produced, elementType)
        && !call.ParameterTypes.IsDefaultOrEmpty
        && (operand is SemanticExpression.Constant
            || CSharpTypeRenderer.RenderName(TypeOf(operand)) == CSharpTypeRenderer.RenderName(call.ParameterTypes[0]))
            ? AsDeclared(call.ParameterTypes, operand, 0)
            // 常数元素按数组的元素类型写（元素存储的立即数常按 32 / 64 位定型）：RTLFixerTool 的 `new char[] { 'ً', … }`
            // 原来写成 `new char[] { 1611, …, 64608L }`，long 接不到 char 上（CS0266）。
            : element is SemanticExpression.Constant constant
                && CSharpLiteralTyping.Retype(constant, ManagedArrayType.ConstraintOf(elementType, constant.Evidence), _enums) is { } typed
                ? Emit(typed)
                : element is not SemanticExpression.Constant
                    && ManagedArrayType.ConstraintOf(elementType, element.Evidence) is TypeConstraint.Integer { Width: < 32 } narrowElement
                    && TypeOf(element) is TypeConstraint.Integer or TypeConstraint.Unknown
                    ? CSharpCoercion.Apply(Emit(element), TypeOf(element), narrowElement)
                    : Emit(element);

    /// <summary>
    /// 对象初始化器的一个成员值（成员赋值，按成员类型写）。清零 / 丢失值的占位按成员类型写 <c>default(T)</c>，
    /// 与赋值句一致——否则占位自带的 object 类型会写成 <c>point = (Vector3)(default(object))</c>。
    /// </summary>
    /// <summary>初始化器里的成员赋值和普通赋值一样：后缀说的正是成员类型时不写（<c>new T { OnlineCount = 0 }</c>）。</summary>
    private ExpressionSyntax InitializerMember(TypeConstraint member, SemanticExpression value, int index, ImmutableArray<TypeConstraint> types) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default" } zero && member is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
            && !CSharpCoercion.BoxesTypeParameterZero(zero.Type, member)
            ? Emit(zero with { Type = member })
            : IsScalarParameter(member)
                ? CSharpLiteralSuffix.PlainFor(AsDeclared(types, value, index), CSharpTypeRenderer.RenderName(member))
                : CSharpCoercion.Apply(Emit(value), TypeOf(value), member);

    /// <summary>
    /// dup Vd.2S/4S, Wn 把通用寄存器的位串原样铺进 lane（ARM64 没有转换）。降层把 lane 定成浮点时，铺进来的整数常数
    /// 是那个 float 的编码：RestoreEnergy(int.MaxValue) 的 2147483648f 是 0x4F000000，按数值转写成 (float)1325400064L 值就错了。
    /// 按 float32 解读不是正规有限值（1、2 这类小整数是非正规位型，NaN）时不认。
    /// </summary>
    private static SemanticExpression.Constant? SplatFloat(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "arm64.dup" or "arm64.lane_splat",
            Arguments: [SemanticExpression.Constant { Type: TypeConstraint.Integer } constant],
            Type: TypeConstraint.Float
        }
        && SemanticConstants.TryInt64(constant, out var raw)
        && LaneFloat(raw) is { } lane
            ? new SemanticExpression.Constant(lane, new TypeConstraint.Float(32, constant.Evidence), constant.Evidence)
            : null;

    /// <summary>
    /// 32 位位串按 float32 解读：±0、±Inf 与正规有限值才给（指数全 0 而非零的非正规位型、NaN 不给）；超出 32 位（符号扩展的负数除外）不给。
    /// </summary>
    private static float? LaneFloat(long raw)
    {
        if (raw is < int.MinValue or > uint.MaxValue)
        {
            return null;
        }

        var bits = unchecked((uint)raw);
        var exponent = (bits >> 23) & 0xFF;
        var mantissa = bits & 0x7FFFFF;
        return exponent == 0 && mantissa != 0 || exponent == 0xFF && mantissa != 0
            ? null
            : BitConverter.UInt32BitsToSingle(bits);
    }

    /// <summary>
    /// 只有方法名、没有 <see cref="MethodKey"/> 的托管调用。源码就是
    /// <c>this.Get(args)</c> / <c>settings = value</c>，不能因为绑定没齐就写成
    /// <c>CallUnknown</c>。libc / memcpy 那些名字不会走到这里。
    /// </summary>
    private ExpressionSyntax? TryEmitUnboundNamedCall(SemanticExpression.Call call)
    {
        if (call.Method is not null
            || !NamedCallIntrinsicFolding.TryBareName(
                call.DisplayName.StartsWith("call.", StringComparison.Ordinal)
                    ? call.DisplayName
                    : "call." + call.DisplayName,
                out var name))
        {
            return null;
        }

        var property = CSharpNames.PropertyOf(name, call.Arguments.Length);
        var member = SyntaxFactory.IdentifierName(
            property ?? CSharpNames.MethodIdentifier(name, "UnknownCall"));
        ExpressionSyntax target;
        if (call.Receiver is { } receiver && CanEmitNamedReceiver(receiver, name, property is not null, call.Arguments.Length))
        {
            var disposableType = new TypeKey("mscorlib.dll", "System", "IDisposable");
            var receiverSyntax = property is null
                && name == "Dispose"
                && call.Arguments.Length == 0
                && NeedsDeclaringTypeCast(receiver, disposableType)
                    ? ReceiverAs(receiver, disposableType)
                    : MemberReceiver(receiver);
            target = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                receiverSyntax,
                member);
        }
        else if (call.Receiver is null)
        {
            target = member;
        }
        else
        {
            return null;
        }

        if (property is not null)
        {
            return call.Arguments.Length == 0
                ? target
                : SyntaxFactory.AssignmentExpression(
                    SyntaxKind.SimpleAssignmentExpression,
                    target,
                    Emit(call.Arguments[0]));
        }

        return SyntaxFactory.InvocationExpression(
            target,
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
                call.Arguments.Select(argument => SyntaxFactory.Argument(Emit(argument))))));
    }

    private bool CanEmitNamedReceiver(SemanticExpression receiver, string bareName, bool isProperty, int argumentCount)
    {
        if (NeedsReceiverCast(receiver))
        {
            return !isProperty
                && ((bareName is "ToString" or "GetHashCode" or "GetType" && argumentCount == 0)
                    || (bareName == "Equals" && argumentCount == 1));
        }

        return CanInvokeDirectly(receiver)
            || receiver is SemanticExpression.Parameter
                or SemanticExpression.Local
                or SemanticExpression.Field
                or SemanticExpression.NewObject
                or SemanticExpression.Call;
    }

    /// <summary>
    /// <c>frintp</c>/<c>frintm</c>/<c>frintn</c> 就是 <c>Math.Ceiling/Floor/Round</c>。
    /// 内联 banker's rounding 没收干净时，至少不要把机器指令名印出来。
    /// </summary>
    private ExpressionSyntax? TryEmitMathRoundIntrinsic(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Arguments.Length != 1)
        {
            return null;
        }

        // fcvtms/u、fcvtps/u、fcvtns/u、fcvtas/u 是"按舍入模式取整再转整数"一条指令；
        // frinta / fcvtas / fcvtau 为 AwayFromZero（不同于默认的 ToEven 银行家舍入），必须显式传 MidpointRounding.AwayFromZero。
        var (method, toInteger, awayFromZero, unsigned) = intrinsic.Name switch
        {
            "arm64.frintp" => ("Ceiling", false, false, false),
            "arm64.frintm" => ("Floor", false, false, false),
            "arm64.frintn" or "arm64.frintx" or "arm64.frinti" or "arm64.frint32x" or "arm64.frint64x" => ("Round", false, false, false),
            "arm64.frinta" => ("Round", false, true, false),
            "arm64.frintz" or "arm64.frint32z" or "arm64.frint64z" => ("Truncate", false, false, false),
            "arm64.fcvtps" => ("Ceiling", true, false, false),
            "arm64.fcvtpu" => ("Ceiling", true, false, true),
            "arm64.fcvtms" => ("Floor", true, false, false),
            "arm64.fcvtmu" => ("Floor", true, false, true),
            "arm64.fcvtns" => ("Round", true, false, false),
            "arm64.fcvtnu" => ("Round", true, false, true),
            "arm64.fcvtas" => ("Round", true, true, false),
            "arm64.fcvtau" => ("Round", true, true, true),
            _ => (null, false, false, false)
        };
        if (method is null)
        {
            return null;
        }

        var args = awayFromZero
            ? SyntaxFactory.SeparatedList(
                [
                    SyntaxFactory.Argument(Emit(intrinsic.Arguments[0])),
                    SyntaxFactory.Argument(
                        SyntaxFactory.MemberAccessExpression(
                            SyntaxKind.SimpleMemberAccessExpression,
                            SyntaxFactory.ParseName("System.MidpointRounding"),
                            SyntaxFactory.IdentifierName("AwayFromZero")))
                ])
            : SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Argument(Emit(intrinsic.Arguments[0])));
        ExpressionSyntax rounded = SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.ParseName("System.Math"),
                SyntaxFactory.IdentifierName(method)))
            .WithArgumentList(SyntaxFactory.ArgumentList(args));
        if (!toInteger)
        {
            // 单精度 float 取整：System.Math.Ceiling/Floor/Round 返回 double，赋回 float 会报 CS0266；补 (float) 兼容 netstandard2.0/2.1。
            return intrinsic.Type is TypeConstraint.Float { Width: 32 }
                || TypeOf(intrinsic.Arguments[0]) is TypeConstraint.Float { Width: 32 } && intrinsic.Type is not TypeConstraint.Float { Width: 64 }
                ? SyntaxFactory.CastExpression(
                    SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.FloatKeyword)),
                    rounded)
                : rounded;
        }

        var isUnsigned = unsigned || intrinsic.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
        var isWide = intrinsic.Type is TypeConstraint.Integer { Width: 64 };
        var integer = (isWide, isUnsigned) switch
        {
            (true, true) => SyntaxKind.ULongKeyword,
            (true, false) => SyntaxKind.LongKeyword,
            (false, true) => SyntaxKind.UIntKeyword,
            (false, false) => SyntaxKind.IntKeyword
        };
        return SyntaxFactory.CastExpression(SyntaxFactory.PredefinedType(SyntaxFactory.Token(integer)), rounded);
    }

    /// <summary>
    /// ARM 把 double 转 int32 时，Inf/NaN 写成 <c>bits == 0x7FF0… ? INT_MIN : (int)x</c>。
    /// C# 里就是 <c>(int)x</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitFloatToIntSentinel(
        SemanticExpression condition,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse)
    {
        if (!FloatToIntSentinel.TryUnwrap(condition, whenTrue, whenFalse, out var value))
        {
            return null;
        }

        return SyntaxFactory.CastExpression(
            SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.IntKeyword)),
            Parenthesized(Emit(value)));
    }

    /// <summary>
    /// wrapper 只有偏移 0 的 <c>ex</c>。落地点没被结构化收成 catch 时，
    /// <c>load.unknown(begin_catch)</c> / <c>load(wrapper)</c> 就是刚捕到的异常。
    /// </summary>
    private ExpressionSyntax? TryEmitCaughtLoad(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (!StructuredCxxPersonality.TryOffsetZeroLoad(intrinsic, out var source))
        {
            return null;
        }

        if (StructuredCxxPersonality.IsBeginCatch(source)
            || StructuredCxxPersonality.IsCaughtWrapper(source)
            || StructuredCxxPersonality.IsCaughtException(source))
        {
            return SyntaxFactory.IdentifierName("e");
        }

        return null;
    }

    private ExpressionSyntax? TryEmitIdentityLoad(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic is not
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var source]
            }
            || !IsManagedString(TypeOf(source))
            || !IsManagedString(intrinsic.Type) && intrinsic.Type is not TypeConstraint.Unknown)
        {
            return null;
        }

        return Emit(source);
    }

    /// <summary>
    /// IL 的 <c>ldtoken</c> + <c>GetTypeFromHandle</c> 在 C# 里就是 <c>typeof(T)</c>。
    /// 形参是 <c>RuntimeTypeHandle</c>，按声明转换会写成
    /// <c>(RuntimeTypeHandle)((object)typeof(T))</c>。
    /// </summary>
    private ExpressionSyntax? TryEmitTypeFromHandle(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? Tail(call.DisplayName);
        if (!name.EndsWith("GetTypeFromHandle", StringComparison.Ordinal)
            || call.Arguments.Length != 1)
        {
            return null;
        }

        var inner = Emit(call.Arguments[0]);
        while (true)
        {
            switch (inner)
            {
                case ParenthesizedExpressionSyntax parenthesized:
                    inner = parenthesized.Expression;
                    continue;
                case CastExpressionSyntax cast:
                    inner = cast.Expression;
                    continue;
                case TypeOfExpressionSyntax typeOf:
                    return typeOf;
                default:
                    return null;
            }
        }
    }

    /// <summary>
    /// TypeInfo 槽在源码里就是 <c>typeof(T)</c>。写成
    /// <c>Invoke("metadata.type:…")</c> 既不可读，后面的 isinst / 委托构造也认不出来。
    /// </summary>
    private static ExpressionSyntax? TryEmitTypeof(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (!FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out _,
                out var fullName))
        {
            return null;
        }

        if (fullName == "System.Void")
        {
            return SyntaxFactory.TypeOfExpression(
                SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.VoidKeyword)));
        }

        // 数组后缀不能跟着名字一起做标识符安全化：`T[]` 会变成 `T__`，那不是类型。
        // 剥下来、安全化基名、再拼回去。
        var rank = ManagedArrayType.RankOf(fullName);
        if (rank >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            return SyntaxFactory.TypeOfExpression(
                SyntaxFactory.ParseTypeName(
                    CSharpNames.TypeName(fullName[..^suffix.Length]) + suffix));
        }

        // 名字后面带着实参表（见 TypeofName）：封闭的按实参写（typeof(SortedSet<PathNodeId>)），开放的定义实参位留空（typeof(List<>)）。
        if (TypeofName.TrySplit(fullName, out _, out _))
        {
            return SyntaxFactory.TypeOfExpression(SyntaxFactory.ParseTypeName(TypeofArgument(fullName)));
        }

        return SyntaxFactory.TypeOfExpression(
            SyntaxFactory.ParseTypeName(CSharpNames.TypeName(fullName)));
    }

    /// <summary>typeof 名字里的一个类型（含实参表、数组后缀）写成 C# 类型名；空串是开放的实参位。</summary>
    private static string TypeofArgument(string name)
    {
        if (name.Length == 0)
        {
            return string.Empty;
        }

        if (ManagedArrayType.RankOf(name) is var rank and >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            return TypeofArgument(name[..^suffix.Length]) + suffix;
        }

        return TypeofName.TrySplit(name, out var head, out var arguments)
            ? CSharpNames.GenericTypeName(string.Empty, head, [.. arguments.Select(TypeofArgument)])
            : CSharpTypeRenderer.ManagedName(name);
    }

    /// <summary>
    /// <c>il2cpp_codegen_sizeof</c> 在源码里就是 <c>sizeof(T)</c>。
    /// 2020–6000 都读 klass 上的体积域，发射成 Invoke 只是把开放 T 的体积藏起来。
    /// </summary>
    private ExpressionSyntax? TryEmitSizeof(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Name != "sizeof" || intrinsic.Arguments.Length < 1)
        {
            return null;
        }

        var type = intrinsic.Arguments[0] is SemanticExpression.RuntimeIntrinsic typeInfo
            && TryEmitTypeof(typeInfo) is TypeOfExpressionSyntax typeOf
                ? typeOf.Type
                : CSharpTypeRenderer.RenderStorage(intrinsic.Arguments[0].Type);
        return SyntaxFactory.SizeOfExpression(type);
    }

    /// <summary>
    /// 降层若没吃掉 fcvt 的舍入立即数，会留下 <c>ssa.float_convert(x, mode)</c>。
    /// C# 里就是一次强制转换，mode 不是源码操作数。
    /// </summary>
    private ExpressionSyntax? TryEmitLeftoverConvert(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic.Arguments.Length < 1)
        {
            return null;
        }

        var name = intrinsic.Name.StartsWith("ssa.", StringComparison.Ordinal)
            ? intrinsic.Name["ssa.".Length..]
            : intrinsic.Name;
        if (name is not ("float_convert" or "int_convert" or "uint_convert" or "cast"
            or "sign_extend" or "zero_extend" or "truncate" or "bit_cast"))
        {
            return null;
        }

        return Emit(
            new SemanticExpression.Unary(
                name,
                intrinsic.Arguments[0],
                intrinsic.Type,
                intrinsic.Evidence));
    }

    /// <summary>
    /// 只读常量表已经按越界检查读成了各项常数。源码是稠密 <c>switch</c>，
    /// 写成 <c>e switch { 0 => 100, … }</c> 才能和成员名对上。
    /// </summary>
    private ExpressionSyntax? TryEmitConstLookup(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        SemanticExpression? fallbackExpression = null)
    {
        if (intrinsic.Name != "const.lookup" || intrinsic.Arguments.Length < 3)
        {
            return null;
        }

        var index = intrinsic.Arguments[0];
        // 无符号越界检查常给枚举下标套一层非收窄整数转换（如 `(uint)easingFunction` / `(int)sound`）；
        // 查表外层守卫已证明下标落在表长内，剥回原枚举可按枚举成员名发射 switch 表达式。
        index = PeelEnumIndexCast(index);
        // 表从枚举的某个成员开始（下标是 `e - k` 或 `e + (-k)`，外层或操作数可能带非收窄转换）：源码按枚举成员写。
        long bias = 0;
        var unwrappedIndex = PeelNonNarrowingIntCast(index);
        if (unwrappedIndex is SemanticExpression.Binary { Operator: "-" or "+", Left: var minuend, Right: SemanticExpression.Constant subtrahend } offsetOp
            && PeelEnumIndexCast(minuend) is var peeledMinuend
            && EnumKey(TypeOf(peeledMinuend)) is not null
            && SemanticConstants.TryInt64(subtrahend, out var first))
        {
            index = peeledMinuend;
            bias = offsetOp.Operator == "-" ? first : -first;
        }

        var indexType = TypeOf(index);
        var arms = new SwitchExpressionArmSyntax[intrinsic.Arguments.Length];
        var enumTarget = CSharpLiteralTyping.IsEnumTarget(intrinsic.Type, _enums);
        for (var slot = 1; slot < intrinsic.Arguments.Length; slot++)
        {
            var pattern = SyntaxFactory.ConstantPattern(
                CSharpLiteralSuffix.Plain(CSharpExpressionPrimitives.Constant(
                    new SemanticExpression.Constant(
                        slot - 1 + bias,
                        indexType,
                        index.Evidence),
                    _enums)));
            var armExpr = intrinsic.Arguments[slot];
            if (enumTarget
                && armExpr is SemanticExpression.Constant slotConst
                && CSharpLiteralTyping.Retype(slotConst, intrinsic.Type, _enums) is { } retypedSlot)
            {
                armExpr = retypedSlot;
            }

            arms[slot - 1] = SyntaxFactory.SwitchExpressionArm(
                pattern,
                Emit(armExpr));
        }

        // 外层 `ssa.select` 已给出越界默认分支时直接作为 `_ => fallback` 发射；否则补 `_ => throw new ArgumentOutOfRangeException()`。
        var discardExpr = fallbackExpression is not null
            ? Emit(fallbackExpression)
            : SyntaxFactory.ThrowExpression(
                SyntaxFactory.ObjectCreationExpression(
                    SyntaxFactory.ParseTypeName("System.ArgumentOutOfRangeException"))
                    .WithArgumentList(SyntaxFactory.ArgumentList()));
        arms[^1] = SyntaxFactory.SwitchExpressionArm(
            SyntaxFactory.DiscardPattern(),
            discardExpr);

        // 带尾逗号：格式化才给最后一臂换行，右花括号才有自己的一行。
        return SyntaxFactory.SwitchExpression(
            Parenthesized(Emit(index)),
            SyntaxFactory.SeparatedList(arms, arms.Select(_ => SyntaxFactory.Token(SyntaxKind.CommaToken))));
    }

    private ExpressionSyntax? TryEmitGuardedConstLookupSelect(
        SemanticExpression condition,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse)
    {
        if (PeelNonNarrowingIntCast(whenTrue) is SemanticExpression.RuntimeIntrinsic { Name: "const.lookup", Arguments.Length: >= 3 } trueLookup
            && IsExactConstLookupBoundsGuard(condition, onTrueBranch: true, trueLookup))
        {
            return TryEmitConstLookup(trueLookup, whenFalse);
        }

        if (PeelNonNarrowingIntCast(whenFalse) is SemanticExpression.RuntimeIntrinsic { Name: "const.lookup", Arguments.Length: >= 3 } falseLookup
            && IsExactConstLookupBoundsGuard(condition, onTrueBranch: false, falseLookup))
        {
            return TryEmitConstLookup(falseLookup, whenTrue);
        }

        return null;

        bool IsExactConstLookupBoundsGuard(SemanticExpression cond, bool onTrueBranch, SemanticExpression.RuntimeIntrinsic lookup)
        {
            var count = lookup.Arguments.Length - 1;
            var targetIdx = PeelEnumIndexCast(lookup.Arguments[0]);
            if (PeelNonNarrowingIntCast(targetIdx) is SemanticExpression.Binary { Operator: "+" or "-" })
            {
                return false;
            }

            if (cond is SemanticExpression.Unary { Operator: "!", Operand: var negInner })
            {
                return IsExactConstLookupBoundsGuard(negInner, !onTrueBranch, lookup);
            }

            if (cond is not SemanticExpression.Binary { Operator: var op, Left: var left, Right: var right })
            {
                return false;
            }

            // 枚举范围糖化形态：`x >= 0 && x <= count - 1`（或反相 `!(x < 0 || x > count - 1)`）
            if ((onTrueBranch && op == "&&") || (!onTrueBranch && op == "||"))
            {
                return (IsZeroLowerBound(left, onTrueBranch, targetIdx) && IsExactUpperBoundGuard(right, onTrueBranch, lookup, allowSignedWithProvenLower: true))
                    || (IsZeroLowerBound(right, onTrueBranch, targetIdx) && IsExactUpperBoundGuard(left, onTrueBranch, lookup, allowSignedWithProvenLower: true));
            }

            return IsExactUpperBoundGuard(cond, onTrueBranch, lookup, allowSignedWithProvenLower: false);
        }

        bool IsZeroLowerBound(SemanticExpression boundExpr, bool onTrueBranch, SemanticExpression targetIdx)
        {
            if (boundExpr is SemanticExpression.Unary { Operator: "!", Operand: var neg })
            {
                return IsZeroLowerBound(neg, !onTrueBranch, targetIdx);
            }

            if (boundExpr is not SemanticExpression.Binary { Operator: var bop, Left: var bLeft, Right: var bRight })
            {
                return false;
            }

            var eff = onTrueBranch ? bop : bop switch
            {
                ">" => "<=",
                ">u" => "<=u",
                ">=" => "<",
                ">=u" => "<u",
                "<" => ">=",
                "<u" => ">=u",
                "<=" => ">",
                "<=u" => ">u",
                _ => null
            };
            if (eff is ">=" or ">=u" && SemanticConstants.TryInt64(bRight, out var zRight) && zRight == 0)
            {
                return SemanticDefinitions.StructurallyEqual(PeelEnumIndexCast(bLeft), targetIdx);
            }

            if (eff is "<=" or "<=u" && SemanticConstants.TryInt64(bLeft, out var zLeft) && zLeft == 0)
            {
                return SemanticDefinitions.StructurallyEqual(PeelEnumIndexCast(bRight), targetIdx);
            }

            if (eff is ">" or ">u" && SemanticConstants.TryInt64(bRight, out var mRight) && mRight == -1)
            {
                return SemanticDefinitions.StructurallyEqual(PeelEnumIndexCast(bLeft), targetIdx);
            }

            return false;
        }

        bool IsExactUpperBoundGuard(SemanticExpression cond, bool onTrueBranch, SemanticExpression.RuntimeIntrinsic lookup, bool allowSignedWithProvenLower)
        {
            var count = lookup.Arguments.Length - 1;
            var targetIdx = PeelEnumIndexCast(lookup.Arguments[0]);
            if (cond is SemanticExpression.Unary { Operator: "!", Operand: var negInner })
            {
                return IsExactUpperBoundGuard(negInner, !onTrueBranch, lookup, allowSignedWithProvenLower);
            }

            if (cond is not SemanticExpression.Binary { Operator: var op, Left: var left, Right: var right })
            {
                return false;
            }

            var effOp = onTrueBranch ? op : op switch
            {
                ">" => "<=",
                ">u" => "<=u",
                ">=" => "<",
                ">=u" => "<u",
                "<" => ">=",
                "<u" => ">=u",
                "<=" => ">",
                "<=u" => ">u",
                _ => null
            };
            if (effOp is null)
            {
                return false;
            }

            long limit;
            SemanticExpression cmpIdx;
            bool inclusive;
            bool isUnsigned;
            if (SemanticConstants.TryInt64(right, out limit))
            {
                cmpIdx = left;
                isUnsigned = allowSignedWithProvenLower
                    || effOp is "<u" or "<=u"
                    || TypeOf(left) is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    || TypeOf(right) is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
                if (effOp is "<" or "<u") inclusive = false;
                else if (effOp is "<=" or "<=u") inclusive = true;
                else return false;
            }
            else if (SemanticConstants.TryInt64(left, out limit))
            {
                cmpIdx = right;
                isUnsigned = allowSignedWithProvenLower
                    || effOp is ">u" or ">=u"
                    || TypeOf(right) is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    || TypeOf(left) is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
                if (effOp is ">" or ">u") inclusive = false;
                else if (effOp is ">=" or ">=u") inclusive = true;
                else return false;
            }
            else
            {
                return false;
            }

            if (!isUnsigned)
            {
                return false;
            }

            var maxVal = inclusive ? limit : limit - 1;
            return maxVal == count - 1
                && SemanticDefinitions.StructurallyEqual(PeelEnumIndexCast(cmpIdx), targetIdx);
        }
    }

    private SemanticExpression PeelEnumIndexCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate",
                Operand: var inner
            } unary
            && !(unary.Type is TypeConstraint.Integer { Width: > 0 and var dst }
                && inner.Type is TypeConstraint.Integer { Width: > 0 and var src }
                && dst < src))
        {
            if (EnumKey(TypeOf(inner)) is not null)
            {
                return inner;
            }

            current = inner;
        }

        return expression;
    }

    private static SemanticExpression PeelNonNarrowingIntCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "truncate",
                Operand: var inner
            } unary
            && !(unary.Type is TypeConstraint.Integer { Width: > 0 and var dst }
                && inner.Type is TypeConstraint.Integer { Width: > 0 and var src }
                && dst < src))
        {
            current = inner;
        }

        return current;
    }

    /// <summary>
    /// 未被调用或委托折叠消费掉的裸 <c>MethodInfo*</c> 槽发射为合法无残留 C# 反射函数指针/句柄表达式
    /// （<c>typeof(Owner).GetMethod("Method", (BindingFlags)60).MethodHandle.GetFunctionPointer()</c>），
    /// 彻底杜绝 <c>Il2CppIntrinsics.Unknown&lt;IntPtr&gt;</c> 残留。
    /// </summary>
    private static ExpressionSyntax? TryEmitMethodInfo(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (!FactDbVirtualDispatchResolver.TryParseUsageName(
                intrinsic.Name,
                out _,
                out var fullName,
                out var methodName))
        {
            return null;
        }

        var stem = CSharpNames.StripSharedGenericSuffix(methodName) ?? methodName;
        var tick = stem.IndexOf('`');
        if (tick > 0)
        {
            stem = stem[..tick];
        }

        var angle = stem.IndexOf('<');
        if (angle > 0)
        {
            stem = stem[..angle];
        }

        var displayMember = CSharpNames.PropertyOf(methodName, 0)
            ?? CSharpNames.MethodIdentifier(methodName, "Method");
        var display = $"{CSharpNames.TypeName(fullName)}.{displayMember}";
        var ownerTypeSyntax = SyntaxFactory.ParseTypeName(CSharpNames.TypeName(fullName));
        var getMethod = BuildReflectionMemberLookup(ownerTypeSyntax, "GetMethod", stem, display);
        if (intrinsic.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System.Reflection", Name: "MethodInfo" or "MethodBase" } })
        {
            return getMethod;
        }

        var methodHandle = SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            getMethod,
            SyntaxFactory.IdentifierName("MethodHandle"));
        if (intrinsic.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "RuntimeMethodHandle" } })
        {
            return methodHandle;
        }

        return SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                methodHandle,
                SyntaxFactory.IdentifierName("GetFunctionPointer")));
    }

    private static ExpressionSyntax? TryEmitFieldInfo(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        const string prefix = "metadata.field:";
        if (!intrinsic.Name.StartsWith(prefix, StringComparison.Ordinal))
        {
            return null;
        }

        var raw = intrinsic.Name[prefix.Length..].Trim();
        var atTag = raw.LastIndexOf("@fieldRef[", StringComparison.Ordinal);
        if (atTag >= 0 && raw.EndsWith(']'))
        {
            raw = raw[..atTag];
        }

        var sep = raw.IndexOf("::", StringComparison.Ordinal);
        if (sep <= 0 || sep + 2 >= raw.Length)
        {
            return intrinsic.Type is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "RuntimeFieldHandle" } }
                ? SyntaxFactory.DefaultExpression(SyntaxFactory.ParseTypeName("global::System.RuntimeFieldHandle"))
                : SyntaxFactory.DefaultExpression(SyntaxFactory.ParseTypeName("global::System.IntPtr"));
        }

        var ownerFullName = raw[..sep];
        var fieldName = raw[(sep + 2)..];
        var ownerTypeSyntax = SyntaxFactory.ParseTypeName(CSharpNames.TypeName(ownerFullName));
        var getField = BuildReflectionMemberLookup(ownerTypeSyntax, "GetField", fieldName);
        if (intrinsic.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System.Reflection", Name: "FieldInfo" or "MemberInfo" } })
        {
            return getField;
        }

        var fieldHandle = SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            getField,
            SyntaxFactory.IdentifierName("FieldHandle"));
        if (intrinsic.Type is TypeConstraint.Integer or TypeConstraint.NativePointer)
        {
            return SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                fieldHandle,
                SyntaxFactory.IdentifierName("Value"));
        }

        return fieldHandle;
    }

    private static InvocationExpressionSyntax BuildReflectionMemberLookup(
        TypeSyntax ownerTypeSyntax,
        string lookupMethodName,
        string rawMemberName,
        string? provenanceComment = null)
    {
        var nameArg = SyntaxFactory.Argument(
            SyntaxFactory.LiteralExpression(
                SyntaxKind.StringLiteralExpression,
                SyntaxFactory.Literal(rawMemberName)));
        if (!string.IsNullOrEmpty(provenanceComment) && !provenanceComment.Contains("*/", StringComparison.Ordinal))
        {
            nameArg = nameArg.WithTrailingTrivia(SyntaxFactory.Comment($"/* {provenanceComment} */"));
        }

        return SyntaxFactory.InvocationExpression(
            SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                SyntaxFactory.TypeOfExpression(ownerTypeSyntax),
                SyntaxFactory.IdentifierName(lookupMethodName)),
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList(
            [
                nameArg,
                SyntaxFactory.Argument(
                    SyntaxFactory.CastExpression(
                        SyntaxFactory.ParseTypeName("global::System.Reflection.BindingFlags"),
                        SyntaxFactory.LiteralExpression(
                            SyntaxKind.NumericLiteralExpression,
                            SyntaxFactory.Literal(60))))
            ])));
    }

    /// <summary>
    /// usage 名末尾 <c>`N</c> 里的类型参数个数。带 token 的形态是 <c>`N[0x…]</c>，
    /// 方括号要先去掉。认不出就当 0。
    /// </summary>
    private static int UsageGenericArity(string usage)
    {
        var tick = usage.LastIndexOf('`');
        if (tick < 0)
        {
            return 0;
        }

        var rest = usage[(tick + 1)..];
        var bracket = rest.IndexOf('[', StringComparison.Ordinal);
        return int.TryParse(
            bracket >= 0 ? rest[..bracket] : rest,
            out var arity)
            ? arity
            : 0;
    }

    internal static bool IsManagedString(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } named }
        && named.Namespace == "System"
        && named.Name == "String";

    /// <summary>
    /// 条件选择写成三元表达式。<c>cond ? 1 : 0</c> 在结果本身就是 bool 时连三元都不必写——
    /// 那就是条件自己。
    /// </summary>
    private ExpressionSyntax? TryEmitNullCoalesce(
        SemanticExpression condition,
        SemanticExpression whenTrue,
        SemanticExpression whenFalse)
    {
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } comparison)
        {
            return null;
        }

        SemanticExpression? tested = null;
        if (IsNullConstant(comparison.Right))
        {
            tested = comparison.Left;
        }
        else if (IsNullConstant(comparison.Left))
        {
            tested = comparison.Right;
        }

        if (tested is null || TypeOf(tested) is not TypeConstraint.ManagedReference)
        {
            return null;
        }

        // `== null ? fallback : x` 与 `!= null ? x : fallback` 两种极性。
        var (same, fallback) = comparison.Operator == "==" ? (whenFalse, whenTrue) : (whenTrue, whenFalse);
        if (!SameReference(tested, same))
        {
            return null;
        }

        return SyntaxFactory.BinaryExpression(
            SyntaxKind.CoalesceExpression,
            Emit(tested),
            Emit(fallback));
    }

    private static bool IsNullConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var zero) && zero == 0;

    private static bool SameReference(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                FieldKey.TokenCompatibleEquals(a.Key, b.Key)
                && (a.Receiver is null && b.Receiver is null
                    || a.Receiver is { } ar && b.Receiver is { } br && SameReference(ar, br)),
            _ => false
        };

    private ExpressionSyntax? TryEmitSelect(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (intrinsic is not
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            })
        {
            return null;
        }

        // 条件是常量（前面的折叠把条件定成了真 / 假，NativeAds.Hide 的 `false ? (Guid?)default(Guid) : default(Guid?)`）：只有一臂会被选，写那一臂。
        if (condition is SemanticExpression.Constant { Value: bool decided })
        {
            var chosen = decided ? whenTrue : whenFalse;
            return Emit(CSharpTypeRenderer.RenderName(TypeOf(chosen)) == CSharpTypeRenderer.RenderName(TypeOf(intrinsic))
                || TypeOf(intrinsic) is TypeConstraint.Unknown or TypeConstraint.Conflict
                    ? chosen
                    : new SemanticExpression.Unary("cast", chosen, TypeOf(intrinsic), intrinsic.Evidence));
        }

        // `x == null ? y : x` / `x != null ? x : y` 就是 `x ?? y`（x 是引用）。
        if (TryEmitNullCoalesce(condition, whenTrue, whenFalse) is { } coalesced)
        {
            return coalesced;
        }

        if (TryEmitGuardedConstLookupSelect(condition, whenTrue, whenFalse) is { } guardedSwitch)
        {
            return guardedSwitch;
        }

        // `x == null ? null : x.a` 就是 `x?.a`。
        if (CSharpNullConditional.NullTest(condition, TypeOf) is ({ } tested, var notNull)
            && (notNull ? (whenFalse, whenTrue) : (whenTrue, whenFalse)) is (SemanticExpression.Constant { Value: null or 0 or 0L or 0UL }, var access)
            // 结果是没有约束的类型形参时写不了 `?.`（CS8978）。
            && TypeOf(access) is TypeConstraint.ManagedReference { Type: var accessed } && !(accessed is { } open && CSharpCoercion.IsUnboundTypeParameter(open))
            && CSharpNullConditional.Bind(Emit(tested), Emit(access)) is { } conditionalAccess)
        {
            return conditionalAccess;
        }

        var testSource = condition;
        var trueArm = whenTrue;
        var falseArm = whenFalse;
        ExpressionSyntax test;
        if (TryUserConversionBooleanCompare(condition, out var conversionOperand, out var negated))
        {
            // `op_Implicit(x) == false` 是 C# 的 `x ? b : a`：比较字面量是
            // il2cpp 的 1-bit bool（2020–6000 都是 0/1 字节），不是整数相等。
            // 这里直接发操作数，不要再走 T → bool 的 ToPointer。
            if (negated)
            {
                trueArm = whenFalse;
                falseArm = whenTrue;
            }

            test = Emit(conversionOperand);
        }
        else
        {
            if (TryNegatedSelectCondition(condition, out var inner))
            {
                // `!c ? a : b` / `c == 0 ? a : b` 就是 `c ? b : a`。
                testSource = inner;
                trueArm = whenFalse;
                falseArm = whenTrue;
            }

            test = IsBooleanValued(testSource)
                ? Emit(testSource)
                : CSharpCoercion.Apply(
                    Emit(testSource),
                    TypeOf(testSource),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, testSource.Evidence));
        }
        if (IsBoolean(TypeOf(intrinsic))
            && IsLiteral(whenTrue, 1)
            && IsLiteral(whenFalse, 0))
        {
            return IsBooleanValued(condition)
                ? Emit(condition)
                : CSharpCoercion.Apply(
                    Emit(condition),
                    TypeOf(condition),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, condition.Evidence));
        }

        if (TryEmitFloatToIntSentinel(condition, whenTrue, whenFalse) is { } converted)
        {
            return converted;
        }

        // 选的是整颗值（一臂本身就是 select 的类型，FPSCounterData 的 `value ? new Vector2(…) : default(Vector2)`）：
        // 常量臂（清零的 0）跟着 select 的类型写，不按浮点偏好把整条式子拉成 float。
        if (!SelectsWholeValue(trueArm, falseArm, intrinsic)
            && PreferFloat(trueArm, falseArm, intrinsic) is { } floatType)
        {
            return SyntaxFactory.ConditionalExpression(
                Parenthesized(test),
                Parenthesized(Coerced(trueArm, floatType)),
                Parenthesized(Coerced(falseArm, floatType)));
        }

        // 两臂均为托管引用（或 null）而 select 节点本身仍停在整数/Unknown 时，绝不按整数把托管引用强转成 ToPointer：
        // 取两臂公共引用类型（同类型用原类型，否则退回 object）。
        // 若一臂是枚举、另一臂是整数（或两个不同枚举）且 selectType 未收敛，统一收成底层整数，避免 CS0173！
        var selectType = TypeOf(intrinsic);
        if (selectType is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Conflict)
        {
            var trueType = TypeOf(trueArm);
            var falseType = TypeOf(falseArm);
            var trueRefOrNull = trueType is TypeConstraint.ManagedReference
                || trueArm is SemanticExpression.Constant { Value: null };
            var falseRefOrNull = falseType is TypeConstraint.ManagedReference
                || falseArm is SemanticExpression.Constant { Value: null };
            if (trueRefOrNull && falseRefOrNull
                && (trueType is TypeConstraint.ManagedReference || falseType is TypeConstraint.ManagedReference))
            {
                if (trueType is TypeConstraint.ManagedReference { Type: { } tk }
                    && falseType is TypeConstraint.ManagedReference { Type: { } fk }
                    && CSharpTypeRenderer.RenderName(trueType) != CSharpTypeRenderer.RenderName(falseType))
                {
                    if (CSharpCoercion.TypeHierarchy is { } sh && sh(tk, fk) == true)
                    {
                        selectType = falseType;
                    }
                    else if (CSharpCoercion.TypeHierarchy is { } sh2 && sh2(fk, tk) == true)
                    {
                        selectType = trueType;
                    }
                    else if (CSharpCoercion.CommonSupertype?.Invoke([tk, fk]) is { } lubKey
                        && !IsSystemObjectType(lubKey)
                        && IsNameableHere(lubKey)
                        && CSharpTypeRenderer.IsDirectTypeName(lubKey))
                    {
                        selectType = new TypeConstraint.ManagedReference(lubKey, intrinsic.Evidence);
                    }
                    else
                    {
                        var castTrue = SyntaxFactory.CastExpression(
                            SyntaxFactory.PredefinedType(SyntaxFactory.Token(SyntaxKind.ObjectKeyword)),
                            Parenthesized(Emit(trueArm)));
                        return SyntaxFactory.ConditionalExpression(
                            Parenthesized(test),
                            Parenthesized(castTrue),
                            Parenthesized(Emit(falseArm)));
                    }
                }
                else
                {
                    selectType = trueType is TypeConstraint.ManagedReference ? trueType : falseType;
                }
            }
            else if (selectType is TypeConstraint.Unknown or TypeConstraint.Conflict
                && ((IsEnumLike(trueType) && falseType is TypeConstraint.Integer { Width: >= 8 })
                    || (IsEnumLike(falseType) && trueType is TypeConstraint.Integer { Width: >= 8 })
                    || (EnumKey(trueType) is { } e1 && EnumKey(falseType) is { } e2 && !TypeKey.SameDefinition(e1, e2))))
            {
                selectType = EnumUnderlyingArithmeticType(trueType, falseType, selectType, intrinsic.Evidence);
            }
        }

        // 一臂是字面量、另一臂是 long：类型由另一臂定，`c ? x : 0` 不用写 `0L`。
        return SyntaxFactory.ConditionalExpression(
            Parenthesized(test),
            Parenthesized(CoercedArm(trueArm, falseArm, selectType)),
            Parenthesized(CoercedArm(falseArm, trueArm, selectType)));
    }

    private ExpressionSyntax CoercedArm(SemanticExpression arm, SemanticExpression other, TypeConstraint type)
    {
        if (arm is SemanticExpression.Constant literal && other is not SemanticExpression.Constant)
        {
            var otherType = TypeOf(other);
            if (CSharpTypeRenderer.IsPointer(otherType)
                && (literal.Value is null || (SemanticConstants.TryInt64(literal, out var zero) && zero == 0)))
            {
                return CSharpCoercion.Apply(Emit(literal), literal.Type, otherType);
            }

            if ((CSharpTypeRenderer.RenderName(otherType) == "long"
                 // ulong 那臂：非负的 int 常量能隐式转过去，`c ? 0 : u` 的类型还是 ulong。
                 || CSharpTypeRenderer.RenderName(otherType) == "ulong" && SemanticConstants.TryInt64(literal, out var bits) && bits >= 0)
                && CSharpLiteralTyping.InLongContext(literal) is { } plain)
            {
                return Emit(plain);
            }
        }

        return Coerced(arm, type);
    }

    /// <summary>
    /// <c>csel</c> 的一臂：字面量臂按另一臂（不是字面量时）的类型写——C# 条件表达式的类型由两臂定，
    /// 寄存器里的 0 对着引用臂 / 指针臂是 <c>null</c>（<c>incremental ? newestWheel : null</c>，写成 <c>0L</c> 是 CS0173），
    /// 对着 int / float 臂是 <c>0</c> / <c>0f</c>。写不成那个类型的字面量照原样。
    /// </summary>
    private ExpressionSyntax EmitSelectArm(SemanticExpression arm, SemanticExpression other, TypeConstraint? selectedType = null)
    {
        // ECMA-334 §12.18：条件表达式一臂是 bool（非字面量）、另一臂是数值或枚举
        // （0 / 1 以外的整数字面量，或任意非 bool 的整数/枚举/浮点表达式，如嵌套 ssa.select/cselect）时，
        // bool 与数值/枚举之间无公共隐式转换（CS0029 / CS1503）。把 bool 臂物化为目标数值/枚举（int 为 `cond ? 1 : 0`）。
        if (arm is not SemanticExpression.Constant && IsBooleanValued(arm))
        {
            TypeConstraint? numericTarget = null;
            if (other is SemanticExpression.Constant { Value: var otherValue }
                && SemanticConstants.TryInt64(otherValue, out var otherBits)
                && otherBits is not (0 or 1))
            {
                numericTarget = selectedType is TypeConstraint.Integer { Width: >= 8 } or TypeConstraint.Enum or TypeConstraint.Float
                    ? selectedType
                    : new TypeConstraint.Integer(32, Signedness.Signed, arm.Evidence);
            }
            else if (other is not SemanticExpression.Constant && !IsBooleanValued(other))
            {
                var otherType = TypeOf(other);
                if (otherType is TypeConstraint.Integer { Width: >= 8 } or TypeConstraint.Enum or TypeConstraint.Float)
                {
                    numericTarget = otherType;
                }
                else if (selectedType is TypeConstraint.Integer { Width: >= 8 } or TypeConstraint.Enum or TypeConstraint.Float)
                {
                    numericTarget = selectedType;
                }
            }

            if (numericTarget is not null)
            {
                return CSharpCoercion.Apply(
                    Emit(arm),
                    new TypeConstraint.Integer(1, Signedness.Unsigned, arm.Evidence),
                    numericTarget);
            }
        }

        if (arm is not SemanticExpression.Constant constant || other is SemanticExpression.Constant)
        {
            return Emit(arm);
        }

        if (SemanticConstants.TryInt64(constant.Value, out var armBits) && armBits is not (0 or 1) && IsBooleanValued(other))
        {
            return Emit(arm);
        }

        var target = TypeOf(other);
        if (CSharpLiteralTyping.Retype(constant, target, _enums) is { } retyped)
        {
            return Emit(retyped);
        }

        // 另一臂不是字面量时条件表达式的类型由它定（int 常量能隐式转过去）：`c ? x : 0L` 的后缀不用写。
        return (target is TypeConstraint.ManagedReference
                || CSharpTypeRenderer.IsPointer(target)
                || TypeKeyOf(target) is { } parameter && CSharpCoercion.IsUnboundTypeParameter(parameter))
               && (constant.Value is null || (SemanticConstants.TryInt64(constant, out var bits) && bits == 0))
            ? CSharpCoercion.Apply(Emit(constant), constant.Type, target)
            : CSharpLiteralSuffix.PlainFor(Emit(arm), CSharpTypeRenderer.RenderName(target));
    }

    /// <summary>
    /// csel 两臂都不是字面量、C# 类型是两种互相没有隐式转换的整数（int 与 uint、long 与 ulong、short 与 ushort……）时，
    /// C# 定不出条件表达式的类型（ECMA-334 §12.18，CS0173；TextCore SaveSpriteVertexInfo 的 `(a > (uint)a2) ? num : a`）。
    /// 两臂都按选择本身的整数类型写：csel 选的是寄存器里的位，同宽的有无符号互换、加宽都不改选出来的那几位。
    /// 选择没定成整数时取两臂里宽的那种（一样宽取有符号的）。别的情况为 null，照常按另一臂写字面量臂。
    /// </summary>
    private TypeConstraint? UnrelatedIntegerArms(SemanticExpression whenTrue, SemanticExpression whenFalse, SemanticExpression.RuntimeIntrinsic select)
    {
        var trueType = TypeOf(whenTrue);
        var falseType = TypeOf(whenFalse);
        // 一臂是枚举、另一臂是整数（或两个不同的枚举）：C# 条件表达式无公共隐式转换（CS0173），统一按枚举底层整数类型发射。
        if ((IsEnumLike(trueType) && falseType is TypeConstraint.Integer { Width: >= 8 } && whenFalse is not SemanticExpression.Constant)
            || (IsEnumLike(falseType) && trueType is TypeConstraint.Integer { Width: >= 8 } && whenTrue is not SemanticExpression.Constant)
            || (EnumKey(trueType) is { } leftEnum && EnumKey(falseType) is { } rightEnum && !TypeKey.SameDefinition(leftEnum, rightEnum)))
        {
            return TypeOf(select) is TypeConstraint.Integer { Width: >= 8 } selInt
                ? selInt
                : EnumUnderlyingArithmeticType(trueType, falseType, TypeOf(select), select.Evidence);
        }

        if (whenTrue is SemanticExpression.Constant
            || whenFalse is SemanticExpression.Constant
            || trueType is not TypeConstraint.Integer { Width: >= 8 } left
            || falseType is not TypeConstraint.Integer { Width: >= 8 } right
            || CSharpTypeRenderer.RenderName(left) is var leftName && CSharpTypeRenderer.RenderName(right) is var rightName
                && (!IsIntegerName(leftName) || !IsIntegerName(rightName)
                    || CSharpCoercion.IsImplicitNumeric(leftName, rightName) || CSharpCoercion.IsImplicitNumeric(rightName, leftName)))
        {
            return null;
        }

        if (TypeOf(select) is TypeConstraint.Integer { Width: >= 8 } selected && IsIntegerName(CSharpTypeRenderer.RenderName(selected)))
        {
            return selected;
        }

        if (left.Width != right.Width)
        {
            return left.Width > right.Width ? left : right;
        }

        // 同宽异符号（如 int 与 uint）：不能强行把 uint 窄成有符号 int（0x80000000u 会变成负数），
        // 32 位以内统一扩宽到更大的有符号整数（short/ushort -> int, int/uint -> long）。
        if (left.Signedness != right.Signedness && left.Width <= 32)
        {
            return new TypeConstraint.Integer(left.Width < 32 ? 32 : 64, Signedness.Signed, select.Evidence);
        }

        return left.Signedness == Signedness.Signed ? left : right;

        static bool IsIntegerName(string name) => name is "byte" or "sbyte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "char";
    }

    private bool SelectsWholeValue(SemanticExpression whenTrue, SemanticExpression whenFalse, SemanticExpression.RuntimeIntrinsic intrinsic) =>
        TypeOf(intrinsic) is TypeConstraint.ManagedValue or TypeConstraint.ManagedReference
        && new[] { whenTrue, whenFalse }.Any(arm => arm is not SemanticExpression.Constant
            && CSharpTypeRenderer.RenderName(TypeOf(arm)) == CSharpTypeRenderer.RenderName(TypeOf(intrinsic)));

    /// <summary>
    /// ARM 常用整数 0 和 float 常量做 <c>csel</c>。源码是 <c>cond ? 0f : 0.15f</c>，
    /// 不能先收成 long 再转回来。
    /// </summary>
    private TypeConstraint? PreferFloat(
        SemanticExpression whenTrue,
        SemanticExpression whenFalse,
        SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        // 宽度由非常量臂定：常量臂（`movi d1, #0` 清出来的 0.0）只是跟着另一臂走，按可精确表示改写成 0f；
        // 让它（或按 d 寄存器定宽的 select 本身）把整条式子拉成 double，赋回 float 就编译不过。
        // 选窄的那一臂不改值：常量能精确表示才改写，表示不了的照旧显式转换。
        var armWidths = new[] { whenTrue, whenFalse }
            .Where(arm => arm is not SemanticExpression.Constant && TypeOf(arm) is TypeConstraint.Float)
            .Select(arm => ((TypeConstraint.Float)TypeOf(arm)).Width)
            .ToArray();
        if (armWidths.Length > 0)
        {
            return new TypeConstraint.Float(armWidths.Max(), intrinsic.Evidence);
        }

        if (IsFloatType(TypeOf(intrinsic)))
        {
            return TypeOf(intrinsic);
        }

        var trueFloat = IsFloatType(TypeOf(whenTrue)) || whenTrue is SemanticExpression.Constant { Value: float or double };
        var falseFloat = IsFloatType(TypeOf(whenFalse)) || whenFalse is SemanticExpression.Constant { Value: float or double };
        if (!trueFloat && !falseFloat)
        {
            return null;
        }

        var width = TypeOf(whenTrue) is TypeConstraint.Float { Width: 64 }
            || TypeOf(whenFalse) is TypeConstraint.Float { Width: 64 }
            || whenTrue is SemanticExpression.Constant { Value: double }
            || whenFalse is SemanticExpression.Constant { Value: double }
            ? 64
            : 32;
        return new TypeConstraint.Float(width, intrinsic.Evidence);
    }

    private static bool IsFloatType(TypeConstraint type) => type is TypeConstraint.Float;

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: { } key } => key,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        _ => null
    };

    private ExpressionSyntax? TryDelegateMethodGroup(SemanticExpression expression) =>
        expression is SemanticExpression.NewObject created
            ? TryEmitDelegateMethodGroup(created)
            : expression is SemanticExpression.Unary unary
                ? TryDelegateMethodGroup(unary.Operand)
                : null;

    private static SemanticExpression.NewObject? UnwrapDelegateNewObject(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary unary)
        {
            expression = unary.Operand;
        }
        return expression as SemanticExpression.NewObject;
    }

    private ExpressionSyntax EmitCallUnknownArgument(
        ImmutableArray<TypeConstraint> parameterTypes,
        SemanticExpression argument,
        int index)
    {
        if (TryDelegateMethodGroup(argument) is { } methodGroup)
        {
            return WrapMethodGroupAsObject(argument, methodGroup);
        }
        return AsDeclared(parameterTypes, argument, index);
    }

    private ExpressionSyntax EmitMethodGroupForTarget(
        SemanticExpression argument,
        ExpressionSyntax methodGroup,
        TypeConstraint declared)
    {
        if (declared is TypeConstraint.ManagedReference { Type: { } targetType })
        {
            if (targetType is { Namespace: "System", Name: "Delegate" or "MulticastDelegate" or "Object" })
            {
                return WrapMethodGroupAsObject(argument, methodGroup);
            }
            return methodGroup;
        }
        return WrapMethodGroupAsObject(argument, methodGroup);
    }

    private ExpressionSyntax WrapMethodGroupAsObject(
        SemanticExpression argument,
        ExpressionSyntax methodGroup)
    {
        if (UnwrapDelegateNewObject(argument) is { ObjectType: var dt }
            && dt is not { Namespace: "System", Name: "Delegate" or "MulticastDelegate" or "Object" }
            && (dt.Arity == 0 || dt.IsConstructed)
            && IsNameableHere(dt))
        {
            return SyntaxFactory.CastExpression(
                SyntaxFactory.ParseTypeName(CSharpTypeRenderer.RenderName(dt)),
                Parenthesized(methodGroup));
        }

        // 无具体委托类型可转换（例如降级为 nint 函数指针的未折叠 .ctor 实参）：用标准反射句柄代替 Il2CppIntrinsics 残留。
        if (methodGroup is MemberAccessExpressionSyntax { Expression: var ownerExpr, Name: var memberSyntax })
        {
            var ownerSyntax = SyntaxFactory.ParseTypeName(ownerExpr.ToString());
            var getMethod = BuildReflectionMemberLookup(ownerSyntax, "GetMethod", memberSyntax.Identifier.ValueText);
            var methodHandle = SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                getMethod,
                SyntaxFactory.IdentifierName("MethodHandle"));
            return SyntaxFactory.InvocationExpression(
                SyntaxFactory.MemberAccessExpression(
                    SyntaxKind.SimpleMemberAccessExpression,
                    methodHandle,
                    SyntaxFactory.IdentifierName("GetFunctionPointer")));
        }

        return SyntaxFactory.DefaultExpression(SyntaxFactory.ParseTypeName("global::System.IntPtr"));
    }

    /// <summary>
    /// 只有一个实例字段的值类型 T（<c>DateTime { ulong _dateData }</c>）：y 的那个字段读出来就是 y 的全部位，接到要 T 的位置上就是 y 本身。
    /// 按寄存器传 T 时机器码是 <c>ldr x0, [dt]</c> 读那 8 字节，读折叠按布局落到了唯一的字段上；以前在要 DateTime 的实参位置写成
    /// <c>new DateTime { _dateData = dt._dateData }</c>（私有字段，CS1061）。枚举、基元不在此列（<see cref="CSharpCoercion.SoleField"/>）。
    /// </summary>
    internal SemanticExpression WholeOfSoleField(SemanticExpression value, TypeConstraint target) =>
        value is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var key }
        && target is TypeConstraint.ManagedValue { Type: var wanted }
        && (TypeOf(receiver) switch { TypeConstraint.ManagedValue { Type: var direct } => direct, TypeConstraint.ManagedByRef { Type: { } referenced } => referenced, _ => (TypeKey?)null }) is { } held
        && TypeKey.SameDefinition(wanted, held)
        && CSharpCoercion.SoleField?.Invoke(wanted) is var (soleName, _)
        && string.Equals(soleName, key.Name, StringComparison.Ordinal)
            ? receiver
            : value;

    private ExpressionSyntax Coerced(SemanticExpression value, TypeConstraint target) =>
        WholeOfSoleField(value, target) is var whole && !ReferenceEquals(whole, value)
            ? Emit(whole)
            : TryDelegateMethodGroup(value) is { } methodGroup
            ? methodGroup
            : value is SemanticExpression.Constant constant
                && CSharpLiteralTyping.Retype(constant, target, _enums) is { } retyped
                    ? Emit(retyped)
                    : TryEmitBitCastForTarget(value, target)
                        ?? TryNarrowedBinary(value, target)
                        ?? CSharpCoercion.Apply(Emit(value), TypeOf(value), target);

    /// <summary>
    /// <c>!c ? a : b</c>、<c>c == 0 ? a : b</c> 就是 <c>c ? b : a</c>。
    /// </summary>
    private static bool TryNegatedSelectCondition(
        SemanticExpression condition,
        out SemanticExpression inner)
    {
        inner = condition;
        if (condition is SemanticExpression.Unary { Operator: "!", Operand: var negated })
        {
            inner = negated;
            return true;
        }

        if (condition is not SemanticExpression.Binary
            {
                Operator: "==" or "!=",
                Left: var left,
                Right: var right
            } binary)
        {
            return false;
        }

        var literalOnRight = IsLiteral(right, 0) || IsLiteral(right, 1);
        var literalOnLeft = IsLiteral(left, 0) || IsLiteral(left, 1);
        if (!literalOnRight && !literalOnLeft)
        {
            return false;
        }

        var literal = literalOnRight ? right : left;
        var value = literalOnRight ? left : right;
        var comparedZero = IsLiteral(literal, 0);
        var inverted = binary.Operator == "==" ? comparedZero : !comparedZero;
        if (!inverted)
        {
            return false;
        }

        // 只有布尔（1-bit）的 `== 0` / `!= 1` 才等价于 `!b`；
        // 对非布尔整数（无论有符号还是无符号）及浮点，`u != 1` 绝不等价于 `u == 0`（对 u >= 2 或 float f != 0 && f != 1 均静默出错），
        // 且浮点的 `f == 0` 反转成 `f != 0` 还会破坏 NaN 语义！
        if (value.Type is TypeConstraint.Float
            || value.Type is TypeConstraint.Integer { Width: > 1 }
            || !comparedZero && !IsBoolean(value.Type))
        {
            return false;
        }

        // 用户定义转换跟 i1 / 整数 0 比，由 TryUserConversionBooleanCompare
        // / TryEmitBooleanTest 按字面量宽度分流。这里剥掉会把
        // `op_Implicit(x) == false` 收成对包装类型做 ToPointer。
        if (IsUserConversion(value, out _))
        {
            return false;
        }

        // 只有条件本身已经是 bool / 整数真值时才剥掉 == 0。
        // 值类型局部 == 0 剥完再强制转 bool，会收成 ToPointer(struct) != 0。
        if (!IsBoolean(value.Type) && !IsNumeric(value.Type))
        {
            return false;
        }

        inner = value;
        return true;
    }

    /// <summary>
    /// il2cpp 的 bool 是 0/1 字节（2020–6000，codegen 与 <c>vm/Object.h</c> 一致）。
    /// 用户定义转换的结果常被装进 32 位寄存器，但比较立即数仍带着 1-bit 定型。
    /// 那是源码里的 <c>if (x)</c> / <c>x ? a : b</c>，不是 <c>(int)x != 0</c>。
    /// 跟 32 位 0 比才是整数相等，不动。
    /// </summary>
    private static bool TryUserConversionBooleanCompare(
        SemanticExpression condition,
        out SemanticExpression operand,
        out bool negated)
    {
        operand = condition;
        negated = false;
        if (condition is not SemanticExpression.Binary
            {
                Operator: "==" or "!=",
                Left: var left,
                Right: var right
            } binary)
        {
            return false;
        }

        SemanticExpression literal;
        if (IsUserConversion(left, out operand) && IsBooleanZeroOrOne(right))
        {
            literal = right;
        }
        else if (IsUserConversion(right, out operand) && IsBooleanZeroOrOne(left))
        {
            literal = left;
        }
        else
        {
            operand = condition;
            return false;
        }

        var comparedZero = IsLiteral(literal, 0);
        negated = binary.Operator == "==" ? comparedZero : !comparedZero;
        return true;
    }

    private static bool TryPeelBooleanConversion(
        SemanticExpression operand,
        SemanticExpression.Binary binary,
        out SemanticExpression inner) =>
        IsUserConversion(operand, out inner)
        && (IsBooleanZeroOrOne(binary.Left) || IsBooleanZeroOrOne(binary.Right));

    private static bool IsUserConversion(SemanticExpression expression, out SemanticExpression operand)
    {
        operand = expression;
        switch (expression)
        {
            case SemanticExpression.Call
            {
                Receiver: null,
                Arguments: [var argument]
            } call when IsUserConversionName(call.Method?.Name ?? call.DisplayName):
                operand = argument;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Arguments: [var argument]
            } intrinsic when IsUserConversionName(intrinsic.Name):
                operand = argument;
                return true;
            default:
                return false;
        }
    }

    private static bool IsUserConversionName(string name)
    {
        var simple = name;
        var separator = simple.LastIndexOf("::", StringComparison.Ordinal);
        if (separator >= 0)
        {
            simple = simple[(separator + 2)..];
        }

        var dot = simple.LastIndexOf('.');
        if (dot >= 0)
        {
            simple = simple[(dot + 1)..];
        }

        return simple is "op_Implicit" or "op_Explicit"
            or "op_CheckedExplicit" or "op_UncheckedExplicit";
    }

    private static bool IsBooleanZeroOrOne(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant
        && IsBoolean(constant.Type)
        && (IsLiteral(constant, 0) || IsLiteral(constant, 1));

    private static bool IsLiteral(SemanticExpression expression, long value) =>
        expression is SemanticExpression.Constant { Value: { } number }
        && SemanticConstants.TryInt64(number, out var bits)
        && bits == value;

    /// <summary>
    /// 调用破坏的 caller-saved、以及本方法从未写入的实参寄存器：单独成句时由语句发射端丢掉。
    /// 被当成值用的（进了表达式）是来源没接上的值——照实写成 <c>Il2CppIntrinsics.Unknown</c>，算残留。
    /// 以前这里一律写成 <c>default</c>：HFA 返回值的 lane（<c>new Vector4(default(float), y, v.z, v.w)</c>）、整颗返回值
    /// （<c>state.PositionDampingBypass = new Vector3(0f, 0f, 0f)</c>）、帧地址（<c>long info = default(long) - 144</c>）都被它掩成了看不出来的错码。
    /// 确实不存在的实参（调用点没给值）由语义层证明后写成显式的默认值（CallResultRegisterBinding / 降层的死实参），不靠这里兜。
    /// </summary>
    internal static bool IsAbiPlaceholder(SemanticExpression expression) =>
        SemanticAbi.IsPlaceholder(expression);

    /// <summary>
    /// IL2CPP_TRACE_INVOKE=1：语句发射端丢掉的 <c>局部 = 占位</c>，那颗局部在别处还有真的赋值（汇合局部）——
    /// 这条路上之后若还读它，读到的是前面留下的旧值或未赋值（看不出来）。先按全语料数，再决定按活跃性保留。
    /// </summary>
    internal void TraceDroppedPlaceholderAssign(SemanticExpression.Local local, SemanticExpression value)
    {
        if (s_traceInvoke && !IsProbe && value is SemanticExpression.Unknown unknown && _names.IsDefined(local))
        {
            Console.Error.WriteLine(
                $"[placeholder-assign]\t{_declaringType?.FullName}::{_ownerMethod}\t{unknown.Reason}\t0x{Disassembly.TailUnmerging.OriginalAddress(unknown.Address ?? 0):X}\t{local.PreferredName}#{local.Id}");
        }
    }

    private ExpressionSyntax EmitUnknown(SemanticExpression.Unknown unknown)
    {
        // IL2CPP_TRACE_INVOKE=1：进了产物的占位值每一处打一行（按全语料数来源没接上的值）。
        if (s_traceInvoke && !IsProbe && IsAbiPlaceholder(unknown))
        {
            Console.Error.WriteLine(
                $"[placeholder]\t{_declaringType?.FullName}::{_ownerMethod}\t{unknown.Reason}\t0x{Disassembly.TailUnmerging.OriginalAddress(unknown.Address ?? 0):X}\t{SemanticConversions.TargetText(unknown.Type)}");
        }

        if (unknown.Reason == Semantics.DeadReceiverFolding.EliminatedReceiverReason
            && unknown.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue)
        {
            var targetSyntax = CSharpTypeRenderer.RenderStorage(unknown.Type);
            var targetText = targetSyntax.ToString();
            if (targetText is not ("object" or "void"))
            {
                return unknown.Type is TypeConstraint.ManagedValue
                    ? SyntaxFactory.DefaultExpression(targetSyntax)
                    : SyntaxFactory.ParenthesizedExpression(
                        SyntaxFactory.CastExpression(
                            targetSyntax,
                            SyntaxFactory.LiteralExpression(SyntaxKind.NullLiteralExpression)));
            }
        }

        var arguments = new List<ExpressionSyntax>
        {
            SyntaxFactory.LiteralExpression(
                SyntaxKind.StringLiteralExpression,
                SyntaxFactory.Literal(unknown.Reason))
        };
        if (unknown.Address is { } address)
        {
            // 拆尾拷贝出来的指令印原地址（产物里的地址要对得回镜像）。
            arguments.Add(CSharpExpressionPrimitives.Numeric($"0x{Disassembly.TailUnmerging.OriginalAddress(address):X}UL"));
        }

        return EmitGenericIntrinsic(unknown.Type, "Unknown", arguments);
    }

    /// <summary>
    /// 泛型参数占位没有程序集——metadata 解析出来的类型总带一个。这种名字（<c>T</c>）在非泛型
    /// 的发射上下文里压根不存在，写进类型实参就是一条 CS0411「无法从用法推断类型参数」。退成
    /// <c>object</c>：<c>Invoke&lt;object&gt;</c> 总编得过，而 intrinsic 的返回值本来也只是给
    /// 调用点接住的。
    /// </summary>
    private static bool IsUnboundTypeParameter(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
        && CSharpCoercion.IsUnboundTypeParameter(key);

    private static readonly bool s_traceInvoke = Environment.GetEnvironmentVariable("IL2CPP_TRACE_INVOKE") == "1";

    /// <summary>残留探针借发射器试发一次（<see cref="CSharpResidueProbe"/>）：不是产物，不记 trace。</summary>
    internal bool IsProbe { get; init; }

    /// <summary>
    /// IL2CPP_TRACE_INVOKE=1：每一处落成 <c>Il2CppIntrinsics.Invoke</c> / <c>InvokeVoid</c> 的运行时指令（即产物里的残留）打一行：
    /// 方法、名字、产生它的指令地址、实参（语义 IR 写法）。只做观测。
    /// </summary>
    internal void TraceInvoke(string name, IEnumerable<SemanticExpression> arguments, EvidenceSet evidence)
    {
        if (!s_traceInvoke || IsProbe)
        {
            return;
        }

        var address = evidence.Items
            .Where(item => item.SourceKind == EvidenceSourceKind.Instruction && item.AddressStart is not null)
            .Select(item => item.AddressStart!.Value)
            .DefaultIfEmpty(0UL)
            .Min();
        // 只读对照（IL2CPP_TRACE_ORIGINS=1）：来源引擎对这条指令访问的地址的判断，接在后面三栏。
        var origin = Analysis.Origins.OriginTrace.Enabled
            ? "\t" + (Analysis.Origins.OriginTrace.DescribeAt(address, name.StartsWith("store", StringComparison.Ordinal)) ?? "no-site\t\t")
            : string.Empty;
        Console.Error.WriteLine(
            $"[invoke]\t{_declaringType?.FullName}::{_ownerMethod}\t{name}\t0x{Disassembly.TailUnmerging.OriginalAddress(address):X}\t{string.Join(" | ", arguments.Select(SemanticDump.Expression))}{origin}");
    }

    private static InvocationExpressionSyntax EmitGenericIntrinsic(
        TypeConstraint type,
        string method,
        IEnumerable<ExpressionSyntax> arguments)
    {
        var generic = SyntaxFactory.GenericName(CSharpNames.Identifier(method))
            .WithTypeArgumentList(
                SyntaxFactory.TypeArgumentList(
                    SyntaxFactory.SingletonSeparatedList(
                        CSharpTypeRenderer.RenderName(type) == "void"
                        || IsUnboundTypeParameter(type)
                            ? SyntaxFactory.PredefinedType(
                                SyntaxFactory.Token(SyntaxKind.ObjectKeyword))
                            : CSharpTypeRenderer.RenderTypeArgument(type))));
        var target = SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            SyntaxFactory.IdentifierName("Il2CppIntrinsics"),
            generic);
        return SyntaxFactory.InvocationExpression(
            target,
            SyntaxFactory.ArgumentList(
                SyntaxFactory.SeparatedList(arguments.Select(SyntaxFactory.Argument))));
    }

    private ArgumentListSyntax Arguments(IEnumerable<SemanticExpression> arguments) =>
        SyntaxFactory.ArgumentList(
            SyntaxFactory.SeparatedList(
                arguments.Select(item => SyntaxFactory.Argument(Emit(item)))));

    private static string Tail(string name)
    {
        var separator = name.LastIndexOf("::", StringComparison.Ordinal);
        return separator < 0 ? name : name[(separator + 2)..];
    }
}
