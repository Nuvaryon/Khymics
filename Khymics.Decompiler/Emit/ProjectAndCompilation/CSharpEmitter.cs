using System.Collections.Immutable;
using System.Text.Json;
using System.Text.Json.Serialization;
using Khymics.Decompiler.Emit.Hir;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

public sealed record CSharpEmission(
    string Source,
    string IntrinsicSupport,
    string FactsJson,
    string DiagnosticsJson);

public sealed class CSharpEmitter(
    IEnumMemberNamer? enumMembers = null,
    IParameterDefaultLookup? parameterDefaults = null,
    CSharpShellUsings? usings = null,
    IDeclaredFieldAccessibility? fieldAccess = null,
    IParameterNameLookup? parameterNames = null,
    TargetAbi? targetAbi = null)
{
    private readonly IEnumMemberNamer? _enums = enumMembers;
    private readonly IParameterDefaultLookup? _parameterDefaults = parameterDefaults;
    private readonly IParameterNameLookup? _parameterNames =
        parameterNames ?? parameterDefaults as IParameterNameLookup;
    private readonly TargetAbi? _targetAbi = targetAbi;

    internal sealed record CSharpEmitContext(
        IEnumMemberNamer? Enums,
        IParameterDefaultLookup? ParameterDefaults,
        IParameterNameLookup? ParameterNames,
        IInstanceFieldLookup? InstanceFields,
        IMethodSignatureLookup? Signatures,
        IGenericConstraintLookup? GenericConstraints,
        ITrivialConstructorLookup? TrivialConstructors,
        TargetAbi? TargetAbi,
        TargetAbiSpec TargetAbiSpec,
        Func<TypeKey, bool?>? IsValueType,
        Func<TypeKey, bool>? IsStaticType,
        Func<TypeConstraint, TypeConstraint, UserConversionKind?>? HasUserConversion,
        Func<TypeKey, bool?>? IsGenericParameter);

    private CSharpEmitContext CreateContext(
        IEnumMemberNamer? enums,
        IParameterDefaultLookup? defaults,
        IParameterNameLookup? paramNames,
        TargetAbi? abiOverride,
        IInstanceFieldLookup? instanceFieldsOverride,
        IGenericConstraintLookup? genericConstraintsOverride,
        ITrivialConstructorLookup? trivialConstructorsOverride)
    {
        var effectiveNames = paramNames ?? defaults as IParameterNameLookup;
        var signatures = defaults as IMethodSignatureLookup;
        var instanceFields = instanceFieldsOverride ?? fieldAccess as IInstanceFieldLookup;
        var genericConstraints = genericConstraintsOverride ?? fieldAccess as IGenericConstraintLookup;
        var trivialConstructors = trivialConstructorsOverride ?? fieldAccess as ITrivialConstructorLookup;
        var effectiveAbi = abiOverride ?? _targetAbi ?? (fieldAccess as FactDbSemanticAdapters)?.AbiDescriptor.Abi;
        var abiSpec = (effectiveAbi ?? TargetAbi.Aapcs64).ToSpec();
        var defaultLookup = defaults as ParameterDefaultLookup;
        Func<TypeKey, bool?>? isValueType = signatures is not null
            ? key => signatures.IsValueType(key)
            : null;
        Func<TypeKey, bool>? isStaticType = signatures is not null
            ? key => signatures.IsStaticType(key)
            : null;
        Func<TypeConstraint, TypeConstraint, UserConversionKind?>? hasUserConversion = defaultLookup is not null
            ? (from, to) => defaultLookup.GetUserConversion(from, to)
            : null;
        Func<TypeKey, bool?>? isGenericParameter = signatures is not null
            ? key => signatures.IsGenericParameter(key)
            : null;
        return new CSharpEmitContext(
            enums,
            defaults,
            effectiveNames,
            instanceFields,
            signatures,
            genericConstraints,
            trivialConstructors,
            effectiveAbi,
            abiSpec,
            isValueType,
            isStaticType,
            hasUserConversion,
            isGenericParameter);
    }

    private static IDisposable EnterEmitContextScope(CSharpEmitContext ctx)
    {
        var currentHooks = new CSharpCoercionHooks(
            CSharpCoercion.TypeHierarchy,
            CSharpCoercion.CommonSupertype,
            CSharpCoercion.IsEnumType,
            CSharpCoercion.IsValueType,
            CSharpCoercion.FieldType,
            CSharpCoercion.SoleField,
            CSharpCoercion.IsSoleFieldPublic,
            CSharpCoercion.IsSoleFieldWritable,
            CSharpCoercion.HasUserNumericConversion,
            CSharpCoercion.MatchingUnionField,
            CSharpCoercion.ReturnType,
            CSharpCoercion.HasUserConversion,
            CSharpCoercion.IsGenericParameter,
            CSharpCoercion.IsEmptyStruct,
            CSharpCoercion.FirstFieldName);

        var scopedHooks = currentHooks with
        {
            IsEnumType = ctx.Enums is not null ? ctx.Enums.IsEnum : currentHooks.IsEnumType,
            IsValueType = currentHooks.IsValueType ?? ctx.IsValueType,
            HasUserConversion = currentHooks.HasUserConversion ?? ctx.HasUserConversion,
            IsGenericParameter = currentHooks.IsGenericParameter ?? ctx.IsGenericParameter
        };

        var coercionScope = CSharpCoercion.EnterScope(scopedHooks);
        var previousStatic = DeclaredMemberCollector.IsStaticType;
        if (previousStatic is null && ctx.IsStaticType is not null)
        {
            DeclaredMemberCollector.IsStaticType = ctx.IsStaticType;
        }

        return new EmitContextScopeRestore(coercionScope, previousStatic);
    }

    private sealed class EmitContextScopeRestore(
        IDisposable coercionScope,
        Func<TypeKey, bool>? previousStatic) : IDisposable
    {
        public void Dispose()
        {
            DeclaredMemberCollector.IsStaticType = previousStatic;
            coercionScope.Dispose();
        }
    }

    private static IDisposable? EnterMethodTypeParameterScope(
        StructuredMethod method,
        bool requireParameterDefaults,
        IParameterDefaultLookup? parameterDefaults)
    {
        if (requireParameterDefaults && parameterDefaults is null)
        {
            return null;
        }

        var (combined, inScope) = BuildTypeParameterScopeNames(method);
        return CSharpTypeRenderer.EnterSharedTypeParameterScope(
            combined.Length > 0 ? combined : null,
            inScope.Count > 0 ? inScope : null,
            fallbackName: "object",
            noTypeParametersInScope: combined.Length == 0);
    }

    private static (string[] Combined, HashSet<string> InScope) BuildTypeParameterScopeNames(StructuredMethod method)
    {
        var typeArity = DeclaringTypeArity(method);
        var methodArity = EffectiveMethodGenericArity(method.Method);
        var typeParamNames = Enumerable.Range(0, typeArity)
            .Select(index => index == 0 ? "T" : $"T{index}")
            .ToArray();
        var methodPrefix = typeArity > 0 ? "TM" : "T";
        var methodParamNames = Enumerable.Range(0, methodArity)
            .Select(index => index == 0 ? methodPrefix : $"{methodPrefix}{index}")
            .ToArray();
        var combined = new string[typeParamNames.Length + methodParamNames.Length];
        typeParamNames.CopyTo(combined, 0);
        methodParamNames.CopyTo(combined, typeParamNames.Length);
        var inScope = combined.ToHashSet(StringComparer.Ordinal);
        return (combined, inScope);
    }

    private static Func<MethodKey, int, string, bool>? BuildCtorParamMapper(
        StructuredMethod method,
        ITrivialConstructorLookup? trivialConstructors)
    {
        if (trivialConstructors is null)
        {
            return null;
        }

        var aritiesByType = new Dictionary<TypeKey, HashSet<int>>();
        foreach (var expr in StructuredExpressionWalk.All(method.Body))
        {
            if (expr is SemanticExpression.NewObject created)
            {
                if (!aritiesByType.TryGetValue(created.ObjectType, out var arities))
                {
                    arities = [];
                    aritiesByType[created.ObjectType] = arities;
                }

                arities.Add(created.Arguments.Length);
            }
        }

        if (aritiesByType.Count == 0)
        {
            return null;
        }

        return (ctorKey, paramIndex, fieldName) =>
        {
            if (!aritiesByType.TryGetValue(ctorKey.DeclaringType, out var arities))
            {
                return false;
            }

            var normalizedTarget = NormalizeFieldName(fieldName);
            foreach (var arity in arities)
            {
                if (paramIndex >= arity)
                {
                    continue;
                }

                if (trivialConstructors.TrivialConstructorFields(ctorKey.DeclaringType, arity) is { } fields
                    && paramIndex < fields.Length
                    && string.Equals(NormalizeFieldName(fields[paramIndex].Name), normalizedTarget, StringComparison.OrdinalIgnoreCase))
                {
                    return true;
                }
            }

            return false;
        };

        static string NormalizeFieldName(string name)
        {
            var trimmed = name.TrimStart('_');
            if (trimmed.Length > 2 && trimmed[0] == 'm' && trimmed[1] == '_')
            {
                trimmed = trimmed[2..];
            }

            return trimmed;
        }
    }

    private static readonly JsonSerializerOptions JsonOptions = new()
    {
        WriteIndented = true,
        Converters = { new JsonStringEnumConverter() }
    };

    /// <summary>
    /// 单方法预览只补本类型里真正用到的字段。外类型、外方法一律不造
    /// <c>throw NotSupportedException("声明桩")</c>——那不是源码，完整游戏看按类型导出。
    /// </summary>
    private MemberDeclarationSyntax[] DeclaredMembers(StructuredMethod method)
    {
        var fields = DeclaredMemberCollector.Fields(
            method.Body,
            method.Method.DeclaringType,
            method.Method.Name);
        return [.. fields.Select(field => StubField(
            field,
            forceStatic: false,
            method.Method.DeclaringType))];
    }

    private MemberDeclarationSyntax StubField(
        DeclaredMemberCollector.DeclaredField field,
        bool forceStatic,
        TypeKey? owner = null)
    {
        var modifiers = FieldModifiers(forceStatic || field.IsStatic, owner, field.Name);

        // 访问点已经写成属性名了，声明也得是属性——自动属性在源码里就是这一行。
        if (field.IsAutoProperty)
        {
            return SyntaxFactory
                .PropertyDeclaration(
                    CSharpTypeRenderer.RenderStorage(field.Type),
                    field.Name)
                .AddModifiers(modifiers)
                .AddAccessorListAccessors(
                    AutoAccessor(SyntaxKind.GetAccessorDeclaration),
                    AutoAccessor(SyntaxKind.SetAccessorDeclaration));
        }

        return SyntaxFactory
            .FieldDeclaration(
                SyntaxFactory.VariableDeclaration(
                        CSharpTypeRenderer.RenderStorage(field.Type))
                    .AddVariables(SyntaxFactory.VariableDeclarator(
                        SyntaxFactory.Identifier(field.Name))))
            .AddModifiers(modifiers);
    }

    /// <summary>
    /// il2cpp 的字段访问位与 <c>FieldAttributes</c> 相同：private &lt; … &lt; public。
    /// 查不到就保持 public，单文件桩才编得过。
    /// </summary>
    private SyntaxToken[] FieldModifiers(bool isStatic, TypeKey? owner, string name)
    {
        var access = FieldAccessTokens(owner, name);
        return isStatic
            ? [.. access, SyntaxFactory.Token(SyntaxKind.StaticKeyword)]
            : access;
    }

    private SyntaxToken[] FieldAccessTokens(TypeKey? owner, string name)
    {
        if (owner is not { } type || fieldAccess?.FieldAccessMask(type, name) is not { } mask)
        {
            return [SyntaxFactory.Token(SyntaxKind.PublicKeyword)];
        }

        return mask switch
        {
            0x02 or 0x03 => [SyntaxFactory.Token(SyntaxKind.InternalKeyword)],
            0x04 => [SyntaxFactory.Token(SyntaxKind.ProtectedKeyword)],
            0x05 =>
            [
                SyntaxFactory.Token(SyntaxKind.ProtectedKeyword),
                SyntaxFactory.Token(SyntaxKind.InternalKeyword)
            ],
            0x06 => [SyntaxFactory.Token(SyntaxKind.PublicKeyword)],
            _ => [SyntaxFactory.Token(SyntaxKind.PrivateKeyword)]
        };
    }

    /// <summary>
    /// 自动属性的访问器：这个成员在源码里就是自动属性，桩也照自动属性写——它有真实存储，
    /// 抛异常的访问器会把"读写这个属性"变成不可执行。
    /// </summary>
    private static AccessorDeclarationSyntax AutoAccessor(SyntaxKind kind) =>
        SyntaxFactory
            .AccessorDeclaration(kind)
            .WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken));

    /// <summary>
    /// 桩方法只为让这一个文件自洽，绝不冒充实现——体内直接抛，避免被误读成已恢复的逻辑。
    /// </summary>
    private static MemberDeclarationSyntax StubMethod(
        DeclaredMemberCollector.DeclaredMethod stub,
        SyntaxKind? extraModifier = null) =>
        stub.Operator is { } sugar
            ? StubOperator(stub, sugar)
            : stub.IsIndexer
                ? StubIndexer(stub)
                : stub.IsProperty
                    ? StubProperty(stub, extraModifier)
                    : StubMethodCore(stub, extraModifier);

    /// <summary>
    /// 索引器桩。调用点写成了 <c>x[i]</c>，只有索引器声明接得住；索引器不能是静态的。
    /// </summary>
    private static MemberDeclarationSyntax StubIndexer(
        DeclaredMemberCollector.DeclaredMethod stub) =>
        SyntaxFactory
            .IndexerDeclaration(CSharpTypeRenderer.RenderStorage(stub.ReturnType))
            .AddModifiers(SyntaxFactory.Token(SyntaxKind.PublicKeyword))
            .WithParameterList(SyntaxFactory.BracketedParameterList(
                SyntaxFactory.SeparatedList(stub.Parameters.Select((type, index) =>
                    SyntaxFactory
                        .Parameter(SyntaxFactory.Identifier($"index{index}"))
                        .WithType(CSharpTypeRenderer.RenderStorage(type))))))
            .AddAccessorListAccessors(
                Accessor(SyntaxKind.GetAccessorDeclaration),
                Accessor(SyntaxKind.SetAccessorDeclaration));

    /// <summary>
    /// 运算符桩。调用点已经写成 <c>a + b</c>、<c>(int)x</c>，只有真正的运算符声明才接得住。
    /// </summary>
    private static MemberDeclarationSyntax StubOperator(
        DeclaredMemberCollector.DeclaredMethod stub,
        CSharpOperators.Operator sugar)
    {
        var modifiers = SyntaxFactory.TokenList(
            SyntaxFactory.Token(SyntaxKind.PublicKeyword),
            SyntaxFactory.Token(SyntaxKind.StaticKeyword));
        var parameters = SyntaxFactory.ParameterList(
            SyntaxFactory.SeparatedList(stub.Parameters.Select((type, index) =>
            {
                var param = SyntaxFactory.Parameter(SyntaxFactory.Identifier($"arg{index}"));
                if (type is TypeConstraint.ManagedByRef byRef)
                {
                    param = param.WithType(CSharpTypeRenderer.RenderByRefElement(byRef));
                    if (byRef.Direction == ByRefDirection.In && byRef.Type is not null)
                    {
                        param = param.AddModifiers(SyntaxFactory.Token(SyntaxKind.InKeyword));
                    }

                    return param;
                }

                return param.WithType(CSharpTypeRenderer.RenderStorage(type));
            })));
        var body = SyntaxFactory.ArrowExpressionClause(StubThrow());
        var semicolon = SyntaxFactory.Token(SyntaxKind.SemicolonToken);
        if (sugar.Kind == CSharpOperators.Kind.Conversion)
        {
            return SyntaxFactory
                .ConversionOperatorDeclaration(
                    SyntaxFactory.Token(SyntaxKind.ExplicitKeyword),
                    CSharpTypeRenderer.RenderStorage(stub.ReturnType))
                .WithModifiers(modifiers)
                .WithParameterList(parameters)
                .WithExpressionBody(body)
                .WithSemicolonToken(semicolon);
        }

        return SyntaxFactory
            .OperatorDeclaration(
                CSharpTypeRenderer.RenderStorage(stub.ReturnType),
                SyntaxFactory.Token(
                    SyntaxFactory.TriviaList(),
                    SyntaxFactory.ParseToken(sugar.Token).Kind(),
                    SyntaxFactory.TriviaList()))
            .WithModifiers(modifiers)
            .WithParameterList(parameters)
            .WithExpressionBody(body)
            .WithSemicolonToken(semicolon);
    }

    /// <summary>
    /// 属性桩两个访问器都补上：调用点只用到一侧时另一侧无害，而只补一侧会在另一侧
    /// 出现时变成 CS0154/CS0200。
    /// </summary>
    private static MemberDeclarationSyntax StubProperty(
        DeclaredMemberCollector.DeclaredMethod stub,
        SyntaxKind? extraModifier)
    {
        var isByRef = stub.ReturnType is TypeConstraint.ManagedByRef { Type: { FullName: not "System.Void" } };
        var propertyType = isByRef
            ? RenderMethodReturnType(stub.ReturnType)
            : CSharpTypeRenderer.RenderStorage(stub.ReturnType);
        var declaration = SyntaxFactory
            .PropertyDeclaration(propertyType, stub.Name)
            .AddModifiers(extraModifier is { } modifier
                ?
                [
                    SyntaxFactory.Token(SyntaxKind.PublicKeyword),
                    SyntaxFactory.Token(modifier)
                ]
                : [SyntaxFactory.Token(SyntaxKind.PublicKeyword)]);
        return isByRef
            ? declaration.AddAccessorListAccessors(
                SyntaxFactory
                    .AccessorDeclaration(SyntaxKind.GetAccessorDeclaration)
                    .WithBody(SyntaxFactory.Block(StubThrowStatement())))
            : declaration.AddAccessorListAccessors(
                Accessor(SyntaxKind.GetAccessorDeclaration),
                Accessor(SyntaxKind.SetAccessorDeclaration));
    }

    private static AccessorDeclarationSyntax Accessor(SyntaxKind kind) =>
        SyntaxFactory
            .AccessorDeclaration(kind)
            .WithExpressionBody(SyntaxFactory.ArrowExpressionClause(StubThrow()))
            .WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken));

    private static ThrowStatementSyntax StubThrowStatement() =>
        SyntaxFactory.ThrowStatement(
            SyntaxFactory.ObjectCreationExpression(
                    SyntaxFactory.ParseTypeName("System.NotSupportedException"))
                .WithArgumentList(SyntaxFactory.ArgumentList(
                    SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.Argument(
                            SyntaxFactory.LiteralExpression(
                                SyntaxKind.StringLiteralExpression,
                                SyntaxFactory.Literal(
                                    "声明桩：该成员定义在本方法之外")))))));

    private static ThrowExpressionSyntax StubThrow() =>
        SyntaxFactory.ThrowExpression(
            SyntaxFactory.ObjectCreationExpression(
                    SyntaxFactory.ParseTypeName("System.NotSupportedException"))
                .WithArgumentList(SyntaxFactory.ArgumentList(
                    SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.Argument(
                            SyntaxFactory.LiteralExpression(
                                SyntaxKind.StringLiteralExpression,
                                SyntaxFactory.Literal(
                                    "声明桩：该成员定义在本方法之外")))))));

    private static MemberDeclarationSyntax StubMethodCore(
        DeclaredMemberCollector.DeclaredMethod stub,
        SyntaxKind? extraModifier)
    {
        var isByRefReturn = stub.GenericArity != 1
            && stub.ReturnType is TypeConstraint.ManagedByRef { Type: { FullName: not "System.Void" } };
        var returnType = stub.GenericArity == 1
            && stub.ReturnType is TypeConstraint.ManagedReference
            ? SyntaxFactory.IdentifierName("T")
            : isByRefReturn
                ? RenderMethodReturnType(stub.ReturnType)
                : CSharpTypeRenderer.RenderStorage(stub.ReturnType);
        var declaration = SyntaxFactory
            .MethodDeclaration(returnType, stub.Name)
            .AddModifiers(extraModifier is { } modifier
                ?
                [
                    SyntaxFactory.Token(SyntaxKind.PublicKeyword),
                    SyntaxFactory.Token(modifier)
                ]
                : [SyntaxFactory.Token(SyntaxKind.PublicKeyword)])
            .WithParameterList(SyntaxFactory.ParameterList(
                SyntaxFactory.SeparatedList(stub.Parameters.Select((type, index) =>
                {
                    var param = SyntaxFactory.Parameter(SyntaxFactory.Identifier($"arg{index}"));
                    if (type is TypeConstraint.ManagedByRef byRef)
                    {
                        param = param.WithType(CSharpTypeRenderer.RenderByRefElement(byRef));
                        if (byRef.Type is not null)
                        {
                            param = param.AddModifiers(SyntaxFactory.Token(ByRefKeyword(byRef.Direction)));
                        }

                        return param;
                    }

                    return param.WithType(CSharpTypeRenderer.RenderStorage(type));
                }))));
        declaration = isByRefReturn
            ? declaration.WithBody(SyntaxFactory.Block(StubThrowStatement()))
            : declaration
                .WithExpressionBody(SyntaxFactory.ArrowExpressionClause(StubThrow()))
                .WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken));
        return stub.GenericArity == 1
            ? declaration.AddTypeParameterListParameters(SyntaxFactory.TypeParameter("T"))
            : declaration;
    }

    /// <summary>
    /// 宿主类型里的嵌套类型桩。<c>Outer.Inner</c> 在 script.json 里写成"命名空间 Outer + 类型
    /// Inner"，而 Outer 就是本文件的宿主类：发成命名空间会与类名撞车，发成嵌套类才对。
    /// </summary>
    private MemberDeclarationSyntax[] NestedTypeStubs(
        ImmutableArray<DeclaredMemberCollector.ExternalType> nested) =>
        [
            .. nested.Select(item => (MemberDeclarationSyntax)SyntaxFactory
                .ClassDeclaration(CSharpNames.Identifier(item.Name, "type"))
                .AddModifiers(SyntaxFactory.Token(SyntaxKind.PublicKeyword))
                .AddMembers([
                    .. item.Fields.Select(
                        (Func<DeclaredMemberCollector.DeclaredField, MemberDeclarationSyntax>)(
                            field => StubField(field, forceStatic: false))),
                    .. item.Methods.Select(
                        (Func<DeclaredMemberCollector.DeclaredMethod, MemberDeclarationSyntax>)(
                            declared => StubMethod(
                                declared,
                                declared.IsStatic ? SyntaxKind.StaticKeyword : null)))
                ]))
        ];

    /// <summary>
    /// 为外部程序集里被静态调用的类型补桩，让 <c>DG.Tweening.ShortcutExtensions.DOKill(...)</c>
    /// 这种贴近源码的写法能原样保留下来，而不是退回成不可读的 intrinsic 调用。
    /// </summary>
    private MemberDeclarationSyntax[] ExternalTypeStubs(
        ImmutableArray<DeclaredMemberCollector.ExternalType> externals)
    {
        // 嵌套类型的外层类型落在命名空间位（`A.B` 下的 `C`）。外层自己也要发桩时，同一个名字
        // 就既是类又是命名空间（CS0101）。按包含关系发成真正的嵌套类，引用处写 `A.B.C` 照样
        // 解析得到，而且这本来就是 C# 里嵌套类型的写法。
        var outer = externals
            .Select(FullName)
            .ToHashSet(StringComparer.Ordinal);
        var inner = externals
            .Where(item => outer.Contains(item.Namespace))
            .GroupBy(item => item.Namespace, StringComparer.Ordinal)
            .ToDictionary(
                group => group.Key,
                group => group.ToArray(),
                StringComparer.Ordinal);

        // 类本身不能是 static：同一个外部类型往往还出现在返回位、参数位和变量声明上，
        // 静态类在那些位置一律非法。方法保持 static 即可满足调用点的写法。
        ClassDeclarationSyntax Build(DeclaredMemberCollector.ExternalType external) =>
            SyntaxFactory
                .ClassDeclaration(CSharpNames.Identifier(external.Name, "type"))
                .AddModifiers(SyntaxFactory.Token(SyntaxKind.PublicKeyword))
                .AddMembers([
                    .. external.Fields.Select(
                        (Func<DeclaredMemberCollector.DeclaredField, MemberDeclarationSyntax>)(
                            item => StubField(item, forceStatic: false))),
                    // 实例成员也会进来（`((T)x).M()` 这种调用点），各按自己的静态性发。
                    .. external.Methods
                        .Where(item => !(item.IsProperty
                            && external.Fields.Any(field =>
                                field.IsAutoProperty
                                && string.Equals(
                                    field.Name,
                                    item.Name,
                                    StringComparison.Ordinal))))
                        .Select(
                        (Func<DeclaredMemberCollector.DeclaredMethod, MemberDeclarationSyntax>)(
                            item => StubMethod(
                                item,
                                item.IsStatic ? SyntaxKind.StaticKeyword : null))),
                    .. inner
                        .GetValueOrDefault(FullName(external), [])
                        .Select((Func<DeclaredMemberCollector.ExternalType, MemberDeclarationSyntax>)(
                            item => Build(item)))
                ]);

        return
        [
            .. externals
                .Where(item => !outer.Contains(item.Namespace))
                .Select(external => string.IsNullOrWhiteSpace(external.Namespace)
                    ? (MemberDeclarationSyntax)Build(external)
                    : SyntaxFactory
                        .NamespaceDeclaration(SyntaxFactory.ParseName(
                            CSharpNames.TypeName(external.Namespace)))
                        .AddMembers(Build(external)))
        ];
    }

    /// <summary>
    /// 这个文件里真实存在的命名空间与类型全名。省略前缀之前要拿它核对：省掉之后剩下的名字
    /// 得仍然指向同一个东西，而在单方法导出文件里，除了宿主类型就只有桩，能数得清。
    /// </summary>
    private static readonly HashSet<string> s_systemAmbiguousSimpleNames = new(StringComparer.Ordinal)
    {
        "Object", "Type", "String", "Void", "Array", "Delegate", "Enum", "ValueType",
        "Exception", "Attribute", "Math", "Random", "Action", "Func", "Nullable"
    };

    private static (List<string> Types, List<string> Namespaces) DeclaredNames(
        StructuredMethod method,
        ImmutableArray<DeclaredMemberCollector.ExternalType> externals)
    {
        var types = new List<string>();
        var namespaces = new List<string>();
        var seenTypes = new HashSet<string>(StringComparer.Ordinal);
        void Add(string? enclosingNamespace, string typeName)
        {
            var space = enclosingNamespace ?? string.Empty;
            for (var value = space; value.Length > 0;)
            {
                namespaces.Add(value);
                var dot = value.LastIndexOf('.');
                value = dot < 0 ? string.Empty : value[..dot];
            }

            var full = space.Length == 0 ? typeName : $"{space}.{typeName}";
            if (seenTypes.Add(full))
            {
                types.Add(full);
            }
        }

        var ownNamespace = method.Method.DeclaringType.Namespace ?? string.Empty;
        Add(ownNamespace, DeclaringTypeName(method));
        foreach (var external in externals)
        {
            Add(external.Namespace, external.Name);
        }

        if (ownNamespace.Length > 0)
        {
            void AddSameNamespaceKey(TypeKey key)
            {
                foreach (var arg in key.Arguments)
                {
                    AddSameNamespaceKey(arg);
                }

                if (!string.Equals(key.Namespace, ownNamespace, StringComparison.Ordinal)
                    || string.IsNullOrWhiteSpace(key.Name))
                {
                    return;
                }

                var raw = key.Name;
                var bracket = raw.IndexOfAny(['[', '*', '&']);
                if (bracket >= 0)
                {
                    raw = raw[..bracket];
                }

                var tick = raw.IndexOf('`');
                if (tick >= 0)
                {
                    raw = raw[..tick];
                }

                var angle = raw.IndexOf('<');
                if (angle >= 0)
                {
                    raw = raw[..angle];
                }

                if (raw.Length == 0 || s_systemAmbiguousSimpleNames.Contains(raw))
                {
                    return;
                }

                Add(ownNamespace, CSharpNames.TypeName(raw));
            }

            static void AddConstraintSameNamespace(TypeConstraint constraint, Action<TypeKey> add)
            {
                switch (constraint)
                {
                    case TypeConstraint.ManagedReference { Type: { } r }:
                        add(r);
                        break;
                    case TypeConstraint.ManagedValue { Type: var v }:
                        add(v);
                        break;
                    case TypeConstraint.ManagedByRef { Type: { } b }:
                        add(b);
                        break;
                    case TypeConstraint.Enum { Type: var e }:
                        add(e);
                        break;
                }
            }

            AddConstraintSameNamespace(method.ReturnType, AddSameNamespaceKey);
            foreach (var parameter in method.Parameters)
            {
                AddConstraintSameNamespace(parameter.Type, AddSameNamespaceKey);
            }
        }

        return (types, namespaces);
    }

    private static string FullName(DeclaredMemberCollector.ExternalType external) =>
        string.IsNullOrWhiteSpace(external.Namespace)
            ? external.Name
            : $"{external.Namespace}.{external.Name}";

    /// <summary>
    /// 方法体末尾那条空 <c>return;</c>：机器码里它是真实存在的返回指令，C# 里落到方法尾
    /// 本来就返回。源码不会这么写，删掉不改变行为。带值的 return 与不在末尾的 return 都留着。
    /// 最后一句是 <c>if (c) { work; return; }</c> 时，then 里那条 return 同样多余——if 后面
    /// 没有语句，掉下去也是返回。最后一句是 try（各个 catch、finally 之前的 try 块）或 using / lock 时同理：
    /// 落出它们也是到方法尾，finally / Dispose 照样执行（<c>catch { return; }</c>，g3 Tracker.SendFile、g1 GameQualityManager）。
    /// switch 节与循环体里的 return 不动：前者不能落空，后者是跳出循环。
    /// </summary>
    /// <param name="iterator">
    /// 迭代器体（另有 <c>yield return</c>）：末尾的 <c>yield break;</c> 同样多余——落到迭代器尾就是结束枚举。
    /// </param>
    internal static BlockSyntax TrimTrailingReturn(BlockSyntax body, bool iterator = false)
    {
        // 末尾的局部函数声明（放在块末）不挡落出的 return：先拿开，修剪完再接回去。
        var statements = body.Statements.ToList();
        var declarations = new List<StatementSyntax>();
        while (statements.Count > 0 && statements[^1] is LocalFunctionStatementSyntax)
        {
            declarations.Insert(0, statements[^1]);
            statements.RemoveAt(statements.Count - 1);
        }

        while (statements.Count > 0)
        {
            statements[^1] = TrimTailStatement(statements[^1], iterator);
            if (statements[^1] is not ReturnStatementSyntax { Expression: null }
                && !(iterator && statements[^1] is YieldStatementSyntax yielded && yielded.IsKind(SyntaxKind.YieldBreakStatement)))
            {
                break;
            }

            statements.RemoveAt(statements.Count - 1);
        }

        return body.WithStatements(SyntaxFactory.List(statements.Concat(declarations)));
    }

    private static StatementSyntax TrimTailStatement(StatementSyntax statement, bool iterator) =>
        statement switch
        {
            BlockSyntax block => TrimTrailingReturn(block, iterator),
            IfStatementSyntax { Else: null, Statement: BlockSyntax then } guarded =>
                guarded.WithStatement(TrimTrailingReturn(then, iterator)),
            IfStatementSyntax
            {
                Else.Statement: BlockSyntax otherwise,
                Statement: BlockSyntax then
            } branched =>
                branched
                    .WithStatement(TrimTrailingReturn(then, iterator))
                    .WithElse(branched.Else.WithStatement(TrimTrailingReturn(otherwise, iterator))),
            TryStatementSyntax guarded =>
                guarded
                    .WithBlock(TrimTrailingReturn(guarded.Block, iterator))
                    .WithCatches(SyntaxFactory.List(guarded.Catches.Select(handler => handler.WithBlock(TrimTrailingReturn(handler.Block, iterator))))),
            UsingStatementSyntax { Statement: BlockSyntax scoped } resource => resource.WithStatement(TrimTrailingReturn(scoped, iterator)),
            LockStatementSyntax { Statement: BlockSyntax locked } held => held.WithStatement(TrimTrailingReturn(locked, iterator)),
            _ => statement
        };

    /// <summary>体里（不算 lambda / 局部函数）有 <c>yield return</c>：去掉末尾的 yield break 之后仍是迭代器。</summary>
    internal static bool HasYieldReturn(BlockSyntax body) =>
        body.DescendantNodes(node => node is not AnonymousFunctionExpressionSyntax and not LocalFunctionStatementSyntax)
            .OfType<YieldStatementSyntax>()
            .Any(statement => statement.IsKind(SyntaxKind.YieldReturnStatement));

    /// <summary>
    /// 方法开头那一长串 <c>T x = default(T);</c>：控制流回退成 goto 时，每个局部都必须提前声明
    /// （C# 要求跨标签使用的变量在同一层作用域里，且能证明已赋值）。一个变量占一行，几十个就是
    /// 几十行开场噪声。它们全是纯声明，彼此无序可言，按类型并成几条即可。
    /// </summary>
    private static BlockSyntax GroupDeclarations(BlockSyntax body)
    {
        var prefix = body.Statements
            .TakeWhile(statement => statement is LocalDeclarationStatementSyntax declaration
                && declaration.Declaration.Variables.All(variable => IsZeroInitializer(variable.Initializer?.Value)))
            .Cast<LocalDeclarationStatementSyntax>()
            .ToArray();
        if (prefix.Length < 2)
        {
            return body;
        }

        var grouped = new List<StatementSyntax>();
        foreach (var group in prefix.GroupBy(
            declaration => declaration.Declaration.Type.IsVar
                ? $"__var__{declaration.SpanStart}_{declaration.Declaration.Variables.FirstOrDefault()?.Identifier.ValueText}"
                : declaration.Declaration.Type.ToString(),
            StringComparer.Ordinal))
        {
            if (group.First().Declaration.Type.IsVar)
            {
                grouped.AddRange(group);
                continue;
            }

            // default(T) 在声明里已经写了 T，写成 default；null / 0 / false 这些本身就短，原样留着。
            var variables = group
                .SelectMany(declaration => declaration.Declaration.Variables)
                .Select(variable => variable.Initializer?.Value is DefaultExpressionSyntax
                    ? variable.WithInitializer(
                        SyntaxFactory.EqualsValueClause(
                            SyntaxFactory.LiteralExpression(SyntaxKind.DefaultLiteralExpression)))
                    : variable);
            grouped.Add(SyntaxFactory.LocalDeclarationStatement(
                SyntaxFactory.VariableDeclaration(group.First().Declaration.Type)
                    .WithVariables(SyntaxFactory.SeparatedList(variables))));
        }

        return body.WithStatements(SyntaxFactory.List(
            grouped.Concat(body.Statements.Skip(prefix.Length))));
    }

    /// <summary>零值初值：<c>default(T)</c> / <c>default</c> / <c>null</c> / 数值零 / <c>false</c>。</summary>
    private static bool IsZeroInitializer(ExpressionSyntax? value) =>
        value switch
        {
            DefaultExpressionSyntax => true,
            LiteralExpressionSyntax literal => literal.Kind() switch
            {
                SyntaxKind.DefaultLiteralExpression or SyntaxKind.NullLiteralExpression or SyntaxKind.FalseLiteralExpression => true,
                SyntaxKind.NumericLiteralExpression => literal.Token.Value is { } number && Convert.ToDouble(number, System.Globalization.CultureInfo.InvariantCulture) == 0,
                _ => false
            },
            _ => false
        };

    /// <summary>
    /// 只发方法体。按类型发射时，签名由 metadata 的成员表定（那才是完整的），方法体接到那份
    /// 签名上；形参名跟着方法体走，否则体里引用的名字对不上声明。
    /// </summary>
    public static CSharpMethodBody EmitBody(
        StructuredMethod method,
        IEnumMemberNamer? enumMembers = null,
        IParameterDefaultLookup? parameterDefaults = null,
        IParameterNameLookup? parameterNames = null,
        TargetAbi? targetAbi = null,
        IInstanceFieldLookup? instanceFields = null,
        IGenericConstraintLookup? genericConstraints = null,
        ITrivialConstructorLookup? trivialConstructors = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var emitter = new CSharpEmitter(enumMembers, parameterDefaults, null, null, parameterNames, targetAbi);
        var ctx = emitter.CreateContext(
            enumMembers,
            parameterDefaults,
            parameterNames,
            targetAbi,
            instanceFields,
            genericConstraints,
            trivialConstructors);
        using var scope = EnterEmitContextScope(ctx);
        return EmitBodyCore(method, ctx);
    }

    private static CSharpMethodBody EmitBodyCore(
        StructuredMethod method,
        CSharpEmitContext ctx)
    {
        using var sharedTypeParamScope = EnterMethodTypeParameterScope(method, requireParameterDefaults: true, ctx.ParameterDefaults);
        method = HirLegalizer.Legalize(
            method,
            ctx.Enums,
            ctx.ParameterNames,
            ctx.TargetAbi,
            ctx.InstanceFields,
            ctx.Signatures,
            ctx.IsValueType ?? CSharpCoercion.IsValueType,
            BuildCtorParamMapper(method, ctx.TrivialConstructors),
            ctx.TargetAbiSpec);
        var localTypes = DeclaredMemberCollector.LocalTypes(method.Body, method.Locals);
        var hir = HirVerifier.LowerAndVerify(method, localTypes, ctx.Enums, ctx.GenericConstraints, ctx.TargetAbi);
        var names = new CSharpSymbolNames(
            method.Parameters,
            allowThis: !method.IsStatic,
            method.Body,
            CSharpLocalNaming.Suggest(
                method.Body,
                localTypes,
                ctx.ParameterNames));
        var statementEmitter = new CSharpStatementEmitter(
            names,
            BodyReturnType(method, ctx.Enums),
            localTypes,
            method.Method.DeclaringType,
            method.Method.Name,
            ctx.Enums,
            ctx.ParameterDefaults,
            ctx.GenericConstraints);
        var emitted = statementEmitter.EmitBlock(method.Body);
        ImmutableArray<string> parameters = [.. method.Parameters.Select(names.Parameter)];
        var result = Finish(emitted);
        if (InitializerPrologue(method) is not { } prologue)
        {
            return result;
        }

        // 构造器开头的字段初始化：另起发射器（那几句不碰局部，DeclaredLocals 从空开始），值按字段类型写好，
        // 剩下的体单独再发一遍。用不用由类型外壳按 metadata 决定。
        CSharpStatementEmitter Fresh() => new(
            names,
            BodyReturnType(method, ctx.Enums),
            localTypes,
            method.Method.DeclaringType,
            method.Method.Name,
            ctx.Enums,
            ctx.ParameterDefaults,
            ctx.GenericConstraints);
        var stores = Fresh().EmitBlock(method.Body with { Statements = [.. method.Body.Statements.Take(prologue.Count)] });
        if (stores.Statements.Count != prologue.Fields.Length)
        {
            return result;
        }

        var initializers = ImmutableArray.CreateBuilder<CSharpFieldInitializer>(prologue.Fields.Length);
        for (var index = 0; index < prologue.Fields.Length; index++)
        {
            if (stores.Statements[index] is not ExpressionStatementSyntax
                {
                    Expression: AssignmentExpressionSyntax { RawKind: (int)SyntaxKind.SimpleAssignmentExpression } assignment
                })
            {
                return result;
            }

            initializers.Add(new CSharpFieldInitializer(prologue.Fields[index].Key.Name, assignment.Right, prologue.Pure[index]));
        }

        var rest = Fresh().EmitBlock(method.Body with { Statements = [.. method.Body.Statements.Skip(prologue.Count)] });
        return result with
        {
            FieldInitializers = initializers.MoveToImmutable(),
            WithoutFieldInitializers = Finish(rest)
        };

        CSharpMethodBody Finish(BlockSyntax block)
        {
            var initializer = method.Method.Name == ".ctor" ? ConstructorChain(ref block) : null;
            var bodyReturn = BodyReturnType(method, ctx.Enums);
            var returnsNonVoid = method.Method.Name is not (".ctor" or ".cctor")
                && bodyReturn is not null and not TypeConstraint.Unknown
                && CSharpTypeRenderer.RenderName(bodyReturn) != "void";
            var body = CSharpReachability.Terminated(
                GroupDeclarations(TrimTrailingReturn(block, iterator: HasYieldReturn(block))),
                returnsNonVoid);
            var allowAsync = AsyncStateMachineFolding.IsFolded(method.Diagnostics)
                && !hir.Diagnostics.Any(d => d.Code == "HIR007");
            return new CSharpMethodBody(
                CSharpBodySugar.Apply(
                    body,
                    method,
                    parameters,
                    ctx.Signatures),
                parameters,
                initializer,
                allowAsync)
            {
                InstanceArguments = [.. PrintedGenericTypeKeys.Normalize(method.Method.DeclaringType).Arguments.Select(CSharpTypeRenderer.RenderName)],
                InstanceShared =
                [
                    .. PrintedGenericTypeKeys.Normalize(method.Method.DeclaringType).Arguments.Select(argument =>
                        argument is { Namespace: "System", Name: "Object" }
                        || argument.Name is FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
                ],
                HirDiagnostics = hir.Diagnostics
            };
        }
    }

    private sealed record Prologue(int Count, ImmutableArray<SemanticExpression.Field> Fields, ImmutableArray<bool> Pure);

    /// <summary>
    /// C# 把字段初始化器编进构造器开头、基类构造调用之前（ECMA-334 §15.11.3），静态的编进 <c>.cctor</c>。
    /// 这里找出那一段：从第一句起，一句一个本类字段（实例构造器经 this、静态构造器是静态字段），值不依赖 this、形参、局部；
    /// 实例构造器里紧跟着的必须是对基类构造的调用，或者体就到此为止（基类构造没有可见效果、整个被内联掉了）；
    /// 静态构造器整个体都得是这一段。同一字段只写一次。返回这一段的长度、字段，以及各值是不是字面量（没有副作用）。
    /// </summary>
    private static Prologue? InitializerPrologue(StructuredMethod method)
    {
        var instance = method.Method.Name == ".ctor" && !method.IsStatic;
        if (!instance && !(method.Method.Name == ".cctor" && method.IsStatic))
        {
            return null;
        }

        var statements = method.Body.Statements;
        var fields = ImmutableArray.CreateBuilder<SemanticExpression.Field>();
        var pure = ImmutableArray.CreateBuilder<bool>();
        var seen = new HashSet<string>(StringComparer.Ordinal);
        var index = 0;
        for (; index < statements.Length; index++)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Field field, Value: var value }
                }
                || !TypeKey.SameDefinition(field.Key.DeclaringType, method.Method.DeclaringType)
                || (instance
                    ? field.IsStatic || field.Receiver is not SemanticExpression.Parameter { Index: -1 }
                    : !field.IsStatic)
                || !IsInitializerValue(value)
                || !seen.Add(field.Key.Name))
            {
                break;
            }

            fields.Add(field);
            pure.Add(value is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" });
        }

        if (fields.Count == 0)
        {
            return null;
        }

        var rest = statements.Skip(index)
            .Where(statement => statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } })
            .ToArray();
        var ends = rest.Length == 0
            || instance
                && rest[0] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            Method: { Name: ".ctor" } constructor,
                            Receiver: SemanticExpression.Parameter { Index: -1 }
                        }
                    }
                }
                && !TypeKey.SameDefinition(constructor.DeclaringType, method.Method.DeclaringType);
        return ends ? new Prologue(index, fields.ToImmutable(), pure.ToImmutable()) : null;
    }

    /// <summary>
    /// 能写进字段初始化器的值：字面量、零值、静态字段及其上的字段读、静态调用、构造、数组、这些的运算。
    /// 碰到 this、形参、局部、lambda、未解析的 intrinsic 就不行（初始化器里没有它们，或没法原样写）。
    /// </summary>
    private static bool IsInitializerValue(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" } => true,
            SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsInitializerValue(receiver),
            SemanticExpression.Call call => (call.Receiver is null || IsInitializerValue(call.Receiver))
                && call.StructureReturn is null
                && call.Arguments.All(IsInitializerValue),
            SemanticExpression.NewObject created => created.Arguments.All(IsInitializerValue),
            SemanticExpression.NewArray array => IsInitializerValue(array.Length)
                && array.ExtraLengths.All(IsInitializerValue)
                && (array.Elements.IsDefault || array.Elements.All(IsInitializerValue)),
            SemanticExpression.Unary unary => IsInitializerValue(unary.Operand),
            SemanticExpression.Binary binary => IsInitializerValue(binary.Left) && IsInitializerValue(binary.Right),
            _ => false
        };

    /// <summary>
    /// 构造体顶层一句 this 上的基类 / 本类构造调用、实参里没有 this：那是 <c>: base(…)</c> / <c>: this(…)</c>，从体里摘下来。
    /// 它前面的语句是字段初始化（IL 里先于基类构造）：C# 写不出「先写字段再调基类」，这些写留在体里，只改了它们与基类构造的先后；
    /// 实参用到前面算出来的局部就提不上去。
    /// </summary>
    private static ConstructorInitializerSyntax? ConstructorChain(ref BlockSyntax body)
    {
        var first = body.Statements
            .OfType<ExpressionStatementSyntax>()
            .FirstOrDefault(statement => statement.Expression.GetAnnotations(CSharpExpressionEmitter.ConstructorChainAnnotation).Any());
        if (first is not { Expression: InvocationExpressionSyntax call }
            || call.GetAnnotations(CSharpExpressionEmitter.ConstructorChainAnnotation).FirstOrDefault()?.Data is not { } chain
            || call.ArgumentList.Arguments.Count < 2
            || call.ArgumentList.Arguments[1].Expression is not ThisExpressionSyntax)
        {
            return null;
        }

        var rest = call.ArgumentList.Arguments.Skip(2).ToList();
        if (rest.Any(argument => argument.DescendantNodesAndSelf().Any(node => node is ThisExpressionSyntax or BaseExpressionSyntax)))
        {
            return null;
        }

        var preStatements = body.Statements.TakeWhile(statement => statement != first).ToList();
        var postStatements = body.Statements.SkipWhile(statement => statement != first).Skip(1).ToList();
        var inlinedDecls = new HashSet<StatementSyntax>();

        // 构造器调用前为实参算出的单次使用局部临时量（例如 `PayDelegate d = app.TryPayCost; base(..., d);`）：
        // 若初值不引用 this/base、且该局部只用于构造器实参（不跨 base 存活、不按 ref/out 传出），将其内联进 `: base(...)` / `: this(...)` 并删去临时声明。
        for (var i = preStatements.Count - 1; i >= 0; i--)
        {
            if (preStatements[i] is not LocalDeclarationStatementSyntax
                {
                    Declaration:
                    {
                        Type: var declType,
                        Variables: [{ Identifier.ValueText: var localName, Initializer.Value: { } initExpr }]
                    }
                } decl
                || initExpr is IdentifierNameSyntax)
            {
                continue;
            }

            var restRefs = rest
                .SelectMany(arg => SimpleVariableReferences(arg))
                .Where(id => id.Identifier.ValueText == localName)
                .ToList();
            if (restRefs.Count == 0)
            {
                continue;
            }

            if (restRefs.Count != 1
                || initExpr.DescendantNodesAndSelf().Any(node => node is ThisExpressionSyntax or BaseExpressionSyntax)
                || restRefs[0].Parent is ArgumentSyntax { RefKindKeyword.RawKind: not 0 }
                || postStatements.Any(stmt => SimpleVariableReferences(stmt).Any(id => id.Identifier.ValueText == localName))
                || preStatements.Where((stmt, idx) => idx != i && !inlinedDecls.Contains(stmt))
                    .Any(stmt => SimpleVariableReferences(stmt).Any(id => id.Identifier.ValueText == localName)))
            {
                continue;
            }

            var targetArgIndex = -1;
            for (var argIndex = 0; argIndex < rest.Count; argIndex++)
            {
                if (rest[argIndex].DescendantNodesAndSelf().Contains(restRefs[0]))
                {
                    targetArgIndex = argIndex;
                    break;
                }
            }

            if (targetArgIndex < 0)
            {
                continue;
            }

            // 若初值可能有副作用（调用、对象创建、赋值、自增/自减等），内联到 `: base(...)` 的第 targetArgIndex 位时，
            // 绝不可越过前面任一有副作用的实参，或越过后面尚未内联的有副作用语句（防止 `var a = Next(); var b = Next(); base(b, a)` 调换调用顺序）。
            if (MayHaveSideEffects(initExpr))
            {
                var reorders = false;
                for (var prevArg = 0; prevArg < targetArgIndex; prevArg++)
                {
                    if (MayHaveSideEffects(rest[prevArg].Expression))
                    {
                        reorders = true;
                        break;
                    }
                }

                if (!reorders)
                {
                    for (var later = i + 1; later < preStatements.Count; later++)
                    {
                        if (!inlinedDecls.Contains(preStatements[later]) && StatementMayHaveSideEffects(preStatements[later]))
                        {
                            reorders = true;
                            break;
                        }
                    }
                }

                if (reorders)
                {
                    continue;
                }
            }

            var replacement = NeedsExplicitInitializerType(initExpr, declType) && !declType.IsVar
                ? SyntaxFactory.CastExpression(declType, ParenthesizeIfNeeded(initExpr))
                : ParenthesizeIfNeeded(initExpr);
            rest[targetArgIndex] = rest[targetArgIndex].ReplaceNode(restRefs[0], replacement);

            inlinedDecls.Add(decl);
        }

        var declared = preStatements
            .Where(statement => !inlinedDecls.Contains(statement))
            .SelectMany(statement =>
                statement.DescendantNodesAndSelf()
                    .SelectMany(node => node switch
                    {
                        VariableDeclaratorSyntax variable => [variable.Identifier.ValueText],
                        SingleVariableDesignationSyntax designation => [designation.Identifier.ValueText],
                        ForEachStatementSyntax foreachStmt => [foreachStmt.Identifier.ValueText],
                        _ => Array.Empty<string>()
                    }))
            .ToHashSet();
        if (rest.Any(argument => SimpleVariableReferences(argument).Any(name => declared.Contains(name.Identifier.ValueText))))
        {
            return null;
        }

        var remaining = body.Statements.Where(statement => statement != first && !inlinedDecls.Contains(statement));
        body = body.WithStatements(SyntaxFactory.List(remaining));
        return SyntaxFactory.ConstructorInitializer(
            chain == "this" ? SyntaxKind.ThisConstructorInitializer : SyntaxKind.BaseConstructorInitializer,
            SyntaxFactory.ArgumentList(SyntaxFactory.SeparatedList<ArgumentSyntax>(rest)));

        static IEnumerable<IdentifierNameSyntax> SimpleVariableReferences(SyntaxNode root) =>
            root.DescendantNodesAndSelf()
                .OfType<IdentifierNameSyntax>()
                .Where(id => !(id.Parent is MemberAccessExpressionSyntax access && ReferenceEquals(access.Name, id))
                    && !(id.Parent is NameColonSyntax nameColon && ReferenceEquals(nameColon.Name, id))
                    && !(id.Parent is QualifiedNameSyntax qualified && ReferenceEquals(qualified.Right, id)));

        static bool NeedsExplicitInitializerType(ExpressionSyntax expr, TypeSyntax declType)
        {
            if (expr is AnonymousFunctionExpressionSyntax
                or LiteralExpressionSyntax { RawKind: (int)SyntaxKind.NullLiteralExpression or (int)SyntaxKind.DefaultLiteralExpression })
            {
                return true;
            }

            if (declType.IsVar)
            {
                return false;
            }

            if (expr is CastExpressionSyntax existingCast
                && string.Equals(existingCast.Type.ToString(), declType.ToString(), StringComparison.Ordinal))
            {
                return false;
            }

            if (declType is PredefinedTypeSyntax predefined)
            {
                var kind = predefined.Keyword.Kind();
                if (kind is SyntaxKind.IntKeyword or SyntaxKind.BoolKeyword or SyntaxKind.StringKeyword or SyntaxKind.ObjectKeyword)
                {
                    return false;
                }

                if (kind is not (SyntaxKind.SByteKeyword or SyntaxKind.ByteKeyword
                    or SyntaxKind.ShortKeyword or SyntaxKind.UShortKeyword
                    or SyntaxKind.UIntKeyword or SyntaxKind.LongKeyword or SyntaxKind.ULongKeyword
                    or SyntaxKind.FloatKeyword or SyntaxKind.DoubleKeyword or SyntaxKind.DecimalKeyword
                    or SyntaxKind.CharKeyword))
                {
                    return false;
                }

                if (expr is LiteralExpressionSyntax literal)
                {
                    var alreadyExact = (kind, literal.Token.Value) switch
                    {
                        (SyntaxKind.UIntKeyword, uint) => true,
                        (SyntaxKind.LongKeyword, long) => true,
                        (SyntaxKind.ULongKeyword, ulong) => true,
                        (SyntaxKind.FloatKeyword, float) => true,
                        (SyntaxKind.DoubleKeyword, double) => true,
                        (SyntaxKind.DecimalKeyword, decimal) => true,
                        (SyntaxKind.CharKeyword, char) => true,
                        _ => false
                    };
                    return !alreadyExact;
                }

                return expr is PrefixUnaryExpressionSyntax { Operand: LiteralExpressionSyntax } or CastExpressionSyntax;
            }

            if (declType is NameSyntax)
            {
                return expr is LiteralExpressionSyntax { RawKind: (int)SyntaxKind.NumericLiteralExpression }
                    or PrefixUnaryExpressionSyntax { Operand: LiteralExpressionSyntax { RawKind: (int)SyntaxKind.NumericLiteralExpression } };
            }

            return false;
        }

        static bool StatementMayHaveSideEffects(StatementSyntax statement) =>
            statement switch
            {
                LocalDeclarationStatementSyntax local => local.Declaration.Variables.Any(v =>
                    v.Initializer is { Value: var value } && MayHaveSideEffects(value)),
                ExpressionStatementSyntax expr => MayHaveSideEffects(expr.Expression),
                _ => true
            };

        static bool MayHaveSideEffects(ExpressionSyntax expr) =>
            expr.DescendantNodesAndSelf(node => node is not AnonymousFunctionExpressionSyntax).Any(node => node switch
            {
                InvocationExpressionSyntax => true,
                ObjectCreationExpressionSyntax => true,
                ImplicitObjectCreationExpressionSyntax => true,
                AssignmentExpressionSyntax => true,
                AwaitExpressionSyntax => true,
                ThrowExpressionSyntax => true,
                PostfixUnaryExpressionSyntax => true,
                PrefixUnaryExpressionSyntax prefix when prefix.Kind() is SyntaxKind.PreIncrementExpression or SyntaxKind.PreDecrementExpression => true,
                _ => false
            });

        static ExpressionSyntax ParenthesizeIfNeeded(ExpressionSyntax expr) =>
            expr is IdentifierNameSyntax
                or LiteralExpressionSyntax
                or MemberAccessExpressionSyntax
                or InvocationExpressionSyntax
                or ElementAccessExpressionSyntax
                or ObjectCreationExpressionSyntax
                or CastExpressionSyntax
                or ParenthesizedExpressionSyntax
                ? expr
                : SyntaxFactory.ParenthesizedExpression(expr);
    }

    /// <summary>
    /// <c>return e</c> 汇合的目标类型。async 方法（方法体自己含 await，不算嵌套的 lambda）返回的是任务类型：C# 规范里
    /// 带值的 return 汇合到任务类型的结果类型 T（<c>Task&lt;T&gt;</c> / <c>ValueTask&lt;T&gt;</c> / 任务型类型的唯一类型实参），
    /// 不是声明的 <c>Task&lt;T&gt;</c> 本身——按后者汇合会凭空写出 <c>(Task&lt;T&gt;)(object)e</c>。基元结果按数值规则汇合；
    /// 其余结果类型不知道是值类型还是引用类型，不强转，由值自己的类型决定。
    /// </summary>
    internal static TypeConstraint? BodyReturnType(StructuredMethod method, IEnumMemberNamer? enumMembers = null)
    {
        // 折回的 async 方法即使一次 await 都没有，return 的也是任务结果。
        if (!AwaitsInBody(method.Body) && !AsyncStateMachineFolding.IsFolded(method.Diagnostics))
        {
            return method.ReturnType;
        }

        return UnwrapTaskReturnType(method.ReturnType, enumMembers);
    }

    internal static TypeConstraint? BodyReturnType(SemanticExpression.Lambda lambda, IEnumMemberNamer? enumMembers = null)
    {
        if (lambda.Graph is not { } graph)
        {
            return null;
        }

        var isAsync = AsyncStateMachineFolding.IsFolded(graph.Diagnostics.Items)
            || (lambda.StructuredBody is { } structured && AwaitsInBody(structured));
        return isAsync ? UnwrapTaskReturnType(graph.ReturnType, enumMembers) : graph.ReturnType;
    }

    internal static TypeConstraint? UnwrapTaskReturnType(TypeConstraint returnType, IEnumMemberNamer? enumMembers = null) =>
        AsyncStateMachineFolding.IsAsyncIteratorReturn(returnType)
            ? null
            : returnType switch
            {
                TypeConstraint.ManagedReference { Type.Arguments: [var result] } task => TaskResultTarget(result, task.Evidence, enumMembers),
                TypeConstraint.ManagedValue { Type.Arguments: [var result] } task => TaskResultTarget(result, task.Evidence, enumMembers),
                _ => null
            };

    internal static TypeConstraint? TaskResultTarget(TypeKey result, EvidenceSet evidence, IEnumMemberNamer? enumMembers = null)
    {
        switch (result.FullName)
        {
            case "System.Boolean": return new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
            case "System.Byte": return new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
            case "System.SByte": return new TypeConstraint.Integer(8, Signedness.Signed, evidence);
            case "System.Char": return new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true);
            case "System.UInt16": return new TypeConstraint.Integer(16, Signedness.Unsigned, evidence);
            case "System.Int16": return new TypeConstraint.Integer(16, Signedness.Signed, evidence);
            case "System.UInt32": return new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
            case "System.Int32": return new TypeConstraint.Integer(32, Signedness.Signed, evidence);
            case "System.UInt64": return new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
            case "System.Int64": return new TypeConstraint.Integer(64, Signedness.Signed, evidence);
            case "System.Single": return new TypeConstraint.Float(32, evidence);
            case "System.Double": return new TypeConstraint.Float(64, evidence);
            case "System.String":
            case "System.Object":
                return new TypeConstraint.ManagedReference(result, evidence);
        }

        if (CSharpCoercion.IsEnumType?.Invoke(result) == true || enumMembers?.IsEnum(result) == true)
        {
            var (width, signed) = enumMembers?.Underlying(result) ?? (32, true);
            return new TypeConstraint.Enum(
                result,
                new TypeConstraint.Integer(width, signed ? Signedness.Signed : Signedness.Unsigned, evidence),
                evidence);
        }

        if (CSharpCoercion.IsUnboundTypeParameter(result) || ManagedArrayType.IsArray(result))
        {
            return new TypeConstraint.ManagedReference(result, evidence);
        }

        return CSharpCoercion.IsValueType?.Invoke(result) switch
        {
            true => new TypeConstraint.ManagedValue(result, evidence),
            false => new TypeConstraint.ManagedReference(result, evidence),
            null => null
        };
    }

    /// <summary>方法体自己有没有 await：lambda / 局部函数体里的 await 只让那个 lambda 变 async。</summary>
    private static bool AwaitsInBody(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => SemanticExpressionWalk.Roots(semantic.Statement).Any(AwaitsOutsideLambdas),
            StructuredStatement.Block block => block.Statements.Any(AwaitsInBody),
            StructuredStatement.If conditional => AwaitsOutsideLambdas(conditional.Condition)
                || AwaitsInBody(conditional.Then)
                || conditional.Else is { } otherwise && AwaitsInBody(otherwise),
            StructuredStatement.While loop => AwaitsOutsideLambdas(loop.Condition) || AwaitsInBody(loop.Body),
            StructuredStatement.DoWhile loop => AwaitsInBody(loop.Body) || AwaitsOutsideLambdas(loop.Condition),
            StructuredStatement.For loop => SemanticExpressionWalk.Roots(loop.Initializer).Any(AwaitsOutsideLambdas)
                || AwaitsOutsideLambdas(loop.Condition)
                || SemanticExpressionWalk.Roots(loop.Iterator).Any(AwaitsOutsideLambdas)
                || AwaitsInBody(loop.Body),
            StructuredStatement.ForEach loop => AwaitsOutsideLambdas(loop.Collection) || AwaitsInBody(loop.Body),
            StructuredStatement.Using scoped => AwaitsOutsideLambdas(scoped.Initializer) || AwaitsInBody(scoped.Body),
            StructuredStatement.Switch selection => AwaitsOutsideLambdas(selection.Selector)
                || selection.Cases.Any(entry => AwaitsInBody(entry.Body))
                || AwaitsInBody(selection.Default),
            StructuredStatement.Try guarded =>
                AwaitsInBody(guarded.Body)
                || guarded.AllCatches().Any(c => AwaitsInBody(c.Body))
                || (guarded.EffectiveFinally is { } fin && AwaitsInBody(fin)),
            _ => false
        };

    private static bool AwaitsOutsideLambdas(SemanticExpression? expression) =>
        expression switch
        {
            null or SemanticExpression.Lambda => false,
            SemanticExpression.Await => true,
            _ => SemanticExpressionWalk.Children(expression).Any(AwaitsOutsideLambdas)
        };

    public CSharpEmission Emit(StructuredMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var ctx = CreateContext(
            _enums,
            _parameterDefaults,
            _parameterNames,
            _targetAbi,
            null,
            null,
            null);
        using var scope = EnterEmitContextScope(ctx);
        return EmitCore(method, ctx);
    }

    private CSharpEmission EmitCore(StructuredMethod method, CSharpEmitContext ctx)
    {
        using var sharedTypeParamScope = EnterMethodTypeParameterScope(method, requireParameterDefaults: true, ctx.ParameterDefaults);
        var recovered = ctx.InstanceFields is FactDbSemanticAdapters factsDb
            ? RuntimeDelegateDeclaration.Recover(method, factsDb) : null;
        method = HirLegalizer.Legalize(
            method,
            ctx.Enums,
            ctx.ParameterNames,
            ctx.TargetAbi,
            ctx.InstanceFields,
            ctx.Signatures,
            ctx.IsValueType ?? CSharpCoercion.IsValueType,
            BuildCtorParamMapper(method, ctx.TrivialConstructors),
            ctx.TargetAbiSpec);
        var localTypes = DeclaredMemberCollector.LocalTypes(method.Body, method.Locals);
        var hir = HirVerifier.LowerAndVerify(method, localTypes, ctx.Enums, ctx.GenericConstraints, ctx.TargetAbi);
        var names = new CSharpSymbolNames(
            PropertyAccessorParameters(method),
            allowThis: !method.IsStatic,
            method.Body,
            CSharpLocalNaming.Suggest(method.Body, localTypes, ctx.ParameterNames));
        var statementEmitter = new CSharpStatementEmitter(
            names,
            BodyReturnType(method, ctx.Enums),
            localTypes,
            method.Method.DeclaringType,
            method.Method.Name,
            ctx.Enums,
            ctx.ParameterDefaults,
            ctx.GenericConstraints);
        var emitted = statementEmitter.EmitBlock(method.Body);
        var body = CSharpReachability.Terminated(GroupDeclarations(
            TrimTrailingReturn(emitted, iterator: HasYieldReturn(emitted))));
        // this. 由下面整份类型的 Shorten 一并处理（形参、泛型形参都在那棵树上）。
        var parameterNames = method.Parameters.Select(names.Parameter).ToArray();
        body = CSharpTypeArgumentElision.Elide(
            body,
            parameterNames,
            CSharpBodySugar.ConcreteParameterTypes(method, parameterNames));
        body = CSharpLiteralSuffix.PlainUnderNumericCasts(body);
        var compilerEmbeddedAttribute = IsCompilerEmbeddedAttribute(method);
        var allowAsync = AsyncStateMachineFolding.IsFolded(method.Diagnostics)
            && !hir.Diagnostics.Any(d => d.Code == "HIR007");
        var member = CreateMember(
            method,
            body,
            names,
            compilerEmbeddedAttribute,
            allowAsync);
        var type = SyntaxFactory.ClassDeclaration(
                DeclaringTypeName(method))
            .AddMembers([
                .. DeclaredMembers(method),
                member
            ]);
        type = compilerEmbeddedAttribute
            ? type
                .AddModifiers(
                    SyntaxFactory.Token(SyntaxKind.InternalKeyword),
                    SyntaxFactory.Token(SyntaxKind.SealedKeyword))
                .WithBaseList(SyntaxFactory.BaseList(
                    SyntaxFactory.SingletonSeparatedList<BaseTypeSyntax>(
                        SyntaxFactory.SimpleBaseType(
                            SyntaxFactory.ParseTypeName(
                                "global::System.Attribute")))))
            : type.AddModifiers(
                SyntaxFactory.Token(SyntaxKind.PublicKeyword),
                SyntaxFactory.Token(SyntaxKind.PartialKeyword));
        var typeArity = DeclaringTypeArity(method);
        if (typeArity > 0)
        {
            type = type.WithTypeParameterList(
                TypeParameters(typeArity, "T"));
        }

        var externals = Array.Empty<MemberDeclarationSyntax>();
        var declared = DeclaredNames(method, []);
        type = CSharpNameShortener.Shorten(
            type,
            method.Method.DeclaringType.Namespace ?? string.Empty,
            declared.Types,
            declared.Namespaces,
            DeclaringTypeName(method),
            ctx.Signatures is not null
                ? memberName => ctx.Signatures.HasInstanceMember(method.Method.DeclaringType, memberName) == true
                : null);
        type = CSharpUnsafeContexts.Mark(type);
        MemberDeclarationSyntax memberType = recovered?.Root is { } recoveredRoot
            ? CSharpUnsafeContexts.Mark(recoveredRoot)
            : type;
        MemberDeclarationSyntax rootMember = memberType;
        var ownNamespace = recovered?.Namespace ?? method.Method.DeclaringType.Namespace ?? string.Empty;
        if (!string.IsNullOrWhiteSpace(ownNamespace))
        {
            var name = SyntaxFactory.ParseName(
                CSharpNames.TypeName(ownNamespace));
            rootMember = externals.Length == 0
                ? SyntaxFactory.FileScopedNamespaceDeclaration(name).AddMembers(memberType)
                : SyntaxFactory.NamespaceDeclaration(name).AddMembers(memberType);
        }

        // 从普通入口不可达的块几乎都是 LSDA 落地点。归约跑在「含异常边可达」的集合上，
        // 归约成功就意味着这些块全都表达进了 try/catch，没有一个丢在外面；被排除的只有
        // 正常和异常两条路都到不了的死块，那不是代码。goto 与 dispatcher 形态同理，
        // 布局会把可达的块全部补上。
        //
        // 所以这条「不完整」只在归约器明说还有可达块没消费时才有意义。照着
        // STR_CFG_UNREACHABLE 的条数报，会把每一份带 try 的方法都标成不完整，
        // 反而让人以为 catch 逻辑丢了。
        var dropped = UnreachableBlockCensus.Of(method).DroppedLanding;
        var header = dropped == 0
            ? $"// 反编译方法：{method.Method}；控制流：{method.Fallback}"
            : $"// 反编译方法：{method.Method}；控制流：{method.Fallback}\n"
                + $"// ⚠ 不完整：{dropped} 个基本块从普通入口不可达，未纳入输出"
                + "（通常是异常落地点，需要 LSDA 事实补边）。";
        var unit = SyntaxFactory.CompilationUnit()
            .AddUsings(SyntaxFactory.UsingDirective(SyntaxFactory.IdentifierName("System")))
            .AddMembers([rootMember, .. externals])
            .WithLeadingTrivia(
                SyntaxFactory.Comment(header),
                SyntaxFactory.CarriageReturnLineFeed);
        if (usings is not null)
        {
            unit = usings.Apply(unit, ownNamespace)
                .WithLeadingTrivia(unit.GetLeadingTrivia());
        }
        var source = CSharpRawByteArrays.Expand(
            CSharpRankSpacing.Tighten(CSharpInitializerSpacing.Collapse(unit.NormalizeWhitespace(eol: "\n")).ToFullString()) + "\n");
        var syntaxIssues = CSharpSyntaxAudit.Analyze(source);

        var evidence = EvidenceWalker.Collect(method.Body);
        var facts = JsonSerializer.Serialize(
            new
            {
                schema = "il2cpp-decompiler-facts/1",
                method = method.Method.ToString(),
                controlFlow = method.Fallback.ToString(),
                edgeCoverage = method.EdgeCoverage,
                runtimeDelegate = recovered?.Proof,
                evidence
            },
            JsonOptions);
        var diagnostics = JsonSerializer.Serialize(
            new
            {
                schema = "il2cpp-decompiler-diagnostics/1",
                method = method.Method.ToString(),
                items = method.Diagnostics,
                hir = hir.Diagnostics,
                syntax = syntaxIssues
            },
            JsonOptions);
        return new CSharpEmission(
            source,
            IntrinsicSupportSource.Source,
            facts + "\n",
            diagnostics + "\n");
    }

    private static MemberDeclarationSyntax CreateMember(
        StructuredMethod method,
        BlockSyntax body,
        CSharpSymbolNames names,
        bool compilerEmbeddedAttribute,
        bool allowAsync)
    {
        var modifiers = new List<SyntaxToken>();
        var name = method.Method.Name;
        if (name == ".cctor")
        {
            return SyntaxFactory.ConstructorDeclaration(
                    DeclaringTypeName(method))
                .AddModifiers(SyntaxFactory.Token(SyntaxKind.StaticKeyword))
                .WithBody(body);
        }

        modifiers.Add(SyntaxFactory.Token(
            compilerEmbeddedAttribute
                ? SyntaxKind.InternalKeyword
                : SyntaxKind.PublicKeyword));
        if (method.IsStatic)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.StaticKeyword));
        }

        var arity = CSharpNames.OpenGenericArity(method.Method);
        var typeArity = DeclaringTypeArity(method);
        var typeHasGenerics = typeArity > 0;
        var methodTypeParamPrefix = typeHasGenerics ? "TM" : "T";
        IDisposable? memberTypeParamScope = null;
        if (arity > 0)
        {
            var typeParamNames = Enumerable.Range(0, typeArity)
                .Select(index => index == 0 ? "T" : $"T{index}")
                .ToArray();
            var methodParamNames = Enumerable.Range(0, arity)
                .Select(index => index == 0 ? methodTypeParamPrefix : $"{methodTypeParamPrefix}{index}")
                .ToArray();
            var inScope = new HashSet<string>(typeParamNames, StringComparer.Ordinal);
            inScope.UnionWith(methodParamNames);
            var positional = typeHasGenerics
                && PrintedGenericTypeKeys.Normalize(method.Method.DeclaringType).Arguments
                    .Any(arg => arg.Name is FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName)
                ? [.. typeParamNames, .. methodParamNames]
                : methodParamNames;
            memberTypeParamScope = CSharpTypeRenderer.EnterSharedTypeParameterScope(
                positional,
                inScope,
                fallbackName: "object",
                noTypeParametersInScope: false);
        }

        ParameterListSyntax parameters;
        TypeSyntax returnType;
        try
        {
            parameters = SyntaxFactory.ParameterList(
                SyntaxFactory.SeparatedList(
                    method.Parameters.Select(parameter => DeclareParameter(parameter, names))));
            if (name == ".ctor")
            {
                return SyntaxFactory.ConstructorDeclaration(
                        DeclaringTypeName(method))
                    .WithModifiers(SyntaxFactory.TokenList(modifiers))
                    .WithParameterList(parameters)
                    .WithBody(body);
            }

            // 反编译的这个方法自己就是运算符时，按运算符发。写成 `public static Vector3 op_Addition`
            // 既不像源码，也接不住别处已经写成 `a + b` 的调用点。
            if (CSharpOperators.Classify(
                    method.Method,
                    method.Parameters.Length,
                    hasReceiver: !method.IsStatic,
                    [.. method.Parameters.Select(parameter => parameter.Type)],
                    method.ReturnType) is { } sugar)
            {
                return OwnOperator(method, sugar, body, parameters, modifiers);
            }

            if (CSharpNames.PropertyOf(method.Method.Name, method.Parameters.Length) is { } property)
            {
                return OwnProperty(method, property, body, modifiers);
            }

            returnType = arity == 1 && IsObjectLike(method.ReturnType)
                ? SyntaxFactory.IdentifierName(methodTypeParamPrefix)
                : RenderMethodReturnType(method.ReturnType);
        }
        finally
        {
            memberTypeParamScope?.Dispose();
        }

        var identifier = CSharpNames.MethodIdentifier(method.Method.Name, "UnknownMethod");
        if (allowAsync)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.AsyncKeyword));
        }

        var declaration = SyntaxFactory.MethodDeclaration(
                returnType,
                identifier)
            .WithModifiers(SyntaxFactory.TokenList(modifiers))
            .WithParameterList(parameters)
            .WithBody(body);
        return arity <= 0
            ? declaration
            : declaration.WithTypeParameterList(MethodTypeParameters(arity, methodTypeParamPrefix));
    }

    /// <summary>
    /// 把正在反编译的运算符发成 <c>public static R operator +(...)</c>。转换运算符统一发成
    /// <c>explicit</c>：调用点写的是显式转换，隐式声明能接住显式写法，反之不成立。
    /// </summary>
    private static MemberDeclarationSyntax OwnOperator(
        StructuredMethod method,
        CSharpOperators.Operator sugar,
        BlockSyntax body,
        ParameterListSyntax parameters,
        List<SyntaxToken> modifiers)
    {
        var tokens = SyntaxFactory.TokenList(
            modifiers.Any(token => token.IsKind(SyntaxKind.StaticKeyword))
                ? modifiers
                : [.. modifiers, SyntaxFactory.Token(SyntaxKind.StaticKeyword)]);
        var operatorParameters = SyntaxFactory.ParameterList(
            SyntaxFactory.SeparatedList(
                parameters.Parameters.Select(param =>
                    param.WithModifiers(SyntaxFactory.TokenList(
                        param.Modifiers.Where(m => !m.IsKind(SyntaxKind.RefKeyword) && !m.IsKind(SyntaxKind.OutKeyword)))))));
        return sugar.Kind == CSharpOperators.Kind.Conversion
            ? SyntaxFactory
                .ConversionOperatorDeclaration(
                    SyntaxFactory.Token(SyntaxKind.ExplicitKeyword),
                    CSharpTypeRenderer.Render(method.ReturnType))
                .WithModifiers(tokens)
                .WithParameterList(operatorParameters)
                .WithBody(body)
            : SyntaxFactory
                .OperatorDeclaration(
                    CSharpTypeRenderer.Render(method.ReturnType),
                    SyntaxFactory.Token(
                        SyntaxFactory.TriviaList(),
                        SyntaxFactory.ParseToken(sugar.Token).Kind(),
                        SyntaxFactory.TriviaList()))
                .WithModifiers(tokens)
                .WithParameterList(operatorParameters)
                .WithBody(body);
    }

    /// <summary>
    /// 正在反编译的方法自己就是属性访问器时，按属性发。<c>get_IsReceivingInput()</c>
    /// 不是源码写法，C# 里这个名字已经被属性 <c>IsReceivingInput</c> 占了。
    /// </summary>
    private static MemberDeclarationSyntax OwnProperty(
        StructuredMethod method,
        string propertyName,
        BlockSyntax body,
        List<SyntaxToken> modifiers)
    {
        var isGetter = method.Method.Name.StartsWith("get_", StringComparison.Ordinal);
        var propertyType = isGetter
            ? method.ReturnType
            : method.Parameters.Length > 0
                ? method.Parameters[0].Type
                : method.ReturnType;
        var accessor = SyntaxFactory
            .AccessorDeclaration(
                isGetter
                    ? SyntaxKind.GetAccessorDeclaration
                    : SyntaxKind.SetAccessorDeclaration)
            .WithBody(body);
        return SyntaxFactory
            .PropertyDeclaration(
                isGetter ? RenderMethodReturnType(propertyType) : CSharpTypeRenderer.Render(propertyType),
                propertyName)
            .WithModifiers(SyntaxFactory.TokenList(modifiers))
            .WithAccessorList(SyntaxFactory.AccessorList(
                SyntaxFactory.SingletonList(accessor)));
    }

    private static TypeSyntax RenderMethodReturnType(TypeConstraint returnType)
    {
        var rendered = CSharpTypeRenderer.RenderReturn(returnType);
        if (returnType is TypeConstraint.ManagedByRef { Direction: ByRefDirection.In }
            && rendered is RefTypeSyntax refType
            && refType.ReadOnlyKeyword.IsKind(SyntaxKind.None))
        {
            return refType.WithReadOnlyKeyword(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword));
        }

        return rendered;
    }

    /// <summary>
    /// 属性赋值器的隐式形参在 C# 里必须叫 <c>value</c>。
    /// </summary>
    private static IEnumerable<SemanticExpression.Parameter> PropertyAccessorParameters(
        StructuredMethod method) =>
        method.Method.Name.StartsWith("set_", StringComparison.Ordinal)
        && CSharpNames.PropertyOf(method.Method.Name, method.Parameters.Length) is not null
            ? method.Parameters.Select(parameter => parameter with { Name = "value" })
            : method.Parameters;

    /// <summary>
    /// 形参若是 byref，写成 <c>out T</c> / <c>ref T</c>。C# 视图里这个槽是值，
    /// 签名上的方向来自 metadata 的 PARAM_OUT / PARAM_IN，不能丢。
    /// </summary>
    private static ParameterSyntax DeclareParameter(
        SemanticExpression.Parameter parameter,
        CSharpSymbolNames names)
    {
        if (parameter.Type is TypeConstraint.ManagedByRef byRef)
        {
            return SyntaxFactory
                .Parameter(SyntaxFactory.Identifier(names.Parameter(parameter)))
                .WithType(CSharpTypeRenderer.RenderByRefElement(byRef))
                .AddModifiers(SyntaxFactory.Token(ByRefKeyword(byRef.Direction)));
        }

        return SyntaxFactory
            .Parameter(SyntaxFactory.Identifier(names.Parameter(parameter)))
            .WithType(CSharpTypeRenderer.RenderStorage(parameter.Type));
    }

    private static SyntaxKind ByRefKeyword(ByRefDirection direction) =>
        direction switch
        {
            ByRefDirection.Out => SyntaxKind.OutKeyword,
            ByRefDirection.In => SyntaxKind.InKeyword,
            _ => SyntaxKind.RefKeyword
        };

    private static string DeclaringTypeName(StructuredMethod method)
    {
        var name = CSharpNames.StripSharedGenericSuffix(method.Method.DeclaringType.Name)
            ?? method.Method.DeclaringType.Name;
        var tick = name.IndexOf('`');
        return CSharpNames.Identifier(
            tick < 0 ? name : name[..tick],
            "UnknownType");
    }

    private static int DeclaringTypeArity(StructuredMethod method) =>
        CSharpNames.OpenGenericArity(method.Method.DeclaringType);

    private static int EffectiveMethodGenericArity(MethodKey method) =>
        Math.Max(
            Math.Max(method.GenericArity, method.Arguments.Length),
            CSharpTypeRenderer.ParsePrintedMethodArguments(method.Name, method.DeclaringType.Assembly).Length);

    private static bool IsCompilerEmbeddedAttribute(StructuredMethod method) =>
        string.Equals(
            method.Method.DeclaringType.Namespace,
            "Microsoft.CodeAnalysis",
            StringComparison.Ordinal)
        && string.Equals(
            method.Method.DeclaringType.Name,
            "EmbeddedAttribute",
            StringComparison.Ordinal)
        && DeclaringTypeArity(method) == 0;

    /// <summary>类型的类型形参按位置起名：第 0 个 T、第 k 个 Tk（与语义层给共享实参的占位同名，体里写的就是它们）。</summary>
    private static TypeParameterListSyntax TypeParameters(int count, string prefix) =>
        SyntaxFactory.TypeParameterList(
            SyntaxFactory.SeparatedList(
                Enumerable.Range(0, count)
                    .Select(index =>
                        SyntaxFactory.TypeParameter(
                            index == 0 && prefix == "T" ? "T" : $"{prefix}{index}"))));

    private static TypeParameterListSyntax MethodTypeParameters(int count, string prefix = "T") =>
        SyntaxFactory.TypeParameterList(
            SyntaxFactory.SeparatedList(
                Enumerable.Range(0, count)
                    .Select(index =>
                        SyntaxFactory.TypeParameter(index == 0 ? prefix : $"{prefix}{index}"))));

    private static bool IsObjectLike(TypeConstraint type) =>
        CSharpTypeRenderer.RenderName(type) == "object";
}
