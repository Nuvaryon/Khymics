using System.Collections.Immutable;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Semantics;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 反编译出的方法体，连同它给形参起的名字——外壳的签名要照这些名字写。
/// <paramref name="IsAsync"/>：体是从 async 状态机折回来的，没有 await 也要声明成 async。
/// </summary>
public sealed record CSharpMethodBody(
    BlockSyntax Body,
    ImmutableArray<string> ParameterNames,
    ConstructorInitializerSyntax? Initializer = null,
    bool IsAsync = false)
{
    /// <summary>构造器开头那段字段初始化（按出现顺序）。类型外壳按 metadata 决定是否写回字段声明。</summary>
    public ImmutableArray<CSharpFieldInitializer> FieldInitializers { get; init; } = [];

    /// <summary>去掉 <see cref="FieldInitializers"/> 之后的构造器体（写回字段声明时用它）。</summary>
    public CSharpMethodBody? WithoutFieldInitializers { get; init; }

    /// <summary>体是按泛型类型的哪个实例分析的：类型实参的写法（<c>uint, object, ulong</c>）。非泛型为空。</summary>
    public ImmutableArray<string> InstanceArguments { get; init; } = [];

    /// <summary>
    /// <see cref="InstanceArguments"/> 的哪几位是共享的占位（按引用类型共享的 <c>object</c>、完全共享的占位类型）：这一位说的是「代码是共用的」，
    /// 不是那个形参的类型。每一位都是占位时这份体就是泛型定义本身，体里的类型已经按定义自己的形参写了。
    /// </summary>
    public ImmutableArray<bool> InstanceShared { get; init; } = [];
}

/// <summary>字段初始化器：字段名、按字段类型写好的值、值是不是字面量（没有副作用，先后无关）。</summary>
public sealed record CSharpFieldInitializer(string Field, ExpressionSyntax Value, bool Pure);

/// <summary>
/// 按类型发射一份完整的 C#：类型声明 + metadata 里声明的每一个成员。
///
/// 这与"按方法发射"是两件事。一个方法反编译不出来，不等于它可以从类型里消失——那样产出的
/// <c>.cs</c> 看着像源码，其实少了一半成员，读的人无从知道少了什么。所以成员表由 metadata 定，
/// 方法体能反编译就填反编译的结果，不能就留一句 <c>throw new NotImplementedException()</c>，
/// 并在注释里写明它的地址与原因。
/// </summary>
public sealed class CSharpTypeShellEmitter(
    MetadataMemberModel model,
    MetadataTypeNaming naming,
    CustomAttributeCatalog? attributes = null,
    bool blockScopedNamespaces = false)
{
    private const int TypeVisibilityMask = 0x07;
    private const int TypeNestedPublic = 0x02;
    private const int TypeNestedPrivate = 0x03;
    private const int TypeNestedFamily = 0x04;
    private const int TypeNestedAssembly = 0x05;
    private const int TypeNestedFamAndAssembly = 0x06;
    private const int TypeNestedFamOrAssembly = 0x07;
    private const int TypeLayoutMask = 0x18;
    private const int TypeSequentialLayout = 0x08;
    private const int TypeExplicitLayout = 0x10;
    private const int TypeInterface = 0x20;
    private const int TypeAbstract = 0x80;
    private const int TypeSealed = 0x100;
    private const int TypeSerializable = 0x2000;
    private const uint TypeBeforeFieldInit = 0x00100000;

    private const int FieldAccessMask = 0x07;
    private const int FieldStatic = 0x10;
    private const int FieldInitOnly = 0x20;
    private const int FieldLiteral = 0x40;
    private const int FieldNotSerialized = 0x80;

    private const int MethodAccessMask = 0x07;
    private const int MethodStatic = 0x10;
    private const int MethodFinal = 0x20;
    private const int MethodVirtual = 0x40;
    private const int MethodNewSlot = 0x100;
    private const int MethodAbstract = 0x400;
    private const int MethodSpecialName = 0x800;
    private const int MethodPInvoke = 0x2000;

    /// <summary><c>MethodImplAttributes.InternalCall</c>（ECMA-335 II.23.1.11）：方法体由运行时给（icall），源码里是 <c>extern</c>。</summary>
    private const int MethodImplInternalCall = 0x1000;
    private const int MethodPublic = 0x06;
    private const int MethodPrivate = 0x01;

    private const int ParameterIn = 0x01;
    private const int ParameterOut = 0x02;

    private readonly CSharpShellUsings _usings = new(model, naming);

    /// <summary>一个类型发射时要用到的、按方法定义下标索引的反编译结果。</summary>
    public sealed record Bodies(
        IReadOnlyDictionary<int, CSharpMethodBody> Emitted,
        IReadOnlyDictionary<int, ulong> Addresses,
        IReadOnlyDictionary<int, string> Failures)
    {
        public static Bodies Empty { get; } = new(
            new Dictionary<int, CSharpMethodBody>(),
            new Dictionary<int, ulong>(),
            new Dictionary<string, string>().ToDictionary(_ => 0, _ => string.Empty));
    }

    public string Emit(int typeIndex, Bodies bodies, IReadOnlySet<string>? externallyReferenced = null)
    {
        ArgumentNullException.ThrowIfNull(bodies);
        if (model.TypeAt(typeIndex) is not { } type)
        {
            throw new KeyNotFoundException($"typeDefinitions 里没有下标 {typeIndex}。");
        }

        var declaration = CSharpUnsafeContexts.Mark(CompilerGeneratedMembers.Prune(Declare(type, bodies), externallyReferenced));
        MemberDeclarationSyntax root = declaration;
        if (!string.IsNullOrEmpty(type.Namespace))
        {
            var escapedNamespace = string.Join(
                '.',
                type.Namespace.Split('.').Select(seg => CSharpNames.Identifier(seg, "Namespace")));
            var namespaceName = SyntaxFactory.ParseName(escapedNamespace);
            root = blockScopedNamespaces
                ? SyntaxFactory.NamespaceDeclaration(namespaceName).AddMembers(declaration)
                : SyntaxFactory.FileScopedNamespaceDeclaration(namespaceName).AddMembers(declaration);
        }

        // 整个文件再统一排一次版，集合初始化器的复合项又被拆开：照方法体那边（CSharpEmitter）收回一行。
        var unit = TightenConversionOperators((CompilationUnitSyntax)CSharpInitializerSpacing.Collapse(_usings
            .Apply(SyntaxFactory.CompilationUnit().AddMembers(root), type.Namespace)
            .NormalizeWhitespace()));
        var header = $"// 类型外壳按 global-metadata 的成员表发射：{type.FullName}"
            + $"（token 0x{type.Token:X8}）。方法体来自反编译；未反编译出的成员保留声明。";
        return header + Environment.NewLine + CSharpRawByteArrays.Expand(CSharpRankSpacing.Tighten(unit.ToFullString())) + Environment.NewLine;
    }

    /// <summary>NormalizeWhitespace 在关键字类型后面补空格：<c>implicit operator string (JSONNode d)</c>。源码写 <c>operator string(</c>。</summary>
    internal static CompilationUnitSyntax TightenConversionOperators(CompilationUnitSyntax unit) =>
        unit.ReplaceNodes(
            unit.DescendantNodes().OfType<ConversionOperatorDeclarationSyntax>(),
            (_, conversion) => conversion
                .WithType(conversion.Type.WithoutTrailingTrivia())
                .WithParameterList(conversion.ParameterList.WithoutLeadingTrivia()));

    private MemberDeclarationSyntax Declare(MetadataTypeMembers type, Bodies bodies)
    {
        var modifiers = TypeModifiers(type);
        if (type.IsEnum)
        {
            return Enumeration(type, modifiers);
        }

        if (DelegateInvoke(type) is { } invoke)
        {
            return Delegate(type, invoke, modifiers);
        }

        var isInterface = (type.Flags & TypeInterface) != 0;
        var backing = Backing(type, bodies);
        var members = Members(type, bodies, isInterface, backing);
        TypeDeclarationSyntax declaration = isInterface
            ? SyntaxFactory.InterfaceDeclaration(Name(type))
            : type.IsValueType
                ? SyntaxFactory.StructDeclaration(Name(type))
                : SyntaxFactory.ClassDeclaration(Name(type));
        declaration = declaration
            .WithAttributeLists(TypeAttributeLists(type))
            .WithModifiers(SyntaxFactory.TokenList(modifiers))
            .WithMembers(SyntaxFactory.List(members));
        if (naming.OwnParameters(type.Index) is { Length: > 0 } generics)
        {
            var records = naming.OwnGenericParameters(type.Index);
            // 改写成的类型实参要与声明里的形参同名（编译器生成的 <Key>j__TPar 声明成 _Key_j__TPar）。
            declaration = (TypeDeclarationSyntax)new SharedSelfReferenceRewriter(
                    Name(type),
                    type.Namespace ?? string.Empty,
                    [.. generics.Select(generic => Identifier(generic, "T").ValueText)])
                .Visit(declaration
                    .WithTypeParameterList(TypeParameters(generics, records, variant: isInterface))
                    .WithConstraintClauses(Constraints(type.Index, generics, records)))!;
        }

        if (BaseList(type) is { Count: > 0 } bases)
        {
            declaration = declaration.WithBaseList(
                SyntaxFactory.BaseList(SyntaxFactory.SeparatedList(bases)));
        }

        // 后备字段已经并进自动属性，别处（包括别的方法体里）对它的引用要一起改成属性名。
        if (backing.Count == 0)
        {
            return declaration;
        }

        var renames = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (var pair in backing)
        {
            renames.TryAdd(CSharpNames.Identifier(pair.Key, "field"), pair.Value);
        }

        return (TypeDeclarationSyntax)new BackingFieldRenamer(renames).Visit(declaration)!;
    }

    /// <summary>
    /// 自动属性的后备字段：<c>&lt;X&gt;k__BackingField</c> 配一个同名属性 <c>X</c>。这一对在源码
    /// 里本来就是一句 <c>public X { get; set; }</c>，字段是编译器生成的，只有访问器碰它。
    /// 若织入框架（Photon Fusion <c>[Networked]</c>、Mirror <c>[SyncVar]</c>、Fody 等）保留了后备字段
    /// 但改写了 <c>get_X</c> / <c>set_X</c> 访问器逻辑（包含调用/分支/循环/多条语句或非后备字段访问），
    /// 则绝不能强行折叠成空 <c>{ get; set; }</c>，必须保留织入后的完整属性体与后备字段！
    /// </summary>
    private Dictionary<string, string> Backing(MetadataTypeMembers type, Bodies bodies)
    {
        var propertiesByName = new Dictionary<string, MetadataPropertyMember>(StringComparer.Ordinal);
        foreach (var property in Range(type.Properties, model.Properties))
        {
            propertiesByName.TryAdd(property.Name, property);
        }

        var backing = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (var field in Range(type.Fields, model.Fields))
        {
            if (BackingName(field.Name) is { } name
                // 显式接口自动属性的后备字段形如 `<IFoo.X>k__BackingField`，不能简单改名为非标识符 `IFoo.X`。
                && name.IndexOfAny(['.', '<', '>', '+', '/']) < 0
                && propertiesByName.TryGetValue(name, out var property)
                && !HasWovenAccessorBody(type, property, field.Name, bodies)
                && !HasUnsafeDirectBackingAccess(type, property, field.Name, bodies))
            {
                backing[field.Name] = name;
            }
        }

        return backing;
    }

    /// <summary>
    /// 若属性是 virtual/override 或只读（无 setter），且其它非访问器方法体（非 .ctor）直接读写了后备字段，
    /// 把后备字段改名成属性名会绕过/改写虚派发或在只读属性上写出 CS0200；此时保留后备字段不折叠为自动属性。
    /// </summary>
    private bool HasUnsafeDirectBackingAccess(
        MetadataTypeMembers type,
        MetadataPropertyMember property,
        string backingFieldName,
        Bodies bodies)
    {
        if (bodies.Emitted.Count == 0)
        {
            return false;
        }

        var getter = Accessor(type, property.Get);
        var setter = Accessor(type, property.Set);
        var owner = getter ?? setter;
        if (owner is null)
        {
            return false;
        }

        var isVirtualOrGetOnly = setter is null || (owner.Flags & MethodVirtual) != 0;
        if (!isVirtualOrGetOnly)
        {
            return false;
        }

        var sanitizedBacking = CSharpNames.Identifier(backingFieldName, "field");
        foreach (var method in Range(type.Methods, model.Methods))
        {
            if (method.Index == getter?.Index
                || method.Index == setter?.Index
                || (setter is null && method.Name is ".ctor" or ".cctor")
                || !bodies.Emitted.TryGetValue(method.Index, out var emitted))
            {
                continue;
            }

            if (emitted.Body.DescendantNodes().OfType<IdentifierNameSyntax>()
                .Any(id => id.Identifier.ValueText == sanitizedBacking))
            {
                return true;
            }
        }

        return false;
    }

    private bool HasWovenAccessorBody(
        MetadataTypeMembers type,
        MetadataPropertyMember property,
        string backingFieldName,
        Bodies bodies)
    {
        var sanitizedBacking = CSharpNames.Identifier(backingFieldName, "field");
        bool IsNonTrivial(MetadataMethodMember? accessor, bool isGetter)
        {
            if (accessor is null)
            {
                return false;
            }

            if (!bodies.Emitted.TryGetValue(accessor.Index, out var emitted))
            {
                // 纯桩模式（Bodies.Empty）允许折叠成自动属性；若真实反编译尝试过该访问器但失败/超时，
                // 绝不能静默抹掉织入逻辑，必须按非平凡处理保留原体/报错占位。
                return bodies.Failures.ContainsKey(accessor.Index)
                    || (bodies.Emitted.Count > 0 && bodies.Addresses.GetValueOrDefault(accessor.Index) != 0);
            }

            var statements = emitted.Body.Statements;
            if (statements.Count == 0)
            {
                return false;
            }

            if (statements.Count > 1)
            {
                return true;
            }

            var only = statements[0];
            // 严格核验单条语句确实只是平凡的 `return [this.]<backing>;` 或 `[this.]<backing> = value;`：
            // 任何额外运算、null 合并、方法调用、分支、指针解引用（Photon/Mirror/Fody 织入）均视为非平凡并保留完整属性体！
            if (isGetter)
            {
                if (only is not ReturnStatementSyntax { Expression: { } returned })
                {
                    return true;
                }

                return !IsDirectBackingReference(returned, sanitizedBacking, property.Name, MetadataTypeNaming.Simple(type.Name));
            }

            if (only is not ExpressionStatementSyntax
                {
                    Expression: AssignmentExpressionSyntax
                    {
                        RawKind: (int)SyntaxKind.SimpleAssignmentExpression,
                        Left: var lhs,
                        Right: var rhs
                    }
                })
            {
                return true;
            }

            if (!IsDirectBackingReference(lhs, sanitizedBacking, property.Name, MetadataTypeNaming.Simple(type.Name)))
            {
                return true;
            }

            var valueParam = emitted.ParameterNames is [var firstParam, ..] ? firstParam : "value";
            return rhs is not IdentifierNameSyntax rhsId
                || (rhsId.Identifier.ValueText != "value" && rhsId.Identifier.ValueText != valueParam);
        }

        return IsNonTrivial(Accessor(type, property.Get), isGetter: true)
            || IsNonTrivial(Accessor(type, property.Set), isGetter: false);
    }

    private static bool IsDirectBackingReference(
        ExpressionSyntax expr,
        string sanitizedBacking,
        string propertyName,
        string ownerTypeSimpleName)
    {
        if (expr is MemberAccessExpressionSyntax
            {
                RawKind: (int)SyntaxKind.SimpleMemberAccessExpression,
                Expression: var receiver,
                Name: IdentifierNameSyntax member
            })
        {
            var isTargetField = member.Identifier.ValueText == sanitizedBacking
                || member.Identifier.ValueText == propertyName;
            if (!isTargetField)
            {
                return false;
            }

            return receiver is ThisExpressionSyntax
                || IsOwnerTypeReference(receiver, ownerTypeSimpleName);
        }

        return expr is IdentifierNameSyntax id
            && (id.Identifier.ValueText == sanitizedBacking || id.Identifier.ValueText == propertyName);
    }

    private static bool IsOwnerTypeReference(ExpressionSyntax receiver, string ownerTypeSimpleName) =>
        receiver switch
        {
            IdentifierNameSyntax id => id.Identifier.ValueText == ownerTypeSimpleName,
            GenericNameSyntax generic => generic.Identifier.ValueText == ownerTypeSimpleName,
            MemberAccessExpressionSyntax { Name: SimpleNameSyntax name } => name.Identifier.ValueText == ownerTypeSimpleName,
            AliasQualifiedNameSyntax { Name: SimpleNameSyntax name } => name.Identifier.ValueText == ownerTypeSimpleName,
            _ => false
        };

    private static string? BackingName(string field) =>
        field.StartsWith('<') && field.EndsWith(">k__BackingField", StringComparison.Ordinal)
            ? field[1..field.IndexOf('>', StringComparison.Ordinal)]
            : null;

    private sealed class BackingFieldRenamer(Dictionary<string, string> names)
        : CSharpSyntaxRewriter
    {
        public override SyntaxNode? VisitIdentifierName(IdentifierNameSyntax node) =>
            names.TryGetValue(node.Identifier.ValueText, out var property)
                ? SyntaxFactory.IdentifierName(property).WithTriviaFrom(node)
                : node;
    }

    /// <summary>
    /// il2cpp 对引用类型实参只出一份 <c>__Canon</c> 共享体，体里的当前类型写成 <c>Owner&lt;object&gt;</c>：<c>method-&gt;klass</c> 上的静态字段
    /// （MonoSingleton 的 <c>_lock</c>）、script.json 给共享方法起的声明类型都是这样。源码里那是 <c>Owner&lt;T&gt;</c>；写成 <c>&lt;object&gt;</c>
    /// 指的是另一个封闭类型的静态字段，违反 <c>where T : MonoBehaviour</c> 时还编不过（CS0311）。只改方法体与初值里、实参个数等于本类型
    /// 自己的类型形参且全是 object 的引用；签名、字段类型按 metadata 写，不碰。
    /// </summary>
    private sealed class SharedSelfReferenceRewriter(
        string name,
        string ownNamespace,
        IReadOnlyList<string> parameters)
        : CSharpSyntaxRewriter
    {
        private int _depth;

        public override SyntaxNode? VisitBlock(BlockSyntax node) => InBody(node, base.VisitBlock);

        public override SyntaxNode? VisitArrowExpressionClause(ArrowExpressionClauseSyntax node) =>
            InBody(node, base.VisitArrowExpressionClause);

        public override SyntaxNode? VisitEqualsValueClause(EqualsValueClauseSyntax node) =>
            InBody(node, base.VisitEqualsValueClause);

        public override SyntaxNode? VisitGenericName(GenericNameSyntax node)
        {
            var visited = (GenericNameSyntax)base.VisitGenericName(node)!;
            if (_depth <= 0
                || visited.Identifier.ValueText != name
                || visited.TypeArgumentList.Arguments.Count != parameters.Count
                || !visited.TypeArgumentList.Arguments.Any(IsSharedPlaceholderArgument))
            {
                return visited;
            }

            // 若带了不同命名空间的限定前缀（如 `OtherNs.Box<object>`），它不是本类型自身的共享引用，绝不可改写为 `OtherNs.Box<T>`！
            var qualifier = node.Parent switch
            {
                QualifiedNameSyntax q when ReferenceEquals(q.Right, node) => q.Left.ToString(),
                MemberAccessExpressionSyntax m when ReferenceEquals(m.Name, node) => m.Expression.ToString(),
                _ => null
            };
            if (!string.IsNullOrEmpty(qualifier)
                && !string.Equals(qualifier, ownNamespace, StringComparison.Ordinal)
                && !string.Equals(qualifier, "global::" + ownNamespace, StringComparison.Ordinal)
                && (string.IsNullOrEmpty(ownNamespace) || !ownNamespace.EndsWith("." + qualifier, StringComparison.Ordinal)))
            {
                return visited;
            }

            // 支持部分实例化共享（如 Map<int, object> -> Map<int, TValue>）：逐位将占位实参替换回对应类类型形参，保留已特化的具体实参。
            var updatedArgs = visited.TypeArgumentList.Arguments
                .Select((arg, i) => IsSharedPlaceholderArgument(arg)
                    ? (TypeSyntax)SyntaxFactory.IdentifierName(parameters[i])
                    : arg);
            return visited.WithTypeArgumentList(SyntaxFactory.TypeArgumentList(
                SyntaxFactory.SeparatedList(updatedArgs)));
        }

        private static bool IsSharedPlaceholderArgument(TypeSyntax argument) =>
            argument is PredefinedTypeSyntax { Keyword.RawKind: (int)SyntaxKind.ObjectKeyword }
            || argument is IdentifierNameSyntax { Identifier.ValueText: "__Il2CppFullySharedGenericType" or "__Il2CppFullySharedGenericStructType" or "Il2CppFullySharedGeneric" or "Il2CppFullySharedGenericStruct" }
            || argument is QualifiedNameSyntax { Right: IdentifierNameSyntax { Identifier.ValueText: "__Il2CppFullySharedGenericType" or "__Il2CppFullySharedGenericStructType" or "Il2CppFullySharedGeneric" or "Il2CppFullySharedGenericStruct" } };

        private SyntaxNode? InBody<T>(T node, Func<T, SyntaxNode?> visit)
            where T : SyntaxNode
        {
            _depth++;
            try
            {
                return visit(node);
            }
            finally
            {
                _depth--;
            }
        }
    }

    private IEnumerable<MemberDeclarationSyntax> Members(
        MetadataTypeMembers type,
        Bodies bodies,
        bool isInterface,
        Dictionary<string, string> backing)
    {
        var plan = PlanFieldInitializers(type, bodies, isInterface, backing);
        bodies = plan.Bodies;

        // 属性与事件的访问器不再单独发成方法：C# 里 `X { get; }` 已经占了 `get_X` 这个名字，
        // 两者同时出现是重复定义（CS0082）。
        var accessors = new HashSet<int>();
        var members = new List<MemberDeclarationSyntax>();
        foreach (var property in Range(type.Properties, model.Properties))
        {
            if (Property(type, property, bodies, isInterface, accessors, backing) is { } declaration)
            {
                members.Add(declaration);
            }
        }

        foreach (var bridge in BridgedInterfaceProperties(type, accessors))
        {
            if (Property(type, bridge, bodies, isInterface, accessors, backing) is { } declaration)
            {
                members.Add(declaration);
            }
        }

        var fieldNames = new HashSet<string>(
            Range(type.Fields, model.Fields).Select(field => field.Name),
            StringComparer.Ordinal);
        var eventFieldNames = new HashSet<string>(StringComparer.Ordinal);
        foreach (var @event in Range(type.Events, model.Events))
        {
            var hasBackingField = fieldNames.Contains(@event.Name);
            if (Event(type, @event, bodies, accessors, hasBackingField, out var emittedAsFieldLike) is { } declaration)
            {
                if (emittedAsFieldLike)
                {
                    eventFieldNames.Add(@event.Name);
                }

                members.Add(declaration);
            }
        }

        var fields = new List<MemberDeclarationSyntax>();
        foreach (var field in Range(type.Fields, model.Fields))
        {
            // 自动属性的后备字段由 `X { get; set; }` 一并声明，再单独发一遍就是重复成员。
            // 字段式事件同名：metadata 里事件和 backing field 各有一条，源码只有 `event Action Foo;`。
            if (!backing.ContainsKey(field.Name)
                && !eventFieldNames.Contains(field.Name)
                && Field(type, field, plan.Fields.GetValueOrDefault(field.Name)) is { } declaration)
            {
                fields.Add(declaration);
            }
        }

        var soleConstructor = Range(type.Methods, model.Methods)
            .Count(method => method.Name == ".ctor" && (method.Flags & MethodStatic) == 0) == 1;
        var methods = new List<MemberDeclarationSyntax>();
        foreach (var method in Range(type.Methods, model.Methods))
        {
            if (!accessors.Contains(method.Index)
                && Method(type, method, bodies, isInterface && IsSlot(method), soleConstructor) is { } declaration)
            {
                // 编译器生成的方法（lambda 体 b__、局部函数 g__、async 的 base 包装、迭代器 finally）是否保留，
                // 取决于折叠之后产出的代码还引不引用它：这里先全部发出并标记，发射完整棵类型后按引用裁剪。
                methods.Add(CompilerGeneratedNames.IsCompilerGeneratedMethodName(method.Name)
                    ? CompilerGeneratedMembers.Mark(declaration)
                    : declaration);
            }
        }

        var nested = new List<MemberDeclarationSyntax>();
        for (var slot = type.NestedTypes.Start; slot < type.NestedTypes.End; slot++)
        {
            if (slot >= 0
                && slot < model.NestedTypeIndices.Length
                && model.TypeAt(model.NestedTypeIndices[slot]) is { } inner
                && inner.Index != type.Index)
            {
                // 编译器生成的嵌套类型（显示类、状态机、<>c）折叠消除了就不该出现；折叠没成功、
                // 产出的代码还在引用它时必须照实声明，否则输出引用了不存在的类型。
                var declared = Declare(inner, bodies);
                nested.Add(IsCompilerGeneratedNestedType(inner.Name)
                    ? CompilerGeneratedMembers.Mark(declared)
                    : declared);
            }
        }

        return [.. fields, .. members, .. methods, .. nested];
    }

    private static bool IsCompilerGeneratedNestedType(string? name) =>
        DisplayClassLambdaFolding.IsDisplayClassName(name)
        || DisplayClassLambdaFolding.IsStateMachineName(name)
        || CSharpNames.IsAnonymousTypeName(name)
        || (name is not null && name.EndsWith("e__FixedBuffer", StringComparison.Ordinal));

    private static IEnumerable<T> Range<T>(DefinitionRange range, ImmutableArray<T> table)
    {
        for (var index = range.Start; index < range.End; index++)
        {
            if (index >= 0 && index < table.Length)
            {
                yield return table[index];
            }
        }
    }

    private List<SyntaxToken> TypeModifiers(MetadataTypeMembers type)
    {
        var nested = model.DeclaringTypes.TryGetValue(type.Index, out var outer);
        var visibility = (int)(type.Flags & TypeVisibilityMask);
        if (nested && outer >= 0 && outer < model.Types.Length)
        {
            visibility = NestedVisibility(
                visibility,
                type.Index,
                Range(model.Types[outer].Fields, model.Fields).Select(field => naming.Node(field.TypeIndex)));
        }

        var modifiers = new List<SyntaxToken>();
        switch (visibility)
        {
            case TypeNestedPrivate when nested:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.PrivateKeyword));
                break;
            case TypeNestedFamily when nested:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ProtectedKeyword));
                break;
            case TypeNestedAssembly:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.InternalKeyword));
                break;
            case TypeNestedFamAndAssembly when nested:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.PrivateKeyword));
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ProtectedKeyword));
                break;
            case TypeNestedFamAndAssembly:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.InternalKeyword));
                break;
            case TypeNestedFamOrAssembly when nested:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ProtectedKeyword));
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.InternalKeyword));
                break;
            case 0:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.InternalKeyword));
                break;
            default:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.PublicKeyword));
                break;
        }

        if (type.IsEnum || (type.Flags & TypeInterface) != 0)
        {
            return modifiers;
        }

        if (type.IsValueType)
        {
            if (attributes?.IsReadOnlyStruct(type.Index) == true)
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword));
            }

            if (attributes?.IsByRefLike(type.Index) == true
                || (model.Version >= 29 && type.IsByRefLikeBit))
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.RefKeyword));
            }

            return modifiers;
        }

        var isStatic = (type.Flags & TypeAbstract) != 0 && (type.Flags & TypeSealed) != 0;
        if (isStatic)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.StaticKeyword));
        }
        else if ((type.Flags & TypeAbstract) != 0)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.AbstractKeyword));
        }
        else if ((type.Flags & TypeSealed) != 0 && !type.IsValueType)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.SealedKeyword));
        }

        return modifiers;
    }

    private SyntaxList<AttributeListSyntax> TypeAttributeLists(MetadataTypeMembers type)
    {
        var lists = new List<AttributeListSyntax>();
        if (type.IsEnum)
        {
            if (attributes?.HasTypeAttribute(type.Index, "System", "FlagsAttribute") == true)
            {
                lists.Add(SimpleAttribute("System.Flags"));
            }

            AddObsoleteAttribute(lists, type.Index, type.Token);
            return SyntaxFactory.List(lists);
        }

        var isInterface = (type.Flags & TypeInterface) != 0;
        var isDelegate = DelegateInvoke(type) is not null;
        if (!isInterface
            && (type.Flags & TypeSerializable) != 0
            && !IsCompilerGeneratedNestedType(type.Name)
            && !isDelegate)
        {
            lists.Add(SimpleAttribute("System.Serializable"));
        }

        if (isDelegate
            && attributes?.GetUnmanagedFunctionPointerCallingConvention(type.Index) is { } fnPtrCc
            && CallingConventionSyntax(fnPtrCc) is { } fnPtrCcExpr)
        {
            lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.InteropServices.UnmanagedFunctionPointer"),
                    SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.AttributeArgument(fnPtrCcExpr)))))));
        }

        if (!isInterface && !isDelegate)
        {
            if (attributes?.GetStructLayout(type.Index) is { } layout)
            {
                var args = new List<AttributeArgumentSyntax>
                {
                    SyntaxFactory.AttributeArgument(LayoutKindSyntax(layout.LayoutKind))
                };
                if (layout.Pack > 0)
                {
                    args.Add(NamedAttributeArgument("Pack", SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(layout.Pack))));
                }

                if (layout.Size > 0)
                {
                    args.Add(NamedAttributeArgument("Size", SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(layout.Size))));
                }

                if (CharSetSyntax(layout.CharSet) is { } charSet)
                {
                    args.Add(NamedAttributeArgument("CharSet", charSet));
                }

                lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                    SyntaxFactory.Attribute(
                        SyntaxFactory.ParseName("System.Runtime.InteropServices.StructLayout"),
                        SyntaxFactory.AttributeArgumentList(SyntaxFactory.SeparatedList(args))))));
            }
            else if ((type.Flags & TypeLayoutMask) == TypeExplicitLayout)
            {
                lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                    SyntaxFactory.Attribute(
                        SyntaxFactory.ParseName("System.Runtime.InteropServices.StructLayout"),
                        SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(
                            SyntaxFactory.AttributeArgument(LayoutKindSyntax(2))))))));
            }
            else if (!type.IsValueType
                && (type.Flags & TypeLayoutMask) == TypeSequentialLayout
                && !IsCompilerGeneratedNestedType(type.Name))
            {
                lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                    SyntaxFactory.Attribute(
                        SyntaxFactory.ParseName("System.Runtime.InteropServices.StructLayout"),
                        SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(
                            SyntaxFactory.AttributeArgument(LayoutKindSyntax(0))))))));
            }
        }

        if (type.IsValueType
            && attributes?.GetInlineArrayLength(type.Index) is { } inlineLen)
        {
            lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.CompilerServices.InlineArray"),
                    SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.AttributeArgument(
                            SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(inlineLen)))))))));
        }

        if (attributes?.GetAsyncMethodBuilder(type.Index) is { } builderRef
            && RenderOpenTypeOf(builderRef.TypeIndex) is { } openBuilder)
        {
            lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.CompilerServices.AsyncMethodBuilder"),
                    SyntaxFactory.ParseAttributeArgumentList($"(typeof({openBuilder}))")))));
        }

        AddObsoleteAttribute(lists, type.Index, type.Token);
        return SyntaxFactory.List(lists);
    }

    private void AddObsoleteAttribute(List<AttributeListSyntax> lists, int declaringTypeIndex, uint token)
    {
        if (token == 0 || attributes?.GetObsolete(declaringTypeIndex, token) is not var (message, isError))
        {
            return;
        }

        // C# 编译器为每个 ref struct（IsByRefLikeAttribute）在 IL 元数据中自动合成此 Obsolete(error=true)
        // 占位特性以阻挡 C# 7.2 之前的旧编译器；在 C# 源码中显式写出它会导致 Roslyn 对每次引用报 CS0619。
        if (isError && string.Equals(
                message,
                "Types with embedded references are not supported in this version of your compiler.",
                StringComparison.Ordinal))
        {
            return;
        }

        var args = new List<AttributeArgumentSyntax>();
        if (message is not null)
        {
            args.Add(SyntaxFactory.AttributeArgument(
                SyntaxFactory.LiteralExpression(SyntaxKind.StringLiteralExpression, SyntaxFactory.Literal(message))));
            if (isError)
            {
                args.Add(SyntaxFactory.AttributeArgument(
                    SyntaxFactory.LiteralExpression(SyntaxKind.TrueLiteralExpression)));
            }
        }

        lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
            args.Count > 0
                ? SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Obsolete"),
                    SyntaxFactory.AttributeArgumentList(SyntaxFactory.SeparatedList(args)))
                : SyntaxFactory.Attribute(SyntaxFactory.ParseName("System.Obsolete")))));
    }

    private string? RenderOpenTypeOf(int typeIndex)
    {
        if (naming.Node(typeIndex)?.TypeDefinitionIndex is not { } defIndex
            || model.TypeAt(defIndex) is not { } target)
        {
            return null;
        }

        var tick = target.Name.IndexOf('`', StringComparison.Ordinal);
        var arity = tick >= 0 && int.TryParse(target.Name[(tick + 1)..], System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var parsed)
            ? parsed
            : 0;
        var plain = CSharpNames.Identifier(tick < 0 ? target.Name : target.Name[..tick], "UnknownType");
        var qualified = string.IsNullOrEmpty(target.Namespace) ? plain : target.Namespace + "." + plain;
        return arity <= 0 ? qualified : qualified + "<" + new string(',', arity - 1) + ">";
    }

    private static AttributeListSyntax SimpleAttribute(string name) =>
        SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
            SyntaxFactory.Attribute(SyntaxFactory.ParseName(name))));

    private static AttributeArgumentSyntax NamedAttributeArgument(string name, ExpressionSyntax value) =>
        SyntaxFactory.AttributeArgument(
            SyntaxFactory.NameEquals(SyntaxFactory.IdentifierName(name)),
            null,
            value);

    private static ExpressionSyntax QualifiedEnumMember(string qualifiedEnum, string member) =>
        SyntaxFactory.MemberAccessExpression(
            SyntaxKind.SimpleMemberAccessExpression,
            SyntaxFactory.ParseName(qualifiedEnum),
            SyntaxFactory.IdentifierName(member));

    private static ExpressionSyntax LayoutKindSyntax(int layoutKind) => layoutKind switch
    {
        0 => QualifiedEnumMember("System.Runtime.InteropServices.LayoutKind", "Sequential"),
        2 => QualifiedEnumMember("System.Runtime.InteropServices.LayoutKind", "Explicit"),
        3 => QualifiedEnumMember("System.Runtime.InteropServices.LayoutKind", "Auto"),
        _ => SyntaxFactory.CastExpression(
            SyntaxFactory.ParseTypeName("System.Runtime.InteropServices.LayoutKind"),
            SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(layoutKind)))
    };

    private static ExpressionSyntax? CharSetSyntax(int charSet) => charSet switch
    {
        2 => QualifiedEnumMember("System.Runtime.InteropServices.CharSet", "Ansi"),
        3 => QualifiedEnumMember("System.Runtime.InteropServices.CharSet", "Unicode"),
        4 => QualifiedEnumMember("System.Runtime.InteropServices.CharSet", "Auto"),
        _ => null
    };

    private static ExpressionSyntax? CallingConventionSyntax(int callingConvention) => callingConvention switch
    {
        1 => QualifiedEnumMember("System.Runtime.InteropServices.CallingConvention", "Winapi"),
        2 => QualifiedEnumMember("System.Runtime.InteropServices.CallingConvention", "Cdecl"),
        3 => QualifiedEnumMember("System.Runtime.InteropServices.CallingConvention", "StdCall"),
        4 => QualifiedEnumMember("System.Runtime.InteropServices.CallingConvention", "ThisCall"),
        5 => QualifiedEnumMember("System.Runtime.InteropServices.CallingConvention", "FastCall"),
        _ => null
    };

    /// <summary>
    /// C# 的可访问性一致性（§7.5.5）：字段的类型至少要和字段本身一样可访问，IL 不要求。编译器生成的
    /// <c>&lt;PrivateImplementationDetails&gt;</c> 里 <c>__StaticArrayInitTypeSize=N</c> 是 private 的嵌套结构体，
    /// 用它的静态字段却是 internal 的（五个输入每个都有，CS0052）。外层类型里有比它宽的字段用到这个嵌套类型
    /// （直接、数组 / 指针元素、泛型实参）时，照那些字段的访问级别写：只放宽、不收窄——放宽一个只有外层自己在用的类型不改语义。
    /// </summary>
    /// <param name="visibility">嵌套类型自己的可见性位（TypeAttributes &amp; 7）。</param>
    /// <param name="fields">外层类型各字段的类型节点（il2cpp 把字段的访问位记在它的 Il2CppType 上）。</param>
    internal static int NestedVisibility(int visibility, int nested, IEnumerable<Il2CppTypeNode?> fields)
    {
        foreach (var field in fields)
        {
            if (field is not null && Mentions(field, nested))
            {
                visibility = JoinVisibility(visibility, (field.Attributes & FieldAccessMask) switch
                {
                    0x02 => TypeNestedFamAndAssembly,
                    0x03 => TypeNestedAssembly,
                    0x04 => TypeNestedFamily,
                    0x05 => TypeNestedFamOrAssembly,
                    0x06 => TypeNestedPublic,
                    _ => TypeNestedPrivate
                });
            }
        }

        return visibility;
    }

    private static bool Mentions(Il2CppTypeNode node, int type) =>
        node.TypeDefinitionIndex == type
        || node.Element is { } element && Mentions(element, type)
        || node.Arguments.Any(argument => Mentions(argument, type));

    /// <summary>两种嵌套可见性里都看得见的最窄一种：private protected 比 protected、internal 都窄，protected 与 internal 合起来是 protected internal。</summary>
    private static int JoinVisibility(int left, int right) => (left, right) switch
    {
        _ when left == right => left,
        (TypeNestedPublic, _) or (_, TypeNestedPublic) => TypeNestedPublic,
        (TypeNestedPrivate, _) or (TypeNestedFamAndAssembly, not TypeNestedPrivate) => right,
        (_, TypeNestedPrivate) or (_, TypeNestedFamAndAssembly) => left,
        _ => TypeNestedFamOrAssembly
    };

    /// <summary>
    /// 基类与接口。<c>System.Object</c>／<c>ValueType</c>／<c>Enum</c> 这三个是 C# 用别的语法
    /// 表达的（不写、<c>struct</c>、<c>enum</c>），写出来反而编不过。
    /// </summary>
    private List<BaseTypeSyntax> BaseList(MetadataTypeMembers type)
    {
        var bases = new List<BaseTypeSyntax>();
        if ((type.Flags & TypeInterface) == 0
            && !type.IsValueType
            && Parent(type) is { } parent
            && !IsImplicitBase(parent))
        {
            bases.Add(SyntaxFactory.SimpleBaseType(SyntaxFactory.ParseTypeName(parent)));
        }

        for (var slot = type.Interfaces.Start; slot < type.Interfaces.End; slot++)
        {
            if (slot >= 0
                && slot < model.InterfaceTypeIndices.Length
                && naming.Render(model.InterfaceTypeIndices[slot]) is { } name
                && name != "object")
            {
                bases.Add(SyntaxFactory.SimpleBaseType(SyntaxFactory.ParseTypeName(name)));
            }
        }

        return bases;
    }

    private string? Parent(MetadataTypeMembers type) =>
        type.ParentTypeIndex >= 0 ? naming.Render(type.ParentTypeIndex) : null;

    private static bool IsImplicitBase(string name) =>
        name is "object" or "System.ValueType" or "System.Enum" or "System.Object";

    private MemberDeclarationSyntax Enumeration(
        MetadataTypeMembers type,
        List<SyntaxToken> modifiers)
    {
        var members = new List<EnumMemberDeclarationSyntax>();
        var underlying = "int";
        foreach (var field in Range(type.Fields, model.Fields))
        {
            // 枚举的实例字段只有一个 value__，它的类型就是底层类型；别的成员都是常量。
            if (field.Name == "value__")
            {
                underlying = naming.Render(field.TypeIndex);
                continue;
            }

            var member = SyntaxFactory.EnumMemberDeclaration(Identifier(field.Name, "Value"));
            var memberAttrs = new List<AttributeListSyntax>();
            AddObsoleteAttribute(memberAttrs, type.Index, field.Token);
            if (memberAttrs.Count > 0)
            {
                member = member.WithAttributeLists(SyntaxFactory.List(memberAttrs));
            }

            members.Add(naming.FieldConstant(field.Index) is { } value
                && CSharpConstants.Literal(value) is { } literal
                ? member.WithEqualsValue(SyntaxFactory.EqualsValueClause(literal))
                : member);
        }

        var declaration = SyntaxFactory.EnumDeclaration(Name(type))
            .WithAttributeLists(TypeAttributeLists(type))
            .WithModifiers(SyntaxFactory.TokenList(modifiers))
            .WithMembers(SyntaxFactory.SeparatedList(members));
        return underlying == "int"
            ? declaration
            : declaration.WithBaseList(
                SyntaxFactory.BaseList(
                    SyntaxFactory.SingletonSeparatedList<BaseTypeSyntax>(
                        SyntaxFactory.SimpleBaseType(
                            SyntaxFactory.ParseTypeName(underlying)))));
    }

    /// <summary>
    /// 委托类型在 C# 里只能用 <c>delegate</c> 声明：继承 <c>MulticastDelegate</c> 是编译器专属
    /// 特权（CS0644）。签名照它的 <c>Invoke</c> 写。
    /// </summary>
    private MetadataMethodMember? DelegateInvoke(MetadataTypeMembers type)
    {
        if (Parent(type) is not ("System.MulticastDelegate" or "System.Delegate"))
        {
            return null;
        }

        foreach (var method in Range(type.Methods, model.Methods))
        {
            if (method.Name == "Invoke")
            {
                return method;
            }
        }

        return null;
    }

    private MemberDeclarationSyntax Delegate(
        MetadataTypeMembers type,
        MetadataMethodMember invoke,
        List<SyntaxToken> modifiers)
    {
        var declaration = SyntaxFactory
            .DelegateDeclaration(ReturnType(type, invoke), Name(type))
            .WithAttributeLists(TypeAttributeLists(type))
            .WithModifiers(SyntaxFactory.TokenList(
                modifiers.Where(token => !token.IsKind(SyntaxKind.StaticKeyword)
                    && !token.IsKind(SyntaxKind.SealedKeyword)
                    && !token.IsKind(SyntaxKind.AbstractKeyword))))
            .WithParameterList(Parameters(type, invoke, null));
        return naming.OwnParameters(type.Index) is { Length: > 0 } generics
            ? declaration
                .WithTypeParameterList(TypeParameters(generics, naming.OwnGenericParameters(type.Index), variant: true))
                .WithConstraintClauses(Constraints(type.Index, generics, naming.OwnGenericParameters(type.Index)))
            : declaration;
    }

    /// <summary>形参表；接口 / 委托的形参按 metadata 的变型位写 <c>out T</c> / <c>in T</c>（GenericParameterAttributes 的 0x1 / 0x2）。</summary>
    private static TypeParameterListSyntax TypeParameters(
        ImmutableArray<string> names,
        ImmutableArray<MetadataGenericParameter> records,
        bool variant) =>
        SyntaxFactory.TypeParameterList(
            SyntaxFactory.SeparatedList(
                names.Select((name, slot) =>
                {
                    var parameter = SyntaxFactory.TypeParameter(Identifier(name, "T"));
                    var flags = variant && slot < records.Length ? records[slot].Flags & 0x3 : 0;
                    return flags switch
                    {
                        1 => parameter.WithVarianceKeyword(SyntaxFactory.Token(SyntaxKind.OutKeyword)),
                        2 => parameter.WithVarianceKeyword(SyntaxFactory.Token(SyntaxKind.InKeyword)),
                        _ => parameter
                    };
                })));

    private SyntaxList<TypeParameterConstraintClauseSyntax> Constraints(
        int ownerTypeIndex,
        ImmutableArray<string> names,
        ImmutableArray<MetadataGenericParameter> records) =>
        ConstraintClauses(
            [.. names.Select((name, slot) =>
            {
                var hasRecord = slot < records.Length;
                var flags = hasRecord ? records[slot].Flags : 0;
                var constraintIndices = hasRecord
                    ? Enumerable
                        .Range(records[slot].ConstraintsStart, Math.Max(records[slot].ConstraintsCount, 0))
                        .Where(index => index >= 0 && index < model.GenericParameterConstraints.Length)
                        .Select(index => model.GenericParameterConstraints[index])
                        .ToArray()
                    : [];
                var isUnmanaged = hasRecord
                    && (flags & 0x8) != 0
                    && (attributes?.IsUnmanagedGenericParameter(ownerTypeIndex, records[slot].Index) == true
                        || constraintIndices.Any(typeIndex =>
                            HasRequiredModifier(typeIndex, "System.Runtime.InteropServices", "UnmanagedType")
                            || naming.Render(typeIndex) is "System.Runtime.InteropServices.UnmanagedType"));
                IReadOnlyList<(string Type, bool IsInterface)> types =
                [
                    .. constraintIndices
                        .Where(typeIndex => naming.Render(typeIndex) is not "System.Runtime.InteropServices.UnmanagedType")
                        .Select(typeIndex => (naming.Render(typeIndex), IsInterfaceType(typeIndex)))
                ];
                return (Name: name, Flags: flags, Types: types, IsUnmanaged: isUnmanaged);
            })]);

    /// <summary>
    /// override / 显式接口实现的泛型方法：C# 不允许重复基类的接口/基类/new() 约束（CS0460），
    /// 但允许并要求在方法签名包含 <c>T?</c> 时写 <c>where T : struct</c>（防 CS0453）。
    /// </summary>
    private static SyntaxList<TypeParameterConstraintClauseSyntax> OverrideConstraints(
        ImmutableArray<string> names,
        ImmutableArray<MetadataGenericParameter> records)
    {
        var clauses = new List<TypeParameterConstraintClauseSyntax>();
        for (var slot = 0; slot < names.Length && slot < records.Length; slot++)
        {
            if ((records[slot].Flags & 0x8) != 0)
            {
                clauses.Add(SyntaxFactory.TypeParameterConstraintClause(
                    SyntaxFactory.IdentifierName(Identifier(names[slot], "T")),
                    SyntaxFactory.SingletonSeparatedList<TypeParameterConstraintSyntax>(
                        SyntaxFactory.ClassOrStructConstraint(SyntaxKind.StructConstraint))));
            }
        }

        return SyntaxFactory.List(clauses);
    }

    /// <summary>类型引用落在哪个类型定义上（泛型实例取它的定义）；数组、指针、类型形参没有。</summary>
    internal int? DefinitionOf(int typeIndex) => naming.Node(typeIndex)?.TypeDefinitionIndex;

    private bool IsInterfaceType(int typeIndex) =>
        naming.Node(typeIndex)?.TypeDefinitionIndex is { } definition
        && model.TypeAt(definition) is { } constraint
        && (constraint.Flags & TypeInterface) != 0;

    /// <summary>
    /// 泛型形参的约束子句（ECMA-335 II.23.1.7 的 GenericParameterAttributes + 约束类型表）：0x8 是 <c>struct</c>（C# 编译器同时记下的
    /// <c>System.ValueType</c> 约束与 0x10 不再另写），0x4 是 <c>class</c>，0x10 是 <c>new()</c>（放最后）；约束类型里先写类、再写接口，
    /// <c>object</c> 不能写成约束。没有约束的形参不写子句。DictionaryExtension 的 <c>AddIfNotNull&lt;T&gt;(…, T? value) where T : struct</c>
    /// 少了这一句就编不过（CS0453 / CS1061）。
    /// </summary>
    internal static SyntaxList<TypeParameterConstraintClauseSyntax> ConstraintClauses(
        IReadOnlyList<(string Name, int Flags, IReadOnlyList<(string Type, bool IsInterface)> Types)> parameters) =>
        ConstraintClauses([.. parameters.Select(p => (p.Name, p.Flags, p.Types, false))]);

    internal static SyntaxList<TypeParameterConstraintClauseSyntax> ConstraintClauses(
        IReadOnlyList<(string Name, int Flags, IReadOnlyList<(string Type, bool IsInterface)> Types, bool IsUnmanaged)> parameters)
    {
        var clauses = new List<TypeParameterConstraintClauseSyntax>();
        foreach (var (name, flags, types, isUnmanaged) in parameters)
        {
            var constraints = new List<TypeParameterConstraintSyntax>();
            var valueType = (flags & 0x8) != 0;
            if (isUnmanaged)
            {
                constraints.Add(SyntaxFactory.TypeConstraint(SyntaxFactory.IdentifierName("unmanaged")));
            }
            else if (valueType)
            {
                constraints.Add(SyntaxFactory.ClassOrStructConstraint(SyntaxKind.StructConstraint));
            }
            else if ((flags & 0x4) != 0)
            {
                constraints.Add(SyntaxFactory.ClassOrStructConstraint(SyntaxKind.ClassConstraint));
            }

            foreach (var (type, _) in types
                .Where(item => item.Type is not ("object" or "System.Object")
                    && !((valueType || isUnmanaged) && item.Type is "System.ValueType" or "ValueType"))
                .OrderBy(item => item.IsInterface))
            {
                constraints.Add(SyntaxFactory.TypeConstraint(SyntaxFactory.ParseTypeName(type)));
            }

            if ((flags & 0x10) != 0 && !valueType && !isUnmanaged)
            {
                constraints.Add(SyntaxFactory.ConstructorConstraint());
            }

            // C# 13 GenericParameterAttributes.AllowByRefLike (0x20): `allows ref struct` 必须排在所有约束末尾。
            if ((flags & 0x20) != 0)
            {
                constraints.Add(SyntaxFactory.AllowsConstraintClause(
                    SyntaxFactory.SingletonSeparatedList<AllowsConstraintSyntax>(
                        SyntaxFactory.RefStructConstraint())));
            }

            if (constraints.Count > 0)
            {
                clauses.Add(SyntaxFactory.TypeParameterConstraintClause(
                    SyntaxFactory.IdentifierName(Identifier(name, "T")),
                    SyntaxFactory.SeparatedList(constraints)));
            }
        }

        return SyntaxFactory.List(clauses);
    }

    private static string Name(MetadataTypeMembers type) =>
        CSharpNames.Identifier(MetadataTypeNaming.Simple(type.Name), "UnknownType");

    private static SyntaxToken Identifier(string name, string fallback) =>
        SyntaxFactory.Identifier(CSharpNames.Identifier(name, fallback));

    private TypeSyntax ReturnType(MetadataMethodMember method) => ReturnType(method.ReturnTypeIndex);

    private TypeSyntax ReturnType(MetadataTypeMembers type, MetadataMethodMember method)
    {
        var typeIndex = method.ReturnTypeIndex;
        var rendered = SyntaxFactory.ParseTypeName(naming.Render(typeIndex));
        if (naming.Node(typeIndex) is { ByRef: true } or { Kind: Il2CppTypeGraph.ByRefKind })
        {
            var isReadOnlyReturn = HasRequiredModifier(typeIndex, "System.Runtime.CompilerServices", "IsReadOnlyAttribute")
                || (!type.IsValueType && attributes?.IsReadOnlyMethod(type.Index, method.Token) == true);
            return isReadOnlyReturn
                ? SyntaxFactory.RefType(rendered).WithReadOnlyKeyword(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword))
                : SyntaxFactory.RefType(rendered);
        }

        return rendered;
    }

    /// <summary>
    /// 声明里的返回类型。签名的返回类型带 byref（ECMA-335 II.23.2.11 RetType 的 BYREF）就是按引用返回：<c>ref T</c>
    /// （方法、属性、索引器、委托、接口成员都一样写）。少了它声明成按值返回 T，体里的 <c>return ref f</c> 和调用点的 <c>ref x.P</c> 都编不过。
    /// </summary>
    private TypeSyntax ReturnType(int typeIndex)
    {
        var type = SyntaxFactory.ParseTypeName(naming.Render(typeIndex));
        return naming.Node(typeIndex) is { ByRef: true } or { Kind: Il2CppTypeGraph.ByRefKind }
            ? SyntaxFactory.RefType(type)
            : type;
    }

    private bool HasRequiredModifier(int typeIndex, string @namespace, string name)
    {
        var current = naming.Node(typeIndex);
        for (var depth = 0; depth < 16 && current is not null; depth++)
        {
            if (current.Kind == Il2CppTypeGraph.CModReqd)
            {
                var modIdx = current.ModifierTypeDefinitionIndex ?? current.TypeDefinitionIndex;
                if (modIdx is { } defIdx
                    && model.TypeAt(defIdx) is { } modType
                    && string.Equals(modType.Namespace, @namespace, StringComparison.Ordinal)
                    && string.Equals(modType.Name, name, StringComparison.Ordinal))
                {
                    return true;
                }
            }

            current = current.Element;
        }

        return false;
    }

    private bool IsVolatileField(MetadataTypeMembers type, MetadataFieldMember field) =>
        HasRequiredModifier(field.TypeIndex, "System.Runtime.CompilerServices", "IsVolatile")
        || attributes?.HasFieldAttribute(type.Index, field.Token, "System.Runtime.CompilerServices", "IsVolatile") == true;

    private bool IsInitOnlySetter(MetadataTypeMembers type, MetadataMethodMember setter) =>
        HasRequiredModifier(setter.ReturnTypeIndex, "System.Runtime.CompilerServices", "IsExternalInit")
        || attributes?.HasMethodAttribute(type.Index, setter.Token, "System.Runtime.CompilerServices", "IsExternalInit") == true;

    private ParameterListSyntax Parameters(
        MetadataTypeMembers declaringType,
        MetadataMethodMember method,
        CSharpMethodBody? body,
        bool optionalDefaults = false,
        int? count = null)
    {
        var parameters = new List<ParameterSyntax>();
        var defaults = new List<EqualsValueClauseSyntax?>();
        var effectiveCount = count ?? method.ParameterCount;
        for (var slot = 0; slot < effectiveCount; slot++)
        {
            var index = method.ParameterStart + slot;
            if (index < 0 || index >= model.Parameters.Length)
            {
                continue;
            }

            var parameter = model.Parameters[index];
            var node = naming.Node(parameter.TypeIndex);
            var name = body is { } emitted && slot < emitted.ParameterNames.Length
                ? emitted.ParameterNames[slot]
                : parameter.Name;
            var declared = SyntaxFactory
                .Parameter(Identifier(
                    string.IsNullOrEmpty(name) ? $"arg{slot}" : name,
                    $"arg{slot}"))
                .WithType(SyntaxFactory.ParseTypeName(naming.Render(parameter.TypeIndex)));
            var isByRef = node is { ByRef: true } or { Kind: Il2CppTypeGraph.ByRefKind };
            var isRefStructParam = !isByRef
                && node?.TypeDefinitionIndex is { } paramTypeDef
                && (attributes?.IsByRefLike(paramTypeDef) == true
                    || (model.TypeAt(paramTypeDef) is { IsByRefLikeBit: true } && model.Version >= 29));
            if ((isByRef || isRefStructParam)
                && attributes?.IsScopedRef(declaringType.Index, parameter.Token) == true)
            {
                declared = declared.AddModifiers(SyntaxFactory.Token(SyntaxKind.ScopedKeyword));
            }

            if (isByRef)
            {
                var paramAttrs = node!.Attributes;
                // ECMA-335 + C# 7.2：真正的 `in T` 形参必然同时带有 `ParameterIn` 与 `[IsReadOnlyAttribute]`；
                // 仅带 `ParameterIn` 而无 `[IsReadOnlyAttribute]` 的是可变的 `[In] ref T` 互操作形参，绝不可误发射为只读 `in T`。
                var isReadOnlyInParam = (paramAttrs & ParameterIn) != 0
                    && (paramAttrs & ParameterOut) == 0
                    && (attributes is null
                        || parameter.Token == 0
                        || attributes.HasParameterAttribute(declaringType.Index, parameter.Token, "System.Runtime.CompilerServices", "IsReadOnlyAttribute"));
                declared = declared.AddModifiers(SyntaxFactory.Token(
                    (paramAttrs & ParameterOut) != 0 && (paramAttrs & ParameterIn) == 0
                        ? SyntaxKind.OutKeyword
                        : isReadOnlyInParam
                            ? SyntaxKind.InKeyword
                            : SyntaxKind.RefKeyword));
            }
            else if (slot == effectiveCount - 1
                && attributes is not null
                && ((attributes.IsParamArray(declaringType.Index, parameter.Token)
                        && node?.Kind is Il2CppTypeGraph.SzArray)
                    || attributes.IsParamCollection(declaringType.Index, parameter.Token)))
            {
                declared = declared.AddModifiers(SyntaxFactory.Token(SyntaxKind.ParamsKeyword));
            }

            var paramAttrLists = ParameterAttributeLists(declaringType, parameter);
            if (paramAttrLists.Count > 0)
            {
                declared = declared.WithAttributeLists(paramAttrLists);
            }

            if (optionalDefaults && !declared.Modifiers.Any(SyntaxKind.ParamsKeyword))
            {
                declared = declared.WithDefault(
                    SyntaxFactory.EqualsValueClause(
                        SyntaxFactory.LiteralExpression(SyntaxKind.DefaultLiteralExpression)));
            }

            // C# 7.2+ 允许 `in` 形参带默认值（如 `in Vector3 v = default`）；仅 ref / out / params 不能带默认值。
            var canHaveDefault = !optionalDefaults
                && !declared.Modifiers.Any(m => m.IsKind(SyntaxKind.RefKeyword)
                    || m.IsKind(SyntaxKind.OutKeyword)
                    || m.IsKind(SyntaxKind.ParamsKeyword));
            var defaultClause = canHaveDefault
                ? DefaultValue(index, parameter.TypeIndex, node)
                    ?? (attributes?.GetParameterDecimalConstant(declaringType.Index, parameter.Token) is { } decDefault
                        && CSharpConstants.Literal(decDefault) is { } decLit
                            ? SyntaxFactory.EqualsValueClause(decLit)
                            : null)
                : null;
            defaults.Add(defaultClause);
            parameters.Add(declared);
        }

        // metadata 的 parameterDefaultValues：调用处已经按它省略了尾部实参，声明里得写出来。
        // C# 4.0+ 允许可选形参紧排在末尾 `params` 之前，反向扫描需跳过末尾 `params` 参数。
        if (!optionalDefaults)
        {
            var startSlot = parameters.Count - 1;
            if (startSlot >= 0 && parameters[startSlot].Modifiers.Any(SyntaxKind.ParamsKeyword))
            {
                startSlot--;
            }

            for (var slot = startSlot; slot >= 0 && defaults[slot] is { } value; slot--)
            {
                parameters[slot] = parameters[slot].WithDefault(value);
            }
        }

        return SyntaxFactory.ParameterList(SyntaxFactory.SeparatedList(parameters));
    }

    private SyntaxList<AttributeListSyntax> ParameterAttributeLists(MetadataTypeMembers declaringType, MetadataParameterMember parameter)
    {
        if (attributes is null || parameter.Token == 0)
        {
            return default;
        }

        var lists = new List<AttributeListSyntax>();
        if (attributes.HasParameterAttribute(declaringType.Index, parameter.Token, "System.Runtime.CompilerServices", "CallerMemberNameAttribute"))
        {
            lists.Add(SimpleAttribute("System.Runtime.CompilerServices.CallerMemberName"));
        }

        if (attributes.HasParameterAttribute(declaringType.Index, parameter.Token, "System.Runtime.CompilerServices", "CallerFilePathAttribute"))
        {
            lists.Add(SimpleAttribute("System.Runtime.CompilerServices.CallerFilePath"));
        }

        if (attributes.HasParameterAttribute(declaringType.Index, parameter.Token, "System.Runtime.CompilerServices", "CallerLineNumberAttribute"))
        {
            lists.Add(SimpleAttribute("System.Runtime.CompilerServices.CallerLineNumber"));
        }

        if (attributes.GetMarshalAsUnmanagedType(declaringType.Index, parameter.Token) is { } unmanagedType
            && UnmanagedTypeSyntax(unmanagedType) is { } unmanagedExpr)
        {
            lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.InteropServices.MarshalAs"),
                    SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.AttributeArgument(unmanagedExpr)))))));
        }

        return SyntaxFactory.List(lists);
    }

    private static ExpressionSyntax? UnmanagedTypeSyntax(int unmanagedType)
    {
        var name = unmanagedType switch
        {
            2 => "Bool",
            3 => "I1",
            4 => "U1",
            5 => "I2",
            6 => "U2",
            7 => "I4",
            8 => "U4",
            9 => "I8",
            10 => "U8",
            11 => "R4",
            12 => "R8",
            20 => "LPStr",
            21 => "LPWStr",
            22 => "LPTStr",
            23 => "ByValTStr",
            25 => "IUnknown",
            26 => "IDispatch",
            27 => "Struct",
            28 => "Interface",
            30 => "ByValArray",
            31 => "SysInt",
            32 => "SysUInt",
            38 => "FunctionPtr",
            42 => "LPArray",
            43 => "LPStruct",
            48 => "LPUTF8Str",
            _ => null
        };
        return name is not null
            ? SyntaxFactory.ParseExpression($"System.Runtime.InteropServices.UnmanagedType.{name}")
            : null;
    }

    /// <summary>
    /// 形参默认值的字面量。枚举写成 <c>(E)n</c>；没有数据的默认值（null / default(T)）对值类型写
    /// <c>default</c>，对引用类型写 <c>null</c>。写不出的（decimal 之类）返回 null。
    /// </summary>
    /// <summary>
    /// 可选形参的空默认值写 default（值类型）还是 null（引用类型）。泛型实例按它的泛型定义看：Dictionary&lt;,&gt; / List&lt;&gt; / Action&lt;&gt;
    /// 是类，源码写 null；Nullable&lt;&gt; / KeyValuePair&lt;,&gt; 是值类型写 default。定义查不到时当值类型（default 对两种都合法）。
    /// </summary>
    internal static bool IsValueTypeParameter(Il2CppTypeNode? node, MetadataMemberModel model) =>
        node?.Kind is Il2CppTypeGraph.ValueType
        || node is { Kind: Il2CppTypeGraph.GenericInstance } instance
        && (instance.TypeDefinitionIndex is not { } generic
            || generic < 0
            || generic >= model.Types.Length
            || model.Types[generic].IsValueType);

    private EqualsValueClauseSyntax? DefaultValue(int parameterIndex, int typeIndex, Il2CppTypeNode? node)
    {
        if (!naming.TryParameterDefault(parameterIndex, out var value))
        {
            return null;
        }

        // 类型形参（`T v = default`）同样写不了 null：编译器存的就是 null（CS1750）。
        var isValueType = IsValueTypeParameter(node, model) || node?.Kind is Il2CppTypeGraph.Var or Il2CppTypeGraph.MVar;
        if (value is null)
        {
            return SyntaxFactory.EqualsValueClause(SyntaxFactory.LiteralExpression(
                isValueType ? SyntaxKind.DefaultLiteralExpression : SyntaxKind.NullLiteralExpression));
        }

        return CSharpConstants.Literal(value) is { } literal
            ? SyntaxFactory.EqualsValueClause(EnumConstant(node, typeIndex, value, literal) ?? CSharpLiteralSuffix.Plain(literal))
            : null;
    }

    /// <summary>
    /// 枚举类型上的常量（形参默认值、const 字段初值）：正是某个成员的值时写成员名（源码 <c>Ease ease = Ease.OutSine</c>），
    /// 对不上（标志位组合）写转换 <c>(BindingFlags)52</c>——直接写数编不过（CS0266）。类型不是值类型定义时为 null
    /// （基元在类型图里不是值类型定义节点；别的值类型按 C# 规则没有非空常量默认值，到这里的就是枚举）。
    /// </summary>
    private ExpressionSyntax? EnumConstant(Il2CppTypeNode? node, int typeIndex, object value, ExpressionSyntax literal)
    {
        int definition;
        string renderedEnumType;
        if (node is { Kind: Il2CppTypeGraph.ValueType, TypeDefinitionIndex: { } directDef }
            && directDef >= 0
            && directDef < model.Types.Length)
        {
            definition = directDef;
            renderedEnumType = naming.Render(typeIndex);
        }
        else if (node is { Kind: Il2CppTypeGraph.GenericInstance, TypeDefinitionIndex: { } genericDef, Arguments: [{ Kind: Il2CppTypeGraph.ValueType, TypeDefinitionIndex: { } innerDef }] }
            && genericDef >= 0
            && genericDef < model.Types.Length
            && model.Types[genericDef] is { Namespace: "System", Name: "Nullable`1" }
            && innerDef >= 0
            && innerDef < model.Types.Length)
        {
            // Nullable<Enum> 默认形参值（如 `E? mode = E.Default`）：取出内层枚举定义渲染枚举常量，避免发成裸整数（CS1750）。
            definition = innerDef;
            var nullableRendered = naming.Render(typeIndex);
            renderedEnumType = nullableRendered.EndsWith('?') ? nullableRendered[..^1] : nullableRendered;
        }
        else
        {
            return null;
        }

        var enumType = SyntaxFactory.ParseTypeName(renderedEnumType);
        return EnumMemberNamer.TryMemberOf(model, naming, model.Types[definition], value, out var member)
            ? SyntaxFactory.MemberAccessExpression(
                SyntaxKind.SimpleMemberAccessExpression,
                enumType,
                SyntaxFactory.IdentifierName(CSharpNames.Identifier(member, "Value")))
            : SyntaxFactory.CastExpression(enumType, SyntaxFactory.ParenthesizedExpression(literal));
    }

    private MemberDeclarationSyntax? Field(MetadataTypeMembers type, MetadataFieldMember field, ExpressionSyntax? initializer = null)
    {
        var fieldAttrs = naming.Node(field.TypeIndex)?.Attributes ?? 0;
        var modifiers = new List<SyntaxToken>();
        switch (fieldAttrs & FieldAccessMask)
        {
            case 0x01:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.PrivateKeyword));
                break;
            case 0x02:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.PrivateKeyword));
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ProtectedKeyword));
                break;
            case 0x03:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.InternalKeyword));
                break;
            case 0x04:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ProtectedKeyword));
                break;
            case 0x05:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ProtectedKeyword));
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.InternalKeyword));
                break;
            case 0x06:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.PublicKeyword));
                break;
            default:
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.PrivateKeyword));
                break;
        }

        var attributeLists = FieldAttributeLists(type, field, fieldAttrs);

        // C# 定长缓冲区字段：`[FixedBuffer(typeof(byte), 16)]` -> `public unsafe fixed byte data[16];`
        if (type.IsValueType
            && (fieldAttrs & (FieldStatic | FieldLiteral)) == 0
            && attributes?.GetFixedBuffer(type.Index, field.Token) is { Length: > 0 } fixedBuffer
            && IsLegalFixedBufferElement(naming.Render(fixedBuffer.ElementTypeIndex), out var fixedElementType))
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.FixedKeyword));
            var fixedDeclarator = SyntaxFactory.VariableDeclarator(Identifier(field.Name, "field"))
                .WithArgumentList(SyntaxFactory.BracketedArgumentList(SyntaxFactory.SingletonSeparatedList(
                    SyntaxFactory.Argument(SyntaxFactory.LiteralExpression(
                        SyntaxKind.NumericLiteralExpression,
                        SyntaxFactory.Literal(fixedBuffer.Length))))));
            return SyntaxFactory
                .FieldDeclaration(
                    SyntaxFactory.VariableDeclaration(SyntaxFactory.ParseTypeName(fixedElementType))
                        .WithVariables(SyntaxFactory.SingletonSeparatedList(fixedDeclarator)))
                .WithAttributeLists(attributeLists)
                .WithModifiers(SyntaxFactory.TokenList(modifiers));
        }

        var constant = naming.FieldConstant(field.Index);
        var decimalConstant = constant is null
            && (fieldAttrs & FieldStatic) != 0
            && (fieldAttrs & FieldInitOnly) != 0
            ? attributes?.GetDecimalConstant(type.Index, field.Token)
            : null;
        if (decimalConstant is not null)
        {
            constant = decimalConstant.Value;
        }

        // const 必须有初值。取不到值就退成 static readonly：宁可少一个语义，也不产出编不过的
        // 声明（`const int X;` 是错的）。[DecimalConstant] 对应的 static readonly decimal 也还原成 const decimal。
        if (((fieldAttrs & FieldLiteral) != 0 || decimalConstant is not null) && constant is not null)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.ConstKeyword));
        }
        else
        {
            if ((fieldAttrs & FieldStatic) != 0 || (fieldAttrs & FieldLiteral) != 0)
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.StaticKeyword));
            }

            if ((fieldAttrs & FieldInitOnly) != 0)
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword));
            }
            else if (IsVolatileField(type, field))
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.VolatileKeyword));
            }

            if ((fieldAttrs & (FieldStatic | FieldLiteral)) == 0
                && (fieldAttrs & FieldAccessMask) != 0x01
                && attributes?.IsRequiredMember(type.Index, field.Token) == true)
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.RequiredKeyword));
            }
        }

        var declarator = SyntaxFactory.VariableDeclarator(Identifier(field.Name, "field"));
        if (constant is not null && modifiers.Any(token => token.IsKind(SyntaxKind.ConstKeyword)))
        {
            var literal = CSharpConstants.Literal(constant);
            if (literal is not null)
            {
                declarator = declarator.WithInitializer(SyntaxFactory.EqualsValueClause(
                    EnumConstant(naming.Node(field.TypeIndex), field.TypeIndex, constant, literal) is { } named
                        ? named
                        : CSharpLiteralSuffix.Plain(literal)));
            }
            else
            {
                // 无法写成编译期常量字面量时退回 static readonly，绝不向 EqualsValueClause 传 null 崩掉整个程序集导出。
                modifiers.RemoveAll(token => token.IsKind(SyntaxKind.ConstKeyword));
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.StaticKeyword));
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword));
            }
        }
        else if (initializer is not null)
        {
            declarator = declarator.WithInitializer(SyntaxFactory.EqualsValueClause(initializer));
        }

        var fieldNode = naming.Node(field.TypeIndex);
        TypeSyntax fieldTypeSyntax = SyntaxFactory.ParseTypeName(naming.Render(field.TypeIndex));
        if (fieldNode is { ByRef: true } or { Kind: Il2CppTypeGraph.ByRefKind })
        {
            // C# 11 `ref struct` 中的 `ref T` / `ref readonly T` 字段：Roslyn 语法树中表示为 RefTypeSyntax。
            var refType = SyntaxFactory.RefType(fieldTypeSyntax);
            if (HasRequiredModifier(field.TypeIndex, "System.Runtime.CompilerServices", "IsReadOnlyAttribute")
                || attributes?.HasFieldAttribute(type.Index, field.Token, "System.Runtime.CompilerServices", "IsReadOnlyAttribute") == true)
            {
                refType = refType.WithReadOnlyKeyword(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword));
            }

            fieldTypeSyntax = refType;
        }

        return SyntaxFactory
            .FieldDeclaration(
                SyntaxFactory.VariableDeclaration(fieldTypeSyntax)
                    .WithVariables(SyntaxFactory.SingletonSeparatedList(declarator)))
            .WithAttributeLists(attributeLists)
            .WithModifiers(SyntaxFactory.TokenList(modifiers));
    }

    private static bool IsLegalFixedBufferElement(string rendered, out string elementType)
    {
        elementType = rendered switch
        {
            "bool" or "System.Boolean" => "bool",
            "byte" or "System.Byte" => "byte",
            "sbyte" or "System.SByte" => "sbyte",
            "short" or "System.Int16" => "short",
            "ushort" or "System.UInt16" => "ushort",
            "int" or "System.Int32" => "int",
            "uint" or "System.UInt32" => "uint",
            "long" or "System.Int64" => "long",
            "ulong" or "System.UInt64" => "ulong",
            "char" or "System.Char" => "char",
            "float" or "System.Single" => "float",
            "double" or "System.Double" => "double",
            _ => string.Empty
        };
        return elementType.Length > 0;
    }

    private SyntaxList<AttributeListSyntax> FieldAttributeLists(MetadataTypeMembers type, MetadataFieldMember field, int fieldAttrs)
    {
        var lists = new List<AttributeListSyntax>();
        var isStatic = (fieldAttrs & (FieldStatic | FieldLiteral)) != 0;
        if (!isStatic && attributes?.IsSerializeField(type.Index, field.Token) == true)
        {
            lists.Add(SimpleAttribute("UnityEngine.SerializeField"));
        }

        if (!isStatic && attributes?.IsSerializeReference(type.Index, field.Token) == true)
        {
            lists.Add(SimpleAttribute("UnityEngine.SerializeReference"));
        }

        if (!isStatic && ((fieldAttrs & FieldNotSerialized) != 0 || attributes?.IsNonSerialized(type.Index, field.Token) == true))
        {
            lists.Add(SimpleAttribute("System.NonSerialized"));
        }

        if (isStatic && (fieldAttrs & FieldLiteral) == 0 && attributes?.IsThreadStatic(type.Index, field.Token) == true)
        {
            lists.Add(SimpleAttribute("System.ThreadStatic"));
        }

        if (!isStatic && attributes?.GetFieldOffset(type.Index, field.Token) is { } offset)
        {
            lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.InteropServices.FieldOffset"),
                    SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.AttributeArgument(
                            SyntaxFactory.LiteralExpression(SyntaxKind.NumericLiteralExpression, SyntaxFactory.Literal(offset)))))))));
        }

        if (attributes?.GetMarshalAsUnmanagedType(type.Index, field.Token) is { } unmanagedType
            && UnmanagedTypeSyntax(unmanagedType) is { } unmanagedExpr)
        {
            lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.InteropServices.MarshalAs"),
                    SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.AttributeArgument(unmanagedExpr)))))));
        }

        AddObsoleteAttribute(lists, type.Index, field.Token);
        return SyntaxFactory.List(lists);
    }

    /// <summary>
    /// 继承来的成员替类型实现接口属性时（<c>Component.transform</c> 实现 <c>IAbilityCaster.transform</c>），C# 编译器生成 private 的桥接方法
    /// <c>AnyRPG.IAbilityCaster.get_transform</c>，metadata 里只有方法、没有属性行。照方法发成 <c>Transform IAbilityCaster.get_transform()</c>
    /// 编不过（CS0683：显式实现的方法不能实现访问器）。按「接口限定名.属性名」把这类访问器并成一条属性记录，交给属性那条路发成显式接口属性。
    /// 只认无参 getter / 单参 setter；带下标的（<c>get_Item(int)</c>）不在这里。
    /// </summary>
    private IEnumerable<MetadataPropertyMember> BridgedInterfaceProperties(MetadataTypeMembers type, HashSet<int> accessors)
    {
        var bridged = new Dictionary<string, (int Get, int Set)>(StringComparer.Ordinal);
        foreach (var method in Range(type.Methods, model.Methods))
        {
            if (accessors.Contains(method.Index) || Explicit(method, method.Name) is null)
            {
                continue;
            }

            var mark = LastTopLevelDot(method.Name);
            if (mark <= 0 || mark >= method.Name.Length - 1)
            {
                continue;
            }

            var member = method.Name[(mark + 1)..];
            var relative = method.Index - type.Methods.Start;
            if (member.StartsWith("get_", StringComparison.Ordinal) && member.Length > 4 && method.ParameterCount == 0)
            {
                var key = method.Name[..(mark + 1)] + member[4..];
                bridged[key] = (relative, bridged.TryGetValue(key, out var known) ? known.Set : -1);
            }
            else if (member.StartsWith("set_", StringComparison.Ordinal) && member.Length > 4 && method.ParameterCount == 1)
            {
                var key = method.Name[..(mark + 1)] + member[4..];
                bridged[key] = (bridged.TryGetValue(key, out var known) ? known.Get : -1, relative);
            }
        }

        return bridged.Select(entry => new MetadataPropertyMember(-1, entry.Key, entry.Value.Get, entry.Value.Set, 0, 0));
    }

    private MemberDeclarationSyntax? Property(
        MetadataTypeMembers type,
        MetadataPropertyMember property,
        Bodies bodies,
        bool isInterface,
        HashSet<int> accessors,
        Dictionary<string, string> backing)
    {
        // property 的 get/set 记的是"相对本类型 methodStart 的序号"，不是全局方法下标。
        var getter = Accessor(type, property.Get);
        var setter = Accessor(type, property.Set);
        var source = getter ?? setter;
        if (source is null)
        {
            return null;
        }

        isInterface = isInterface && IsSlot(source);
        var propertyType = getter is not null
            ? naming.Render(getter.ReturnTypeIndex)
            : SetterValueType(setter!);
        if ((getter?.ParameterCount ?? 0) > 0 || (setter?.ParameterCount ?? 0) > 1)
        {
            return Indexer(type, property, getter, setter, bodies, isInterface, accessors);
        }

        if (getter is not null)
        {
            accessors.Add(getter.Index);
        }

        if (setter is not null)
        {
            accessors.Add(setter.Index);
        }

        // 属性本身按访问器里更宽的那个写，另一个窄的单独标出来：源码里的
        // `public X { get; private set; }` 就是这么来的。
        var owner = getter is null || Access(setter) > Access(getter) ? setter! : getter;
        var isAuto = backing.ContainsValue(property.Name);
        var externProperty = !isAuto && ExternProperty(getter, setter, isInterface);
        var canStructReadOnly = type.IsValueType
            && !isInterface
            && !externProperty
            && (owner.Flags & MethodStatic) == 0
            && attributes?.IsReadOnlyStruct(type.Index) != true;
        var getterReadOnly = canStructReadOnly && getter is not null && attributes?.IsReadOnlyMethod(type.Index, getter.Token) == true;
        var setterReadOnly = canStructReadOnly && setter is not null && attributes?.IsReadOnlyMethod(type.Index, setter.Token) == true;
        var explicitSpecifier = Explicit(source.Name) ?? Explicit(property.Name);
        var propertyReadOnly = canStructReadOnly
            && explicitSpecifier is null
            && !(isAuto && setter is not null)
            && (getter is null || getterReadOnly)
            && (setter is null || setterReadOnly)
            && (getterReadOnly || setterReadOnly);
        var list = new List<AccessorDeclarationSyntax>();
        if (getter is not null)
        {
            list.Add(Accessor(
                SyntaxKind.GetAccessorDeclaration,
                type,
                getter,
                bodies,
                isInterface,
                isAuto,
                owner,
                externProperty: externProperty,
                isReadOnlyAccessor: !propertyReadOnly && getterReadOnly));
        }
        else if (isAuto && !isInterface)
        {
            // 自动属性必须有 get（CS8051）：后备字段在、取值器不在，是托管代码裁剪把没人调的取值器删了
            // （UIElements `private BaseSlider<T> slider { get; set; }` 只剩 set_slider）。源码里它在，补回来。
            list.Add(SyntaxFactory.AccessorDeclaration(SyntaxKind.GetAccessorDeclaration).WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken)));
        }

        if (setter is not null)
        {
            // C# (ECMA-334 / CS8341)：`readonly struct` 的自动实现实例属性只允许 `init;` 不允许 `set;`；
            // IL2CPP 元数据可能剥离 setter 返回类型上的 `modreq(IsExternalInit)`，此处按只读结构体不变量兜底为 `init;`。
            var isReadOnlyStruct = attributes?.IsReadOnlyStruct(type.Index) == true;
            var isInstanceProperty = (owner.Flags & MethodStatic) == 0;
            var setterKind = IsInitOnlySetter(type, setter) || (isAuto && isInstanceProperty && isReadOnlyStruct)
                ? SyntaxKind.InitAccessorDeclaration
                : SyntaxKind.SetAccessorDeclaration;
            list.Add(Accessor(
                setterKind,
                type,
                setter,
                bodies,
                isInterface,
                isAuto,
                owner,
                externProperty: externProperty,
                isReadOnlyAccessor: !propertyReadOnly && setterReadOnly));
        }

        var propertyName = explicitSpecifier is not null && property.Name.Contains('.', StringComparison.Ordinal)
            ? Member(property.Name)
            : property.Name;
        var propAttrs = new List<AttributeListSyntax>();
        AddObsoleteAttribute(propAttrs, type.Index, property.Token);
        // 自动属性迁移后备字段上的 Unity/序列化特性为 `[field: SerializeField]` / `[field: NonSerialized]` / `[field: SerializeReference]`。
        if (isAuto)
        {
            var backingFieldName = backing.FirstOrDefault(kv => kv.Value == property.Name).Key;
            if (!string.IsNullOrEmpty(backingFieldName))
            {
                var backingField = Range(type.Fields, model.Fields).FirstOrDefault(f => f.Name == backingFieldName);
                if (backingField is not null)
                {
                    var bfAttrs = naming.Node(backingField.TypeIndex)?.Attributes ?? 0;
                    var isStaticField = (bfAttrs & (FieldStatic | FieldLiteral)) != 0;
                    if (!isStaticField)
                    {
                        var fieldTarget = SyntaxFactory.AttributeTargetSpecifier(SyntaxFactory.Token(SyntaxKind.FieldKeyword));
                        if (attributes?.IsSerializeField(type.Index, backingField.Token) == true)
                        {
                            propAttrs.Add(SimpleAttribute("UnityEngine.SerializeField").WithTarget(fieldTarget));
                        }

                        if (attributes?.IsSerializeReference(type.Index, backingField.Token) == true)
                        {
                            propAttrs.Add(SimpleAttribute("UnityEngine.SerializeReference").WithTarget(fieldTarget));
                        }

                        if ((bfAttrs & FieldNotSerialized) != 0 || attributes?.IsNonSerialized(type.Index, backingField.Token) == true)
                        {
                            propAttrs.Add(SimpleAttribute("System.NonSerialized").WithTarget(fieldTarget));
                        }
                    }
                }
            }
        }

        var declaration = SyntaxFactory
            .PropertyDeclaration(
                getter is not null ? ReturnType(type, getter) : SyntaxFactory.ParseTypeName(propertyType),
                Identifier(propertyName, "Property"))
            .WithAttributeLists(SyntaxFactory.List(propAttrs))
            .WithAccessorList(SyntaxFactory.AccessorList(SyntaxFactory.List(list)));
        if (explicitSpecifier is { } specifier)
        {
            return declaration.WithExplicitInterfaceSpecifier(specifier);
        }

        var propModifiers = ExternModifiers(MethodModifiers(type, owner, isInterface, includeStructReadOnly: false), externProperty);
        if (propertyReadOnly)
        {
            propModifiers.Add(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword));
        }

        if ((owner.Flags & MethodStatic) == 0
            && !isInterface
            && property.Token != 0
            && Access(owner) != MethodPrivate
            && setter is not null
            && attributes?.IsRequiredMember(type.Index, property.Token) == true)
        {
            propModifiers.Add(SyntaxFactory.Token(SyntaxKind.RequiredKeyword));
        }

        return declaration.WithModifiers(SyntaxFactory.TokenList(propModifiers));
    }

    /// <summary>访问级别的宽窄：il2cpp 的访问位就是按 private &lt; … &lt; public 递增的。</summary>
    private static int Access(MetadataMethodMember? method) =>
        method is null ? -1 : method.Flags & MethodAccessMask;

    private static List<SyntaxToken> Accessibility(int flags) =>
        (flags & MethodAccessMask) switch
        {
            0x02 =>
            [
                SyntaxFactory.Token(SyntaxKind.PrivateKeyword),
                SyntaxFactory.Token(SyntaxKind.ProtectedKeyword)
            ],
            0x03 => [SyntaxFactory.Token(SyntaxKind.InternalKeyword)],
            0x04 => [SyntaxFactory.Token(SyntaxKind.ProtectedKeyword)],
            0x05 =>
            [
                SyntaxFactory.Token(SyntaxKind.ProtectedKeyword),
                SyntaxFactory.Token(SyntaxKind.InternalKeyword)
            ],
            0x06 => [SyntaxFactory.Token(SyntaxKind.PublicKeyword)],
            _ => [SyntaxFactory.Token(SyntaxKind.PrivateKeyword)]
        };

    /// <summary>
    /// 带形参的属性是索引器（C# 只能这样声明，metadata 里一般叫 Item）。调用处按 <c>get_X(i)</c> / <c>set_X(i, v)</c> 写成了 <c>x[i]</c>，
    /// 声明也得是 <c>this[…]</c>（SimpleJSON 的 <c>JSONNode this[string aKey]</c>）；写成 get_Item / set_Item 两个方法时调用处编不过（CS0021）。
    /// 形参按 get 的（只有 set 时按 set 去掉末尾的 value）。静态的（C# 里没有）或 get / set 的下标个数对不上时退回方法。
    /// </summary>
    private MemberDeclarationSyntax? Indexer(
        MetadataTypeMembers type,
        MetadataPropertyMember property,
        MetadataMethodMember? getter,
        MetadataMethodMember? setter,
        Bodies bodies,
        bool isInterface,
        HashSet<int> accessors)
    {
        var source = getter ?? setter!;
        var arity = getter?.ParameterCount ?? source.ParameterCount - 1;
        if (arity < 1
            || setter is not null && setter.ParameterCount != arity + 1
            || ((getter?.Flags ?? 0) & MethodStatic) != 0
            || ((setter?.Flags ?? 0) & MethodStatic) != 0)
        {
            return null;
        }

        var parameters = Parameters(type, source, bodies.Emitted.GetValueOrDefault(source.Index), count: arity);
        if (parameters.Parameters.Count != arity)
        {
            return null;
        }

        var names = parameters.Parameters.Select(parameter => parameter.Identifier.ValueText).ToList();
        if (getter is not null)
        {
            accessors.Add(getter.Index);
        }

        if (setter is not null)
        {
            accessors.Add(setter.Index);
        }

        var owner = getter is null || Access(setter) > Access(getter) ? setter! : getter;
        var externIndexer = ExternProperty(getter, setter, isInterface);
        var canStructReadOnly = type.IsValueType
            && !isInterface
            && !externIndexer
            && attributes?.IsReadOnlyStruct(type.Index) != true;
        var getterReadOnly = canStructReadOnly && getter is not null && attributes?.IsReadOnlyMethod(type.Index, getter.Token) == true;
        var setterReadOnly = canStructReadOnly && setter is not null && attributes?.IsReadOnlyMethod(type.Index, setter.Token) == true;
        var explicitIndexer = Explicit(source.Name);
        var indexerReadOnly = canStructReadOnly
            && explicitIndexer is null
            && (getter is null || getterReadOnly)
            && (setter is null || setterReadOnly)
            && (getterReadOnly || setterReadOnly);
        var list = new List<AccessorDeclarationSyntax>();
        if (getter is not null)
        {
            list.Add(Accessor(SyntaxKind.GetAccessorDeclaration, type, getter, bodies, isInterface, isAuto: false, owner, names, externIndexer, isReadOnlyAccessor: !indexerReadOnly && getterReadOnly));
        }

        if (setter is not null)
        {
            var setterKind = IsInitOnlySetter(type, setter)
                ? SyntaxKind.InitAccessorDeclaration
                : SyntaxKind.SetAccessorDeclaration;
            list.Add(Accessor(setterKind, type, setter, bodies, isInterface, isAuto: false, owner, names, externIndexer, isReadOnlyAccessor: !indexerReadOnly && setterReadOnly));
        }

        var valueType = getter is not null
            ? naming.Render(getter.ReturnTypeIndex)
            : setter!.ParameterStart + arity is var last && last >= 0 && last < model.Parameters.Length
                ? naming.Render(model.Parameters[last].TypeIndex)
                : "object";
        var indexerAttrs = new List<AttributeListSyntax>();
        if (property.Token != 0
            && attributes?.GetIndexerName(type.Index, property.Token) is { } customIndexerName)
        {
            indexerAttrs.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.CompilerServices.IndexerName"),
                    SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.AttributeArgument(
                            SyntaxFactory.LiteralExpression(SyntaxKind.StringLiteralExpression, SyntaxFactory.Literal(customIndexerName)))))))));
        }

        AddObsoleteAttribute(indexerAttrs, type.Index, property.Token);
        var declaration = SyntaxFactory
            .IndexerDeclaration(getter is not null ? ReturnType(type, getter) : SyntaxFactory.ParseTypeName(valueType))
            .WithAttributeLists(SyntaxFactory.List(indexerAttrs))
            .WithParameterList(SyntaxFactory.BracketedParameterList(parameters.Parameters))
            .WithAccessorList(SyntaxFactory.AccessorList(SyntaxFactory.List(list)));
        if (explicitIndexer is { } specifier)
        {
            return declaration.WithExplicitInterfaceSpecifier(specifier);
        }

        var indexerModifiers = ExternModifiers(MethodModifiers(type, owner, isInterface, includeStructReadOnly: false), externIndexer);
        if (indexerReadOnly)
        {
            indexerModifiers.Add(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword));
        }

        return declaration.WithModifiers(SyntaxFactory.TokenList(indexerModifiers));
    }

    private static List<SyntaxToken> ExternModifiers(List<SyntaxToken> modifiers, bool isExtern)
    {
        if (isExtern)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.ExternKeyword));
        }

        return modifiers;
    }

    /// <summary>属性 / 索引器的访问器全是 extern（且不是接口、不是抽象的）：属性本身写 <c>extern</c>，访问器不写体。</summary>
    private static bool ExternProperty(MetadataMethodMember? getter, MetadataMethodMember? setter, bool isInterface) =>
        !isInterface
        && (getter ?? setter) is not null
        && (getter is null || IsExtern(getter) && (getter.Flags & MethodAbstract) == 0)
        && (setter is null || IsExtern(setter) && (setter.Flags & MethodAbstract) == 0);

    private AccessorDeclarationSyntax Accessor(
        SyntaxKind kind,
        MetadataTypeMembers type,
        MetadataMethodMember method,
        Bodies bodies,
        bool isInterface,
        bool isAuto,
        MetadataMethodMember owner,
        IReadOnlyList<string>? indices = null,
        bool externProperty = false,
        bool isReadOnlyAccessor = false)
    {
        var accessor = SyntaxFactory.AccessorDeclaration(kind);
        var accessorModifiers = new List<SyntaxToken>();
        // 比属性本身窄的那个访问器要写出自己的访问级别。
        if (Access(method) < Access(owner))
        {
            accessorModifiers.AddRange(Accessibility(method.Flags));
        }

        if (isReadOnlyAccessor)
        {
            accessorModifiers.Add(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword));
        }

        if (accessorModifiers.Count > 0)
        {
            accessor = accessor.WithModifiers(SyntaxFactory.TokenList(accessorModifiers));
        }

        // 自动属性：访问器就是读写后备字段，写成 `{ get; set; }` 与源码一致，也比一份
        // `return this.<X>k__BackingField;` 更准——那个字段本来就不该出现在源码里。
        if (isAuto || isInterface || (method.Flags & MethodAbstract) != 0)
        {
            return accessor.WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken));
        }

        // extern 属性的访问器没有体（`public extern float time { [MethodImpl(MethodImplOptions.InternalCall)] get; }`）。
        // 属性上的 extern 由 ExternProperty 决定：C# 不许一个访问器有体、另一个没有，所以两个访问器都是 extern 才这样写。
        if (externProperty && IsExtern(method))
        {
            return accessor
                .WithAttributeLists(ExternAttributes(type, method))
                .WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken));
        }

        var body = Body(type, method, bodies, rename: kind is SyntaxKind.SetAccessorDeclaration or SyntaxKind.InitAccessorDeclaration, indices);
        return accessor.WithBody(body);
    }

    private string SetterValueType(MetadataMethodMember setter) =>
        setter.ParameterCount > 0
        && setter.ParameterStart >= 0
        && setter.ParameterStart < model.Parameters.Length
            ? naming.Render(model.Parameters[setter.ParameterStart].TypeIndex)
            : "object";

    private MetadataMethodMember? Accessor(MetadataTypeMembers type, int relative)
    {
        if (relative < 0)
        {
            return null;
        }

        var index = type.Methods.Start + relative;
        return index >= 0 && index < model.Methods.Length ? model.Methods[index] : null;
    }

    private MemberDeclarationSyntax? Event(
        MetadataTypeMembers type,
        MetadataEventMember @event,
        Bodies bodies,
        HashSet<int> accessors,
        bool hasBackingField,
        out bool emittedAsFieldLike)
    {
        emittedAsFieldLike = false;
        var add = Accessor(type, @event.Add);
        var remove = Accessor(type, @event.Remove);
        if (add is null || remove is null)
        {
            return null;
        }

        accessors.Add(add.Index);
        accessors.Add(remove.Index);
        var isInterface = (type.Flags & TypeInterface) != 0 && IsSlot(add);
        var isAbstract = isInterface || (add.Flags & MethodAbstract) != 0;
        var explicitSpecifier = Explicit(add, @event.Name) ?? Explicit(add, add.Name);

        // 自定义事件（非接口/非抽象、类型上没有同名后备字段）：
        // 只要源码没有同名后备字段，它就必然是自定义事件 `{ add { ... } remove { ... } }`；
        // 即使 add/remove 反编译失败，也应保留自定义事件壳（内含未反编译占位）而非降级成字段式事件（防 CS0070/CS0071 及丢失自定义语义）。
        // 仅当纯桩模式（bodies.Emitted.Count == 0 && bodies.Failures.Count == 0 && bodies.Addresses.Count == 0）且非显式接口事件时，
        // 仍按轻量字段式事件发射以保持桩简洁。
        var isStubOnly = bodies.Emitted.Count == 0 && bodies.Failures.Count == 0 && bodies.Addresses.Count == 0;
        if (!isAbstract
            && !hasBackingField
            && (explicitSpecifier is not null || !isStubOnly))
        {
            var eventName = explicitSpecifier is not null && @event.Name.Contains('.', StringComparison.Ordinal)
                ? Member(@event.Name)
                : @event.Name;
            var accessorList = SyntaxFactory.AccessorList(SyntaxFactory.List(
            [
                SyntaxFactory.AccessorDeclaration(SyntaxKind.AddAccessorDeclaration)
                    .WithBody(Body(type, add, bodies, rename: true)),
                SyntaxFactory.AccessorDeclaration(SyntaxKind.RemoveAccessorDeclaration)
                    .WithBody(Body(type, remove, bodies, rename: true))
            ]));
            var custom = SyntaxFactory.EventDeclaration(
                    SyntaxFactory.ParseTypeName(naming.Render(@event.TypeIndex)),
                    Identifier(eventName, "Event"))
                .WithAccessorList(accessorList);
            return explicitSpecifier is { } specifier
                ? custom.WithExplicitInterfaceSpecifier(specifier)
                : custom.WithModifiers(SyntaxFactory.TokenList(MethodModifiers(type, add, isInterface)));
        }

        // 接口、抽象或字段式事件：`{ add; remove; }` 在接口里不合法；字段式事件的 add/remove 只是 Delegate.Combine/Remove + CAS。
        emittedAsFieldLike = true;
        return SyntaxFactory.EventFieldDeclaration(
            SyntaxFactory.VariableDeclaration(
                    SyntaxFactory.ParseTypeName(naming.Render(@event.TypeIndex)))
                .WithVariables(
                    SyntaxFactory.SingletonSeparatedList(
                        SyntaxFactory.VariableDeclarator(Identifier(@event.Name, "Event")))))
            .WithModifiers(SyntaxFactory.TokenList(MethodModifiers(type, add, isInterface)));
    }

    private MemberDeclarationSyntax? Method(
        MetadataTypeMembers type,
        MetadataMethodMember method,
        Bodies bodies,
        bool isInterface,
        bool soleConstructor = false)
    {
        var body = bodies.Emitted.GetValueOrDefault(method.Index);
        var parameters = Parameters(
            type,
            method,
            body,
            optionalDefaults: method.Name is ".ctor" && NeedsParameterlessConstruction(type));
        // 扩展方法：有 metadata 的 [ExtensionAttribute] 时对任意顶层非泛型静态类的静态方法标 `this`；
        // 无特性目录时保留对 GetAwaiter(x) 的兼容规则。
        var isTopLevelStaticClass = (method.Flags & MethodStatic) != 0
            && (type.Flags & TypeAbstract) != 0
            && (type.Flags & TypeSealed) != 0
            && type.DeclaringTypeIndex < 0
            && naming.OwnParameters(type.Index).IsDefaultOrEmpty;
        if (isTopLevelStaticClass
            && parameters.Parameters.Count > 0
            && !parameters.Parameters[0].Modifiers.Any(SyntaxKind.ThisKeyword)
            && !parameters.Parameters[0].Modifiers.Any(SyntaxKind.OutKeyword)
            && !parameters.Parameters[0].Modifiers.Any(SyntaxKind.ParamsKeyword)
            && parameters.Parameters[0].Default is null
            && parameters.Parameters[0].Type is not PointerTypeSyntax
            && (attributes?.IsExtensionMethod(type.Index, method.Token) == true
                || (method.Name == "GetAwaiter" && parameters.Parameters.Count == 1)))
        {
            var first = parameters.Parameters[0];
            var withThis = first.WithModifiers(first.Modifiers.Insert(0, SyntaxFactory.Token(SyntaxKind.ThisKeyword)));
            parameters = parameters.WithParameters(parameters.Parameters.Replace(first, withThis));
        }

        var modifiers = MethodModifiers(type, method, isInterface);
        var isAbstract = isInterface || (method.Flags & MethodAbstract) != 0;
        var isExtern = !isAbstract && IsExtern(method);
        if (isExtern)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.ExternKeyword));
        }

        if (method.Name is ".ctor")
        {
            var ctorAttrs = new List<AttributeListSyntax>();
            if (attributes?.IsSetsRequiredMembers(type.Index, method.Token) == true)
            {
                ctorAttrs.Add(SimpleAttribute("System.Diagnostics.CodeAnalysis.SetsRequiredMembers"));
            }

            AddObsoleteAttribute(ctorAttrs, type.Index, method.Token);
            var constructor = SyntaxFactory
                .ConstructorDeclaration(Name(type))
                .WithAttributeLists(SyntaxFactory.List(ctorAttrs))
                .WithModifiers(SyntaxFactory.TokenList(
                    modifiers.Where(token => !IsInheritance(token))))
                .WithParameterList(parameters);
            if (isExtern)
            {
                // `public extern String(char[] value);`：体在运行时里（mscorlib 的 String 构造）。
                return constructor
                    .WithAttributeLists(SyntaxFactory.List(ctorAttrs.Concat(ExternAttributes(type, method))))
                    .WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken));
            }

            if (body?.Initializer is { } initializer)
            {
                constructor = constructor.WithInitializer(
                    DeclaredTypeParameters(initializer, type, method, body.InstanceArguments, body.InstanceShared));
            }

            var constructorBody = WithoutBaseCall(Body(type, method, bodies, rename: false));
            // 空的、唯一的、无参的、访问级别和编译器默认的一样（非抽象类 public、抽象类 protected）：
            // 源码里不写，C# 编译器生成的就是它（ECMA-334 §15.11.5）。
            return constructorBody.Statements.Count == 0
                && ctorAttrs.Count == 0
                && body?.Initializer is null
                && method.ParameterCount == 0
                && soleConstructor
                && !type.IsValueType
                && !NeedsParameterlessConstruction(type)
                && Access(method) == ((type.Flags & TypeAbstract) != 0 ? 0x04 : 0x06)
                    ? null
                    : constructor.WithBody(constructorBody);
        }

        if (method.Name is ".cctor")
        {
            var staticBody = Body(type, method, bodies, rename: false);
            // beforefieldinit 说明源码没有显式静态构造器，只有静态字段初始化器；写回字段之后剩空的就不发。
            return staticBody.Statements.Count == 0
                && (type.Flags & TypeBeforeFieldInit) != 0
                && bodies.Emitted.ContainsKey(method.Index)
                    ? null
                    : SyntaxFactory
                        .ConstructorDeclaration(Name(type))
                        .AddModifiers(SyntaxFactory.Token(SyntaxKind.StaticKeyword))
                        .WithBody(staticBody);
        }

        if (IsDestructor(type, method))
        {
            return SyntaxFactory
                .DestructorDeclaration(Name(type))
                .WithBody(WithoutBaseFinalize(Body(type, method, bodies, rename: false)));
        }

        var isStaticInterfaceOperator = (type.Flags & TypeInterface) != 0 && (method.Flags & MethodStatic) != 0;
        if ((!isAbstract || isStaticInterfaceOperator)
            && !isExtern
            && naming.Parameters(method.GenericContainerIndex).IsDefaultOrEmpty
            && OperatorOf(
                type,
                method,
                [.. Enumerable.Range(method.ParameterStart, Math.Max(method.ParameterCount, 0))
                    .Select(index => index >= 0 && index < model.Parameters.Length
                        ? naming.Node(model.Parameters[index].TypeIndex)
                        : null)],
                naming.Node(method.ReturnTypeIndex),
                model,
                naming.Render) is { } sugar)
        {
            return Operator(
                type,
                method,
                sugar,
                parameters,
                isAbstract ? null : Body(type, method, bodies, rename: false),
                modifiers);
        }

        var declaration = SyntaxFactory
            .MethodDeclaration(ReturnType(type, method), Identifier(method.Name, "UnknownMethod"))
            .WithParameterList(parameters);
        var emittedBody = Body(type, method, bodies, rename: false);
        if ((ContainsAwait(emittedBody) || bodies.Emitted.GetValueOrDefault(method.Index) is { IsAsync: true })
            && modifiers.All(token => !token.IsKind(SyntaxKind.AsyncKeyword)))
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.AsyncKeyword));
        }
        var specifier = Explicit(method, method.Name);
        if (specifier is not null)
        {
            var explicitModifiers = modifiers
                .Where(token => token.IsKind(SyntaxKind.AsyncKeyword) || token.IsKind(SyntaxKind.UnsafeKeyword))
                .ToList();
            declaration = declaration
                .WithExplicitInterfaceSpecifier(specifier)
                .WithIdentifier(Identifier(Member(method.Name), "UnknownMethod"));
            if (explicitModifiers.Count > 0)
            {
                declaration = declaration.WithModifiers(SyntaxFactory.TokenList(explicitModifiers));
            }
        }
        else
        {
            declaration = declaration.WithModifiers(SyntaxFactory.TokenList(modifiers));
        }

        if (naming.Parameters(method.GenericContainerIndex) is { Length: > 0 } generics)
        {
            var records = naming.GenericParameters(method.GenericContainerIndex);
            declaration = declaration.WithTypeParameterList(TypeParameters(generics, records, variant: false));
            // 重写方法和显式接口实现的约束从被重写的那个继承，C# 不许重复写接口/基类约束（CS0460），
            // 但对值类型约束的 `T?` 必须保留 `where T : struct`（防 CS0453）。
            if (specifier is null && modifiers.All(token => !token.IsKind(SyntaxKind.OverrideKeyword)))
            {
                declaration = declaration.WithConstraintClauses(Constraints(type.Index, generics, records));
            }
            else if (OverrideConstraints(generics, records) is { Count: > 0 } overrideClauses)
            {
                declaration = declaration.WithConstraintClauses(overrideClauses);
            }
        }

        var methodAttrs = new List<AttributeListSyntax>();
        if (isExtern)
        {
            methodAttrs.AddRange(ExternAttributes(type, method));
        }

        if (attributes is not null)
        {
            foreach (var symbol in attributes.GetConditionalSymbols(type.Index, method.Token))
            {
                methodAttrs.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                    SyntaxFactory.Attribute(
                        SyntaxFactory.ParseName("System.Diagnostics.Conditional"),
                        SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(
                            SyntaxFactory.AttributeArgument(
                                SyntaxFactory.LiteralExpression(SyntaxKind.StringLiteralExpression, SyntaxFactory.Literal(symbol)))))))));
            }
        }

        AddObsoleteAttribute(methodAttrs, type.Index, method.Token);
        if (methodAttrs.Count > 0)
        {
            declaration = declaration.WithAttributeLists(SyntaxFactory.List(methodAttrs));
        }

        return isAbstract || isExtern
            ? declaration.WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken))
            : declaration.WithBody(emittedBody);
    }

    /// <summary>
    /// 源码里没有体的方法：icall（<c>[MethodImpl(MethodImplOptions.InternalCall)] extern</c>，implFlags 的 InternalCall 位）和 P/Invoke
    /// （<c>[DllImport] extern</c>，flags 的 PinvokeImpl 位）。两个位都在 metadata 里（ECMA-335 II.23.1.10 / II.23.1.11）。
    /// 二进制里它们各有一段 il2cpp 生成的包装体（<c>static ftn; if (!ftn) ftn = il2cpp_codegen_resolve_icall("…"); return ftn(实参)</c>、
    /// P/Invoke 的封送与 <c>il2cpp_codegen_resolve_pinvoke</c>）——那是运行时的胶水，不是源码；照它反编译出来的是
    /// <c>call.indirect(实参, load.unknown(缓存指针的那一格))</c>（UnityEngine 各模块里几乎每个 extern 成员一处）。
    /// </summary>
    private static bool IsExtern(MetadataMethodMember method) =>
        (method.Flags & MethodPInvoke) != 0 || (method.ImplementationFlags & MethodImplInternalCall) != 0;

    /// <summary>icall 写 <c>[MethodImpl(MethodImplOptions.InternalCall)]</c>；P/Invoke 从 metadata 的自定义特性还原 <c>[DllImport("...", ...)]</c>。</summary>
    private SyntaxList<AttributeListSyntax> ExternAttributes(MetadataTypeMembers type, MetadataMethodMember method)
    {
        var lists = new List<AttributeListSyntax>();
        if ((method.ImplementationFlags & MethodImplInternalCall) != 0)
        {
            lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.CompilerServices.MethodImpl"),
                    SyntaxFactory.AttributeArgumentList(SyntaxFactory.SingletonSeparatedList(SyntaxFactory.AttributeArgument(
                        SyntaxFactory.ParseExpression("System.Runtime.CompilerServices.MethodImplOptions.InternalCall"))))))));
        }

        if ((method.Flags & MethodPInvoke) != 0
            && attributes?.GetDllImport(type.Index, method.Token) is { } dllImport
            && !string.IsNullOrEmpty(dllImport.DllName))
        {
            var dllName = dllImport.DllName;
            var args = new List<AttributeArgumentSyntax>
            {
                SyntaxFactory.AttributeArgument(
                    SyntaxFactory.LiteralExpression(SyntaxKind.StringLiteralExpression, SyntaxFactory.Literal(dllName)))
            };
            if (!string.IsNullOrEmpty(dllImport?.EntryPoint))
            {
                args.Add(NamedAttributeArgument(
                    "EntryPoint",
                    SyntaxFactory.LiteralExpression(SyntaxKind.StringLiteralExpression, SyntaxFactory.Literal(dllImport.EntryPoint))));
            }

            if (dllImport?.CallingConvention is { } cc && CallingConventionSyntax(cc) is { } ccExpr)
            {
                args.Add(NamedAttributeArgument("CallingConvention", ccExpr));
            }

            if (dllImport?.CharSet is { } cs && CharSetSyntax(cs) is { } csExpr)
            {
                args.Add(NamedAttributeArgument("CharSet", csExpr));
            }

            if (dllImport?.ExactSpelling == true)
            {
                args.Add(NamedAttributeArgument("ExactSpelling", SyntaxFactory.LiteralExpression(SyntaxKind.TrueLiteralExpression)));
            }

            if (dllImport?.SetLastError == true)
            {
                args.Add(NamedAttributeArgument("SetLastError", SyntaxFactory.LiteralExpression(SyntaxKind.TrueLiteralExpression)));
            }

            lists.Add(SyntaxFactory.AttributeList(SyntaxFactory.SingletonSeparatedList(
                SyntaxFactory.Attribute(
                    SyntaxFactory.ParseName("System.Runtime.InteropServices.DllImport"),
                    SyntaxFactory.AttributeArgumentList(SyntaxFactory.SeparatedList(args))))));
        }

        return SyntaxFactory.List(lists);
    }

    /// <summary>
    /// metadata 里的运算符方法写回运算符声明。C# 编译器把 <c>public static implicit operator LocalizedString(string term)</c>
    /// 编成 specialname 的静态方法 <c>op_Implicit</c>；外壳照普通方法写成 <c>public static LocalizedString op_Implicit(string term)</c>，
    /// 调用点按运算符写出的 <c>locString = "shop_open"</c> / <c>a != null</c> 就没有声明接得住（CS0029、CS0019），
    /// 而调用点写成 <c>JSONNode.op_Inequality(d, null)</c> 又不是源码。判据只用 metadata：静态、public、specialname、
    /// 名字在运算符表里、形参个数对、按值传；再加 C# 对声明的约束（与调用点 <see cref="CSharpOperators.Classify"/> 同一套）：
    /// 二元运算符至少一侧是宿主类型；一元运算符的操作数是宿主，<c>++</c>/<c>--</c> 还要返回宿主；转换运算符两端不同、
    /// 一端是宿主、两端都不是 object（可空值类型按去掉可空之后比：<c>implicit operator int?(JSONNode aNode)</c> 合法）。
    /// 二元 / 一元运算符的可空操作数（<c>Foo?</c>）调用点不写成运算符，外壳也留成方法。
    /// </summary>
    internal static CSharpOperators.Operator? OperatorOf(
        MetadataTypeMembers type,
        MetadataMethodMember method,
        IReadOnlyList<Il2CppTypeNode?> parameters,
        Il2CppTypeNode? returned,
        MetadataMemberModel model,
        Func<Il2CppTypeNode, string> render)
    {
        if ((method.Flags & MethodStatic) == 0
            || (method.Flags & MethodSpecialName) == 0
            || (method.Flags & MethodAccessMask) != MethodPublic
            || CSharpOperators.Shape(method.Name) is not { } shape
            || parameters.Count != shape.Arity
            || returned is null
            // C# 7.2+ 允许运算符参数带 `in` 修饰符（byref 且仅带 ParameterIn），仅拒绝 ref / out / 指针。
            || parameters.Any(parameter =>
                parameter is null
                || parameter.Kind == Il2CppTypeGraph.Ptr
                || ((parameter.ByRef || parameter.Kind == Il2CppTypeGraph.ByRefKind)
                    && !((parameter.Attributes & ParameterIn) != 0 && (parameter.Attributes & ParameterOut) == 0))))
        {
            return null;
        }

        var operands = parameters.Select(parameter => parameter!).ToArray();
        bool Owner(Il2CppTypeNode node) =>
            node.TypeDefinitionIndex == type.Index
            && (node.Kind is Il2CppTypeGraph.Class or Il2CppTypeGraph.ValueType
                || node.Kind == Il2CppTypeGraph.GenericInstance
                    && node.Arguments.All(argument => argument.Kind == Il2CppTypeGraph.Var));
        bool Nullable(Il2CppTypeNode node) =>
            node.Kind == Il2CppTypeGraph.GenericInstance
            && node.TypeDefinitionIndex is { } definition
            && model.TypeAt(definition) is { Namespace: "System", Name: "Nullable`1" };
        bool Value(Il2CppTypeNode node) => node.Kind != Il2CppTypeGraph.Void && !Nullable(node);
        Il2CppTypeNode Underlying(Il2CppTypeNode node) => Nullable(node) && node.Arguments is [var inner] ? inner : node;
        bool Converts(Il2CppTypeNode node) =>
            Underlying(node) is var core && core.Kind is not (Il2CppTypeGraph.Void or ObjectKind) && !Nullable(core);
        var found = shape.Kind switch
        {
            CSharpOperators.Kind.Conversion =>
                Converts(returned)
                && Converts(operands[0])
                && render(Underlying(returned)) != render(Underlying(operands[0]))
                && (Owner(returned) || Owner(operands[0])),
            CSharpOperators.Kind.Binary => operands.All(Value) && operands.Any(Owner),
            _ =>
                Owner(operands[0])
                && (!CSharpOperators.MustProduceOwner(shape.Token) || Owner(returned))
        };
        return found ? new CSharpOperators.Operator(shape.Kind, shape.Token, method.Name) : null;
    }

    /// <summary><c>Il2CppTypeEnum.IL2CPP_TYPE_OBJECT</c>：签名里的 <c>object</c>。</summary>
    private const int ObjectKind = 0x1C;

    private MemberDeclarationSyntax Operator(
        MetadataTypeMembers type,
        MetadataMethodMember method,
        CSharpOperators.Operator sugar,
        ParameterListSyntax parameters,
        BlockSyntax? body,
        List<SyntaxToken> baseModifiers)
    {
        var isInterface = (type.Flags & TypeInterface) != 0;
        var modList = new List<SyntaxToken>();
        if (!isInterface)
        {
            modList.Add(SyntaxFactory.Token(SyntaxKind.PublicKeyword));
            modList.Add(SyntaxFactory.Token(SyntaxKind.StaticKeyword));
        }
        else
        {
            modList.AddRange(baseModifiers);
            if (!modList.Any(t => t.IsKind(SyntaxKind.StaticKeyword)))
            {
                modList.Insert(0, SyntaxFactory.Token(SyntaxKind.StaticKeyword));
            }
        }

        var modifiers = SyntaxFactory.TokenList(modList);
        var isChecked = CSharpOperators.IsChecked(sugar.MetadataName);
        if (sugar.Kind == CSharpOperators.Kind.Conversion)
        {
            var conv = SyntaxFactory
                .ConversionOperatorDeclaration(
                    SyntaxFactory.Token(sugar.Token == "implicit" ? SyntaxKind.ImplicitKeyword : SyntaxKind.ExplicitKeyword),
                    ReturnType(type, method))
                .WithModifiers(modifiers)
                .WithParameterList(parameters);
            if (isChecked)
            {
                conv = conv.WithCheckedKeyword(SyntaxFactory.Token(SyntaxKind.CheckedKeyword));
            }

            return body is null
                ? conv.WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken))
                : conv.WithBody(body);
        }

        var op = SyntaxFactory
            .OperatorDeclaration(
                ReturnType(type, method),
                SyntaxFactory.Token(SyntaxFactory.ParseToken(sugar.Token).Kind()))
            .WithModifiers(modifiers)
            .WithParameterList(parameters);
        if (isChecked)
        {
            op = op.WithCheckedKeyword(SyntaxFactory.Token(SyntaxKind.CheckedKeyword));
        }

        return body is null
            ? op.WithSemicolonToken(SyntaxFactory.Token(SyntaxKind.SemicolonToken))
            : op.WithBody(body);
    }

    private sealed record InitializerPlan(Bodies Bodies, Dictionary<string, ExpressionSyntax> Fields);

    /// <summary>
    /// 构造器开头的字段初始化写回字段声明（<c>private bool _closed = true;</c>、<c>List&lt;T&gt; _items = new List&lt;T&gt;();</c>）。
    /// 判据全来自 metadata：实例的只在类型只有一个实例构造器时写回（多个构造器各抄一份，分不清）；静态的只在类型带
    /// beforefieldinit（源码没有显式静态构造器）、<c>.cctor</c> 整个体都是初始化时写回。字段得在本类型里、静态性对得上、
    /// 不是 const；值有副作用时还得按字段声明的先后出现（C# 按声明顺序执行初始化器）。碰到自动属性的后备字段整段不动
    /// （属性初始化器要属性确实发成自动属性的形状才写得上）。值类型、接口、编译器生成的类型不动。
    /// </summary>
    private InitializerPlan PlanFieldInitializers(
        MetadataTypeMembers type,
        Bodies bodies,
        bool isInterface,
        Dictionary<string, string> backing)
    {
        var fields = new Dictionary<string, ExpressionSyntax>(StringComparer.Ordinal);
        var none = new InitializerPlan(bodies, fields);
        if (isInterface
            || type.IsValueType
            || IsCompilerGeneratedNestedType(type.Name)
            || NeedsParameterlessConstruction(type))
        {
            return none;
        }

        var declared = Range(type.Fields, model.Fields)
            .Select((field, index) => (field, index))
            .GroupBy(pair => pair.field.Name, StringComparer.Ordinal)
            .Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.Single(), StringComparer.Ordinal);
        var replaced = new Dictionary<int, CSharpMethodBody>();
        var methods = Range(type.Methods, model.Methods).ToArray();
        var constructors = methods.Where(method => method.Name == ".ctor" && (method.Flags & MethodStatic) == 0).ToArray();
        if (constructors.Length == 1)
        {
            Take(constructors[0], isStatic: false);
        }
        else if (constructors.Length > 1)
        {
            // 多构造器类：所有非 `: this(...)` 构造器在调用 `: base(...)` 前若具有完全一致的字段初始化前缀，
            // 将该公共前缀提回字段声明（否则留在构造体里会在基类虚调用后才执行，引发 NullReferenceException！）。
            TakeSharedInstanceInitializers(constructors);
        }

        if ((type.Flags & TypeBeforeFieldInit) != 0
            && methods.FirstOrDefault(method => method.Name == ".cctor") is { } cctor
            && bodies.Emitted.GetValueOrDefault(cctor.Index)?.WithoutFieldInitializers is { Body.Statements.Count: 0 })
        {
            Take(cctor, isStatic: true);
        }

        if (replaced.Count == 0)
        {
            return none;
        }

        var emitted = bodies.Emitted.ToDictionary(pair => pair.Key, pair => pair.Value);
        foreach (var (index, body) in replaced)
        {
            emitted[index] = body;
        }

        return new InitializerPlan(bodies with { Emitted = emitted }, fields);

        void Take(MetadataMethodMember method, bool isStatic)
        {
            if (bodies.Emitted.GetValueOrDefault(method.Index) is not
                {
                    FieldInitializers: { Length: > 0 } initializers,
                    WithoutFieldInitializers: { } rest
                })
            {
                return;
            }

            var last = -1;
            var ordered = true;
            foreach (var initializer in initializers)
            {
                if (!declared.TryGetValue(initializer.Field, out var entry) || backing.ContainsKey(initializer.Field))
                {
                    return;
                }

                var attributes = naming.Node(entry.field.TypeIndex)?.Attributes ?? 0;
                if (((attributes & FieldStatic) != 0) != isStatic || (attributes & FieldLiteral) != 0)
                {
                    return;
                }

                ordered &= entry.index > last;
                last = entry.index;
            }

            if (!ordered && !initializers.All(initializer => initializer.Pure))
            {
                return;
            }

            foreach (var initializer in initializers)
            {
                var analysed = bodies.Emitted.GetValueOrDefault(method.Index);
                fields[initializer.Field] = DeclaredTypeParameters(initializer.Value, type, analysed?.InstanceArguments ?? [], analysed?.InstanceShared ?? []);
            }

            replaced[method.Index] = rest;
        }

        void TakeSharedInstanceInitializers(MetadataMethodMember[] ctors)
        {
            var baseChained = new List<(MetadataMethodMember Method, CSharpMethodBody Body)>();
            foreach (var ctor in ctors)
            {
                if (bodies.Emitted.GetValueOrDefault(ctor.Index) is not { } emittedCtor)
                {
                    return;
                }

                // `: this(...)` 构造器不重复执行字段初始化器。
                if (emittedCtor.Initializer?.IsKind(SyntaxKind.ThisConstructorInitializer) == true)
                {
                    continue;
                }

                if (emittedCtor.FieldInitializers.IsDefaultOrEmpty
                    || emittedCtor.WithoutFieldInitializers is null)
                {
                    return;
                }

                baseChained.Add((ctor, emittedCtor));
            }

            if (baseChained.Count == 0)
            {
                return;
            }

            var firstInits = baseChained[0].Body.FieldInitializers;
            // 仅当全部 `: base(...)` 构造器具有完全相同的字段初始化器序列时安全提回。
            foreach (var (_, otherBody) in baseChained.Skip(1))
            {
                if (otherBody.FieldInitializers.Length != firstInits.Length)
                {
                    return;
                }

                for (var idx = 0; idx < firstInits.Length; idx++)
                {
                    if (!string.Equals(firstInits[idx].Field, otherBody.FieldInitializers[idx].Field, StringComparison.Ordinal)
                        || !string.Equals(
                            firstInits[idx].Value.NormalizeWhitespace().ToFullString(),
                            otherBody.FieldInitializers[idx].Value.NormalizeWhitespace().ToFullString(),
                            StringComparison.Ordinal))
                    {
                        return;
                    }
                }
            }

            var last = -1;
            var ordered = true;
            foreach (var initializer in firstInits)
            {
                if (!declared.TryGetValue(initializer.Field, out var entry) || backing.ContainsKey(initializer.Field))
                {
                    return;
                }

                var fieldAttrs = naming.Node(entry.field.TypeIndex)?.Attributes ?? 0;
                if ((fieldAttrs & (FieldStatic | FieldLiteral)) != 0)
                {
                    return;
                }

                ordered &= entry.index > last;
                last = entry.index;
            }

            if (!ordered && !firstInits.All(initializer => initializer.Pure))
            {
                return;
            }

            var sampleBody = baseChained[0].Body;
            foreach (var initializer in firstInits)
            {
                fields[initializer.Field] = DeclaredTypeParameters(initializer.Value, type, sampleBody.InstanceArguments, sampleBody.InstanceShared);
            }

            foreach (var (ctor, emittedCtor) in baseChained)
            {
                replaced[ctor.Index] = emittedCtor.WithoutFieldInitializers!;
            }
        }
    }

    /// <summary>
    /// 构造函数里对基类无参构造的那一句调用。C# 的 <c>: base()</c> 是隐式的。
    /// il2cpp 留下的是 <c>Invoke("call.unknown", this, Base._ctor)</c> 或
    /// <c>CallUnknown(".ctor", this)</c>；带实参的 <c>base(x)</c> 不动。
    /// </summary>
    /// <summary>
    /// 析构函数：C# 编译器把 <c>~T() { … }</c> 编成覆写 Object.Finalize 的 family 虚方法，体是 <c>try { … } finally { base.Finalize(); }</c>。
    /// 照普通方法写出来既不是源码，也编不过（CS0249 不许覆写 Finalize，CS0250 不许调 base.Finalize）。
    /// </summary>
    private bool IsDestructor(MetadataTypeMembers type, MetadataMethodMember method) =>
        method.Name == "Finalize"
        && method.ParameterCount == 0
        && !type.IsValueType
        && (method.Flags & (MethodVirtual | MethodNewSlot | MethodAbstract | MethodStatic)) == MethodVirtual
        && Access(method) == 0x04
        && naming.Parameters(method.GenericContainerIndex).IsDefaultOrEmpty;

    private static BlockSyntax WithoutBaseFinalize(BlockSyntax body)
    {
        var count = body.Statements.Count;
        if (count == 0)
        {
            return body;
        }

        var last = body.Statements[count - 1];
        if (last is TryStatementSyntax { Catches.Count: 0, Finally.Block.Statements: { Count: 1 } finalizer, Block: var guarded }
            && IsBaseFinalize(finalizer[0]))
        {
            return body.WithStatements(body.Statements.RemoveAt(count - 1).AddRange(guarded.Statements));
        }

        return IsBaseFinalize(last) ? body.WithStatements(body.Statements.RemoveAt(count - 1)) : body;
    }

    private static bool IsBaseFinalize(StatementSyntax statement) =>
        statement is ExpressionStatementSyntax
        {
            Expression: InvocationExpressionSyntax
            {
                ArgumentList.Arguments.Count: 0,
                Expression: MemberAccessExpressionSyntax { Expression: BaseExpressionSyntax, Name.Identifier.ValueText: "Finalize" }
            }
        };

    private static BlockSyntax WithoutBaseCall(BlockSyntax body) =>
        body.WithStatements(
            SyntaxFactory.List(body.Statements.Where(statement => !IsParameterlessBaseCtor(statement))));

    private static bool IsParameterlessBaseCtor(StatementSyntax statement)
    {
        if (statement is not ExpressionStatementSyntax
            {
                Expression: InvocationExpressionSyntax invoke
            })
        {
            return false;
        }

        var name = invoke.Expression switch
        {
            MemberAccessExpressionSyntax { Name: SimpleNameSyntax simple } =>
                simple.Identifier.ValueText,
            GenericNameSyntax generic => generic.Identifier.ValueText,
            IdentifierNameSyntax identifier => identifier.Identifier.ValueText,
            _ => ""
        };
        if (name is not ("Invoke" or "InvokeVoid" or "CallUnknown"))
        {
            return false;
        }

        var hasThis = false;
        var hasCtor = false;
        var extras = 0;
        foreach (var argument in invoke.ArgumentList.Arguments)
        {
            switch (argument.Expression)
            {
                case ThisExpressionSyntax:
                    hasThis = true;
                    break;
                case LiteralExpressionSyntax literal
                    when literal.Token.ValueText is "call.unknown" or "call.indirect":
                    break;
                case LiteralExpressionSyntax literal when literal.Token.ValueText is ".ctor":
                    hasCtor = true;
                    break;
                case MemberAccessExpressionSyntax
                {
                    Name.Identifier.ValueText: "_ctor" or ".ctor" or "ctor"
                }:
                    hasCtor = true;
                    break;
                case IdentifierNameSyntax { Identifier.ValueText: "_ctor" }:
                    hasCtor = true;
                    break;
                default:
                    extras++;
                    break;
            }
        }

        return hasThis && (hasCtor || name == "CallUnknown") && extras == 0;
    }

    private static bool IsInheritance(SyntaxToken token) =>
        token.IsKind(SyntaxKind.VirtualKeyword)
        || token.IsKind(SyntaxKind.OverrideKeyword)
        || token.IsKind(SyntaxKind.AbstractKeyword)
        || token.IsKind(SyntaxKind.SealedKeyword)
        || token.IsKind(SyntaxKind.StaticKeyword);

    /// <summary>
    /// 方法体：反编译出来了就用它，没出来就留一句抛出，并把地址与原因写在注释里——读的人得
    /// 知道这里少的是什么，而不是以为这个方法本来就是空的。
    /// </summary>
    /// <summary>
    /// 方法体里的泛型形参在事实库里只有位置（<see cref="FactDbSemanticAdapters"/> 写成 <c>T</c> / <c>T1</c> / <c>T2</c>…），声明的名字在 metadata
    /// 的泛型容器里：<c>GetViewport&lt;t&gt;()</c>、<c>ToEnum&lt;TEnum&gt;()</c> 的体以前写着 <c>typeof(T)</c>、<c>sizeof(T)</c>（CS0246）。
    /// 只有一层泛型时占位指的就是那一层，类型位置上的占位换成那一层声明的名字（与形参表同一个清洗）。两层都泛型时分不出占位是哪一层的，
    /// 体里有叫占位名的局部 / 形参时也不动。
    /// </summary>
    private BlockSyntax DeclaredTypeParameters(
        BlockSyntax body,
        MetadataTypeMembers type,
        MetadataMethodMember method,
        ImmutableArray<string> instance,
        ImmutableArray<bool> shared)
    {
        var own = naming.Parameters(method.GenericContainerIndex);
        var outer = naming.Parameters(type.GenericContainerIndex);
        if (own.IsDefaultOrEmpty && outer.IsDefaultOrEmpty)
        {
            return body;
        }

        if (own.IsDefaultOrEmpty && instance.Length == outer.Length)
        {
            body = (BlockSyntax)new InstanceTypeArguments(instance, shared, [.. outer.Select(name => CSharpNames.Identifier(name, "T"))], OwnAndEnclosingNames(type)).Visit(body);
        }

        var names = new Dictionary<string, string>(StringComparer.Ordinal);
        if (!own.IsDefaultOrEmpty && !outer.IsDefaultOrEmpty)
        {
            // 双重泛型 C<T>.M<U>：方法级占位 TM/TM1… 始终无歧义映射到 own；
            // 仅当方法体实际使用了消歧后的 TM 占位时，才把 T/T1… 映射到 outer（若体里只有裸 T 且无 TM，分不清来自类还是方法，保留不动）。
            var usesMethodPlaceholders = body.DescendantTokens().Any(token =>
                token.IsKind(SyntaxKind.IdentifierToken)
                && (token.ValueText == "TM"
                    || (token.ValueText.Length > 2 && token.ValueText.StartsWith("TM", StringComparison.Ordinal) && char.IsDigit(token.ValueText[2]))));
            if (usesMethodPlaceholders)
            {
                for (var slot = 0; slot < outer.Length; slot++)
                {
                    names[slot == 0 ? "T" : $"T{slot}"] = CSharpNames.Identifier(outer[slot], "T");
                }
            }

            for (var slot = 0; slot < own.Length; slot++)
            {
                names[slot == 0 ? "TM" : $"TM{slot}"] = CSharpNames.Identifier(own[slot], "T");
            }
        }
        else
        {
            var declared = own.IsDefaultOrEmpty ? outer : own;
            for (var slot = 0; slot < declared.Length; slot++)
            {
                names[slot == 0 ? "T" : $"T{slot}"] = CSharpNames.Identifier(declared[slot], "T");
            }
        }

        if (body.DescendantTokens().Any(token => token.IsKind(SyntaxKind.IdentifierToken)
                && token.Parent is VariableDeclaratorSyntax or ParameterSyntax or SingleVariableDesignationSyntax or ForEachStatementSyntax
                && names.ContainsKey(token.ValueText)))
        {
            return body;
        }

        return (BlockSyntax)new TypeParameterPlaceholders(names).Visit(body);
    }

    /// <summary>构造器初始化器（<c>: this(...)</c> / <c>: base(...)</c>）里的泛型占位同样换成声明名。</summary>
    private ConstructorInitializerSyntax DeclaredTypeParameters(
        ConstructorInitializerSyntax initializer,
        MetadataTypeMembers type,
        MetadataMethodMember method,
        ImmutableArray<string> instance,
        ImmutableArray<bool> shared)
    {
        var own = naming.Parameters(method.GenericContainerIndex);
        var outer = naming.Parameters(type.GenericContainerIndex);
        if (own.IsDefaultOrEmpty && outer.IsDefaultOrEmpty)
        {
            return initializer;
        }

        if (own.IsDefaultOrEmpty && instance.Length == outer.Length)
        {
            initializer = (ConstructorInitializerSyntax)new InstanceTypeArguments(
                instance,
                shared,
                [.. outer.Select(name => CSharpNames.Identifier(name, "T"))],
                OwnAndEnclosingNames(type)).Visit(initializer);
        }

        var names = new Dictionary<string, string>(StringComparer.Ordinal);
        if (!own.IsDefaultOrEmpty && !outer.IsDefaultOrEmpty)
        {
            for (var slot = 0; slot < outer.Length; slot++)
            {
                names[slot == 0 ? "T" : $"T{slot}"] = CSharpNames.Identifier(outer[slot], "T");
            }

            for (var slot = 0; slot < own.Length; slot++)
            {
                names[slot == 0 ? "TM" : $"TM{slot}"] = CSharpNames.Identifier(own[slot], "T");
            }
        }
        else
        {
            var declared = own.IsDefaultOrEmpty ? outer : own;
            for (var slot = 0; slot < declared.Length; slot++)
            {
                names[slot == 0 ? "T" : $"T{slot}"] = CSharpNames.Identifier(declared[slot], "T");
            }
        }

        return (ConstructorInitializerSyntax)new TypeParameterPlaceholders(names).Visit(initializer);
    }

    /// <summary>字段初值是从构造体里提出来的，体里的占位同样要换成这个类型声明的名字（<c>_dic = new Dictionary&lt;T, T1&gt;()</c>）。</summary>
    private ExpressionSyntax DeclaredTypeParameters(ExpressionSyntax value, MetadataTypeMembers type, ImmutableArray<string> instance, ImmutableArray<bool> shared)
    {
        var declared = naming.Parameters(type.GenericContainerIndex);
        if (declared.IsDefaultOrEmpty)
        {
            return value;
        }

        var names = new Dictionary<string, string>(StringComparer.Ordinal);
        for (var slot = 0; slot < declared.Length; slot++)
        {
            names[slot == 0 ? "T" : $"T{slot}"] = CSharpNames.Identifier(declared[slot], "T");
        }

        value = (ExpressionSyntax)new TypeParameterPlaceholders(names).Visit(value);
        return instance.Length == declared.Length
            ? (ExpressionSyntax)new InstanceTypeArguments(instance, shared, [.. declared.Select(name => CSharpNames.Identifier(name, "T"))], OwnAndEnclosingNames(type)).Visit(value)
            : value;
    }

    /// <summary>这个类型自己和它外面各层声明时用的名字：体里写「本类型的这个实例」时泛型名的标识符只能是其中之一。</summary>
    private HashSet<string> OwnAndEnclosingNames(MetadataTypeMembers type)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        MetadataTypeMembers? level = type;
        for (var depth = 0; depth < 16 && level is not null; depth++)
        {
            names.Add(Name(level));
            level = model.DeclaringTypes.TryGetValue(level.Index, out var outer) ? model.TypeAt(outer) : null;
        }

        return names;
    }

    /// <summary>
    /// 体是按某个实例分析的（只有值类型实参的泛型类没有共享体，<c>KeyedPriorityQueue&lt;uint, object, ulong&gt;</c>），类型外壳上那是 <c>K, V, P</c>。
    /// 实参表和这个实例一模一样的（类型自己、嵌套类型）写回形参；别的泛型上和实例里唯一一个非 object 实参相同的也是那个形参（<c>Comparer&lt;ulong&gt;.Default</c> 是 <c>Comparer&lt;P&gt;.Default</c>）。
    ///
    /// 实例的每一位都是共享占位（<paramref name="shared"/>：按引用类型共享的 object、完全共享的占位类型）时，这份体就是泛型定义本身：
    /// RGCTX 里取出来的类型已经按定义自己的形参写了（按位置的 <c>T</c> / <c>T1</c>，见 <c>ClassRgctxEntry</c>），实例的写法什么也说明不了——
    /// 而完全共享的占位类型打印出来也是 <c>T</c>。<c>Promise&lt;T, U&gt;</c> 的实例 <c>&lt;object, 占位&gt;</c> 写出来是 <c>object, T</c>：
    /// 以前体里每个按位置的 <c>T</c>（第 0 个形参）都被认成「实例的第 1 位」换成了 <c>U</c>——<c>new WeakReference&lt;U&gt;(target)</c>、<c>Func&lt;U, U&gt;</c>，
    /// 编得过的地方就是错的类型。所以这种体里不逐个认；整张实参表一样的也只认本类型和它外层的名字（体里按实例写的「本类型」，
    /// 别的泛型碰巧写成 <c>&lt;object, T&gt;</c> 的是它自己）。有一位是具体类型的实例（按那个类型特化过的代码）照旧。
    /// </summary>
    private sealed class InstanceTypeArguments(
        ImmutableArray<string> instance,
        ImmutableArray<bool> shared,
        ImmutableArray<string> declared,
        IReadOnlySet<string> owners) : CSharpSyntaxRewriter
    {
        private readonly bool _definition = shared.Length == instance.Length && shared.Length > 0 && shared.All(item => item);

        public override SyntaxNode? VisitGenericName(GenericNameSyntax node)
        {
            var visited = (GenericNameSyntax)base.VisitGenericName(node)!;
            var arguments = visited.TypeArgumentList.Arguments;
            if ((!_definition || owners.Contains(visited.Identifier.ValueText))
                && arguments.Select(argument => argument.ToString()).SequenceEqual(instance))
            {
                return visited.WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList<TypeSyntax>(declared.Select(SyntaxFactory.IdentifierName))));
            }

            if (_definition)
            {
                return visited;
            }

            var ownerOrElementHelper = owners.Contains(visited.Identifier.ValueText)
                || visited.Identifier.ValueText is "Comparer" or "EqualityComparer" or "IComparer" or "IEqualityComparer"
                    or "Nullable" or "KeyValuePair" or "ArraySegment" or "Span" or "ReadOnlySpan" or "Memory" or "ReadOnlyMemory";
            var replaced = arguments.Select(argument =>
            {
                var text = argument.ToString();
                if (text == "object" || instance.Count(item => item == text) != 1)
                {
                    return argument;
                }

                // 对于非宿主/非元素助手容器（如 `List<int>`、`Dictionary<string, float>`），
                // 绝不把常见基元类型实参（int/float/bool/string 等）盲目替换成外层泛型形参 TKey/TValue！
                if (!ownerOrElementHelper && IsCommonConcretePrimitive(text))
                {
                    return argument;
                }

                return (TypeSyntax)SyntaxFactory.IdentifierName(declared[instance.IndexOf(text)]);
            }).ToArray();
            return replaced.SequenceEqual(arguments)
                ? visited
                : visited.WithTypeArgumentList(SyntaxFactory.TypeArgumentList(SyntaxFactory.SeparatedList(replaced)));
        }

        private static bool IsCommonConcretePrimitive(string text) =>
            text is "bool" or "byte" or "sbyte" or "short" or "ushort" or "char"
                or "int" or "uint" or "long" or "ulong" or "nint" or "nuint"
                or "float" or "double" or "decimal" or "string";
    }

    private sealed class TypeParameterPlaceholders(IReadOnlyDictionary<string, string> names) : CSharpSyntaxRewriter
    {
        public override SyntaxNode? VisitIdentifierName(IdentifierNameSyntax node) =>
            names.TryGetValue(node.Identifier.ValueText, out var name) && SyntaxFacts.IsInTypeOnlyContext(node)
                ? node.WithIdentifier(SyntaxFactory.Identifier(name).WithTriviaFrom(node.Identifier))
                : base.VisitIdentifierName(node);
    }

    private BlockSyntax Body(
        MetadataTypeMembers type,
        MetadataMethodMember method,
        Bodies bodies,
        bool rename,
        IReadOnlyList<string>? indices = null)
    {
        // 状态机没有折回宿主方法、输出还引用着它时只保留声明：MoveNext 的体是为内联进宿主分析的
        // （this 已按宿主改写、状态分发保留原样），单独发出来既读不懂也编不过。
        if (method.Name == "MoveNext" && DisplayClassLambdaFolding.IsStateMachineName(type.Name))
        {
            return SyntaxFactory.Block(
                SyntaxFactory.ParseStatement(
                        "throw new System.NotImplementedException("
                        + $"\"{Escape(type.FullName)}::MoveNext 未折回宿主方法\");")
                    .WithLeadingTrivia(
                        SyntaxFactory.Comment(
                            "// 状态机没有折回宿主方法：这里只保留声明，体依赖宿主上下文，单独发出来是错的")));
        }

        if (bodies.Emitted.GetValueOrDefault(method.Index) is { } emitted)
        {
            var body = DeclaredTypeParameters(emitted.Body, type, method, emitted.InstanceArguments, emitted.InstanceShared);
            if (indices is not null)
            {
                // 索引器：下标形参按声明的名字，set 的最后一个固定叫 value；体里用的名字不同就在开头接上。
                var aliases = emitted.ParameterNames
                    .Select((name, slot) => (name, declared: slot < indices.Count ? indices[slot] : rename ? "value" : null))
                    .Where(item => item.declared is not null && item.name != item.declared)
                    .Select(item => SyntaxFactory.ParseStatement($"var {item.name} = {item.declared};"))
                    .ToList();
                return aliases.Count == 0 ? body : body.WithStatements(body.Statements.InsertRange(0, aliases));
            }

            // set／add／remove 的形参在 C# 里固定叫 value，反编译时它叫什么都得接上去。
            if (rename
                && emitted.ParameterNames is [var first, ..]
                && first != "value")
            {
                body = body.WithStatements(
                    body.Statements.Insert(
                        0,
                        SyntaxFactory.ParseStatement($"var {first} = value;")));
            }

            return body;
        }

        var reason = bodies.Failures.GetValueOrDefault(method.Index);
        var address = bodies.Addresses.GetValueOrDefault(method.Index);
        var note = address != 0
            ? $"// 未反编译：0x{address:X}"
            : "// 未反编译：这个方法在本二进制里没有机器码（抽象、接口或被裁剪）";
        return SyntaxFactory.Block(
            SyntaxFactory.ParseStatement(
                    "throw new System.NotImplementedException("
                    + $"\"{Escape(type.FullName)}::{Escape(method.Name)} 未反编译\");")
                .WithLeadingTrivia(
                    SyntaxFactory.Comment(
                        string.IsNullOrEmpty(reason) ? note : $"{note}：{Escape(reason)}")));
    }

    /// <summary>
    /// 方法体自己（不算嵌在里面的 lambda / 局部函数，那些的 await 让 lambda 变 async）有没有 await。
    /// 按语法节点找：这时的树还没排版，`ToFullString()` 里 `await` 和操作数之间没有空格。
    /// </summary>
    private static bool ContainsAwait(BlockSyntax body) =>
        body.DescendantNodes(node =>
                node is not LambdaExpressionSyntax
                    and not AnonymousMethodExpressionSyntax
                    and not LocalFunctionStatementSyntax)
            .OfType<AwaitExpressionSyntax>()
            .Any();

    private static string Escape(string value) =>
        value.Replace("\\", "/", StringComparison.Ordinal)
            .Replace("\"", "'", StringComparison.Ordinal)
            .Replace("\r", " ", StringComparison.Ordinal)
            .Replace("\n", " ", StringComparison.Ordinal);

    /// <summary>
    /// 显式接口实现：metadata 里的名字带着接口全名（<c>System.IDisposable.Dispose</c>）。写成
    /// <c>System_IDisposable_Dispose</c> 会让接口停留在未实现状态（CS0535），得用 C# 的显式实现
    /// 语法把它接回接口上。
    /// </summary>
    /// <summary>
    /// 显式接口实现在 IL 里是 private 的实例方法（C# 编译器生成 private final virtual newslot）。名字带点、却是静态或不是 private 的方法
    /// （Mirror weaver 往 GeneratedNetworkCode 里写的 <c>public static _Read_Mirror.ReadyMessage(NetworkReader)</c>）只是 IL 许、C# 不许的名字：
    /// 照普通名字清洗，与调用处一致。写成显式实现是 CS0538 / CS0708 / CS0246，修饰符也一并丢了（sanandreas 一百多处）。
    /// </summary>
    private static ExplicitInterfaceSpecifierSyntax? Explicit(MetadataMethodMember method, string name) =>
        (method.Flags & MethodStatic) == 0 && (method.Flags & MethodAccessMask) == MethodPrivate
            ? Explicit(name)
            : null;

    private static ExplicitInterfaceSpecifierSyntax? Explicit(string name)
    {
        var mark = LastTopLevelDot(name);
        if (mark <= 0 || mark == name.Length - 1)
        {
            return null;
        }

        var qualifier = name[..mark];
        var parsed = SyntaxFactory.ParseName(qualifier);
        return parsed.ContainsDiagnostics
            ? null
            : SyntaxFactory.ExplicitInterfaceSpecifier(parsed);
    }

    private static string Member(string name)
    {
        var mark = LastTopLevelDot(name);
        return mark >= 0 && mark < name.Length - 1 ? name[(mark + 1)..] : name;
    }

    /// <summary>
    /// 按尖括号深度扫描显式接口实现名（如 <c>System.Collections.Generic.IEnumerable&lt;UnityEngine.Vector3&gt;.GetEnumerator</c>），
    /// 返回最外层（<c>angleDepth == 0</c>）的最后一个点号，避免把泛型实参内的命名空间点号误切为成员分隔符。
    /// </summary>
    internal static int LastTopLevelDot(string name)
    {
        var depth = 0;
        var last = -1;
        for (var i = 0; i < name.Length; i++)
        {
            switch (name[i])
            {
                case '<':
                    depth++;
                    break;
                case '>' when depth > 0:
                    depth--;
                    break;
                case '.' when depth == 0:
                    last = i;
                    break;
            }
        }

        return last;
    }

    /// <summary>
    /// 迭代器状态机是 class，启动方法写 <c>new d__N()</c>，但 metadata 里的构造只收
    /// <c>int state</c>。给形参默认值后无参 new 才能编过。struct 自带无参构造，不用补。
    /// </summary>
    private static bool NeedsParameterlessConstruction(MetadataTypeMembers type) =>
        !type.IsValueType
        && (DisplayClassLambdaFolding.IsStateMachineName(type.Name)
            || DisplayClassLambdaFolding.IsDisplayClassName(type.Name));

    /// <summary>
    /// 编译器生成的状态机用 private 方法去填 IEnumerator / IAsyncStateMachine。
    /// 名字没有接口前缀时，写成 public 才能对上接口。
    /// </summary>
    private static bool PromotesPrivateInterfaceMethod(
        MetadataTypeMembers type,
        MetadataMethodMember method) =>
        DisplayClassLambdaFolding.IsStateMachineName(type.Name)
        && method.Name is "MoveNext" or "SetStateMachine";

    /// <summary>
    /// 接口里只有声明的成员槽。成员在接口里不等于成员没有体：静态成员和默认实现在接口里有自己的体和修饰符
    /// （C# 8；ECMA-335 II.12.2），调用方也按静态成员去调。有没有体由 metadata 的 Abstract 位说明，不由所在类型的种类说明。
    /// </summary>
    private static bool IsSlot(MetadataMethodMember method) =>
        (method.Flags & MethodAbstract) != 0;

    private List<SyntaxToken> MethodModifiers(
        MetadataTypeMembers type,
        MetadataMethodMember method,
        bool isInterface,
        bool includeStructReadOnly = true)
    {
        if (isInterface)
        {
            // C# 11 `static abstract` 接口成员：metadata 带 Static | Abstract，绝不可丢掉 static abstract 退成实例槽！
            if ((method.Flags & MethodStatic) != 0)
            {
                return
                [
                    SyntaxFactory.Token(SyntaxKind.StaticKeyword),
                    SyntaxFactory.Token(SyntaxKind.AbstractKeyword)
                ];
            }

            return [];
        }

        // 状态机把 IEnumerator.MoveNext / IAsyncStateMachine.SetStateMachine 标成 private。
        // C# 里 private 不能满足接口；提到 public，导入的嵌套类型才能编过。
        if (PromotesPrivateInterfaceMethod(type, method))
        {
            return [SyntaxFactory.Token(SyntaxKind.PublicKeyword)];
        }

        var modifiers = Accessibility(method.Flags);
        if ((method.Flags & MethodStatic) != 0)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.StaticKeyword));
            // C# 11 `static virtual` 接口默认实现成员（非 abstract、带 Virtual 且非 Final）。
            if ((type.Flags & TypeInterface) != 0
                && (method.Flags & MethodVirtual) != 0
                && (method.Flags & MethodFinal) == 0)
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.VirtualKeyword));
            }

            return modifiers;
        }

        // 值类型不能声明新的虚槽（接口实现的 final|virtual 必须丢掉），但覆写 System.Object 的
        // Equals(object) / GetHashCode() / ToString() 必须保留 override（否则破坏虚分派并报 CS0114）。
        if (type.IsValueType)
        {
            if ((method.Flags & MethodNewSlot) == 0
                && (method.Flags & MethodVirtual) != 0
                && OverridesObjectMethod(method))
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.OverrideKeyword));
            }

            if (includeStructReadOnly
                && method.Name is not (".ctor" or ".cctor")
                && attributes?.IsReadOnlyStruct(type.Index) != true
                && attributes?.IsReadOnlyMethod(type.Index, method.Token) == true)
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.ReadOnlyKeyword));
            }

            return modifiers;
        }

        // 覆写的前提是这个方法自己是虚的：非虚的同名成员（`public new SphereCollider Collider`，返回类型都和基类的 Collider 不同）没有 NewSlot 位，
        // 只看「没开新槽 + 基类有同名虚成员」会写成 override（actor-controller BodySphere / BodyCapsule，CS1715）。
        // C# 9+ 协变返回覆写（`public override Derived Clone()`）在 IL 中同时带 Virtual | NewSlot 以及 [PreserveBaseOverridesAttribute]
        // 或在派生类 VTable 中覆写基类同签名不同返回类型的虚槽，同样必须发射 override 而非 virtual！
        var reuse = (method.Flags & MethodNewSlot) == 0 && (method.Flags & (MethodVirtual | MethodAbstract)) != 0;
        var covariantOverride = (method.Flags & MethodNewSlot) != 0
            && (method.Flags & MethodVirtual) != 0
            && (attributes?.IsPreserveBaseOverrides(type.Index, method.Token) == true
                || OverridesCovariantly(type, method));
        var overrides = (reuse && Overrides(type, method)) || covariantOverride;
        if ((method.Flags & MethodAbstract) != 0)
        {
            // 抽象覆写（`public abstract override void Foo();`）：只写 override 会触发 CS0501（无方法体却不带 abstract）。
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.AbstractKeyword));
            if (overrides)
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.OverrideKeyword));
            }

            return modifiers;
        }

        if (overrides)
        {
            if ((method.Flags & MethodFinal) != 0)
            {
                modifiers.Add(SyntaxFactory.Token(SyntaxKind.SealedKeyword));
            }

            modifiers.Add(SyntaxFactory.Token(SyntaxKind.OverrideKeyword));
        }
        else if ((method.Flags & MethodVirtual) != 0 && (method.Flags & MethodFinal) == 0)
        {
            modifiers.Add(SyntaxFactory.Token(SyntaxKind.VirtualKeyword));
        }

        return modifiers;
    }

    /// <summary>
    /// 这个方法是不是覆写基类的成员。只按 il2cpp 的 <c>REUSE_SLOT</c> 位写 <c>override</c> 是不
    /// 够的：基类里没有可覆写的同名且同签名成员时，<c>override</c> 直接编不过（CS0115）。
    /// </summary>
    /// <summary>
    /// 检测 C# 9+ 协变返回覆写（IL 标有 Virtual|NewSlot，返回类型为基类虚方法返回类型的更派生子类型）：
    /// 基类链上存在同签名非 final 虚/抽象方法、返回类型不同且派生方法返回类型可赋给基类返回类型（继承链可达）时返回 true。
    /// </summary>
    private bool OverridesCovariantly(MetadataTypeMembers type, MetadataMethodMember method)
    {
        if (method.ReturnTypeIndex < 0)
        {
            return false;
        }

        var derivedReturnDef = DefinitionOf(method.ReturnTypeIndex);
        if (derivedReturnDef is null)
        {
            return false;
        }

        var methodGenericArity = naming.Parameters(method.GenericContainerIndex).Length;
        var seen = new HashSet<int>();
        var current = Base(type);
        while (current is { } parent && seen.Add(parent.Index))
        {
            foreach (var candidate in Range(parent.Methods, model.Methods))
            {
                if (candidate.Name == method.Name
                    && candidate.ParameterCount == method.ParameterCount
                    && (candidate.Flags & (MethodVirtual | MethodAbstract)) != 0
                    && (candidate.Flags & MethodFinal) == 0
                    && naming.Parameters(candidate.GenericContainerIndex).Length == methodGenericArity
                    && ParametersMatchForOverride(candidate, method)
                    && candidate.ReturnTypeIndex != method.ReturnTypeIndex
                    && DefinitionOf(candidate.ReturnTypeIndex) is { } baseReturnDef
                    && baseReturnDef != derivedReturnDef
                    && DerivesFromTypeDef(derivedReturnDef.Value, baseReturnDef))
                {
                    return true;
                }
            }

            current = Base(parent);
        }

        return false;
    }

    private bool DerivesFromTypeDef(int derivedDefIndex, int baseDefIndex)
    {
        var seen = new HashSet<int>();
        var current = model.TypeAt(derivedDefIndex);
        while (current is not null && seen.Add(current.Index))
        {
            if (current.Index == baseDefIndex)
            {
                return true;
            }

            current = Base(current);
        }

        return false;
    }

    private bool Overrides(MetadataTypeMembers type, MetadataMethodMember method)
    {
        var methodGenericArity = naming.Parameters(method.GenericContainerIndex).Length;
        var seen = new HashSet<int>();
        var current = Base(type);
        while (current is { } parent && seen.Add(parent.Index))
        {
            foreach (var candidate in Range(parent.Methods, model.Methods))
            {
                if (candidate.Name == method.Name
                    && candidate.ParameterCount == method.ParameterCount
                    && (candidate.Flags & (MethodVirtual | MethodAbstract)) != 0
                    && (candidate.Flags & MethodFinal) == 0
                    && naming.Parameters(candidate.GenericContainerIndex).Length == methodGenericArity
                    && ParametersMatchForOverride(candidate, method))
                {
                    return true;
                }
            }

            current = Base(parent);
        }

        // 基类链的尽头 System.Object 在类型图里不是类型定义节点，它的几个虚方法上面查不到（匿名类型的 Equals / ToString 写成 virtual，密封类型里 CS0549）。
        return (method.Flags & MethodVirtual) != 0 && OverridesObjectMethod(method);
    }

    private bool OverridesObjectMethod(MetadataMethodMember method) =>
        naming.Parameters(method.GenericContainerIndex).IsDefaultOrEmpty
        && (method.Name is "ToString" or "GetHashCode" or "Finalize" && method.ParameterCount == 0
            || method.Name == "Equals" && method.ParameterCount == 1 && IsObjectParameter(method, 0));

    private bool IsObjectParameter(MetadataMethodMember method, int slot)
    {
        var index = method.ParameterStart + slot;
        if (index < 0 || index >= model.Parameters.Length)
        {
            return false;
        }

        var typeIndex = model.Parameters[index].TypeIndex;
        var node = naming.Node(typeIndex);
        if (node is { ByRef: true } or { Kind: Il2CppTypeGraph.ByRefKind })
        {
            return false;
        }

        return naming.Render(typeIndex) is "object" or "System.Object";
    }

    private bool ParametersMatchForOverride(MetadataMethodMember baseMethod, MetadataMethodMember derivedMethod)
    {
        for (var slot = 0; slot < derivedMethod.ParameterCount; slot++)
        {
            var baseIndex = baseMethod.ParameterStart + slot;
            var derivedIndex = derivedMethod.ParameterStart + slot;
            if (baseIndex < 0 || baseIndex >= model.Parameters.Length
                || derivedIndex < 0 || derivedIndex >= model.Parameters.Length)
            {
                return false;
            }

            var baseTypeIndex = model.Parameters[baseIndex].TypeIndex;
            var derivedTypeIndex = model.Parameters[derivedIndex].TypeIndex;
            if (baseTypeIndex == derivedTypeIndex)
            {
                continue;
            }

            var baseNode = naming.Node(baseTypeIndex);
            var derivedNode = naming.Node(derivedTypeIndex);
            if (baseNode is null || derivedNode is null)
            {
                // 无 Il2CppType 图（轻量单测模型）时无法进一步比对参数类型，按个数匹配放行。
                continue;
            }

            if (baseNode.ByRef != derivedNode.ByRef)
            {
                return false;
            }

            // 泛型基类的形参位置（Var/MVar）在派生类里可被实例化为具体类型或对应位置形参。
            if (ContainsGenericVar(baseNode))
            {
                continue;
            }

            if (!string.Equals(naming.Render(baseTypeIndex), naming.Render(derivedTypeIndex), StringComparison.Ordinal))
            {
                return false;
            }
        }

        return true;
    }

    private static bool ContainsGenericVar(Il2CppTypeNode node) =>
        node.Kind is Il2CppTypeGraph.Var or Il2CppTypeGraph.MVar
        || (node.Element is { } element && ContainsGenericVar(element))
        || node.Arguments.Any(ContainsGenericVar);

    private MetadataTypeMembers? Base(MetadataTypeMembers type) =>
        type.ParentTypeIndex >= 0
        && naming.Node(type.ParentTypeIndex) is { TypeDefinitionIndex: { } index }
            ? model.TypeAt(index)
            : null;
}
