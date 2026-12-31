using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 收集方法体里用到的、属于宿主类型的成员。
///
/// 单方法导出时宿主类型只有一个 partial 桩，字段与基类方法都无处可寻，Roslyn 报的
/// CS1061 全是这么来的——那不是逻辑错，是导出形态造成的假阳性。这里按使用点上已定型的
/// 签名补声明，类型天然自洽：声明用的就是读写/调用它时用的那个类型。
/// </summary>
internal static class DeclaredMemberCollector
{
    private static readonly AsyncLocal<Func<TypeKey, bool>?> s_isStaticType = new();

    internal static Func<TypeKey, bool>? IsStaticType
    {
        get => s_isStaticType.Value;
        set => s_isStaticType.Value = value;
    }

    private static bool IsDisallowedStorageKey(TypeKey key) =>
        key.FullName == "System.Void"
        || (string.Equals(key.Namespace, "System", StringComparison.Ordinal)
            && string.Equals(key.Name, "Void", StringComparison.Ordinal))
        || Semantics.ArrayAddressing.IsByReferenceType(key)
        || IsStaticType?.Invoke(key) == true;

    private static bool IsDisallowedStorageType(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: var tk } => IsDisallowedStorageKey(tk),
        TypeConstraint.ManagedReference { Type: { } tk } => IsDisallowedStorageKey(tk),
        TypeConstraint.ManagedByRef { Type: { } tk } => IsDisallowedStorageKey(tk),
        TypeConstraint.Enum { Type: var tk } => IsDisallowedStorageKey(tk),
        _ => false
    };

    private static SemanticExpression UnwrapAddressOf(SemanticExpression expression)
    {
        while (expression is SemanticExpression.AddressOf addr)
        {
            expression = addr.Target;
        }

        return expression;
    }

    internal readonly record struct DeclaredField(
        string Name,
        TypeConstraint Type,
        bool IsStatic,
        bool IsAutoProperty = false);

    internal readonly record struct DeclaredMethod(
        string Name,
        TypeConstraint ReturnType,
        ImmutableArray<TypeConstraint> Parameters,
        bool IsStatic = false,
        bool IsProperty = false,
        CSharpOperators.Operator? Operator = null,
        bool IsIndexer = false,
        int GenericArity = 0);

    /// <summary>
    /// 调用点写成了下标，桩里就得是索引器声明。取值器的返回类型是元素类型，赋值器那边元素
    /// 类型在最后一个形参上。
    /// </summary>
    private static DeclaredMethod? AsIndexer(SemanticExpression.Call call, string method)
    {
        call = MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(call);
        if (CSharpNames.IndexerArity(method, call.Arguments.Length) is not { } arity)
        {
            return null;
        }

        var declared = Declared(call);
        var element = CSharpNames.IsSetter(method) ? declared[arity] : call.Type;
        var indices = declared.Take(arity).ToImmutableArray();
        return new DeclaredMethod(
            "this[" + string.Join(",", indices.Select(CSharpTypeRenderer.RenderName)) + "]",
            element,
            indices,
            IsIndexer: true);
    }

    /// <summary>
    /// 调用点写成了运算符，桩里就必须是真的运算符声明——名叫 <c>op_Addition</c> 的静态方法
    /// 接不住 <c>a + b</c>（CS0019）。相等与大小比较还要成对声明（CS0216），一并补上。
    /// </summary>
    private static IEnumerable<DeclaredMethod> AsOperators(
        SemanticExpression.Call call,
        CSharpOperators.Operator sugar)
    {
        // 与 null 比较不经用户定义运算符，发射端也没写成运算符调用，补了就是个没人用的桩。
        if (sugar.Token is "==" or "!=" && CSharpOperators.NullComparison(call) is not null)
        {
            yield break;
        }

        var member = new DeclaredMethod(
            OperatorKey(sugar, call.ParameterTypes, call.Type),
            call.Type,
            call.ParameterTypes,
            IsStatic: true,
            Operator: sugar);
        yield return member;

        if (CSharpOperators.Counterpart(sugar.Token) is { } counterpart)
        {
            var pair = sugar with { Token = counterpart };
            yield return member with
            {
                Name = OperatorKey(pair, call.ParameterTypes, call.Type),
                Operator = pair
            };
        }
    }

    /// <summary>
    /// 构造器不补桩：调用点写不成成员调用（<c>x._ctor()</c> 既编不过也不像源码），发射端
    /// 已经把它留成 intrinsic，补一个 <c>_ctor</c> 方法只是没人用的噪声。
    /// </summary>
    private static bool IsConstructor(MethodKey method) =>
        method.Name is ".ctor" or ".cctor";

    /// <summary>这次调用会不会被发射成运算符。判定与发射端共用，两边必须一致。</summary>
    private static CSharpOperators.Operator? Operator(
        SemanticExpression.Call call,
        MethodKey method) =>
        CSharpOperators.Classify(
            method,
            call.Arguments.Length,
            call.Receiver is not null,
            CSharpOperators.ParameterTypes(call),
            call.Type);

    /// <summary>
    /// 运算符的去重键。同一个记号可以有多个重载（转换运算符尤其如此：<c>int</c> 进、
    /// <c>int</c> 出是两个不同的声明），按签名而不是按名字归并。
    /// </summary>
    private static string OperatorKey(
        CSharpOperators.Operator sugar,
        ImmutableArray<TypeConstraint> parameters,
        TypeConstraint returnType) =>
        $"operator {sugar.Token}("
        + string.Join(
            ",",
            parameters.Select(item => item is TypeConstraint.ManagedByRef byRef
                ? CSharpTypeRenderer.RenderByRefName(byRef)
                : CSharpTypeRenderer.RenderName(item)))
        + $")->{CSharpTypeRenderer.RenderName(returnType)}";

    /// <summary>
    /// 调用点若是属性访问器，桩要补的是属性而不是方法——调用点已经写成了 `x.localScale = v`。
    /// 取值器给出属性类型，赋值器给出的是实参类型，取到哪个都能定型。
    /// </summary>
    private static DeclaredMethod? AsProperty(
        SemanticExpression.Call call,
        string method,
        bool isStatic)
    {
        call = MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(call);
        if (CSharpNames.PropertyOf(method, call.Arguments.Length) is not { } name)
        {
            return null;
        }

        return new DeclaredMethod(
            name,
            call.Arguments.Length == 0
                ? call.Type
                : Declared(call) is [var only, ..] ? only : call.Arguments[0].Type,
            [],
            isStatic,
            true);
    }

    /// <summary>
    /// 同名的取值器与赋值器归并成一个属性。类型取信息量更大的那个：取值器的返回类型是
    /// 属性自己的类型，赋值器那边只是实参在寄存器里的样子。
    /// </summary>
    private static void Merge(
        Dictionary<string, DeclaredMethod> bucket,
        DeclaredMethod member,
        bool preferType)
    {
        if (!bucket.TryGetValue(member.Name, out var existing))
        {
            bucket[member.Name] = member;
            return;
        }

        if (member.GenericArity > existing.GenericArity)
        {
            existing = existing with { GenericArity = member.GenericArity };
            bucket[member.Name] = existing;
        }

        if ((member.IsProperty && existing.IsProperty
                || member.IsIndexer && existing.IsIndexer)
            && preferType)
        {
            bucket[member.Name] = existing with { ReturnType = member.ReturnType };
        }
    }

    public static ImmutableArray<DeclaredField> Fields(
        StructuredStatement.Block body,
        TypeKey declaringType,
        string? emittedMethodName = null)
    {
        ArgumentNullException.ThrowIfNull(body);
        var ownerProperty = CSharpNames.AccessorProperty(emittedMethodName);
        var found = new Dictionary<string, DeclaredField>(StringComparer.Ordinal);
        foreach (var field in Expressions(body).OfType<SemanticExpression.Field>())
        {
            // 只补本类型的成员。别的类型该有什么，不是这一个方法说了算。
            // 继承来的字段例外：声明它的是基类，可访问它的表达式却是 this，而单文件的桩
            // 没有基类可继承，不在这里补就是一条 CS1061。
            if (!SameType(field.Key.DeclaringType, declaringType)
                && !(field.Receiver is { } receiver
                    && IsReferenceTo(receiver.Type, declaringType)))
            {
                continue;
            }

            var name = CSharpNames.FieldMember(field.Key.Name, ownerProperty);
            if (found.TryGetValue(name, out var existing))
            {
                // 同一字段在不同访问点定型不同时，保留信息量更大的那个。
                // 引用类型上的 `pool > 0L` 会把字段标成 long，不能盖过 metadata 的
                // Stack / StringBuilder；整数宽度只是寄存器账。
                if (BetterFieldType(field.Type, existing.Type) is { } better)
                {
                    found[name] = existing with { Type = better };
                }

                continue;
            }

            found[name] = new DeclaredField(
                name,
                field.Type,
                field.IsStatic,
                IsAutoProperty: CSharpNames.BackingProperty(field.Key.Name) == name);
        }

        // 字段节点自己常还是 Unknown / 寄存器宽度。实例调用的声明类型
        // 就是接收者的运行时类型（CLR 事实，跟 Unity 版本无关）：
        // `builder.Append(...)` 的 builder 只能是 StringBuilder。
        foreach (var call in Expressions(body).OfType<SemanticExpression.Call>())
        {
            if (call.Receiver is not SemanticExpression.Field field
                || call.Method is not { } method
                || IsSystemObject(method.DeclaringType)
                || !CSharpTypeRenderer.IsDirectTypeName(method.DeclaringType))
            {
                continue;
            }

            if (!SameType(field.Key.DeclaringType, declaringType)
                && !(field.Receiver is { } receiver
                    && IsReferenceTo(receiver.Type, declaringType)))
            {
                continue;
            }

            var name = CSharpNames.FieldMember(field.Key.Name, ownerProperty);
            if (!found.TryGetValue(name, out var existing)
                || BetterFieldType(
                    new TypeConstraint.ManagedReference(method.DeclaringType, call.Evidence),
                    existing.Type) is not { } better)
            {
                continue;
            }

            found[name] = existing with { Type = better };
        }

        return [.. found.Values.OrderBy(item => item.Name, StringComparer.Ordinal)];
    }

    /// <summary>
    /// 以宿主类型实例为接收者的调用。<c>get_transform</c> 这类实际定义在基类上，而桩没有
    /// 基类型，于是每一处都被判成 CS1061。按调用点的签名补一个桩声明即可——它只为让这个
    /// 文件自洽，不冒充真实实现。
    /// </summary>
    public static ImmutableArray<DeclaredMethod> Methods(
        StructuredStatement.Block body,
        TypeKey declaringType,
        string emittedMethodName)
    {
        ArgumentNullException.ThrowIfNull(body);
        // 接收者是不是本类型，要按全方法统一后的类型判——发射器写调用点时用的就是它。
        // 两边取的类型不一致，就会出现"调用照本类型发了、桩却没补"的 CS1061。
        var localTypes = LocalTypes(body);
        var found = new Dictionary<string, DeclaredMethod>(StringComparer.Ordinal);
        foreach (var call in Expressions(body).OfType<SemanticExpression.Call>())
        {
            if (call.Method is not { } method || IsConstructor(method))
            {
                continue;
            }

            // 两种都要补：以本类型实例为接收者的调用（多为基类方法，报 CS1061），
            // 以及以本类型名限定的静态调用（报 CS0117）。后者渲染成 `Type.Member(...)`，
            // 桩里同样没有。
            var isStatic = call.Receiver is null && SameType(method.DeclaringType, declaringType);
            if (!isStatic
                && (call.Receiver is null
                    || !SameType(
                        InstanceOwner(call.Receiver, method.DeclaringType, declaringType, localTypes),
                        declaringType)))
            {
                continue;
            }

            // 正在发射的方法自己就是这个运算符时不补：那条声明已经发成了运算符（重复定义）。
            if (Operator(call, method) is { } sugar
                && !string.Equals(sugar.MetadataName, emittedMethodName, StringComparison.Ordinal))
            {
                foreach (var declared in AsOperators(call, sugar))
                {
                    found.TryAdd(declared.Name, declared);
                }

                continue;
            }

            var indexer = call.Receiver is not null ? AsIndexer(call, method.Name) : null;
            var property = indexer is null ? AsProperty(call, method.Name, isStatic) : null;
            var sugared = indexer ?? property;
            var name = sugared?.Name ?? CSharpNames.MethodIdentifier(method.Name, "call");

            // 正在发射的方法自己已经有声明了，再补一个就是重复定义。
            if (string.Equals(name, emittedMethodName, StringComparison.Ordinal))
            {
                continue;
            }

            // 正在发射的方法是 `get_X`，属性 `X` 就不能再声明——C# 认为它已经占了
            // `get_X` 这个名字（CS0082）。
            if (property is not null
                && string.Equals(
                    name,
                    CSharpNames.AccessorProperty(emittedMethodName),
                    StringComparison.Ordinal))
            {
                continue;
            }

            Merge(
                found,
                sugared ?? FromCall(call, name, isStatic, method),
                preferType: indexer is not null
                    ? !CSharpNames.IsSetter(method.Name)
                    : call.Arguments.Length == 0);
        }

        return [.. found.Values.OrderBy(item => item.Name, StringComparer.Ordinal)];
    }

    /// <summary>
    /// 桩的形参按被调方法声明的类型写：调用点已经把实参转成这些类型了，桩若按实参在寄存器里
    /// 的样子声明，转过去反倒对不上。解不出签名时才退回实参自己的类型。
    /// </summary>
    private static DeclaredMethod FromCall(
        SemanticExpression.Call call,
        string name,
        bool isStatic,
        MethodKey method) =>
        new(
            name,
            call.Type,
            Declared(call),
            isStatic,
            GenericArity: method.Arguments.Length);

    private static ImmutableArray<TypeConstraint> Declared(SemanticExpression.Call call) =>
        !call.ParameterTypes.IsDefaultOrEmpty
        && call.ParameterTypes.Length == call.Arguments.Length
            ? call.ParameterTypes
            : [.. call.Arguments.Select(argument => argument.Type)];

    /// <summary>局部在全方法统一后的类型；不是局部或没统一记录时就是它自己的类型。</summary>
    private static TypeConstraint Unified(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> localTypes) =>
        expression is SemanticExpression.Local local
        && localTypes.TryGetValue(local.Id, out var unified)
            ? unified
            : expression.Type;

    /// <summary>
    /// 别的类型上的字段桩。后备字段在那边也是自动属性，发成属性才与访问点的写法一致。
    /// </summary>
    private static DeclaredField External(SemanticExpression.Field field, bool isStatic)
    {
        var name = CSharpNames.FieldMember(field.Key.Name, null);
        return new DeclaredField(
            name,
            field.Type,
            isStatic,
            IsAutoProperty: CSharpNames.BackingProperty(field.Key.Name) == name);
    }

    /// <summary>外部类型上的静态成员，按 (命名空间, 类型名) 归并。</summary>
    internal readonly record struct ExternalType(
        string Namespace,
        string Name,
        ImmutableArray<DeclaredMethod> Methods,
        ImmutableArray<DeclaredField> Fields);

    /// <summary>
    /// 收集 <c>DG.Tweening.ShortcutExtensions.DOKill(...)</c> 这类外部静态调用。这些类型
    /// 属于别的程序集，单文件编译里根本不存在，每一处都是一条 CS0103。补一个同名桩比退回
    /// <c>CallUnknown</c> 更接近源码——调用点的写法原样保留。
    /// </summary>
    public static ImmutableArray<ExternalType> ExternalStatics(
        StructuredStatement.Block body,
        TypeKey declaringType)
    {
        ArgumentNullException.ThrowIfNull(body);
        var localTypes = LocalTypes(body);
        var methods = new Dictionary<(string, string), Dictionary<string, DeclaredMethod>>();
        var fields = new Dictionary<(string, string), Dictionary<string, DeclaredField>>();
        foreach (var expression in Expressions(body))
        {
            switch (expression)
            {
                case SemanticExpression.Call { Receiver: null, Method: { } method } call
                    when !IsConstructor(method)
                        && Qualifies(method.DeclaringType, declaringType):
                {
                    var bucket = Bucket(methods, method.DeclaringType);
                    if (Operator(call, method) is { } sugar)
                    {
                        foreach (var declared in AsOperators(call, sugar))
                        {
                            bucket.TryAdd(declared.Name, declared);
                        }

                        break;
                    }

                    var property = AsProperty(call, method.Name, isStatic: true);
                    var name = property?.Name ?? CSharpNames.Identifier(method.Name, "call");

                    // 同名不同参的重载在桩里会撞车，保留首个即可：桩只为让引用处编得过。
                    Merge(
                        bucket,
                        property ?? FromCall(call, name, isStatic: true, method),
                        preferType: call.Arguments.Length == 0);
                    break;
                }

                // 以别的类型的实例为接收者的调用：那个类型在单文件编译里也只是个桩，成员不补
                // 就是一条 CS1061。桩要补在发射器做成员查找时用的类型上——接收者的统一类型能
                // 直接书写就是它，否则调用点会把接收者转成被调方法的宿主类型。
                case SemanticExpression.Call { Receiver: { } receiver, Method: { } instance } call
                    when !IsConstructor(instance)
                        && Qualifies(
                            InstanceOwner(
                                receiver,
                                instance.DeclaringType,
                                declaringType,
                                localTypes),
                            declaringType):
                {
                    var owner = InstanceOwner(receiver, instance.DeclaringType, declaringType, localTypes);
                    var bucket = Bucket(methods, owner);
                    var indexed = AsIndexer(call, instance.Name);
                    var member = indexed ?? AsProperty(call, instance.Name, isStatic: false);
                    var name = member?.Name ?? CSharpNames.Identifier(instance.Name, "call");
                    Merge(
                        bucket,
                        member ?? FromCall(call, name, isStatic: false, instance),
                        preferType: indexed is not null
                            ? !CSharpNames.IsSetter(instance.Name)
                            : call.Arguments.Length == 0);
                    break;
                }

                case SemanticExpression.Field { IsStatic: true } field
                    when Qualifies(field.Key.DeclaringType, declaringType):
                {
                    var bucket = Bucket(fields, field.Key.DeclaringType);
                    bucket.TryAdd(
                        CSharpNames.FieldMember(field.Key.Name, null),
                        External(field, isStatic: true));
                    break;
                }

                // 别的类型的实例字段：`other.someField` 一样要有个能查到的成员。
                case SemanticExpression.Field { IsStatic: false, Receiver: { } target } field
                    when Qualifies(
                        InstanceOwner(target, field.Key.DeclaringType, declaringType, localTypes),
                        declaringType):
                {
                    var bucket = Bucket(
                        fields,
                        InstanceOwner(target, field.Key.DeclaringType, declaringType, localTypes));
                    bucket.TryAdd(
                        CSharpNames.FieldMember(field.Key.Name, null),
                        External(field, isStatic: false));
                    break;
                }

                // 值类型跟数字比会发成 `(float)energy < 5f`，转换运算符必须声明在
                // 值类型上。ObscuredFloat 一类在外部程序集，不补桩就是 CS0030。
                case SemanticExpression.Binary binary
                    when ComparisonConversion(binary, declaringType, localTypes)
                        is { } conversion:
                {
                    var bucket = Bucket(methods, conversion.Owner);
                    bucket.TryAdd(conversion.Method.Name, conversion.Method);
                    break;
                }
            }
        }

        return
        [
            .. methods.Keys.Concat(fields.Keys).Distinct()
                .Select(key => new ExternalType(
                    key.Item1,
                    key.Item2,
                    Sorted(methods, key, item => item.Name),
                    Sorted(fields, key, item => item.Name)))
                // 一个成员都没用到的类型不必发桩：与 null 比较这类形状会先占下位置再放弃。
                .Where(item => !item.Methods.IsEmpty || !item.Fields.IsEmpty)
                .OrderBy(item => item.Namespace, StringComparer.Ordinal)
                .ThenBy(item => item.Name, StringComparer.Ordinal)
        ];
    }

    /// <summary>
    /// 发射器给实例调用做成员查找时用的那个类型：接收者的统一类型能直接书写就用它，否则
    /// 调用点会把接收者转成被调方法的宿主类型。
    /// </summary>
    private static TypeKey InstanceOwner(
        SemanticExpression receiver,
        TypeKey declaredOwner,
        TypeKey currentType,
        IReadOnlyDictionary<int, TypeConstraint> localTypes) =>
        receiver is SemanticExpression.Parameter { Index: -1 }
            // 接收者写出来就是 `this`，成员查找一定落在正在发射的这个类型上。
            ? currentType
            : Unified(receiver, localTypes) switch
        {
            TypeConstraint.ManagedReference { Type: { } reference }
                when CSharpTypeRenderer.IsDirectTypeName(reference) => reference,
            TypeConstraint.ManagedValue { Type: { } value }
                when CSharpTypeRenderer.IsDirectTypeName(value) => value,
            _ => declaredOwner
        };

    private static (TypeKey Owner, DeclaredMethod Method)? ComparisonConversion(
        SemanticExpression.Binary binary,
        TypeKey declaringType,
        IReadOnlyDictionary<int, TypeConstraint> localTypes)
    {
        if (binary.Operator is not ("<" or "<=" or ">" or ">="))
        {
            return null;
        }

        var left = Unified(binary.Left, localTypes);
        var right = Unified(binary.Right, localTypes);
        if (ValueTypeOwner(left) is { } from && IsNumericConstraint(right))
        {
            return Qualifies(from, declaringType)
                ? (from, ConversionStub(left, right))
                : null;
        }

        if (ValueTypeOwner(right) is { } other && IsNumericConstraint(left))
        {
            return Qualifies(other, declaringType)
                ? (other, ConversionStub(right, left))
                : null;
        }

        return null;
    }

    private static TypeKey? ValueTypeOwner(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue
        {
            Type: { Namespace: not "System" and not "UnityEngine" } key
        }
            ? key
            : null;

    private static bool IsNumericConstraint(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 1 }
            or TypeConstraint.Float
            or TypeConstraint.Enum;

    private static DeclaredMethod ConversionStub(
        TypeConstraint from,
        TypeConstraint to)
    {
        var sugar = new CSharpOperators.Operator(
            CSharpOperators.Kind.Conversion,
            "explicit",
            "op_Explicit");
        return new DeclaredMethod(
            OperatorKey(sugar, [from], to),
            to,
            [from],
            IsStatic: true,
            Operator: sugar);
    }

    private static bool Qualifies(TypeKey owner, TypeKey declaringType) =>
        !SameType(owner, declaringType)
        && CSharpTypeRenderer.IsDirectTypeName(owner)
        && !string.IsNullOrWhiteSpace(owner.Name)
        && !ShadowsFramework(owner)
        && !CollidesWithEnclosingNamespace(owner, declaringType);

    /// <summary>
    /// 框架类型不补桩：它们是真实存在的（编译时就有引用），补一个同名的反而把真类型盖住。
    /// <c>System.*</c> 盖住会让 <c>typeof</c>、字符串插值编不过（CS0656）。
    /// <c>UnityEngine.*</c> 同样不该出现在游戏脚本里——那是引擎程序集，源码只有
    /// <c>using UnityEngine;</c>，不会在每个 <c>.cs</c> 末尾再造一份 <c>namespace UnityEngine</c>。
    /// </summary>
    private static bool ShadowsFramework(TypeKey owner) =>
        IsFrameworkNamespace(owner.Namespace, "System")
        || IsFrameworkNamespace(owner.Namespace, "UnityEngine")
        || IsFrameworkNamespace(owner.Namespace, "UnityEditor");

    private static bool IsFrameworkNamespace(string? ns, string root) =>
        string.Equals(ns, root, StringComparison.Ordinal)
        || ns?.StartsWith(root + ".", StringComparison.Ordinal) == true;

    /// <summary>
    /// 编译器生成的嵌套类型在 script.json 里把外层类型放在命名空间位（<c>CardsObject</c> 下的
    /// <c>&lt;ChooseCard&gt;d__23</c>），发射出来就是一个同名命名空间。再补一个同名的类，
    /// 命名空间与类型撞车（CS0101/CS0118）。
    ///
    /// 嵌套两层时（<c>A.B</c> 下的 <c>C</c>）本文件的命名空间是 <c>A.B</c>，而要补的桩是
    /// <c>A</c>：撞的仍是同一件事，按前缀判。
    /// </summary>
    private static bool CollidesWithEnclosingNamespace(TypeKey owner, TypeKey declaringType) =>
        !string.IsNullOrEmpty(declaringType.Namespace)
        && (declaringType.Namespace.Equals(owner.FullName, StringComparison.Ordinal)
            || declaringType.Namespace.StartsWith(
                owner.FullName + ".",
                StringComparison.Ordinal));

    private static Dictionary<string, T> Bucket<T>(
        Dictionary<(string, string), Dictionary<string, T>> buckets,
        TypeKey owner)
    {
        var key = (owner.Namespace ?? string.Empty, owner.Name);
        if (!buckets.TryGetValue(key, out var bucket))
        {
            bucket = new Dictionary<string, T>(StringComparer.Ordinal);
            buckets[key] = bucket;
        }

        return bucket;
    }

    private static ImmutableArray<T> Sorted<T>(
        Dictionary<(string, string), Dictionary<string, T>> buckets,
        (string, string) key,
        Func<T, string> name) =>
        buckets.TryGetValue(key, out var bucket)
            ? [.. bucket.Values.OrderBy(name, StringComparer.Ordinal)]
            : [];

    /// <summary>
    /// 统一每个局部的类型。语义层是逐点定型的：同一个 SSA 值先在赋值点建成 <c>Unknown</c>，
    /// 之后才从使用点细化到具体类型，而已经发出的那条赋值持有的是旧记录（不可变）。
    /// 结果就是声明写 <c>object</c>、使用处却是 <c>IEnumerator</c>，白白多出一堆转换错误。
    ///
    /// 各处类型不一致时保守退回，不挑一个去压另一个。
    /// </summary>
    public static ImmutableDictionary<int, TypeConstraint> LocalTypes(
        StructuredStatement.Block body,
        SemanticLocalTable? seedLocals = null)
    {
        ArgumentNullException.ThrowIfNull(body);
        var joined = new Dictionary<int, TypeConstraint>();
        var conflicting = new HashSet<int>();
        var disallowedObserved = new HashSet<int>();
        var observed = new Dictionary<int, List<TypeConstraint>>();
        foreach (var local in Expressions(body).OfType<SemanticExpression.Local>())
        {
            // Conflict 是 SSA 把无关类型硬并到一起的残骸，不能盖过赋值右值上已经
            // 收成的具体类型（<c>new List&lt;T&gt;</c> 的 T 就在右值上）。
            if (local.Type is not TypeConstraint.Conflict)
            {
                Observe(joined, conflicting, disallowedObserved, observed, local.Id, local.Type);
            }
            else if (seedLocals is not null
                && seedLocals.TryGet(local.Id, out var seeded)
                && seeded.DeclaredType is not TypeConstraint.Unknown and not TypeConstraint.Conflict
                && !IsDisallowedStorageType(seeded.DeclaredType))
            {
                Observe(joined, conflicting, disallowedObserved, observed, local.Id, seeded.DeclaredType);
            }
        }

        if (seedLocals is not null)
        {
            foreach (var (id, symbol) in seedLocals.Symbols)
            {
                if (symbol.DeclaredType is not TypeConstraint.Unknown and not TypeConstraint.Conflict
                    && !IsDisallowedStorageType(symbol.DeclaredType)
                    && joined.TryGetValue(id, out var existing)
                    && existing is TypeConstraint.Unknown)
                {
                    joined[id] = symbol.DeclaredType;
                }
            }
        }

        foreach (var assign in Assignments(body))
        {
            // 右值上的类型（<c>new List&lt;T&gt;</c>）只在目标自己还没定型时吸收。
            // 赋值两端本来就类型不同——那是要靠转换接住的，不能并成同一个声明。
            if (assign.Target is SemanticExpression.Local local)
            {
                var inferred = InferAssignedType(assign.Value, joined);
                if (IsOpen(local.Type)
                    || IsRegisterWidthHolding(local.Type, inferred)
                    || local.Type is TypeConstraint.Integer && inferred is TypeConstraint.Float)
                {
                    Observe(joined, conflicting, disallowedObserved, observed, local.Id, inferred);
                }
            }
        }

        // 若局部同时被赋过明确的浮点右值与明确的整数右值（如复用了栈槽的 int=16777217 与 float=1.5f，或 int 字段与 float 字段），
        // 绝不可把该局部合并声明成 float/double（会悄悄舍入低位精度）；退回冲突（object）。
        // 仅有浮点赋值 + 0/可精确表示的常量（或仅在读取处带整数视图）仍保留 float/double。
        foreach (var group in Assignments(body)
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id))
        {
            if (joined.GetValueOrDefault(group.Key) is not TypeConstraint.Float { Width: var floatWidth } existingFloat)
            {
                continue;
            }

            var hasRealIntAssign = false;
            var hasFloatAssign = false;
            foreach (var assign in group)
            {
                var rhs = assign.Value;
                var inferred = InferAssignedType(rhs, joined);
                if (inferred is TypeConstraint.Float)
                {
                    hasFloatAssign = true;
                }
                else if (rhs is SemanticExpression.Constant constant)
                {
                    if (SemanticConstants.TryInt64(constant, out var num) && num != 0)
                    {
                        var exactLimit = floatWidth == 32 ? (1L << 24) : (1L << 53);
                        var isNiceFloatBits = floatWidth == 32
                            && ConstantPoolFolding.TryIntegerBitsForEmit(constant.Value) is { } bits
                            && ConstantPoolFolding.TryNiceFloat(bits) is not null;
                        if (Math.Abs(num) > exactLimit && !isNiceFloatBits)
                        {
                            hasRealIntAssign = true;
                        }
                    }
                }
                else if (inferred is TypeConstraint.Integer { Signedness: not Signedness.Unknown })
                {
                    hasRealIntAssign = true;
                }
            }

            if (hasRealIntAssign && hasFloatAssign)
            {
                joined[group.Key] = new TypeConstraint.Unknown(existingFloat.Evidence);
                conflicting.Add(group.Key);
            }
        }

        // 整数宽度的局部（寄存器里零扩展着的一颗 char）按 char 声明，前提是它每一次赋的都是 char（字面量在 char 里原样放得下）。
        // 以前只要有一处赋的是 char 就定成 char：各路汇到同一颗局部、别的路上是 sbyte / int / long 时，那些值全被写成 `(char)(long)x`
        // 截成 16 位（Newtonsoft EnumUtils.ToUInt64 各 case 的返回值，静默错码）。
        // 求到不动点：一颗局部定成 char 之后，拿它算出来的值（`65535 & c`）才是 char，赋它的那颗局部跟着定。
        var integerTargets = Assignments(body)
            .Where(assign => assign.Target is SemanticExpression.Local { Type: TypeConstraint.Integer { IsCharacter: false } })
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.Select(assign => assign.Value).ToList());
        for (var settled = false; !settled;)
        {
            settled = true;
            foreach (var (id, values) in integerTargets)
            {
                if (joined.GetValueOrDefault(id) is TypeConstraint.Integer { IsCharacter: true })
                {
                    continue;
                }

                TypeConstraint.Integer? character = null;
                var every = true;
                foreach (var value in values)
                {
                    if (value is SemanticExpression.Constant)
                    {
                        continue;
                    }

                    var type = value is SemanticExpression.Local source && joined.TryGetValue(source.Id, out var unified)
                        ? unified
                        : InferAssignedType(value, joined);
                    if (type is TypeConstraint.Integer { IsCharacter: true } found)
                    {
                        character ??= found;
                    }
                    else
                    {
                        every = false;
                        break;
                    }
                }

                if (every
                    && character is not null
                    && values.OfType<SemanticExpression.Constant>().All(constant => CSharpLiteralTyping.Retype(constant, character) is not null))
                {
                    Observe(joined, conflicting, disallowedObserved, observed, id, character);
                    settled &= joined.GetValueOrDefault(id) is not TypeConstraint.Integer { IsCharacter: true };
                }
            }
        }

        JoinReferencesByHierarchy(joined, conflicting, observed);

        // 局部被赋了类型用法，通常就是源码里的 `Type t = typeof(X)`。但要是它还被当成实例
        // 接收者去调别的类型的成员，它就不是 `System.Type`——typeof 的结果只能调 Type 自己
        // 的成员。那种情况跟着推断出来的类型走，硬改成 Type 只会让调用点编不过。
        var foreign = ForeignInstanceReceivers(body);
        foreach (var assign in Assignments(body))
        {
            if (assign.Target is SemanticExpression.Local local
                && IsTypeUsage(assign.Value)
                && !foreign.Contains(local.Id))
            {
                joined[local.Id] = new TypeConstraint.ManagedReference(
                    new TypeKey("mscorlib.dll", "System", "Type"),
                    assign.Evidence);
                conflicting.Remove(local.Id);
            }
        }

        // 定型没落到具体类型、或者停在寄存器宽度上的局部，跟着调用点写明的接收者类型走。
        // 声明成 long 再在调用点写 `.Replace(...)` 是编不过的，而这类局部恰恰是引用被塞进
        // 通用寄存器后定型链断掉的产物。
        foreach (var (id, receiver) in ReceiverTypes(body))
        {
            if (!joined.TryGetValue(id, out var current)
                || IsOpen(current)
                || current is TypeConstraint.Integer { Width: 64 })
            {
                joined[id] = receiver;
                conflicting.Remove(id);
            }
        }

        var allLocalAssignments = Assignments(body)
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.ToList());

        bool IsBooleanCompatibleValue(SemanticExpression expr, HashSet<int> boolLocals) =>
            LooksBoolean(expr)
            || expr is SemanticExpression.Constant constant
                && (constant.Value is bool
                    || SemanticConstants.TryInt64(constant, out var number) && number is 0 or 1)
            || PeelLocal(expr) is { } localRef
                && (boolLocals.Contains(localRef.Id)
                    || joined.GetValueOrDefault(localRef.Id) is TypeConstraint.Integer { Width: 1 })
            || expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [_, var whenTrue, var whenFalse]
                }
                && IsBooleanCompatibleValue(whenTrue, boolLocals)
                && IsBooleanCompatibleValue(whenFalse, boolLocals);

        var booleanAssigned = new HashSet<int>();
        foreach (var (id, localAssigns) in allLocalAssignments)
        {
            // IL2CPP 把 `a && b` 写进 32/64 位寄存器。Join 两个 Integer 会取更宽的，
            // 声明就停在 int/long，使用点再 `!= 0`。只有当该局部的**全部**赋值都与布尔兼容
            // （布尔运算 / 0 / 1 / bool 局部）且至少有一处明确是布尔运算时才按 bool 声明，
            // 绝不把另一分支赋了 42 的整数局部改写成 bool！
            if (!localAssigns.Any(assign =>
                LooksBoolean(assign.Value)
                && assign.Target is SemanticExpression.Local local
                && (IsOpen(local.Type) || local.Type is TypeConstraint.Integer { Width: not 1 })))
            {
                continue;
            }

            if (!localAssigns.All(assign => IsBooleanCompatibleValue(assign.Value, booleanAssigned)))
            {
                continue;
            }

            joined[id] = new TypeConstraint.Integer(
                1,
                Signedness.Unsigned,
                localAssigns[0].Evidence);
            conflicting.Remove(id);
            booleanAssigned.Add(id);
        }

        var propagatedBool = true;
        while (propagatedBool)
        {
            propagatedBool = false;
            foreach (var (id, localAssigns) in allLocalAssignments)
            {
                // `x = a && b; y = x;` 的 y 仍带着寄存器宽度。只跟这次逻辑运算走，
                // 且仅当 y 的全部赋值均与布尔兼容时才收成 bool（不破坏赋过非 0/1 整数的局部）。
                if (booleanAssigned.Contains(id)
                    || !localAssigns.Any(assign =>
                        PeelLocal(assign.Value) is { } source && booleanAssigned.Contains(source.Id))
                    || !localAssigns.All(assign => IsBooleanCompatibleValue(assign.Value, booleanAssigned)))
                {
                    continue;
                }

                joined[id] = new TypeConstraint.Integer(
                    1,
                    Signedness.Unsigned,
                    localAssigns[0].Evidence);
                conflicting.Remove(id);
                booleanAssigned.Add(id);
                propagatedBool = true;
            }
        }

        NarrowRegisterWidthIntegers(body, joined);

        // 赋过装箱值（同一栈格分路装过 double / int 的 object 载体，及抄走它的局部）的局部就是 object：
        // 这里的 object 不是「还没定型」，不能再按其余赋值（Dictionary / List / string）并成 IEnumerable，
        // 否则装进去的数要写成 `(IEnumerable)(object)num`。
        foreach (var (id, boxed) in BoxedLocals(body))
        {
            joined[id] = boxed;
            conflicting.Remove(id);
        }

        // 拆箱（转成值类型）的操作数是一颗盒子：声明成某个类就拆不出来（`(Vector2)transform` 是 CS0030）。同一颗 object 在一个分支里
        // castclass 成类（castclass 交回同一个指针，判空那次出现带着类的定型）、在另几个分支里拆箱（actor-controller BodyShape.Serialize 的
        // `lValue`）：按 object 声明，castclass 那一支照写 `(Transform)value`。
        foreach (var id in UnboxedOperands(body))
        {
            if (joined.TryGetValue(id, out var current)
                && current is TypeConstraint.ManagedReference { Type: { } reference }
                && reference.FullName is not ("System.Object" or "System.ValueType" or "System.Enum"))
            {
                joined[id] = new TypeConstraint.ManagedReference(BoxedObjectType, current.Evidence);
                conflicting.Remove(id);
            }
        }

        // 赋自 object 且在方法内用 `is T` / `as T` 测试过运行时类型的局部（例如 `object v = item.Value; if (!(v is string)) ... v as Dictionary<,>`）：
        // 若被窄化成了某个被测类型（或测试了多个不同类型），改回 object，避免另一分支触发 CS0039 与运行期强转异常。
        foreach (var id in TypeTestedObjectLocals(body, joined))
        {
            if (joined.TryGetValue(id, out var current))
            {
                joined[id] = new TypeConstraint.ManagedReference(BoxedObjectType, current.Evidence);
                conflicting.Remove(id);
            }
        }

        ConcreteInstances(body, joined, conflicting);

        // 按引用交出的局部（ref / out 实参）：实参变量的类型必须与形参的被引用类型完全相同（ECMA-334 §12.6.2.3 / §9.2.6），
        // 套了转换的 `ref (int)x` 不是变量（CS1510）。形参类型出自 metadata 签名，声明跟它走，别处的读写由转换接住
        // （Cinemachine `int heading = (int)m_Heading.m_Definition; LegacyUpgrade(ref heading, …)` 曾写成 `ref (int)definition`）。
        foreach (var (id, referent) in ByRefArgumentTypes(body, joined))
        {
            joined[id] = referent;
            conflicting.Remove(id);
        }

        // `foreach (var x in coll)`（TypedItem == false）的循环变量在 C# 中由集合元素类型定型，
        // 不能被循环体里 `if (x is Derived)` 分支收窄后的局部出现盖成 Derived（否则发射层省略强制转换触发 CS1061）。
        foreach (var (id, elementType) in ForEachVarItemTypes(body, joined))
        {
            joined[id] = elementType;
            conflicting.Remove(id);
        }

        // 诊断（默认关）：每个局部各处出现时带的类型、赋值右值推出的类型、最后定下的声明类型。
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LOCALTYPES") == "1")
        {
            foreach (var (id, seen) in observed.OrderBy(entry => entry.Key))
            {
                var assigned = Assignments(body)
                    .Where(assign => assign.Target is SemanticExpression.Local { Id: var target } && target == id)
                    .Select(assign => CSharpTypeRenderer.RenderName(InferAssignedType(assign.Value, joined)));
                Console.Error.WriteLine(
                    $"[localtype] {id} seen=[{string.Join(", ", seen.Select(CSharpTypeRenderer.RenderName).Distinct())}]"
                    + $" assigned=[{string.Join(", ", assigned.Distinct())}]"
                    + $" final={(joined.TryGetValue(id, out var final) ? CSharpTypeRenderer.RenderName(final) : "-")}"
                    + $"{(conflicting.Contains(id) ? " conflict" : string.Empty)}");
            }
        }

        // 值是 Unknown 的两种来源要分开：没人说过话的局部照旧留给赋值点自己定型；
        // 定型互相冲突或出现非法存储类型（静态类 / System.Void）而降到 Unknown 的，必须记下来，
        // 声明与使用才会一致地发成 object，防止 CSharpStatementEmitter 回退到 local.Type。
        foreach (var (id, current) in joined.ToList())
        {
            if (IsDisallowedStorageType(current))
            {
                joined[id] = new TypeConstraint.Unknown(current.Evidence);
                conflicting.Add(id);
            }
            else if (current is TypeConstraint.Unknown && disallowedObserved.Contains(id))
            {
                conflicting.Add(id);
            }
        }

        return joined
            .Where(entry => entry.Value is not TypeConstraint.Unknown
                || conflicting.Contains(entry.Key))
            .ToImmutableDictionary(entry => entry.Key, entry => entry.Value);
    }

    private static IEnumerable<int> TypeTestedObjectLocals(
        StructuredStatement.Block body,
        IReadOnlyDictionary<int, TypeConstraint> joined)
    {
        var testedByLocal = new Dictionary<int, HashSet<string>>();
        foreach (var expr in Expressions(body))
        {
            if (expr is SemanticExpression.Unary
                {
                    Operator: "as" or "is",
                    Operand: var operand,
                    Type: TypeConstraint.ManagedReference { Type: { } tested }
                }
                && tested.FullName != "System.Object")
            {
                var inner = operand;
                while (inner is SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var next })
                {
                    inner = next;
                }

                if (inner is SemanticExpression.Local local)
                {
                    if (!testedByLocal.TryGetValue(local.Id, out var set))
                    {
                        testedByLocal[local.Id] = set = new HashSet<string>(StringComparer.Ordinal);
                    }

                    set.Add(CSharpTypeRenderer.RenderName(new TypeConstraint.ManagedReference(tested, expr.Evidence)));
                }
            }
        }

        if (testedByLocal.Count == 0)
        {
            yield break;
        }

        var assignedObject = new HashSet<int>();
        foreach (var assign in Assignments(body))
        {
            if (assign.Target is SemanticExpression.Local target
                && testedByLocal.ContainsKey(target.Id)
                && InferAssignedType(assign.Value, joined) is TypeConstraint.ManagedReference { Type.FullName: "System.Object" })
            {
                assignedObject.Add(target.Id);
            }
        }

        foreach (var (id, testedNames) in testedByLocal)
        {
            if (!assignedObject.Contains(id)
                || !joined.TryGetValue(id, out var current)
                || current is not TypeConstraint.ManagedReference { Type: { } reference }
                || reference.FullName is "System.Object" or "System.ValueType" or "System.Enum")
            {
                continue;
            }

            var currentName = CSharpTypeRenderer.RenderName(current);
            if (testedNames.Contains(currentName) || testedNames.Count >= 2)
            {
                yield return id;
            }
        }
    }

    private static IEnumerable<(int Id, TypeConstraint ElementType)> ForEachVarItemTypes(
        StructuredStatement statement,
        IReadOnlyDictionary<int, TypeConstraint> joined)
    {
        foreach (var loop in CollectForEach(statement))
        {
            if (loop.TypedItem || loop.Item is not { } item)
            {
                continue;
            }

            var collectionType = loop.Collection is SemanticExpression.Local collLocal
                && joined.TryGetValue(collLocal.Id, out var unified)
                    ? unified
                    : loop.Collection.Type;
            var elementType = TryCollectionElementType(collectionType, item.Evidence)
                ?? (item.Type is not (TypeConstraint.Unknown or TypeConstraint.Conflict) ? item.Type : null);
            if (elementType is not null && !IsDisallowedStorageType(elementType))
            {
                yield return (item.Id, elementType);
            }
        }
    }

    private static IEnumerable<StructuredStatement.ForEach> CollectForEach(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.ForEach loop:
                yield return loop;
                foreach (var child in CollectForEach(loop.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements.SelectMany(CollectForEach))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.If conditional:
                foreach (var child in CollectForEach(conditional.Then))
                {
                    yield return child;
                }

                if (conditional.Else is { } otherwise)
                {
                    foreach (var child in CollectForEach(otherwise))
                    {
                        yield return child;
                    }
                }

                break;
            case StructuredStatement.While loop:
                foreach (var child in CollectForEach(loop.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.DoWhile loop:
                foreach (var child in CollectForEach(loop.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.For loop:
                foreach (var child in CollectForEach(loop.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Using scoped:
                foreach (var child in CollectForEach(scoped.Body))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Switch selection:
                foreach (var child in selection.Cases.SelectMany(entry => CollectForEach(entry.Body))
                             .Concat(CollectForEach(selection.Default)))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Try guarded:
                foreach (var child in CollectForEach(guarded.Body)
                             .Concat(CollectForEach(guarded.Handler))
                             .Concat(guarded.Catches.IsDefaultOrEmpty ? [] : guarded.Catches.SelectMany(c => CollectForEach(c.Body)))
                             .Concat(guarded.Finally is { } fin ? CollectForEach(fin) : []))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Semantic semantic:
                foreach (var child in NestedLambdaBodies.Of(semantic.Statement).SelectMany(CollectForEach))
                {
                    yield return child;
                }

                break;
        }
    }

    private static TypeConstraint? TryCollectionElementType(TypeConstraint collectionType, EvidenceSet evidence)
    {
        if (ManagedArrayType.TryElement(collectionType, out var arrayElem))
        {
            return arrayElem;
        }

        if (collectionType is TypeConstraint.ManagedReference { Type: { Arguments: [var elemKey] } key }
            && key.Name is "List`1" or "IList`1" or "IEnumerable`1" or "ICollection`1"
                or "IReadOnlyList`1" or "IReadOnlyCollection`1" or "HashSet`1" or "Queue`1" or "Stack`1" or "LinkedList`1")
        {
            // 使用 ManagedArrayType.ConstraintOf 按元素真实类别返回基元/值类型/引用类型，
            // 避免把 List<int> / List<Vector3> 的迭代元素错标为 ManagedReference！
            return ManagedArrayType.ConstraintOf(elemKey, evidence);
        }

        return null;
    }

    /// <summary>
    /// 按引用交出的那个局部：实参就是局部，或者是枚举局部的 <c>value__</c> 交给整数形参——<c>value__</c> 是枚举值的整数存储，
    /// 交出它就是交出这个变量本身，源码里那是一个整数局部（<c>int heading = (int)m_Definition; LegacyUpgrade(ref heading)</c>）。
    /// </summary>
    internal static SemanticExpression.Local? ByRefLocal(SemanticExpression argument, TypeKey referent)
    {
        argument = UnwrapAddressOf(argument);
        return argument switch
        {
            SemanticExpression.Local local => local,
            SemanticExpression.Field { Key.Name: "value__", Receiver: SemanticExpression.Local local }
                when CSharpExpressionEmitter.ValueOf(referent, local.Evidence) is TypeConstraint.Integer => local,
            _ => null
        };
    }

    /// <summary>
    /// 作为 ref / out / in 实参交出去的局部 → 形参的被引用类型。几处交给不同的类型（要拆临时量才说得通）、被引用类型还带着类型形参
    /// 或是共享占位 object 时不给；`in` 实参若已与形参隐式兼容（如 `int` → `in double` 或 `Derived` → `in Base`）保留原类型。
    /// </summary>
    private static Dictionary<int, TypeConstraint> ByRefArgumentTypes(
        StructuredStatement.Block body,
        IReadOnlyDictionary<int, TypeConstraint> joined)
    {
        var found = new Dictionary<int, TypeConstraint?>();
        foreach (var call in Expressions(body).OfType<SemanticExpression.Call>())
        {
            if (call.ParameterTypes.IsDefaultOrEmpty)
            {
                continue;
            }

            var isUnsafeInteriorPtrOp = call.Method is { Name: var unsafeOpName } unsafeOpMethod
                && (call.DeclaringInstance ?? unsafeOpMethod.DeclaringType) is
                {
                    Namespace: "System.Runtime.CompilerServices" or "Internal.Runtime.CompilerServices",
                    Name: "Unsafe"
                }
                && (unsafeOpName is "Add" or "AddByteOffset" or "Subtract" or "SubtractByteOffset" or "AsPointer" or "ByteOffset" or "AreSame" or "IsAddressLessThan" or "IsAddressGreaterThan"
                    || unsafeOpName.StartsWith("Add`", StringComparison.Ordinal)
                    || unsafeOpName.StartsWith("Add<", StringComparison.Ordinal)
                    || unsafeOpName.StartsWith("AddByteOffset`", StringComparison.Ordinal)
                    || unsafeOpName.StartsWith("AddByteOffset<", StringComparison.Ordinal)
                    || unsafeOpName.StartsWith("Subtract`", StringComparison.Ordinal)
                    || unsafeOpName.StartsWith("Subtract<", StringComparison.Ordinal)
                    || unsafeOpName.StartsWith("SubtractByteOffset`", StringComparison.Ordinal)
                    || unsafeOpName.StartsWith("SubtractByteOffset<", StringComparison.Ordinal)
                    || unsafeOpName.StartsWith("AsPointer`", StringComparison.Ordinal)
                    || unsafeOpName.StartsWith("AsPointer<", StringComparison.Ordinal));

            // 实参与形参按下标一一对应（接收者另放，见 EmitArgument）。
            for (var index = 0; index < call.ParameterTypes.Length && index < call.Arguments.Length; index++)
            {
                if (isUnsafeInteriorPtrOp
                    && call.Arguments[index] is not SemanticExpression.AddressOf
                    && !(call.Arguments[index] is SemanticExpression.Local refLoc && RefLocalBinding.IsRefLocal(refLoc)))
                {
                    continue;
                }

                if (call.ParameterTypes[index] is not TypeConstraint.ManagedByRef { Direction: ByRefDirection.Ref or ByRefDirection.Out or ByRefDirection.In, Type: { } key } byRef
                    || ByRefLocal(call.Arguments[index], key) is not { } local)
                {
                    continue;
                }

                // 局部已经按开放形声明（泛型定义体里的 `List<KeyValuePair<TKey, TValue>>`）而形参还是共享实例的闭合形时，
                // 该换的是形参那一边（共享形擦除），不拿共享实例去压开放形的声明。
                var declaredNow = joined.TryGetValue(local.Id, out var now) ? now : local.Type;
                var exactObjectByRef = IsSystemObject(key)
                    && byRef.Direction is ByRefDirection.Ref or ByRefDirection.Out
                    && local.Type is TypeConstraint.ManagedReference { Type: { } origKey }
                    && IsSystemObject(origKey);
                TypeConstraint? referent = exactObjectByRef
                    ? new TypeConstraint.ManagedReference(key, byRef.Evidence)
                    : MentionsTypeParameter(key)
                        || IsSystemObject(key)
                        || IsDisallowedStorageKey(key)
                        || KeyOfDeclared(declaredNow) is { } openNow && MentionsTypeParameter(openNow)
                        ? null
                        : CSharpExpressionEmitter.TryByRefCallValueType(key, byRef.Evidence) is { } primitive
                            ? primitive
                            : CSharpCoercion.IsValueType?.Invoke(key) switch
                            {
                                true => new TypeConstraint.ManagedValue(key, byRef.Evidence),
                                false => new TypeConstraint.ManagedReference(key, byRef.Evidence),
                                null => CSharpCoercion.IsEnumType?.Invoke(key) == true
                                    ? new TypeConstraint.ManagedValue(key, byRef.Evidence)
                                    : ManagedArrayType.IsArray(key) || string.Equals(key.FullName, "System.String", StringComparison.Ordinal)
                                        ? new TypeConstraint.ManagedReference(key, byRef.Evidence)
                                        : declaredNow switch
                                        {
                                            TypeConstraint.ManagedReference => new TypeConstraint.ManagedReference(key, byRef.Evidence),
                                            _ => new TypeConstraint.ManagedValue(key, byRef.Evidence)
                                        }
                            };

                if (referent is not null
                    && byRef.Direction == ByRefDirection.In
                    && IsImplicitlyCompatibleWithInReferent(declaredNow, referent))
                {
                    continue;
                }

                found[local.Id] = found.TryGetValue(local.Id, out var earlier) && (earlier is null || referent is null || !TypeConstraintShape.Same(earlier, referent))
                    ? null
                    : referent;
            }
        }

        return found
            .Where(entry => entry.Value is not null)
            .ToDictionary(entry => entry.Key, entry => entry.Value!);
    }

    private static bool IsImplicitlyCompatibleWithInReferent(TypeConstraint declared, TypeConstraint referent)
    {
        if (TypeConstraintShape.Same(declared, referent))
        {
            return true;
        }

        if (declared is TypeConstraint.ManagedReference { Type: { } declKey }
            && referent is TypeConstraint.ManagedReference { Type: { } refKey })
        {
            return CSharpCoercion.TypeHierarchy?.Invoke(declKey, refKey) == true;
        }

        var from = CSharpTypeRenderer.RenderName(declared);
        var to = CSharpTypeRenderer.RenderName(referent);
        return (declared, referent) switch
        {
            (TypeConstraint.Integer { Width: > 1 }, TypeConstraint.Integer { Width: > 1 } or TypeConstraint.Float) =>
                CSharpCoercion.IsImplicitNumeric(from, to),
            (TypeConstraint.Float, TypeConstraint.Float) =>
                CSharpCoercion.IsImplicitNumeric(from, to),
            _ => false
        };
    }

    /// <summary>
    /// 局部的定型里还留着类型形参（降层时按泛型定义里的字段 / 返回类型定的：`T[] items2`），赋进来的值却都是它的同一个具体实例
    /// （`positions.Resize(n).Items` 已按接收者 ExposedList&lt;float&gt; 闭合成 float[]）：声明跟着具体的走。T 不在作用域里时写成 T[] 编不过
    /// （CS0246，spine PathConstraint.ComputeWorldPositions 等），在作用域里 T[] 也装不下 float[]。有一处赋值还带着类型形参、或几处实例不同，不动。
    /// </summary>
    private static void ConcreteInstances(
        StructuredStatement.Block body,
        Dictionary<int, TypeConstraint> joined,
        HashSet<int> conflicting)
    {
        // 读回一个换了声明的数组的元素的局部（`T item = items3[i]`）下一轮才看得见具体的元素类型。
        for (var round = 0; round < 4 && ConcreteInstancesOnce(body, joined, conflicting); round++)
        {
        }
    }

    private static bool ConcreteInstancesOnce(
        StructuredStatement.Block body,
        Dictionary<int, TypeConstraint> joined,
        HashSet<int> conflicting)
    {
        var chosen = new Dictionary<int, TypeConstraint?>();
        foreach (var assign in Assignments(body))
        {
            if (assign.Target is not SemanticExpression.Local local
                || !joined.TryGetValue(local.Id, out var current)
                || KeyOfDeclared(current) is not { } open
                || !MentionsTypeParameter(open)
                // 声明点的占位（`x = Uninitialized()`、`default`）不说类型。
                || assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.IsEmpty: true })
            {
                continue;
            }

            // 元素读的类型按数组局部此刻的声明取（节点上记的还是换声明之前的 T）。
            var inferred = assign.Value is SemanticExpression.ArrayElement { Array: SemanticExpression.Local array, Second: null }
                && joined.TryGetValue(array.Id, out var arrayType)
                && ManagedArrayType.TryElement(arrayType, out var elementType)
                    ? elementType
                    : InferAssignedType(assign.Value, joined);
            chosen[local.Id] = ManagedArrayType.KeyOf(inferred) is { } concrete
                && IsInstanceOf(open, concrete)
                && (!chosen.TryGetValue(local.Id, out var earlier) || earlier is not null && TypeConstraintShape.Same(earlier, inferred))
                    ? inferred
                    : null;
        }

        var changed = false;
        foreach (var (id, type) in chosen)
        {
            if (type is not null && !TypeConstraintShape.Same(joined[id], type))
            {
                joined[id] = type;
                conflicting.Remove(id);
                changed = true;
            }
        }

        return changed;
    }

    private static TypeKey? KeyOfDeclared(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue { Type: var value } => value,
            _ => null
        };

    /// <summary>类型里有没有类型形参（本身、数组元素、构造实参里）。</summary>
    private static bool MentionsTypeParameter(TypeKey key)
    {
        var rank = ManagedArrayType.RankOf(key.Name);
        if (rank >= 1)
        {
            var element = key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] };
            return MentionsTypeParameter(element);
        }

        return key.Name.Length > 0 && CSharpCoercion.IsUnboundTypeParameter(key)
            || key.IsConstructed && key.Arguments.Any(MentionsTypeParameter);
    }

    /// <summary><paramref name="concrete"/> 是把 <paramref name="open"/> 里的类型形参换成具体类型得到的实例（T → float、T[] → float[]、List&lt;T&gt; → List&lt;float&gt;）。</summary>
    private static bool IsInstanceOf(TypeKey open, TypeKey concrete)
    {
        if (MentionsTypeParameter(concrete))
        {
            return false;
        }

        var openRank = ManagedArrayType.RankOf(open.Name);
        var concreteRank = ManagedArrayType.RankOf(concrete.Name);
        if (openRank >= 1 || concreteRank >= 1)
        {
            if (openRank == concreteRank)
            {
                var openElement = open with { Name = open.Name[..^ManagedArrayType.RankSuffix(openRank).Length] };
                var concreteElement = concrete with { Name = concrete.Name[..^ManagedArrayType.RankSuffix(concreteRank).Length] };
                return IsInstanceOf(openElement, concreteElement);
            }

            return openRank == 0 && !open.IsConstructed && CSharpCoercion.IsUnboundTypeParameter(open);
        }

        if (!open.IsConstructed && CSharpCoercion.IsUnboundTypeParameter(open))
        {
            return true;
        }

        return open.IsConstructed
            && concrete.IsConstructed
            && TypeKey.SameDefinition(open, concrete)
            && open.Arguments.Length == concrete.Arguments.Length
            && open.Arguments.Zip(concrete.Arguments).All(pair => pair.First.Equals(pair.Second) || IsInstanceOf(pair.First, pair.Second));
    }

    private static readonly TypeKey BoxedObjectType = new("mscorlib.dll", "System", "Object");

    /// <summary>当过拆箱操作数的局部：<c>(T)x</c>，T 是值类型（结构体 / 枚举）。</summary>
    private static HashSet<int> UnboxedOperands(StructuredStatement.Block body) =>
        Expressions(body)
            .OfType<SemanticExpression.Unary>()
            .Where(cast => cast is { Operator: "cast", Type: TypeConstraint.ManagedValue or TypeConstraint.Enum })
            .Select(cast => cast.Operand)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();

    private static Dictionary<int, TypeConstraint> BoxedLocals(StructuredStatement.Block body)
    {
        var boxed = new Dictionary<int, TypeConstraint>();
        var assignments = Assignments(body).Where(assign => assign.Target is SemanticExpression.Local).ToList();
        bool grew;
        do
        {
            grew = false;
            foreach (var assign in assignments)
            {
                var target = ((SemanticExpression.Local)assign.Target).Id;
                var type = assign.Value switch
                {
                    SemanticExpression.Unary { Operator: "box" } box => box.Type,
                    SemanticExpression.Local source => boxed.GetValueOrDefault(source.Id),
                    _ => null
                };
                if (type is not null && boxed.TryAdd(target, type))
                {
                    grew = true;
                }
            }
        }
        while (grew);

        return boxed;
    }

    /// <summary>
    /// 停在寄存器宽度（64 位整数）上、却只被赋过 32 位及更窄整数（int / uint / short / bool / 枚举，
    /// 来自调用的声明返回类型、字段、数组长度）和放得下的字面量的局部，按那个窄类型声明。
    /// AAPCS64 里 32 位返回值只占 w0、高 32 位未定义，`bl` 之后整颗 x0 只是寄存器宽度，不是 C# 的 long：
    /// `long count = list.Count;` 源码是 `int count`。赋的都是同一个窄值，C# 里窄局部在任何用到 long 的地方
    /// 都会照样（有符号地）扩宽，和原来的 long 声明一样，读法不变。
    /// 有一处赋的是真 64 位值（long 字段、64 位运算的结果）、被按 ref / out 传出去、窄类型彼此不一致，都不动。
    /// 赋值来自别的局部时跟着那个局部的结果走（不动点）。
    /// </summary>
    private static void NarrowRegisterWidthIntegers(
        StructuredStatement.Block body,
        Dictionary<int, TypeConstraint> joined)
    {
        var blockedByUse = new HashSet<int>();
        foreach (var expression in Expressions(body))
        {
            switch (expression)
            {
                case SemanticExpression.Call call:
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (UnwrapAddressOf(call.Arguments[index]) is SemanticExpression.Local local
                            && !call.ParameterTypes.IsDefaultOrEmpty
                            && index < call.ParameterTypes.Length)
                        {
                            var paramType = call.ParameterTypes[index];
                            // 按 ref/out/in 传出、或实参位元数据明确要求 64 位整数（窄化为 int 会改变重载决议或装箱类型）时禁止窄化。
                            if (paramType is TypeConstraint.ManagedByRef
                                or TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unknown })
                            {
                                blockedByUse.Add(local.Id);
                            }
                        }
                    }

                    break;
                case SemanticExpression.NewObject allocation:
                    for (var index = 0; index < allocation.Arguments.Length; index++)
                    {
                        if (UnwrapAddressOf(allocation.Arguments[index]) is SemanticExpression.Local local
                            && !allocation.ParameterTypes.IsDefaultOrEmpty
                            && index < allocation.ParameterTypes.Length
                            && allocation.ParameterTypes[index] is TypeConstraint.ManagedByRef
                                or TypeConstraint.Integer { Width: 64, Signedness: not Signedness.Unknown })
                        {
                            blockedByUse.Add(local.Id);
                        }
                    }

                    break;
                case SemanticExpression.Binary binary
                    when binary.Type is TypeConstraint.Integer { Width: 64 }:
                    // 64 位移位（x << 32 在 int 上变成 x << 0）以及 64 位算术/位运算：
                    // 若局部窄化成 int 会导致 32 位移位掩码或 32 位截断溢出，禁止窄化。
                    if (binary.Operator is "<<" or ">>" or ">>>"
                        && binary.Left is SemanticExpression.Local shiftLeft)
                    {
                        blockedByUse.Add(shiftLeft.Id);
                    }
                    else if (binary.Operator is "+" or "-" or "*" or "/" or "%" or "&" or "|" or "^")
                    {
                        var leftIs64 = binary.Left is not SemanticExpression.Local
                            && binary.Left.Type is TypeConstraint.Integer { Width: 64 };
                        var rightIs64 = binary.Right is not SemanticExpression.Local
                            && binary.Right.Type is TypeConstraint.Integer { Width: 64 };
                        if (!rightIs64 && binary.Left is SemanticExpression.Local leftLocal)
                        {
                            blockedByUse.Add(leftLocal.Id);
                        }

                        if (!leftIs64 && binary.Right is SemanticExpression.Local rightLocal)
                        {
                            blockedByUse.Add(rightLocal.Id);
                        }
                    }

                    break;
                case SemanticExpression.Unary { Operator: "-" or "~", Type: TypeConstraint.Integer { Width: 64 }, Operand: SemanticExpression.Local unaryLocal }:
                    blockedByUse.Add(unaryLocal.Id);
                    break;
                case SemanticExpression.RuntimeIntrinsic { Name: "value_box" or "il2cpp_value_box" } box:
                    foreach (var arg in box.Arguments)
                    {
                        if (arg is SemanticExpression.Local boxedLocal)
                        {
                            blockedByUse.Add(boxedLocal.Id);
                        }
                    }

                    break;
            }
        }

        var assigned = Assignments(body)
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => !blockedByUse.Contains(group.Key)
                && joined.GetValueOrDefault(group.Key) is TypeConstraint.Integer { Width: 64, IsCharacter: false })
            .ToDictionary(group => group.Key, group => group.Select(assign => assign.Value).ToList());
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (id, values) in assigned)
            {
                if (joined[id] is not TypeConstraint.Integer { Width: 64 })
                {
                    continue;
                }

                TypeConstraint? narrow = null;
                var blocked = false;
                foreach (var value in values.Where(value => value is not SemanticExpression.Constant))
                {
                    var type = value is SemanticExpression.Local source && joined.TryGetValue(source.Id, out var unified)
                        ? unified
                        : InferAssignedType(value, joined);
                    if (type is not (TypeConstraint.Integer { Width: >= 1 and <= 32 } or TypeConstraint.Enum)
                        || narrow is not null
                            && CSharpTypeRenderer.RenderName(narrow) != CSharpTypeRenderer.RenderName(type))
                    {
                        blocked = true;
                        break;
                    }

                    narrow ??= type;
                }

                // 字面量（`mov x8, xzr` 的 0）不定宽，只要在窄类型里原样放得下。
                if (!blocked
                    && narrow is not null
                    && !TypeConstraintShape.Same(joined[id], narrow)
                    && values.OfType<SemanticExpression.Constant>().All(constant =>
                        CSharpTypeRenderer.RenderName(constant.Type) == CSharpTypeRenderer.RenderName(narrow)
                        || CSharpLiteralTyping.Retype(constant, narrow) is not null))
                {
                    joined[id] = narrow;
                    changed = true;
                }
            }
        }
    }

    private static void Observe(
        Dictionary<int, TypeConstraint> joined,
        HashSet<int> conflicting,
        HashSet<int> disallowedObserved,
        Dictionary<int, List<TypeConstraint>> observed,
        int id,
        TypeConstraint type)
    {
        if (IsDisallowedStorageType(type))
        {
            disallowedObserved.Add(id);
            type = new TypeConstraint.Unknown(type.Evidence);
        }

        if (!observed.TryGetValue(id, out var seen))
        {
            observed[id] = seen = [];
        }

        seen.Add(type);
        // 一旦发生过真冲突（joined 已退为 Unknown），后续再观察到新类型不能借 Join(Unknown, next) 把冲突盖掉，
        // 否则声明类型取决于语句顺序（例如两个不同枚举分支装箱到同一 object 局部会被后一个枚举盖掉）。
        // 全部观察到的类型仍记在 observed 里，供后面的 JoinReferencesByHierarchy 求最小公共引用超类型。
        if (conflicting.Contains(id))
        {
            return;
        }

        if (!joined.TryGetValue(id, out var existing))
        {
            joined[id] = type;
            return;
        }

        var result = Join(existing, type);
        if (result is TypeConstraint.Unknown
            && existing is not TypeConstraint.Unknown
            && type is not TypeConstraint.Unknown)
        {
            conflicting.Add(id);
        }

        joined[id] = result;
    }

    /// <summary>
    /// 两两合并遇到互不相关的引用类型就退成 Unknown（声明成 object、每个使用点都要强转），而且退了之后
    /// 下一处出现会把它盖掉（结果跟出现顺序有关）。冲突局部的全部出现若都是引用（或只说明"是个寄存器值"），
    /// 按类型层级取这些引用类型的最小公共超类型：<c>Dog</c>、<c>Cat</c> 并成 <c>Animal</c>。层级说不清就照旧。
    /// </summary>
    private static void JoinReferencesByHierarchy(
        Dictionary<int, TypeConstraint> joined,
        HashSet<int> conflicting,
        Dictionary<int, List<TypeConstraint>> observed)
    {
        if (CSharpCoercion.CommonSupertype is not { } common)
        {
            return;
        }

        foreach (var id in conflicting.Order().ToList())
        {
            var references = new List<TypeKey>();
            var evidence = EvidenceSet.Empty;
            var mixed = false;
            foreach (var type in observed[id])
            {
                switch (type)
                {
                    case TypeConstraint.ManagedReference { Type: { } key } when !IsSystemObject(key):
                        if (!references.Contains(key))
                        {
                            references.Add(key);
                        }

                        evidence = evidence.Union(type.Evidence);
                        break;
                    case TypeConstraint.Unknown
                        or TypeConstraint.ManagedReference
                        or TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unknown }:
                        break;
                    default:
                        mixed = true;
                        break;
                }
            }

            if (!mixed && references.Count >= 2 && common(references) is { } supertype)
            {
                joined[id] = new TypeConstraint.ManagedReference(supertype, evidence);
                conflicting.Remove(id);
            }
        }
    }

    /// <summary>
    /// 取两个定型的公共上界。
    ///
    /// φ 拷贝会把同一个寄存器在不同路径上的值搬到一处，这些值的类型可以毫无关系——一条路
    /// 上是字符串、另一条是整数。这种情况没有公共上界，落到 <c>Unknown</c>（发成 object）：
    /// 那是唯一能同时接住引用与装箱值的声明类型。之前的做法是"冲突就不记"，结果声明按其中
    /// 一条写、使用点按另一条读，转换补不上也编不过。
    /// </summary>
    private static TypeConstraint Join(TypeConstraint left, TypeConstraint right)
    {
        if (TypeConstraintShape.Same(left, right))
        {
            return left;
        }

        // 同一个枚举的两种写法（字段类型给的值类型键、比较 / 返回给的枚举约束）是同一个类型：取带底层整数的枚举约束，
        // 不当冲突退成 object（ChainOffer 的 `object myState = this.myState; switch (myState)`）。
        if (left is TypeConstraint.Enum { Type: var enumOnLeft }
            && right is TypeConstraint.ManagedValue { Type: var valueOnRight }
            && TypeKey.SameDefinition(enumOnLeft, valueOnRight))
        {
            return left;
        }

        if (right is TypeConstraint.Enum { Type: var enumOnRight }
            && left is TypeConstraint.ManagedValue { Type: var valueOnLeft }
            && TypeKey.SameDefinition(enumOnRight, valueOnLeft))
        {
            return right;
        }

        // Unknown 是"没有信息"，不是"信息为空集"：另一侧只要说了什么就照它。
        if (left is TypeConstraint.Unknown)
        {
            return right;
        }

        if (right is TypeConstraint.Unknown)
        {
            return left;
        }

        if (left is TypeConstraint.Conflict || right is TypeConstraint.Conflict)
        {
            return new TypeConstraint.Unknown(left.Evidence.Union(right.Evidence));
        }

        // 不带 TypeKey 的托管引用只说明"是个引用"，遇到具体引用类型时取具体那个。
        if (left is TypeConstraint.ManagedReference { Type: null } && IsManaged(right))
        {
            return right;
        }

        if (right is TypeConstraint.ManagedReference { Type: null } && IsManaged(left))
        {
            return left;
        }

        // 寄存器宽度推出来的未知符号 64 位整数遇上具体的托管引用：引用才是真类型；
        // 已确认符号的 long / ulong 与引用类型冲突，退回 Unknown（object）。
        if (left is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unknown }
            && right is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef)
        {
            return right;
        }

        if (right is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unknown }
            && left is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef)
        {
            return left;
        }

        if (left is TypeConstraint.ManagedReference { Type: { } leftKey }
            && right is TypeConstraint.ManagedReference { Type: { } rightKey })
        {
            if (IsSystemObject(leftKey) && !IsSystemObject(rightKey))
            {
                return right;
            }

            if (IsSystemObject(rightKey) && !IsSystemObject(leftKey))
            {
                return left;
            }

            if (TypeKey.SameDefinition(leftKey, rightKey))
            {
                if (!leftKey.IsConstructed && rightKey.IsConstructed)
                {
                    return right;
                }

                if (leftKey.IsConstructed && !rightKey.IsConstructed)
                {
                    return left;
                }
            }
        }

        if (left is TypeConstraint.ManagedValue { Type: { } leftValue }
            && right is TypeConstraint.ManagedValue { Type: { } rightValue }
            && TypeKey.SameDefinition(leftValue, rightValue))
        {
            if (!leftValue.IsConstructed && rightValue.IsConstructed)
            {
                return right;
            }

            if (leftValue.IsConstructed && !rightValue.IsConstructed)
            {
                return left;
            }
        }

        // 同一个值类型，一处标成值、一处标成引用。IR 里这两种标注都会落在同一个局部上：
        // `val T` 是值本身，`ref T` 是它在栈上的地址，或者装箱之后的那个引用。类型名是同一
        // 个，不是 φ 并进来的无关类型，所以不该退回 object——那样连 `d.field` 都写不出来。
        // 按值声明：C# 里值类型该装箱的地方会自己装箱，反过来却补不回来。
        if (BoxedPair(left, right) is { } unboxed)
        {
            return unboxed;
        }

        if (left is TypeConstraint.Integer leftInteger
            && right is TypeConstraint.Integer rightInteger)
        {
            var mergedEvidence = leftInteger.Evidence.Union(rightInteger.Evidence);
            // char (16 位) 在 ARM64 寄存器视图里常表现为 32 位 w 寄存器：与 <=32 位整数合并保持 16 位 char，
            // 但绝不把 64 位整数污染成 char，也不产出 Width == 32 && IsCharacter == true 的畸形约束。
            if ((leftInteger.IsCharacter && rightInteger.Width <= 32)
                || (rightInteger.IsCharacter && leftInteger.Width <= 32))
            {
                return new TypeConstraint.Integer(16, Signedness.Unsigned, mergedEvidence, IsCharacter: true);
            }

            var width = Math.Max(leftInteger.Width, rightInteger.Width);
            var signedness = leftInteger.Width > rightInteger.Width
                ? leftInteger.Signedness
                : rightInteger.Width > leftInteger.Width
                    ? rightInteger.Signedness
                    : leftInteger.Signedness == rightInteger.Signedness
                        ? leftInteger.Signedness
                        : leftInteger.Signedness == Signedness.Unknown
                            ? rightInteger.Signedness
                            : rightInteger.Signedness == Signedness.Unknown
                                ? leftInteger.Signedness
                                : Signedness.Signed;
            return new TypeConstraint.Integer(width, signedness, mergedEvidence, IsCharacter: false);
        }

        if (left is TypeConstraint.Float leftFloat
            && right is TypeConstraint.Float rightFloat)
        {
            return leftFloat.Width >= rightFloat.Width ? leftFloat : rightFloat;
        }

        // csel 写进 GPR 时局部还是未定符号的寄存器宽度整数，或单次无符号比较读取视图为同宽整数：
        // 允许同宽整数与浮点合并（混合真整数赋值与浮点赋值由上文冲突检查退回 object，不丢失精度）；绝不把 64 位 long 与 32 位 float 盲目并成 float！
        if (left is TypeConstraint.Integer leftInt && right is TypeConstraint.Float rightFlt
            && (leftInt.Width == rightFlt.Width || leftInt.Signedness == Signedness.Unknown))
        {
            return rightFlt;
        }

        if (right is TypeConstraint.Integer rightInt && left is TypeConstraint.Float leftFlt
            && (rightInt.Width == leftFlt.Width || rightInt.Signedness == Signedness.Unknown))
        {
            return leftFlt;
        }

        // 互不相关的引用类型之间没有继承信息可依，值类型之间也不能互转，一律退回。
        return new TypeConstraint.Unknown(left.Evidence.Union(right.Evidence));
    }

    /// <summary>
    /// 赋值右值节点自己常还是寄存器宽度；<c>csel</c> 一侧已经是 float / 0f 时，
    /// 声明应当跟浮点走，不能停在 <c>object</c>。
    /// </summary>
    private static TypeConstraint InferAssignedType(
        SemanticExpression value,
        IReadOnlyDictionary<int, TypeConstraint> joined)
    {
        if (value is SemanticExpression.Binary { Operator: "&&" or "||" } logic)
        {
            return new TypeConstraint.Integer(1, Signedness.Unsigned, logic.Evidence);
        }

        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [_, var whenTrue, var whenFalse]
            } select)
        {
            if ((FloatTypeOf(whenTrue) ?? FloatTypeOf(whenFalse)) is { } selected)
            {
                return selected;
            }

            if (select.Type is TypeConstraint.Unknown or TypeConstraint.Conflict)
            {
                var combined = Join(InferAssignedType(whenTrue, joined), InferAssignedType(whenFalse, joined));
                if (combined is not TypeConstraint.Unknown)
                {
                    return combined;
                }
            }
        }

        if (value is SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } binary)
        {
            return binary.Type as TypeConstraint.Float
                ?? new TypeConstraint.Float(32, binary.Evidence);
        }

        if (PeelCharacterWidening(value, joined) is { } character)
        {
            return UnifiedCharacter(character, joined);
        }

        if (IsStringCharAccess(value))
        {
            return new TypeConstraint.Integer(
                16,
                Signedness.Unsigned,
                value.Evidence,
                IsCharacter: true);
        }

        return value.Type;
    }

    /// <summary>
    /// <c>string.get_Chars</c> / 字符串索引器在 CLR 里返回 <c>char</c>
    /// （ECMA <c>ELEMENT_TYPE_CHAR</c>），il2cpp 却经常按 <c>uint16</c> 定型。
    /// </summary>
    private static bool IsStringCharAccess(SemanticExpression value) =>
        value is SemanticExpression.Call { Method: { } method }
        && (string.Equals(method.Name, "get_Chars", StringComparison.Ordinal)
            || string.Equals(method.Name, "get_Item", StringComparison.Ordinal)
                && IsSystemString(method.DeclaringType));

    private static bool IsSystemString(TypeKey type) =>
        string.Equals(type.Name, "String", StringComparison.Ordinal)
        && (string.IsNullOrEmpty(type.Namespace)
            || string.Equals(type.Namespace, "System", StringComparison.Ordinal));

    /// <summary>
    /// 同一字段两处定型：metadata 给出的托管类型压过比较点推出来的整数宽度。
    /// </summary>
    private static TypeConstraint? BetterFieldType(
        TypeConstraint candidate,
        TypeConstraint existing)
    {
        if (TypeConstraintShape.Same(candidate, existing))
        {
            return null;
        }

        if (existing is TypeConstraint.Unknown && candidate is not TypeConstraint.Unknown)
        {
            return candidate;
        }

        if (candidate is TypeConstraint.Unknown)
        {
            return null;
        }

        if (existing is TypeConstraint.Integer
            && candidate is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } }
                or TypeConstraint.ManagedValue { Type.Name.Length: > 0 }
                or TypeConstraint.ManagedByRef { Type: { Name.Length: > 0 } })
        {
            return candidate;
        }

        if (existing is TypeConstraint.Integer { IsCharacter: false }
            && candidate is TypeConstraint.Integer { IsCharacter: true })
        {
            return candidate;
        }

        if (existing is TypeConstraint.ManagedReference { Type: { } existingKey }
            && IsSystemObject(existingKey)
            && candidate is TypeConstraint.ManagedReference { Type: { } candidateKey }
            && candidateKey.Name.Length > 0
            && !IsSystemObject(candidateKey))
        {
            return candidate;
        }

        return null;
    }

    private static SemanticExpression? PeelCharacterWidening(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint>? joined)
    {
        if (expression is SemanticExpression.Unary unary
            && IsIntegerWidening(unary.Operator))
        {
            var inner = PeelCharacterWidening(unary.Operand, joined) ?? unary.Operand;
            if (IsCharacterValue(inner, joined))
            {
                return inner;
            }
        }

        if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && IsIntegerWidening(intrinsic.Name)
            && intrinsic.Arguments.Length == 1
            && IsCharacterValue(intrinsic.Arguments[0], joined))
        {
            return intrinsic.Arguments[0];
        }

        if (expression is SemanticExpression.Binary { Operator: "&" } mask)
        {
            if (IsCharacterValue(mask.Left, joined) && IsCharWidthMask(mask.Right))
            {
                return mask.Left;
            }

            // ARM64 常写成 `and w8, wzr, w0` 形状的立即数在左：`65535 & c`。
            if (IsCharacterValue(mask.Right, joined) && IsCharWidthMask(mask.Left))
            {
                return mask.Right;
            }
        }

        return null;
    }

    private static bool IsCharWidthMask(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && value switch
        {
            char character => character == '\uffff',
            ushort number => number == ushort.MaxValue,
            int number => number == ushort.MaxValue,
            uint number => number == ushort.MaxValue,
            long number => number == ushort.MaxValue,
            ulong number => number == ushort.MaxValue,
            _ => false
        };

    private static bool IsCharacterValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint>? joined) =>
        CSharpTypeRenderer.IsCharacter(expression.Type)
        || expression is SemanticExpression.Local local
            && joined is not null
            && joined.TryGetValue(local.Id, out var unified)
            && CSharpTypeRenderer.IsCharacter(unified)
        || IsStringCharAccess(expression);

    private static TypeConstraint UnifiedCharacter(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeConstraint> joined) =>
        expression is SemanticExpression.Local local
        && joined.TryGetValue(local.Id, out var unified)
        && CSharpTypeRenderer.IsCharacter(unified)
            ? unified
            : CSharpTypeRenderer.IsCharacter(expression.Type)
                ? expression.Type
                : new TypeConstraint.Integer(
                    16,
                    Signedness.Unsigned,
                    expression.Evidence,
                    IsCharacter: true);

    private static bool IsIntegerWidening(string name) =>
        name is "int_convert" or "uint_convert" or "cast"
            or "zero_extend" or "sign_extend" or "truncate"
            or "op_Implicit" or "op_Explicit";

    private static TypeConstraint.Float? FloatTypeOf(SemanticExpression expression) =>
        expression.Type as TypeConstraint.Float
        ?? expression switch
        {
            SemanticExpression.Constant { Value: double } constant =>
                new TypeConstraint.Float(64, constant.Evidence),
            SemanticExpression.Constant { Value: float } constant =>
                new TypeConstraint.Float(32, constant.Evidence),
            _ => null
        };

    /// <summary>
    /// 一侧是某个值类型的值、另一侧是同一个类型的引用时，给出值那一侧。两者指的是同一个
    /// 类型，差别只在 IR 怎么标注它；不是这种组合就返回 <see langword="null"/>。
    /// </summary>
    private static TypeConstraint? BoxedPair(TypeConstraint left, TypeConstraint right)
    {
        var (value, reference) =
            left is TypeConstraint.ManagedValue && right is TypeConstraint.ManagedReference
                ? (left, right)
                : right is TypeConstraint.ManagedValue && left is TypeConstraint.ManagedReference
                    ? (right, left)
                    : default((TypeConstraint?, TypeConstraint?));
        return value is TypeConstraint.ManagedValue { Type: { } valueKey }
            && reference is TypeConstraint.ManagedReference { Type: { } referenceKey }
            && TypeKey.SameDefinition(valueKey, referenceKey)
                ? value
                : null;
    }

    private static bool IsOpen(TypeConstraint type) =>
        type is TypeConstraint.Unknown or TypeConstraint.Conflict
        || type is TypeConstraint.ManagedReference { Type: null }
        || type is TypeConstraint.ManagedReference { Type: { } key }
            && (IsSystemObject(key) || !key.IsConstructed && key.Name.Contains('`', StringComparison.Ordinal))
        || type is TypeConstraint.ManagedValue { Type: { } value }
            && !value.IsConstructed && value.Name.Contains('`', StringComparison.Ordinal);

    /// <summary>
    /// 从实例调用反推接收者类型。<c>x.Replace(a, b)</c> 里的 x 只能是 <c>String</c>——实例
    /// 方法的接收者就是它的声明类型，这是 CLR 层面的事实，跟 Unity 版本无关。
    ///
    /// il2cpp 把引用存在通用寄存器里，而"先零初始化再赋引用"是它的常规形状（<c>null</c> 就是
    /// 0）；整数零和引用类型并不到一起，定型就停在 <c>long</c>，调用点随后编不过。这时候调用
    /// 点自己已经写明了答案。
    ///
    /// 同一个局部被当成两个不相干类型的接收者，说明定型已经乱了——挑一个只会把错误固定下来，
    /// 那种情况一并放掉。
    /// </summary>
    private static Dictionary<int, TypeConstraint> ReceiverTypes(StructuredStatement.Block body)
    {
        var found = new Dictionary<int, TypeConstraint>();
        var conflicting = new HashSet<int>();
        foreach (var call in Expressions(body).OfType<SemanticExpression.Call>())
        {
            if (call.Receiver is not SemanticExpression.Local local
                || call.Method is not { } method
                || IsSystemObject(method.DeclaringType)
                || IsDisallowedStorageKey(method.DeclaringType)
                || !CSharpTypeRenderer.IsDirectTypeName(method.DeclaringType))
            {
                continue;
            }

            // 基元的实例方法以值本身为接收者（`ulong index; index.ToString(…)`）：局部就是那颗标量，不是「指向 UInt64 的引用」。
            // 按引用记，清零写成 `ulong index = null`（CS0037）；按标量记还顺带定下了符号（ulong / long）。
            var receiver = ManagedArrayType.ConstraintOf(method.DeclaringType, call.Evidence);
            if (!found.TryGetValue(local.Id, out var existing))
            {
                found[local.Id] = receiver;
            }
            else if (receiver is TypeConstraint.ManagedReference
                ? !IsReferenceTo(existing, method.DeclaringType)
                : !TypeConstraintShape.Same(existing, receiver))
            {
                conflicting.Add(local.Id);
            }
        }

        foreach (var id in conflicting)
        {
            found.Remove(id);
        }

        return found;
    }

    /// <summary>
    /// 被当成实例接收者去调「非 <c>System.Type</c> 成员」的那些局部。<c>typeof</c> 的结果只
    /// 能调 <c>Type</c> 自己的成员，所以这些局部不可能是 <c>Type</c>。
    /// </summary>
    private static HashSet<int> ForeignInstanceReceivers(StructuredStatement.Block body)
    {
        var found = new HashSet<int>();
        foreach (var call in Expressions(body).OfType<SemanticExpression.Call>())
        {
            if (call.Receiver is SemanticExpression.Local local
                && call.Method is { } method
                && !IsSystemType(method.DeclaringType))
            {
                found.Add(local.Id);
            }
        }

        return found;
    }

    private static bool IsSystemType(TypeKey type) =>
        string.Equals(type.Namespace, "System", StringComparison.Ordinal)
        && string.Equals(type.Name, "Type", StringComparison.Ordinal);

    private static bool IsTypeUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal);

    private static bool LooksBoolean(SemanticExpression expression) =>
        expression is SemanticExpression.Binary { Operator: "&&" or "||" };

    private static SemanticExpression.Local? PeelLocal(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                return local;
            }

            if (current is not SemanticExpression.Unary { Operator: not ("!" or "~") } unary)
            {
                return null;
            }

            current = unary.Operand;
        }

        return null;
    }

    /// <summary>
    /// 赋值目标只带着寄存器宽度（64 位整数）时，那不是"这个局部是 long"，只是 SSA
    /// 还没定型。右值已经是具体引用（<c>GetComponent&lt;T&gt;</c>）就跟右值走，
    /// 和 <see cref="Join"/> 里 64 位对托管引用的规则同一条。
    /// 整数 0 和 float 常量的 <c>csel</c> 同样落在 64 位整数上，右值若已是 float 就跟它走。
    /// </summary>
    private static bool IsRegisterWidthHolding(TypeConstraint target, TypeConstraint value) =>
        target is TypeConstraint.Integer { Width: 64 }
        && (value is TypeConstraint.ManagedReference { Type: { } key }
            && !IsSystemObject(key)
            || value is TypeConstraint.Float
            || value is TypeConstraint.ManagedValue { Type.Namespace: not "System" });

    private static bool IsSystemObject(TypeKey type) =>
        string.Equals(type.Namespace, "System", StringComparison.Ordinal)
        && string.Equals(type.Name, "Object", StringComparison.Ordinal);

    private static bool IsManaged(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference
            or TypeConstraint.ManagedByRef
            or TypeConstraint.ManagedValue
            or TypeConstraint.Enum;

    private static bool IsReferenceTo(TypeConstraint type, TypeKey declaringType) =>
        type is TypeConstraint.ManagedReference { Type: { } owner }
        && SameType(owner, declaringType);

    /// <summary>
    /// 程序集名可能因 metadata 与 script 的写法不同而对不上，只比命名空间与类型名。
    /// </summary>
    private static bool SameAssembly(string? left, string? right) =>
        string.IsNullOrWhiteSpace(left)
        || string.IsNullOrWhiteSpace(right)
        || TypeKey.SameAssemblyOrCoreLib(left, right);

    private static bool SameType(TypeKey left, TypeKey right) =>
        SameAssembly(left.Assembly, right.Assembly)
        && string.Equals(left.Namespace, right.Namespace, StringComparison.Ordinal)
        && (string.Equals(left.Name, right.Name, StringComparison.Ordinal)
            // 同一个泛型类型的两种写法：实参打印在名字里（方法键上的 `StatePool<A, B>`）和放在实参表里（按定义视图写的 `StatePool` + [T, T1]）。
            || Written(left) is var (leftHead, leftCount)
                && Written(right) is var (rightHead, rightCount)
                && leftCount == rightCount
                && string.Equals(leftHead, rightHead, StringComparison.Ordinal));

    /// <summary>泛型类型键的名字（不带打印在名字里的实参）和它写出来的实参个数；不是泛型实例为 null。</summary>
    private static (string Head, int Count)? Written(TypeKey key) =>
        key.IsConstructed
            ? (key.Name, key.Arguments.Length)
            : Semantics.PrintedGenericTypeKeys.TryParse(key, out var printed)
                ? (printed.Name, printed.Arguments.Length)
                : null;

    private static IEnumerable<SemanticStatement.Assign> Assignments(
        StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                if (semantic.Statement is SemanticStatement.Assign assign)
                {
                    yield return assign;
                }

                foreach (var child in NestedLambdaBodies.Of(semantic.Statement).SelectMany(Assignments))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements.SelectMany(Assignments))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.If conditional:
                foreach (var child in NestedLambdaBodies.Of(conditional.Condition).SelectMany(Assignments)
                             .Concat(Assignments(conditional.Then))
                             .Concat(conditional.Else is { } otherwise
                                 ? Assignments(otherwise)
                                 : []))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.While loop:
                foreach (var child in NestedLambdaBodies.Of(loop.Condition).SelectMany(Assignments)
                             .Concat(Assignments(loop.Body)))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.DoWhile loop:
                foreach (var child in Assignments(loop.Body)
                             .Concat(NestedLambdaBodies.Of(loop.Condition).SelectMany(Assignments)))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.ForEach loop:
                foreach (var child in NestedLambdaBodies.Of(loop.Collection).SelectMany(Assignments)
                             .Concat(Assignments(loop.Body)))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Using scoped:
                foreach (var child in NestedLambdaBodies.Of(scoped.Initializer).SelectMany(Assignments)
                             .Concat(Assignments(scoped.Body)))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.For loop:
                if (loop.Initializer is { } initializer)
                {
                    yield return initializer;
                    foreach (var child in NestedLambdaBodies.Of(initializer).SelectMany(Assignments))
                    {
                        yield return child;
                    }
                }

                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        yield return extra;
                        foreach (var child in NestedLambdaBodies.Of(extra).SelectMany(Assignments))
                        {
                            yield return child;
                        }
                    }
                }

                foreach (var child in NestedLambdaBodies.Of(loop.Condition).SelectMany(Assignments)
                             .Concat(Assignments(loop.Body)))
                {
                    yield return child;
                }

                if (loop.Iterator is { } iterator)
                {
                    yield return iterator;
                    foreach (var child in NestedLambdaBodies.Of(iterator).SelectMany(Assignments))
                    {
                        yield return child;
                    }
                }

                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        yield return extra;
                        foreach (var child in NestedLambdaBodies.Of(extra).SelectMany(Assignments))
                        {
                            yield return child;
                        }
                    }
                }

                break;
            case StructuredStatement.Switch selection:
                foreach (var child in NestedLambdaBodies.Of(selection.Selector).SelectMany(Assignments)
                             .Concat(selection.Cases.SelectMany(entry =>
                                 entry.Matches.SelectMany(NestedLambdaBodies.Of).SelectMany(Assignments)
                                     .Concat(Assignments(entry.Body))))
                             .Concat(Assignments(selection.Default)))
                {
                    yield return child;
                }

                break;
            case StructuredStatement.Try guarded:
                foreach (var child in Assignments(guarded.Body)
                             .Concat(Assignments(guarded.Handler))
                             .Concat(guarded.Catches.IsDefaultOrEmpty
                                 ? []
                                 : guarded.Catches.SelectMany(c =>
                                     (c.Filter is { } filter ? NestedLambdaBodies.Of(filter).SelectMany(Assignments) : [])
                                         .Concat(Assignments(c.Body))))
                             .Concat(guarded.Finally is { } fin ? Assignments(fin) : []))
                {
                    yield return child;
                }

                break;
        }
    }

    private static IEnumerable<SemanticExpression> Expressions(StructuredStatement statement)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                foreach (var item in Expressions(semantic.Statement))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.Block block:
                foreach (var item in block.Statements.SelectMany(Expressions))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.If conditional:
                foreach (var item in Expressions(conditional.Condition)
                             .Concat(Expressions(conditional.Then))
                             .Concat(conditional.Else is { } otherwise
                                 ? Expressions(otherwise)
                                 : []))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.While loop:
                foreach (var item in Expressions(loop.Condition).Concat(Expressions(loop.Body)))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.DoWhile loop:
                foreach (var item in Expressions(loop.Body).Concat(Expressions(loop.Condition)))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.ForEach loop:
                if (loop.Item is { } loopItem)
                {
                    yield return loopItem;
                }

                foreach (var item in Expressions(loop.Collection).Concat(Expressions(loop.Body)))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.Using scoped:
                yield return scoped.Resource;
                foreach (var item in Expressions(scoped.Initializer).Concat(Expressions(scoped.Body)))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.For loop:
                foreach (var item in Expressions(loop.Initializer)
                             .Concat(loop.ExtraInitializers.IsDefaultOrEmpty ? [] : loop.ExtraInitializers.SelectMany(Expressions))
                             .Concat(Expressions(loop.Condition))
                             .Concat(Expressions(loop.Iterator))
                             .Concat(loop.ExtraIterators.IsDefaultOrEmpty ? [] : loop.ExtraIterators.SelectMany(Expressions))
                             .Concat(Expressions(loop.Body)))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.Switch selection:
                foreach (var item in Expressions(selection.Selector)
                             .Concat(selection.Cases.SelectMany(entry =>
                                 entry.Matches.SelectMany(Expressions)
                                     .Concat(Expressions(entry.Body))))
                             .Concat(Expressions(selection.Default)))
                {
                    yield return item;
                }

                break;
            case StructuredStatement.Try guarded:
                if (guarded.Exception is { } caught)
                {
                    yield return caught;
                }

                foreach (var item in Expressions(guarded.Body).Concat(Expressions(guarded.Handler)))
                {
                    yield return item;
                }

                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Exception is { } clauseEx)
                        {
                            yield return clauseEx;
                        }

                        if (clause.Filter is { } filter)
                        {
                            foreach (var item in Expressions(filter))
                            {
                                yield return item;
                            }
                        }

                        foreach (var item in Expressions(clause.Body))
                        {
                            yield return item;
                        }
                    }
                }

                if (guarded.Finally is { } fin)
                {
                    foreach (var item in Expressions(fin))
                    {
                        yield return item;
                    }
                }

                break;
        }
    }

    private static IEnumerable<SemanticExpression> Expressions(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                Expressions(assign.Target).Concat(Expressions(assign.Value)),
            SemanticStatement.Expression expression => Expressions(expression.Value),
            SemanticStatement.Return { Value: { } value } => Expressions(value),
            SemanticStatement.Throw thrown => Expressions(thrown.Value),
            SemanticStatement.StoreIntrinsic store =>
                store.Arguments.SelectMany(Expressions),
            SemanticStatement.ConditionalBranch branch => Expressions(branch.Condition),
            SemanticStatement.IndirectBranch indirect => Expressions(indirect.Target),
            _ => []
        };

    private static IEnumerable<SemanticExpression> Expressions(SemanticExpression? expression)
    {
        if (expression is null)
        {
            yield break;
        }

        yield return expression;
        // 结构化过的 lambda 以结构化体为准。块图是结构化之前的形：里面早被消掉的局部（枚举器临时量）的编号，结构化时可能已分给了新局部
        // （foreach 的循环变量），两边并进同一个编号，类型一冲突就退回，float 比较被写成 `(int)floor2 > (int)y`
        // （g2 GameCamera.PushOutOfColliders 的局部函数 IsStrictlyValid）。
        if (expression is SemanticExpression.Lambda { StructuredBody: { } structured })
        {
            foreach (var item in Expressions(structured))
            {
                yield return item;
            }

            yield break;
        }

        var children = expression switch
        {
            SemanticExpression.Field field => Wrap(field.Receiver),
            SemanticExpression.AddressOf addr => Wrap(addr.Target),
            SemanticExpression.Dereference deref => Wrap(deref.Pointer),
            SemanticExpression.Binary binary => Wrap(binary.Left, binary.Right),
            SemanticExpression.Unary unary => Wrap(unary.Operand),
            SemanticExpression.Call call =>
                Wrap(call.Receiver, call.StructureReturn).Concat(call.Arguments),
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Arguments,
            SemanticExpression.NewObject allocation => allocation.Arguments,
            SemanticExpression.NewArray allocation => allocation.Lengths,
            SemanticExpression.Lambda lambda => lambda.BodyStatements.SelectMany(Expressions),
            SemanticExpression.Await awaitExpression => Expressions(awaitExpression.Expression),
            SemanticExpression.ArrayElement element => Wrap(element.Array, element.Index, element.Second),
            _ => []
        };

        foreach (var child in children.SelectMany(Expressions))
        {
            yield return child;
        }
    }

    private static IEnumerable<SemanticExpression> Wrap(params SemanticExpression?[] items) =>
        items.Where(item => item is not null)!;
}
