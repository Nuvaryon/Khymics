using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 被调方法在 metadata 里的声明签名（未代入类型实参的那一份）。发射端据此判断泛型方法的
/// 类型实参能不能交给 C# 类型推断、以及一次调用的静态类型。
/// </summary>
public interface IMethodSignatureLookup
{
    /// <summary>metadata 里出现过的全部泛型形参名（类型的与方法的）。</summary>
    IReadOnlySet<string> GenericParameterNames { get; }

    /// <summary>metadata 里全部类型定义的简单名（去掉 arity 后缀）。</summary>
    IReadOnlySet<string> TypeNames { get; }

    /// <summary>
    /// 静态调用 <paramref name="method"/>（<paramref name="parameterCount"/> 个形参）的静态类型：声明的
    /// 返回类型代入调用的类型实参后写成 C# 类型名（命名空间全称，与发射端的类型名同一写法）。
    /// 宿主类型及其基类里的同名方法返回类型不全一样，或有代入不了的形参时给 false。
    /// </summary>
    bool TryGetReturnType(MethodKey method, int parameterCount, out string returnType);

    /// <summary>
    /// 静态调用 <c>C.M&lt;X…&gt;(a0 … a(n-1))</c>（被调方法有 <paramref name="parameterCount"/> 个形参，
    /// 写出来的是 <paramref name="argumentCount"/> 个实参，尾部默认值可能已省掉）省掉类型实参后，
    /// C# 看到的候选集合与代入后的签名是否和显式写法完全相同。成立时按实参位给出每一位的形参
    /// 形态：<see cref="InferenceSlot.TypeParameter"/> 为 -1 表示该位的形参类型不含方法类型形参，
    /// 否则该位的形参类型就是第 k 个方法类型形参本身（<see cref="InferenceSlot.ByRef"/> 标出 ref/out）。
    /// </summary>
    bool TryGetInferenceSlots(
        MethodKey method,
        int parameterCount,
        int argumentCount,
        out ImmutableArray<InferenceSlot> slots);

    /// <summary>
    /// 开放类型实参转发的静态泛型调用（如 <c>ApplyTo(getter, setter, endValue, duration, plugin)</c>）：
    /// 宿主类型链上同名方法全部具备相同泛型元数且无非方法同名成员，且每个方法类型形参都在可见形参类型树（含构造泛型如 <c>DOGetter&lt;T&gt;</c>）中出现。
    /// </summary>
    bool CanInferOpenTypeArguments(MethodKey method, int parameterCount, int argumentCount) => false;

    /// <summary>
    /// 有没有从 <paramref name="from"/> 到 <paramref name="to"/> 的用户定义隐式转换：两个值类型之一声明了
    /// <c>op_Implicit</c>，形参是 from、返回 to。赋值、返回、实参位上 C# 自己调它（ECMA-334 §10.2.12），源码不写强转。
    /// </summary>
    bool HasImplicitConversion(TypeConstraint from, TypeConstraint to) => false;

    /// <summary>
    /// 调用 <paramref name="method"/> 时第 <paramref name="position"/> 位的实参换成只能隐式转到 <paramref name="type"/> 的表达式，
    /// C# 绑定到的方法不变：宿主类型及各级基类里同名的方法在这一位上的形参都按值是 <paramref name="type"/>，
    /// 够不到这一位的方法最后一个形参不是数组（不可能是 params），也没有同名的字段 / 属性 / 事件 / 嵌套类型。
    /// 这一位上每个候选的转换都一样，既不改变谁可用，也不改变谁更好。
    /// </summary>
    bool IsUniformParameter(MethodKey method, int position, TypeConstraint type) => false;

    /// <summary>
    /// 第 <paramref name="position"/> 位的 <c>uint</c> / <c>long</c> / <c>ulong</c> 字面量去掉后缀写成 int 字面量 <paramref name="value"/>，C# 绑定到的方法不变（ECMA-334 §12.6.4）：
    /// 实参个数对不上的同名方法不适用；适用的方法在这一位上要么还是这个类型，要么 int 字面量转不过去，要么这个类型的转换更好。
    /// </summary>
    bool IntLiteralKeepsBinding(MethodKey method, int position, int argumentCount, TypeConstraint type, long value) => false;

    /// <summary>
    /// 宿主类型及各级基类里除了 <paramref name="method"/> 还有别的同名方法够得到第 <paramref name="position"/> 位：
    /// 这一位上的实参可能参与重载决议（无类型的 lambda、<c>null</c> 对几个候选都可转换时 CS0121）。
    /// </summary>
    bool HasOverloadAt(MethodKey method, int position) => false;

    /// <summary>
    /// 从 <paramref name="receiver"/> 往上到 <paramref name="method"/> 的声明类型之前，有一层自己声明了同名、<paramref name="parameterCount"/> 个形参、
    /// 又不覆盖它的方法（隐藏）：C# 按接收者的静态类型查成员会绑到那一个。
    /// </summary>
    bool HiddenBelow(TypeKey receiver, MethodKey method, int parameterCount) => false;

    /// <summary>
    /// 接口方法 <paramref name="method"/> 经类 <paramref name="receiver"/> 调：类和各级基类上都没有同名同形参个数的方法（只有显式实现），
    /// C# 里只能经接口调。查不到类型、方法不在接口上时给 false。
    /// </summary>
    bool OnlyExplicitlyImplemented(TypeKey receiver, MethodKey method, int parameterCount) => false;

    /// <summary>
    /// Unity 绑定的私有包装 <c>Internal_X</c>（公开的 <c>X</c> 体里就是转调它；il2cpp 把公开方法内联掉、调用点只剩包装）：
    /// 同一类型上唯一的 public static <c>X</c> 形参个数相同、各形参是包装形参去掉 <c>[In] ref</c> 的类型、返回类型相同时给出 X。
    /// </summary>
    string? PublicWrapper(MethodKey method, int parameterCount) => null;

    /// <summary>宿主类型及其基类上是否存在参数个数恰好为 <paramref name="arity"/> 的同名重载（用于阻止省略默认参数后误绑到更短重载）。</summary>
    bool HasOverloadWithArity(MethodKey method, int arity) => false;

    /// <summary>宿主类型及其基类上是否存在参数个数恰好为 <paramref name="arity"/> 且各前缀形参均可能接受 <paramref name="argumentTypes"/> 的竞争重载。</summary>
    bool HasOverloadWithArity(MethodKey method, int arity, ImmutableArray<TypeConstraint> argumentTypes) =>
        HasOverloadWithArity(method, arity);

    /// <summary>接收者类型链到字段声明类型之间是否有派生类声明了同名字段（<c>new</c> 隐藏）。</summary>
    bool FieldHiddenBelow(TypeKey receiver, FieldKey field) => false;

    /// <summary>
    /// 元数据中该方法是否带 <c>MethodAttributes.SpecialName</c>（属性/索引器/事件访问器）；
    /// 返回 <c>false</c> 表示它是普通用户方法（如 <c>get_count()</c>/<c>add_item()</c>），绝不能改写为属性/事件语法；
    /// 元数据缺失时返回 <c>null</c>。
    /// </summary>
    bool? IsSpecialNameAccessor(MethodKey method, int parameterCount) => null;

    /// <summary>按成员表中的方法索引查找属性或事件的 C# 访问器名。原始方法名可与成员名完全无关。</summary>
    string? DeclaredAccessorName(MethodKey method, int parameterCount, bool isStatic) => null;

    MethodKey? ExplicitInterfaceMethod(MethodKey method, TypeKey receiver, int parameterCount) => null;

    /// <summary>
    /// 元数据中宿主类型（含基类链）是否声明了指定名称的成员（方法/字段/属性/事件）；
    /// 返回 <c>false</c> 表示 <c>this.name(...)</c> 只能是扩展方法调用，不可省去 <c>this.</c>；
    /// 查不到宿主类型或基类链不完整时返回 <c>null</c>。
    /// </summary>
    bool? HasInstanceMember(TypeKey declaringType, string name) => null;

    /// <summary>
    /// 元数据中该方法名在指定形参个数下的唯一声明泛型元数（<c>0</c> 表示确定为非泛型方法，如 <c>IDictionary&lt;K,V&gt;.CopyTo</c>）；
    /// 找不到或存在不同泛型元数的同名重载时返回 <c>null</c>。
    /// </summary>
    int? DeclaredGenericArity(MethodKey method, int parameterCount) => null;

    /// <summary>
    /// 在实参个数为 <paramref name="argumentCount"/> 的调用点上，宿主类型及基类链中是否存在另一个可适用重载在第 <paramref name="position"/> 位
    /// 声明了与 <paramref name="declaredParameter"/> 不同的形参类型，且可能与 <paramref name="argumentType"/> 发生重载竞争或抢绑。
    /// </summary>
    bool HasCompetingOverloadForArgument(
        MethodKey method,
        int position,
        int argumentCount,
        TypeConstraint declaredParameter,
        TypeConstraint argumentType,
        ImmutableArray<TypeConstraint> allArgumentTypes = default,
        bool isConstant = false,
        int explicitTypeArgumentCount = 0) => false;

    /// <summary>是否存在从 <paramref name="from"/> 到 <paramref name="to"/> 的用户定义显式转换（<c>op_Explicit</c>/<c>op_CheckedExplicit</c>）。</summary>
    bool HasExplicitConversion(TypeConstraint from, TypeConstraint to) => false;

    /// <summary>两个类型之间是否存在用户定义的 <c>op_Equality</c> / <c>op_Inequality</c> 运算符。</summary>
    bool HasEqualityOperator(TypeKey left, TypeKey right) => false;

    /// <summary>两个类型之间是否存在用户定义的关系比较运算符（<c>op_LessThan</c> 等）。</summary>
    bool HasComparisonOperator(TypeKey left, TypeKey right) => false;

    /// <summary>元数据中该类型是否为静态类（abstract + sealed 非值类型非接口）。</summary>
    bool IsStaticType(TypeKey type) => false;

    /// <summary>该键是否对应未绑定的泛型形参而非具体类型定义。</summary>
    bool? IsGenericParameter(TypeKey type) => null;

    /// <summary>元数据中该类型是否为值类型（含枚举）；未知返回 null。</summary>
    bool? IsValueType(TypeKey type) => null;
}

public readonly record struct InferenceSlot(int TypeParameter, bool ByRef)
{
    public static InferenceSlot Closed { get; } = new(-1, false);

    public bool IsClosed => TypeParameter < 0;
}

public sealed partial class ParameterDefaultLookup : IMethodSignatureLookup, IDelegateTypeLookup
{
    public bool? IsDelegate(TypeKey type) => _signatures?.Value.IsDelegate(type);

    public int? InvokeParameterCount(TypeKey type) => _signatures?.Value.InvokeParameterCount(type);

    private readonly Lazy<MethodSignatureIndex>? _signatures;

    public IReadOnlySet<string> GenericParameterNames =>
        _signatures?.Value.GenericParameterNames ?? ImmutableHashSet<string>.Empty;

    public IReadOnlySet<string> TypeNames =>
        _signatures?.Value.TypeNames ?? ImmutableHashSet<string>.Empty;

    public bool TryGetReturnType(MethodKey method, int parameterCount, out string returnType)
    {
        returnType = string.Empty;
        return _signatures is not null
            && _signatures.Value.TryGetReturnType(method, parameterCount, out returnType);
    }

    public bool TryGetInferenceSlots(
        MethodKey method,
        int parameterCount,
        int argumentCount,
        out ImmutableArray<InferenceSlot> slots)
    {
        slots = [];
        return _signatures is not null
            && _signatures.Value.TryGetInferenceSlots(method, parameterCount, argumentCount, out slots);
    }

    public bool CanInferOpenTypeArguments(MethodKey method, int parameterCount, int argumentCount) =>
        _signatures is not null
        && _signatures.Value.CanInferOpenTypeArguments(method, parameterCount, argumentCount);

    public bool HasImplicitConversion(TypeConstraint from, TypeConstraint to) =>
        _signatures is not null && _signatures.Value.HasImplicitConversion(from, to);

    public bool IsUniformParameter(MethodKey method, int position, TypeConstraint type) =>
        _signatures is not null && _signatures.Value.IsUniformParameter(method, position, type);

    public bool IntLiteralKeepsBinding(MethodKey method, int position, int argumentCount, TypeConstraint type, long value) =>
        _signatures is not null && _signatures.Value.IntLiteralKeepsBinding(method, position, argumentCount, type, value);

    public bool HasOverloadAt(MethodKey method, int position) =>
        _signatures is not null && _signatures.Value.HasOverloadAt(method, position);

    public bool HiddenBelow(TypeKey receiver, MethodKey method, int parameterCount) =>
        _signatures is not null && _signatures.Value.HiddenBelow(receiver, method, parameterCount);

    public bool OnlyExplicitlyImplemented(TypeKey receiver, MethodKey method, int parameterCount) =>
        _signatures is not null && _signatures.Value.OnlyExplicitlyImplemented(receiver, method, parameterCount);

    public string? PublicWrapper(MethodKey method, int parameterCount) =>
        _signatures?.Value.PublicWrapper(method, parameterCount);

    public bool HasOverloadWithArity(MethodKey method, int arity) =>
        _signatures is not null && _signatures.Value.HasOverloadWithArity(method, arity);

    public bool HasOverloadWithArity(MethodKey method, int arity, ImmutableArray<TypeConstraint> argumentTypes) =>
        _signatures is not null && _signatures.Value.HasOverloadWithArity(method, arity, argumentTypes);

    public bool FieldHiddenBelow(TypeKey receiver, FieldKey field) =>
        _signatures is not null && _signatures.Value.FieldHiddenBelow(receiver, field);

    public bool? IsSpecialNameAccessor(MethodKey method, int parameterCount) =>
        _signatures?.Value.IsSpecialNameAccessor(method, parameterCount);

    public string? DeclaredAccessorName(MethodKey method, int parameterCount, bool isStatic) =>
        _signatures?.Value.DeclaredAccessorName(method, parameterCount, isStatic);

    public MethodKey? ExplicitInterfaceMethod(MethodKey method, TypeKey receiver, int parameterCount) =>
        _signatures?.Value.ExplicitInterfaceMethod(method, receiver, parameterCount);

    public bool? HasInstanceMember(TypeKey declaringType, string name) =>
        _signatures?.Value.HasInstanceMember(declaringType, name);

    public int? DeclaredGenericArity(MethodKey method, int parameterCount) =>
        _signatures?.Value.DeclaredGenericArity(method, parameterCount);

    public bool HasCompetingOverloadForArgument(
        MethodKey method,
        int position,
        int argumentCount,
        TypeConstraint declaredParameter,
        TypeConstraint argumentType,
        ImmutableArray<TypeConstraint> allArgumentTypes = default,
        bool isConstant = false,
        int explicitTypeArgumentCount = 0) =>
        _signatures is not null
        && _signatures.Value.HasCompetingOverloadForArgument(method, position, argumentCount, declaredParameter, argumentType,
            allArgumentTypes, isConstant, explicitTypeArgumentCount);

    public bool HasExplicitConversion(TypeConstraint from, TypeConstraint to) =>
        _signatures is not null && _signatures.Value.HasExplicitConversion(from, to);

    public bool HasEqualityOperator(TypeKey left, TypeKey right) =>
        _signatures is not null && _signatures.Value.HasEqualityOperator(left, right);

    public bool HasComparisonOperator(TypeKey left, TypeKey right) =>
        _signatures is not null && _signatures.Value.HasComparisonOperator(left, right);

    public bool IsStaticType(TypeKey type) =>
        _signatures is not null && _signatures.Value.IsStaticType(type);

    public bool? IsGenericParameter(TypeKey type) =>
        _signatures?.Value.IsGenericParameter(type);

    public bool? IsValueType(TypeKey type) =>
        _signatures?.Value.IsValueType(type);

    internal UserConversionKind? GetUserConversion(TypeConstraint from, TypeConstraint to) =>
        _signatures?.Value.GetUserConversion(from, to);
}

/// <summary>
/// 按 metadata 的类型定义 / 方法定义建的签名索引。类型按"命名空间.外层.内层"（去掉 arity 后缀）
/// 对上 <see cref="TypeKey"/>；对不上唯一一个定义就一律放弃。
/// </summary>
internal sealed partial class MethodSignatureIndex
{
    private const int TypeInterface = 0x20;
    private const int TypeAbstract = 0x80;
    private const int TypeSealed = 0x100;
    private const int ObjectKind = 0x1C;

    // System.Object 上的方法：静态类也从 object 继承它们，同名时候选集合里会多出一个非泛型方法。
    private static readonly HashSet<string> ObjectMethods = new(StringComparer.Ordinal)
    {
        "Equals", "ReferenceEquals", "GetHashCode", "GetType", "ToString", "MemberwiseClone", "Finalize"
    };

    private static readonly HashSet<int> PrimitiveKinds =
    [
        0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E, 0x18, 0x19, 0x1C
    ];

    private readonly MetadataMemberModel _model;
    private readonly MetadataTypeNaming _naming;
    private readonly Func<int, Il2CppTypeNode?> _decode;
    private readonly Dictionary<string, List<int>> _typesByName = new(StringComparer.Ordinal);
    private readonly Dictionary<int, string> _typeAssembly = [];

    public MethodSignatureIndex(MetadataMemberModel model, MetadataTypeNaming naming)
        : this(model, naming, naming.Node)
    {
    }

    /// <summary><paramref name="decode"/> 把 metadata 的 TypeIndex 解成类型结构（测试里直接给）。</summary>
    internal MethodSignatureIndex(
        MetadataMemberModel model,
        MetadataTypeNaming naming,
        Func<int, Il2CppTypeNode?> decode)
    {
        _model = model;
        _naming = naming;
        _decode = decode;
        foreach (var image in model.Images)
        {
            for (var i = 0; i < image.TypeCount; i++)
            {
                _typeAssembly[image.TypeStart + i] = image.Name;
            }
        }

        foreach (var type in model.Types)
        {
            var name = naming.DefinitionName(type.Index, withNamespace: true, withGenerics: false);
            if (!_typesByName.TryGetValue(name, out var list))
            {
                list = [];
                _typesByName.Add(name, list);
            }

            list.Add(type.Index);
            IndexAccessors(type);
        }

        GenericParameterNames = model.GenericParameters
            .Select(parameter => parameter.Name)
            .Concat(naming.CSharpParameterNames)
            .Where(name => !string.IsNullOrEmpty(name))
            .ToHashSet(StringComparer.Ordinal);
        TypeNames = model.Types
            .Select(type => MetadataTypeNaming.Simple(type.Name))
            .Where(name => name.Length > 0)
            .ToHashSet(StringComparer.Ordinal);
    }

    public IReadOnlySet<string> GenericParameterNames { get; }

    public IReadOnlySet<string> TypeNames { get; }

    public bool TryGetReturnType(MethodKey method, int parameterCount, out string returnType)
    {
        returnType = string.Empty;
        var arity = method.IsConstructed ? method.Arguments.Length : method.GenericArity;
        if (ObjectMethods.Contains(method.Name)
            || TypeIndex(method.DeclaringType) is not { } type)
        {
            return false;
        }

        var classArguments = ClassArguments(type, method.DeclaringType);
        if (ChainWithArguments(type, classArguments) is not { } chain)
        {
            return false;
        }

        // 静态调用 `C.M(...)` 最终绑到哪个重载由 C# 按实参决定，未必是 IR 里那一个。要求 C 及其
        // 基类里所有叫 M 的方法（不论形参个数）返回类型都一样，静态类型才与绑定结果无关。
        var methodArguments = MethodArguments(method);
        string? found = null;
        var target = false;
        foreach (var (level, levelClassArgs) in chain)
        {
            if (HasNonMethodMember(level, method.Name))
            {
                return false;
            }

            foreach (var candidate in Methods(level, method.Name))
            {
                target |= candidate.ParameterCount == parameterCount
                    && Arity(candidate) == arity;
                if (_decode(candidate.ReturnTypeIndex) is not { ByRef: false } node
                    || Render(
                            node,
                            levelClassArgs,
                            Arity(candidate) == arity ? methodArguments : null)
                        is not { } rendered
                    || found is not null && !string.Equals(found, rendered, StringComparison.Ordinal))
                {
                    return false;
                }

                found = rendered;
            }
        }

        if (!target || found is null)
        {
            return false;
        }

        returnType = found;
        return true;
    }

    /// <inheritdoc cref="IMethodSignatureLookup.PublicWrapper"/>
    public string? PublicWrapper(MethodKey method, int parameterCount)
    {
        const string prefix = "Internal_";
        const int accessMask = 0x0007;
        const int publicAccess = 0x0006;
        const int isStatic = 0x0010;
        const int internalCall = 0x1000;
        if (!method.Name.StartsWith(prefix, StringComparison.Ordinal)
            || method.Name.Length <= prefix.Length
            || TypeIndex(method.DeclaringType) is not { } type)
        {
            return null;
        }

        var isUnityBindingNamespace = method.DeclaringType.Namespace is { } ns
            && (ns == "UnityEngine" || ns.StartsWith("UnityEngine.", StringComparison.Ordinal));
        var name = method.Name[prefix.Length..];
        var inner = Methods(type, method.Name).Where(candidate => candidate.ParameterCount == parameterCount).ToList();
        var outer = Methods(type, name).Where(candidate => candidate.ParameterCount == parameterCount).ToList();
        if (inner is not [var wrapped]
            || outer is not [var exposed]
            || (!isUnityBindingNamespace && (wrapped.ImplementationFlags & internalCall) == 0)
            || (wrapped.Flags & isStatic) == 0
            || (wrapped.Flags & accessMask) == publicAccess
            || (exposed.Flags & isStatic) == 0
            || (exposed.Flags & accessMask) != publicAccess
            || Arity(wrapped) != 0
            || Arity(exposed) != 0
            || HasNonMethodMember(type, name)
            || !SameType(_decode(wrapped.ReturnTypeIndex), _decode(exposed.ReturnTypeIndex)))
        {
            return null;
        }

        for (var position = 0; position < parameterCount; position++)
        {
            // 公开方法按值传，包装按 [In] ref 传同一个类型（被调方只读）；按 ref / out 传的不是同一种调用。
            if (ParameterNode(wrapped, position) is not { } passed
                || ParameterNode(exposed, position) is not { ByRef: false } declared
                || passed.ByRef && ((passed.Attributes & 0x0001) == 0 || (passed.Attributes & 0x0002) != 0)
                || !SameType(passed, declared))
            {
                return null;
            }
        }

        return name;
    }

    private Il2CppTypeNode? ParameterNode(MetadataMethodMember method, int position) =>
        method.ParameterStart + position is var index and >= 0 && index < _model.Parameters.Length
            ? _decode(_model.Parameters[index].TypeIndex)
            : null;

    /// <summary>同一个类型（不看 byref 与形参属性）。</summary>
    private static bool SameType(Il2CppTypeNode? left, Il2CppTypeNode? right) =>
        left is not null
        && right is not null
        && left.Kind == right.Kind
        && left.TypeDefinitionIndex == right.TypeDefinitionIndex
        && left.ArrayRank == right.ArrayRank
        && left.GenericParameterIndex == right.GenericParameterIndex
        && (left.Element is null ? right.Element is null : SameType(left.Element, right.Element))
        && left.Arguments.Length == right.Arguments.Length
        && left.Arguments.Zip(right.Arguments).All(pair => SameType(pair.First, pair.Second));

    public bool TryGetInferenceSlots(
        MethodKey method,
        int parameterCount,
        int argumentCount,
        out ImmutableArray<InferenceSlot> slots)
    {
        slots = [];
        var arity = method.Arguments.Length;
        if (arity == 0
            || argumentCount > parameterCount
            || ObjectMethods.Contains(method.Name)
            || TypeIndex(method.DeclaringType) is not { } type
            || _model.TypeAt(type) is not { } declaring
            || (declaring.Flags & TypeInterface) != 0
            || Chain(type) is not { } chain)
        {
            return false;
        }

        // 静态调用 `C.M(...)` 的候选是 C 及其各级基类里所有叫 M 的方法（静态与实例都算，
        // 重载决议之后才查静态性）。同名的字段 / 属性 / 事件 / 嵌套类型会参与成员查找，直接放弃。
        var candidates = new List<MetadataMethodMember>();
        foreach (var level in chain)
        {
            if (HasNonMethodMember(level, method.Name))
            {
                return false;
            }

            candidates.AddRange(Methods(level, method.Name));
        }

        var result = new InferenceSlot?[argumentCount];
        var target = false;
        foreach (var candidate in candidates)
        {
            // 显式写法只看 arity 相同的方法；省掉之后非泛型和别的 arity 也进来了，候选集合就变了。
            if (Arity(candidate) != arity)
            {
                return false;
            }

            target |= candidate.DeclaringTypeIndex == type && candidate.ParameterCount == parameterCount;
            for (var position = 0; position < candidate.ParameterCount; position++)
            {
                if (Slot(candidate, position) is not { } slot)
                {
                    return false;
                }

                if (position >= argumentCount)
                {
                    // 靠默认值补上的形参若含类型形参，推断就少了一条来源；显式写法里它照样可用。
                    if (!slot.IsClosed)
                    {
                        return false;
                    }

                    continue;
                }

                if (result[position] is { } seen && seen != slot)
                {
                    return false;
                }

                result[position] = slot;
            }
        }

        var built = result.Select(slot => slot ?? InferenceSlot.Closed).ToImmutableArray();
        if (!target
            || Enumerable.Range(0, arity).Any(parameter =>
                !built.Any(slot => slot.TypeParameter == parameter)))
        {
            return false;
        }

        slots = built;
        return true;
    }

    public bool CanInferOpenTypeArguments(MethodKey method, int parameterCount, int argumentCount)
    {
        var arity = method.Arguments.Length;
        if (arity == 0
            || argumentCount <= 0
            || argumentCount > parameterCount
            || ObjectMethods.Contains(method.Name)
            || TypeIndex(method.DeclaringType) is not { } type
            || _model.TypeAt(type) is not { } declaring
            || (declaring.Flags & TypeInterface) != 0
            || Chain(type) is not { } chain)
        {
            return false;
        }

        var candidates = new List<MetadataMethodMember>();
        foreach (var level in chain)
        {
            if (HasNonMethodMember(level, method.Name))
            {
                return false;
            }

            candidates.AddRange(Methods(level, method.Name));
        }

        // 仅当目标方法名在继承链上无重载竞争（唯一候选）且至少有一位可见形参直接为裸方法类型形参（MVar）时省略开放类型实参：
        // 既避免改变重载决议，又保留 ICollection<T>/IList<T>/IEnumerable<T> 等容器 RGCTX 调用的显式 `<T>` 实例化。
        if (candidates.Count != 1)
        {
            return false;
        }

        var candidate = candidates[0];
        if (Arity(candidate) != arity
            || candidate.DeclaringTypeIndex != type
            || candidate.ParameterCount != parameterCount)
        {
            return false;
        }

        var inferred = new HashSet<int>();
        var hasBareMVar = false;
        for (var position = 0; position < argumentCount; position++)
        {
            if (Parameter(candidate, position) is not { } paramNode)
            {
                return false;
            }

            if (paramNode.Kind == Il2CppTypeGraph.MVar)
            {
                hasBareMVar = true;
            }

            CollectMethodTypeParameters(paramNode, inferred);
        }

        if (!hasBareMVar)
        {
            return false;
        }

        for (var k = 0; k < arity; k++)
        {
            if (!inferred.Contains(k))
            {
                return false;
            }
        }

        for (var position = argumentCount; position < candidate.ParameterCount; position++)
        {
            if (Parameter(candidate, position) is not { } defaulted)
            {
                return false;
            }

            var defaultedMvars = new HashSet<int>();
            CollectMethodTypeParameters(defaulted, defaultedMvars);
            if (defaultedMvars.Count > 0)
            {
                return false;
            }
        }

        return true;
    }

    private void CollectMethodTypeParameters(Il2CppTypeNode node, HashSet<int> slots, int depth = 0)
    {
        if (depth > 8)
        {
            return;
        }

        if (node.Kind == Il2CppTypeGraph.MVar && GenericNumber(node) is { } mvarSlot && mvarSlot >= 0)
        {
            slots.Add(mvarSlot);
            return;
        }

        if (node.Element is { } element)
        {
            CollectMethodTypeParameters(element, slots, depth + 1);
        }

        if (!node.Arguments.IsDefaultOrEmpty)
        {
            foreach (var arg in node.Arguments)
            {
                CollectMethodTypeParameters(arg, slots, depth + 1);
            }
        }
    }

    public bool HasImplicitConversion(TypeConstraint from, TypeConstraint to) =>
        GetUserConversion(from, to) == UserConversionKind.Implicit;

    public bool HasExplicitConversion(TypeConstraint from, TypeConstraint to) =>
        GetUserConversion(from, to) == UserConversionKind.Explicit;

    internal UserConversionKind? GetUserConversion(TypeConstraint from, TypeConstraint to)
    {
        var parameter = CSharpTypeRenderer.RenderName(from);
        var result = CSharpTypeRenderer.RenderName(to);
        if (parameter == result)
        {
            return null;
        }

        var sourceKey = TypeKeyOf(from);
        var targetKey = TypeKeyOf(to);
        if (sourceKey is null && targetKey is null)
        {
            return null;
        }

        var resolvedAny = false;
        var allNonPrimitiveResolved = true;
        var foundExplicit = false;

        var sourceLevels = ResolveConversionChain(sourceKey, ref resolvedAny, ref allNonPrimitiveResolved);
        var targetLevels = ResolveConversionChain(targetKey, ref resolvedAny, ref allNonPrimitiveResolved);

        var sourceNames = new HashSet<string>(StringComparer.Ordinal) { parameter };
        foreach (var (level, levelArgs) in sourceLevels)
        {
            if (RenderDefinition(level, levelArgs) is { } rendered)
            {
                sourceNames.Add(rendered);
            }
        }

        var targetNames = new HashSet<string>(StringComparer.Ordinal) { result };
        foreach (var (level, levelArgs) in targetLevels)
        {
            if (RenderDefinition(level, levelArgs) is { } rendered)
            {
                targetNames.Add(rendered);
            }
        }

        foreach (var (level, levelArgs) in sourceLevels)
        {
            if (levelArgs is null)
            {
                continue;
            }

            if (MatchesUserOperator(level, levelArgs, "op_Implicit", sourceNames, result, null))
            {
                return UserConversionKind.Implicit;
            }

            if (!foundExplicit
                && (MatchesUserOperator(level, levelArgs, "op_Explicit", sourceNames, null, targetNames)
                    || MatchesUserOperator(level, levelArgs, "op_CheckedExplicit", sourceNames, null, targetNames)))
            {
                foundExplicit = true;
            }
        }

        for (var i = 0; i < targetLevels.Count; i++)
        {
            var (level, levelArgs) = targetLevels[i];
            if (levelArgs is null)
            {
                continue;
            }

            // op_Implicit on target's own type (i == 0) converts S -> T directly;
            // on a base class B of T (i > 0), S -> B only yields an explicit conversion S -> B -> (T)B.
            if (i == 0 && MatchesUserOperator(level, levelArgs, "op_Implicit", sourceNames, result, null))
            {
                return UserConversionKind.Implicit;
            }

            if (!foundExplicit
                && ((i > 0 && MatchesUserOperator(level, levelArgs, "op_Implicit", sourceNames, null, targetNames))
                    || MatchesUserOperator(level, levelArgs, "op_Explicit", sourceNames, null, targetNames)
                    || MatchesUserOperator(level, levelArgs, "op_CheckedExplicit", sourceNames, null, targetNames)))
            {
                foundExplicit = true;
            }
        }

        if (foundExplicit)
        {
            return UserConversionKind.Explicit;
        }

        return resolvedAny && allNonPrimitiveResolved ? UserConversionKind.None : null;
    }

    private List<(int Definition, string[]? Arguments)> ResolveConversionChain(
        TypeKey? key,
        ref bool resolvedAny,
        ref bool allNonPrimitiveResolved)
    {
        if (key is not { } candidateKey)
        {
            return [];
        }

        if (TypeIndex(candidateKey) is not { } type || ClassArguments(type, candidateKey) is not { } arguments)
        {
            if (!IsKnownBuiltInKey(candidateKey))
            {
                allNonPrimitiveResolved = false;
            }

            return [];
        }

        resolvedAny = true;
        return ChainWithArguments(type, arguments) ?? [(type, arguments)];
    }

    private string? RenderDefinition(int definition, string[]? classArguments)
    {
        if (InGenericOuter(definition) || _model.TypeAt(definition) is not { } type)
        {
            return null;
        }

        var count = ContainerCount(type.GenericContainerIndex);
        if (count == 0)
        {
            return _naming.DefinitionName(definition, withNamespace: true, withGenerics: false);
        }

        if (classArguments is null || classArguments.Length != count)
        {
            return null;
        }

        if (type.FullName == "System.Nullable`1")
        {
            return classArguments[0] + "?";
        }

        return _naming.DefinitionName(definition, withNamespace: true, withGenerics: false)
            + "<" + string.Join(", ", classArguments) + ">";
    }

    private bool MatchesUserOperator(
        int type,
        string[] arguments,
        string operatorName,
        HashSet<string> allowedParameters,
        string? exactResult,
        HashSet<string>? allowedResults)
    {
        foreach (var candidate in Methods(type, operatorName))
        {
            if (candidate.ParameterCount != 1 || Arity(candidate) != 0)
            {
                continue;
            }

            if (Parameter(candidate, 0) is not { } input || _decode(candidate.ReturnTypeIndex) is not { } output)
            {
                continue;
            }

            if (input.ByRef && ((input.Attributes & 0x0001) == 0 || (input.Attributes & 0x0002) != 0))
            {
                continue;
            }

            var inputNode = input.ByRef ? input with { ByRef = false } : input;
            if (Render(inputNode, arguments, null) is { } renderedIn
                && allowedParameters.Contains(renderedIn)
                && Render(output, arguments, null) is { } renderedOut
                && (exactResult is not null ? renderedOut == exactResult : allowedResults!.Contains(renderedOut)))
            {
                return true;
            }
        }

        return false;
    }

    public bool HasEqualityOperator(TypeKey left, TypeKey right) =>
        HasBinaryOperator(left, right, "op_Equality") || HasBinaryOperator(left, right, "op_Inequality");

    public bool HasComparisonOperator(TypeKey left, TypeKey right) =>
        HasBinaryOperator(left, right, "op_LessThan")
        || HasBinaryOperator(left, right, "op_GreaterThan")
        || HasBinaryOperator(left, right, "op_LessThanOrEqual")
        || HasBinaryOperator(left, right, "op_GreaterThanOrEqual");

    private bool HasBinaryOperator(TypeKey left, TypeKey right, string operatorName)
    {
        var leftRendered = CSharpTypeRenderer.RenderName(left);
        var rightRendered = CSharpTypeRenderer.RenderName(right);
        foreach (var side in (TypeKey[])[left, right])
        {
            if (TypeIndex(side) is not { } host)
            {
                continue;
            }

            var rootArgs = ClassArguments(host, side);
            var chain = ChainWithArguments(host, rootArgs);
            var levels = chain ?? [(host, rootArgs)];
            foreach (var (level, levelArgs) in levels)
            {
                if (levelArgs is null)
                {
                    continue;
                }

                foreach (var candidate in Methods(level, operatorName))
                {
                    if (candidate.ParameterCount != 2 || Arity(candidate) != 0)
                    {
                        continue;
                    }

                    if (Parameter(candidate, 0) is not { } p0 || Parameter(candidate, 1) is not { } p1)
                    {
                        continue;
                    }

                    if (p0.ByRef && ((p0.Attributes & 0x0001) == 0 || (p0.Attributes & 0x0002) != 0))
                    {
                        continue;
                    }

                    if (p1.ByRef && ((p1.Attributes & 0x0001) == 0 || (p1.Attributes & 0x0002) != 0))
                    {
                        continue;
                    }

                    var r0 = Render(p0.ByRef ? p0 with { ByRef = false } : p0, levelArgs, null);
                    var r1 = Render(p1.ByRef ? p1 with { ByRef = false } : p1, levelArgs, null);
                    if (r0 is null || r1 is null)
                    {
                        continue;
                    }

                    if (BinaryOperandMatches(left, leftRendered, r0)
                        && BinaryOperandMatches(right, rightRendered, r1))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    private bool BinaryOperandMatches(TypeKey actual, string actualRendered, string paramRendered)
    {
        if (string.Equals(actualRendered, paramRendered, StringComparison.Ordinal))
        {
            return true;
        }

        if (paramRendered == "object")
        {
            return true;
        }

        if (TypeIndex(actual) is { } actualIdx && Chain(actualIdx) is { } chain)
        {
            foreach (var link in chain)
            {
                if (_model.TypeAt(link) is { } def)
                {
                    var full = _naming.DefinitionName(link, withNamespace: true, withGenerics: false);
                    var renderedDef = CSharpTypeRenderer.ManagedName(full);
                    if (string.Equals(renderedDef, paramRendered, StringComparison.Ordinal))
                    {
                        return true;
                    }
                }
            }
        }

        return false;
    }

    public bool IsStaticType(TypeKey type) =>
        TypeIndex(type) is { } idx
        && _model.TypeAt(idx) is { } def
        && !def.IsValueType
        && !def.IsEnum
        && (def.Flags & TypeInterface) == 0
        && (def.Flags & TypeAbstract) != 0
        && (def.Flags & TypeSealed) != 0;

    public bool? IsGenericParameter(TypeKey type)
    {
        if (TypeIndex(type) is not null)
        {
            return false;
        }

        if (string.IsNullOrEmpty(type.Namespace)
            && type.Arguments.IsDefaultOrEmpty
            && GenericParameterNames.Contains(type.Name))
        {
            return true;
        }

        if (string.IsNullOrEmpty(type.Assembly)
            && string.IsNullOrEmpty(type.Namespace)
            && !string.IsNullOrEmpty(type.Name)
            && type.Arguments.IsDefaultOrEmpty
            && type.Name.IndexOfAny(['.', '+', '/', '[', '*', '`', '<']) < 0
            && type.Name is "__Il2CppFullySharedGenericType" or "__Il2CppFullySharedGenericStructType")
        {
            return true;
        }

        return null;
    }

    public bool? IsValueType(TypeKey type) =>
        TypeIndex(type) is { } idx && _model.TypeAt(idx) is { } def
            ? def.IsValueType
            : null;

    private static TypeKey? TypeKeyOf(TypeConstraint constraint) => constraint switch
    {
        TypeConstraint.ManagedValue value => value.Type,
        TypeConstraint.ManagedReference { Type: { } reference } => reference,
        TypeConstraint.Enum enumeration => enumeration.Type,
        _ => null
    };

    private static bool IsKnownBuiltInKey(TypeKey key) =>
        key.Namespace == "System"
        && key.Arguments.IsDefaultOrEmpty
        && key.Name is "Void" or "Boolean" or "SByte" or "Byte" or "Char"
            or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64"
            or "Single" or "Double" or "Decimal" or "String" or "Object" or "IntPtr" or "UIntPtr";

    public bool IsUniformParameter(MethodKey method, int position, TypeConstraint type)
    {
        if (position < 0
            || ObjectMethods.Contains(method.Name)
            || TypeIndex(method.DeclaringType) is not { } host)
        {
            return false;
        }

        var classArguments = ClassArguments(host, method.DeclaringType);
        if (ChainWithArguments(host, classArguments) is not { } chain)
        {
            return false;
        }

        var expected = CSharpTypeRenderer.RenderName(type);
        var arity = method.IsConstructed ? method.Arguments.Length : method.GenericArity;
        var methodArguments = MethodArguments(method);
        var target = false;
        foreach (var (level, levelClassArgs) in chain)
        {
            if (HasNonMethodMember(level, method.Name))
            {
                return false;
            }

            foreach (var candidate in Methods(level, method.Name))
            {
                if (candidate.ParameterCount <= position)
                {
                    if (candidate.ParameterCount > 0
                        && Parameter(candidate, candidate.ParameterCount - 1) is not { Kind: not Il2CppTypeGraph.SzArray })
                    {
                        return false;
                    }

                    continue;
                }

                if (Parameter(candidate, position) is not { } node
                    || Render(
                            node,
                            levelClassArgs,
                            Arity(candidate) == arity ? methodArguments : null)
                        != expected)
                {
                    return false;
                }

                target = true;
            }
        }

        return target;
    }

    public bool IntLiteralKeepsBinding(MethodKey method, int position, int argumentCount, TypeConstraint type, long value)
    {
        if (position < 0
            || ObjectMethods.Contains(method.Name)
            || TypeIndex(method.DeclaringType) is not { } host)
        {
            return false;
        }

        var classArguments = ClassArguments(host, method.DeclaringType);
        if (ChainWithArguments(host, classArguments) is not { } chain)
        {
            return false;
        }

        var expected = CSharpTypeRenderer.RenderName(type);
        var arity = method.IsConstructed ? method.Arguments.Length : method.GenericArity;
        var methodArguments = MethodArguments(method);
        var target = false;
        foreach (var (level, levelClassArgs) in chain)
        {
            if (HasNonMethodMember(level, method.Name))
            {
                return false;
            }

            foreach (var candidate in Methods(level, method.Name))
            {
                // 形参比实参少：除非最后一个是数组（可能是 params），不适用。形参比实参多：多出来的都能省（带默认值 / params）才适用
                // （DateTime(int year, int month, int day) 接不了一个实参，不和 DateTime(long ticks) 争 `new DateTime(0)`）。
                if (candidate.ParameterCount < argumentCount)
                {
                    if (candidate.ParameterCount > 0
                        && Parameter(candidate, candidate.ParameterCount - 1) is not { Kind: not Il2CppTypeGraph.SzArray })
                    {
                        return false;
                    }

                    continue;
                }

                if (!OmittableFrom(candidate, argumentCount))
                {
                    continue;
                }

                if (Parameter(candidate, position) is not { } node)
                {
                    return false;
                }

                var rendered = Render(node, levelClassArgs, Arity(candidate) == arity ? methodArguments : null);
                if (rendered == expected)
                {
                    target = true;
                }
                else if (!DeclaredBeatsIntLiteral(expected, node, rendered, value))
                {
                    return false;
                }
            }
        }

        return target;
    }

    /// <summary>
    /// 第 <paramref name="from"/> 位起的形参在调用点都能不写：metadata 里带默认值，或者是最后一个数组形参（可能是 params）。
    /// 写不全的候选对少给了实参的调用不适用，不进重载决议。
    /// </summary>
    private bool OmittableFrom(MetadataMethodMember candidate, int from)
    {
        for (var position = Math.Max(from, 0); position < candidate.ParameterCount; position++)
        {
            if (!_model.ParameterDefaults.ContainsKey(candidate.ParameterStart + position)
                && !(position == candidate.ParameterCount - 1 && Parameter(candidate, position) is { Kind: Il2CppTypeGraph.SzArray }))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>int 字面量对形参类型 <paramref name="expected"/> 的转换不比对这个候选形参的差（候选用不了，或 expected 更好）。说不清的算不行。</summary>
    private bool DeclaredBeatsIntLiteral(string expected, Il2CppTypeNode node, string? rendered, long value)
    {
        if (node.ByRef)
        {
            return true;
        }

        switch (node.Kind)
        {
            case Il2CppTypeGraph.SzArray or Il2CppTypeGraph.Array:
                return true;
            // 引用类型：接口可能被 int 实现（如 IEquatable<int> / IComparable<int> / IConvertible），与 long 重载可能产生 CS0121 二义性；
            // 类本身可能声明了 implicit operator T(int)（如 Newtonsoft.Json.Linq.JToken），需与结构体一样检查用户定义隐式转换。
            case Il2CppTypeGraph.Class:
                if (node.TypeDefinitionIndex is { } classIdx && _model.TypeAt(classIdx) is { } classDef)
                {
                    if ((classDef.Flags & TypeInterface) != 0)
                    {
                        return false;
                    }

                    return rendered is not null && StructLosesToNumeric(classIdx, rendered, expected);
                }

                return true;
            case Il2CppTypeGraph.GenericInstance:
                if (node.TypeDefinitionIndex is { } definition && _model.TypeAt(definition) is { } generic)
                {
                    if (generic.IsValueType || (generic.Flags & TypeInterface) != 0)
                    {
                        return false;
                    }

                    return rendered is not null && StructLosesToNumeric(definition, rendered, expected);
                }

                return false;
            // 枚举：只有字面量 0 才转得过去。结构体看它自己声明的 op_Implicit（见 StructLosesToNumeric）。
            case Il2CppTypeGraph.ValueType:
                return node.TypeDefinitionIndex is { } structure
                    && _model.TypeAt(structure) is { } declared
                    && (declared.IsEnum ? value != 0 : rendered is not null && StructLosesToNumeric(structure, rendered, expected));
            case Il2CppTypeGraph.Var or Il2CppTypeGraph.MVar:
                return false;
        }

        // 数值：int 字面量都转得过去，谁能隐式转到对方谁更好；有符号比无符号好。
        return (expected, rendered) switch
        {
            ("uint", "long" or "ulong" or "float" or "double" or "decimal") => true,
            ("long", "ulong" or "float" or "double" or "decimal") => true,
            ("ulong", "float" or "double" or "decimal") => true,
            (_, "string" or "object" or "bool" or "char") => true,
            _ => false
        };
    }

    /// <summary>
    /// 结构体候选 S 对 int 字面量不比 <paramref name="expected"/> 好：S 没有 int 能隐式转过去的 op_Implicit（这一位绑不上 S）；
    /// 或者 expected 能经 S 的 op_Implicit 隐式转到 S、S 却没有隐式转回 expected 的——按 C# 的「更好的转换目标」，expected 胜出
    /// （BigInteger 的 <c>x &lt; 0</c> 绑 op_LessThan(BigInteger, long)，不用写 <c>0L</c>）。泛型结构体、读不出转换签名的说不清，算不行。
    /// </summary>
    private bool StructLosesToNumeric(int structure, string self, string expected)
    {
        var conversions = new List<(string Input, string Output)>();
        foreach (var candidate in Methods(structure, "op_Implicit"))
        {
            if (candidate.ParameterCount != 1
                || Parameter(candidate, 0) is not { } input
                || _decode(candidate.ReturnTypeIndex) is not { } output
                || Render(input, null, null) is not { } inputName
                || Render(output, null, null) is not { } outputName)
            {
                return false;
            }

            conversions.Add((inputName, outputName));
        }

        if (!conversions.Any(item => item.Output == self && NumericWidens("int", item.Input)))
        {
            return true;
        }

        return conversions.Any(item => item.Output == self && NumericWidens(expected, item.Input))
            && !conversions.Any(item => item.Input == self && NumericWidens(item.Output, expected));
    }

    /// <summary>数值类型之间的恒等或隐式转换（ECMA-334 §10.2.3）。</summary>
    private static bool NumericWidens(string from, string to) =>
        from == to
        || (from, to) switch
        {
            ("sbyte", "short" or "int" or "long" or "float" or "double" or "decimal") => true,
            ("byte", "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "float" or "double" or "decimal") => true,
            ("short", "int" or "long" or "float" or "double" or "decimal") => true,
            ("ushort", "int" or "uint" or "long" or "ulong" or "float" or "double" or "decimal") => true,
            ("int", "long" or "float" or "double" or "decimal") => true,
            ("uint", "long" or "ulong" or "float" or "double" or "decimal") => true,
            ("long" or "ulong", "float" or "double" or "decimal") => true,
            ("char", "ushort" or "int" or "uint" or "long" or "ulong" or "float" or "double" or "decimal") => true,
            ("float", "double") => true,
            _ => false
        };

    /// <summary>
    /// <paramref name="receiver"/> 到声明类型之间某一层的同名同形参个数方法隐藏了它：声明类型上的那个非虚（槽 65535），或者槽号不同（<c>new</c> 开的新槽）。
    /// 覆盖（同槽）不算——经派生类调用还是同一次派发。接收者不在声明类型之下、查不到类型时给 false。
    /// </summary>
    public bool HiddenBelow(TypeKey receiver, MethodKey method, int parameterCount)
    {
        if (TypeIndex(receiver) is not { } low
            || TypeIndex(method.DeclaringType) is not { } high
            || low == high
            || Chain(low) is not { } chain
            || !chain.Contains(high)
            || Methods(high, method.Name).FirstOrDefault(candidate => candidate.ParameterCount == parameterCount) is not { } declared)
        {
            return false;
        }

        foreach (var level in chain.TakeWhile(level => level != high))
        {
            foreach (var candidate in Methods(level, method.Name))
            {
                if (candidate.ParameterCount == parameterCount
                    && (declared.Slot == ushort.MaxValue || candidate.Slot != declared.Slot))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 接口方法经类调用，而类链上没有同名同形参个数的方法：类对它是显式实现（metadata 里的名字带接口全名，IL 里是 private），
    /// 写成 <c>element.Start(…)</c> 找不到（CS1501 / CS1061），要写成 <c>((IStylePropertyAnimations)element).Start(…)</c>。
    /// </summary>
    public bool OnlyExplicitlyImplemented(TypeKey receiver, MethodKey method, int parameterCount)
    {
        if (TypeIndex(method.DeclaringType) is not { } declaring
            || _model.TypeAt(declaring) is not { } definition
            || (definition.Flags & TypeInterface) == 0
            || TypeIndex(receiver) is not { } held
            || held == declaring
            || _model.TypeAt(held) is not { } holder
            || (holder.Flags & TypeInterface) != 0)
        {
            return false;
        }

        var heldArgs = ClassArguments(held, receiver);
        if (ChainWithArguments(held, heldArgs) is not { } chain)
        {
            return false;
        }

        const int accessMask = 0x0007;
        const int publicAccess = 0x0006;
        var interfaceMatches = Methods(declaring, method.Name)
            .Where(candidate => candidate.ParameterCount == parameterCount)
            .ToList();
        if (interfaceMatches.Count == 0)
        {
            return false;
        }

        var genericInterface = definition.GenericContainerIndex >= 0;
        var ifaceArgs = ClassArguments(declaring, method.DeclaringType);
        var methodArgs = MethodArguments(method);
        var targetMethodArity = method.IsConstructed
            ? method.Arguments.Length
            : method.GenericArity > 0
                ? method.GenericArity
                : CSharpTypeRenderer.ParsePrintedMethodArguments(method.Name, method.DeclaringType.Assembly).Length;

        foreach (var (level, levelArgs) in chain)
        {
            var effectiveIfaceArgs = ifaceArgs ?? ImplementedInterfaceArguments(level, levelArgs, declaring);
            foreach (var candidate in Methods(level, method.Name))
            {
                if (candidate.ParameterCount != parameterCount
                    || (candidate.Flags & accessMask) != publicAccess)
                {
                    continue;
                }

                var candArity = Arity(candidate);
                foreach (var ifaceMethod in interfaceMatches)
                {
                    var ifaceArity = Arity(ifaceMethod);
                    if (candArity != ifaceArity)
                    {
                        continue;
                    }

                    if (targetMethodArity > 0 && ifaceArity != targetMethodArity)
                    {
                        continue;
                    }

                    var candMethodPlaceholders = candArity == 0
                        ? []
                        : (methodArgs is { Length: var mlen } && mlen == candArity
                            ? methodArgs
                            : Enumerable.Range(0, candArity).Select(k => $"__M{k}").ToArray());
                    var ifaceMethodPlaceholders = ifaceArity == 0
                        ? []
                        : (methodArgs is { Length: var ilen } && ilen == ifaceArity
                            ? methodArgs
                            : Enumerable.Range(0, ifaceArity).Select(k => $"__M{k}").ToArray());

                    var allMatch = true;
                    for (var i = 0; i < parameterCount; i++)
                    {
                        var candParam = ParameterNode(candidate, i);
                        var ifaceParam = ParameterNode(ifaceMethod, i);
                        if (candParam is null
                            || ifaceParam is null
                            || candParam.ByRef != ifaceParam.ByRef)
                        {
                            allMatch = false;
                            break;
                        }

                        if (!genericInterface && SameType(candParam, ifaceParam))
                        {
                            continue;
                        }

                        var candRendered = Render(candParam with { ByRef = false }, levelArgs, candMethodPlaceholders);
                        var ifaceRendered = Render(ifaceParam with { ByRef = false }, effectiveIfaceArgs, ifaceMethodPlaceholders);
                        if (candRendered is not null && ifaceRendered is not null)
                        {
                            if (!string.Equals(candRendered, ifaceRendered, StringComparison.Ordinal))
                            {
                                allMatch = false;
                                break;
                            }

                            continue;
                        }

                        if (SameTypeWithInterfaceArgs(level, declaring, candParam, ifaceParam))
                        {
                            continue;
                        }

                        // 无法解析构造后的泛型参数类型时保守放行（不误加接口强转）。
                        return false;
                    }

                    if (allMatch)
                    {
                        return false;
                    }
                }
            }
        }

        return true;
    }

    private string[]? ImplementedInterfaceArguments(int level, string[]? levelArgs, int interfaceDefIndex)
    {
        if (_model.TypeAt(level) is not { } definition)
        {
            return null;
        }

        for (var slot = definition.Interfaces.Start; slot < definition.Interfaces.End; slot++)
        {
            if (slot < 0
                || slot >= _model.InterfaceTypeIndices.Length
                || _decode(_model.InterfaceTypeIndices[slot]) is not { TypeDefinitionIndex: var ifaceDef } node
                || ifaceDef != interfaceDefIndex)
            {
                continue;
            }

            if (node.Kind == Il2CppTypeGraph.GenericInstance && !node.Arguments.IsDefaultOrEmpty)
            {
                var rendered = new string[node.Arguments.Length];
                for (var i = 0; i < node.Arguments.Length; i++)
                {
                    if (Render(node.Arguments[i] with { ByRef = false }, levelArgs, null) is not { } argText)
                    {
                        return null;
                    }

                    rendered[i] = argText;
                }

                return rendered;
            }
        }

        return null;
    }

    private bool SameTypeWithInterfaceArgs(
        int level,
        int interfaceDefIndex,
        Il2CppTypeNode candParam,
        Il2CppTypeNode ifaceParam)
    {
        if (_model.TypeAt(level) is not { } definition)
        {
            return false;
        }

        for (var slot = definition.Interfaces.Start; slot < definition.Interfaces.End; slot++)
        {
            if (slot < 0
                || slot >= _model.InterfaceTypeIndices.Length
                || _decode(_model.InterfaceTypeIndices[slot]) is not { TypeDefinitionIndex: var ifaceDef } node
                || ifaceDef != interfaceDefIndex
                || node.Kind != Il2CppTypeGraph.GenericInstance)
            {
                continue;
            }

            if (SameNodeSubstituted(_model, candParam, ifaceParam, node.Arguments))
            {
                return true;
            }
        }

        return false;
    }

    internal static bool SameNodeSubstituted(MetadataMemberModel model, Il2CppTypeNode cand, Il2CppTypeNode iface,
        ImmutableArray<Il2CppTypeNode> ifaceVarArgs)
    {
        if (iface.Kind == Il2CppTypeGraph.Var
            && GenericNumber(model, iface) is { } slot
            && slot >= 0
            && slot < ifaceVarArgs.Length)
        {
            return SameType(cand with { ByRef = false }, ifaceVarArgs[slot] with { ByRef = false });
        }

        if (iface.Kind == Il2CppTypeGraph.MVar && cand.Kind == iface.Kind)
        {
            return GenericNumber(model, iface) is { } number && GenericNumber(model, cand) == number;
        }

        if (cand.Kind != iface.Kind
            || cand.TypeDefinitionIndex != iface.TypeDefinitionIndex
            || cand.ArrayRank != iface.ArrayRank
            || cand.GenericParameterIndex != iface.GenericParameterIndex
            || cand.Arguments.Length != iface.Arguments.Length)
        {
            return false;
        }

        if ((cand.Element is null) != (iface.Element is null))
        {
            return false;
        }

        if (cand.Element is not null && !SameNodeSubstituted(model, cand.Element, iface.Element!, ifaceVarArgs))
        {
            return false;
        }

        for (var i = 0; i < cand.Arguments.Length; i++)
        {
            if (!SameNodeSubstituted(model, cand.Arguments[i], iface.Arguments[i], ifaceVarArgs))
            {
                return false;
            }
        }

        return true;
    }

    public bool HasOverloadWithArity(MethodKey method, int arity, ImmutableArray<TypeConstraint> argumentTypes = default)
    {
        if (arity < 0
            || TypeIndex(method.DeclaringType) is not { } host)
        {
            return false;
        }

        var classArguments = ClassArguments(host, method.DeclaringType);
        if (ChainWithArguments(host, classArguments) is not { } chain)
        {
            return false;
        }

        var methodArity = method.IsConstructed ? method.Arguments.Length : method.GenericArity;
        var methodArguments = MethodArguments(method);
        foreach (var (level, levelClassArgs) in chain)
        {
            if (method.Name == ".ctor" && level != host)
            {
                continue;
            }

            foreach (var candidate in Methods(level, method.Name))
            {
                if (candidate.ParameterCount != arity)
                {
                    continue;
                }

                if (argumentTypes.IsDefaultOrEmpty
                    || AllPositionsCompatible(
                        candidate,
                        levelClassArgs,
                        Arity(candidate) == methodArity ? methodArguments : null,
                        argumentTypes,
                        skipPosition: -1,
                        limit: Math.Min(arity, argumentTypes.Length)))
                {
                    return true;
                }
            }
        }

        return false;
    }

    public bool FieldHiddenBelow(TypeKey receiver, FieldKey field)
    {
        if (TypeIndex(receiver) is not { } low
            || TypeIndex(field.DeclaringType) is not { } high
            || low == high
            || Chain(low) is not { } chain
            || !chain.Contains(high))
        {
            return false;
        }

        foreach (var level in chain.TakeWhile(level => level != high))
        {
            if (_model.TypeAt(level) is not { } definition)
            {
                continue;
            }

            for (var index = definition.Fields.Start; index < definition.Fields.End; index++)
            {
                if (index >= 0 && index < _model.Fields.Length && _model.Fields[index].Name == field.Name)
                {
                    return true;
                }
            }
        }

        return false;
    }

    public bool? IsSpecialNameAccessor(MethodKey method, int parameterCount)
    {
        const int specialName = 0x0800;
        if (TypeIndex(method.DeclaringType) is not { } host
            || Chain(host) is not { } chain)
        {
            return null;
        }

        var foundAny = false;
        foreach (var level in chain)
        {
            foreach (var candidate in Methods(level, method.Name))
            {
                if (candidate.ParameterCount != parameterCount)
                {
                    continue;
                }

                foundAny = true;
                if ((candidate.Flags & specialName) != 0)
                {
                    return true;
                }
            }
        }

        return foundAny ? false : null;
    }

    public bool HasOverloadAt(MethodKey method, int position)
    {
        if (position < 0
            || TypeIndex(method.DeclaringType) is not { } host
            || Chain(host) is not { } chain)
        {
            return false;
        }

        var reaching = 0;
        foreach (var level in chain)
        {
            if (method.Name == ".ctor" && level != host)
            {
                continue;
            }

            foreach (var candidate in Methods(level, method.Name))
            {
                if (candidate.ParameterCount > position && ++reaching > 1)
                {
                    return true;
                }
            }
        }

        return false;
    }

    public int? DeclaredGenericArity(MethodKey method, int parameterCount)
    {
        if (parameterCount < 0
            || TypeIndex(method.DeclaringType) is not { } host
            || Chain(host) is not { } chain)
        {
            return null;
        }

        var candidates = new List<MetadataMethodMember>();
        foreach (var level in chain)
        {
            if (method.Name == ".ctor" && level != host)
            {
                continue;
            }

            foreach (var candidate in Methods(level, method.Name))
            {
                if (candidate.ParameterCount == parameterCount)
                {
                    candidates.Add(candidate);
                }
            }
        }

        if (candidates.Count == 0)
        {
            return null;
        }

        if (method.Token is { } token and not 0)
        {
            var tokenMatches = candidates.Where(candidate => candidate.Token == token).ToList();
            if (tokenMatches.Count == 1)
            {
                return Arity(tokenMatches[0]);
            }
        }

        var arities = candidates.Select(Arity).Distinct().ToList();
        if (arities.Count == 1)
        {
            return arities[0];
        }

        if (method.GenericArity > 0 && arities.Contains(method.GenericArity))
        {
            return method.GenericArity;
        }

        var printed = CSharpTypeRenderer.ParsePrintedMethodArguments(method.Name, method.DeclaringType.Assembly);
        if (method.IsConstructed
            && !printed.IsDefaultOrEmpty
            && printed.Length == method.Arguments.Length
            && arities.Contains(method.Arguments.Length))
        {
            return method.Arguments.Length;
        }

        if (!method.IsConstructed && method.GenericArity == 0 && arities.Contains(0))
        {
            return 0;
        }

        return null;
    }

    public bool HasCompetingOverloadForArgument(
        MethodKey method,
        int position,
        int argumentCount,
        TypeConstraint declaredParameter,
        TypeConstraint argumentType,
        ImmutableArray<TypeConstraint> allArgumentTypes = default,
        bool isConstant = false,
        int explicitTypeArgumentCount = 0)
    {
        if (position < 0
            || argumentCount <= position
            || TypeIndex(method.DeclaringType) is not { } host)
        {
            return false;
        }

        var classArguments = ClassArguments(host, method.DeclaringType);
        if (ChainWithArguments(host, classArguments) is not { } chain)
        {
            return false;
        }

        var expected = CSharpTypeRenderer.RenderName(declaredParameter);
        var argName = CSharpTypeRenderer.RenderName(argumentType);
        if (string.IsNullOrEmpty(expected))
        {
            return false;
        }

        var argIsArray = argName.EndsWith("[]", StringComparison.Ordinal)
            || (argumentType is TypeConstraint.ManagedReference { Type: { } argRef } && ManagedArrayType.IsArray(argRef));
        var expectedIsNumeric = CSharpCoercion.IsNumericName(expected);
        var argIsNumeric = CSharpCoercion.IsNumericName(argName);
        var arity = method.IsConstructed ? method.Arguments.Length : method.GenericArity;
        var methodArguments = MethodArguments(method);

        foreach (var (level, candClassArgs) in chain)
        {
            if (method.Name == ".ctor" && level != host)
            {
                continue;
            }

            foreach (var candidate in Methods(level, method.Name))
            {
                // 只有写出类型实参时才限制泛型元数。裸名可能通过推断选中不同元数的方法。
                var candidateArity = Arity(candidate);
                if (explicitTypeArgumentCount > 0 && candidateArity != explicitTypeArgumentCount)
                    continue;

                // 仅检查对 argumentCount 可适用的同/变长/缺省重载。
                if (candidate.ParameterCount < argumentCount)
                {
                    if (candidate.ParameterCount <= 0
                        || Parameter(candidate, candidate.ParameterCount - 1) is not { Kind: Il2CppTypeGraph.SzArray })
                    {
                        continue;
                    }

                    // ECMA-334 §12.6.4.3：普通形式恒优于展开的 params 形式。非数组实参传给 object 形参绝不会抢绑 params object[]。
                    if (expected == "object" && !argIsArray)
                    {
                        continue;
                    }

                    if (position >= candidate.ParameterCount - 1)
                    {
                        if (expected == "object" && argIsArray)
                        {
                            return true;
                        }

                        continue;
                    }
                }
                else if (candidate.ParameterCount > argumentCount && !OmittableFrom(candidate, argumentCount))
                {
                    continue;
                }

                if (position >= candidate.ParameterCount
                    || Parameter(candidate, position) is not { } node)
                {
                    continue;
                }

                // 该位置按值传入。ref/out 必须写修饰符；in 可以省略，按元素类型判断转换。
                if (node.ByRef && declaredParameter is not TypeConstraint.ManagedByRef)
                {
                    if ((node.Attributes & 0x0003) != 0x0001) continue;
                    node = node with { ByRef = false };
                }

                var candMethodArgs = candidateArity == arity ? methodArguments : null;

                // ECMA-334 §12.6.4.2：其它实参位若与候选重载明显不兼容（如 string 传给 string.Format(IFormatProvider, string, object) 第 0 位），
                // 该重载根本不适用，不参与第 position 位竞争。
                if (!allArgumentTypes.IsDefaultOrEmpty
                    && !AllPositionsCompatible(
                        candidate,
                        candClassArgs,
                        candMethodArgs,
                        allArgumentTypes,
                        skipPosition: position,
                        limit: Math.Min(Math.Min(argumentCount, candidate.ParameterCount), allArgumentTypes.Length)))
                {
                    continue;
                }

                var rendered = Render(node, candClassArgs, candMethodArgs);
                if (rendered == expected)
                {
                    continue;
                }

                if (expected == "object")
                {
                    if (node.Kind == Il2CppTypeGraph.SzArray && position == candidate.ParameterCount - 1)
                    {
                        if (argIsArray)
                        {
                            return true;
                        }

                        continue;
                    }

                    if (rendered is null)
                    {
                        return true;
                    }

                    if (rendered == argName)
                    {
                        return true;
                    }

                    if (argIsNumeric)
                    {
                        if (CSharpCoercion.IsNumericName(rendered) && NumericWidens(argName, rendered))
                        {
                            return true;
                        }

                        if (node.Kind is Il2CppTypeGraph.ValueType or Il2CppTypeGraph.Class or Il2CppTypeGraph.GenericInstance
                            && rendered is not ("string" or "bool" or "char"))
                        {
                            return true;
                        }

                        continue;
                    }

                    if (rendered is not ("string" or "bool" or "char")
                        && !CSharpCoercion.IsNumericName(rendered)
                        && node.Kind is not (Il2CppTypeGraph.SzArray or Il2CppTypeGraph.Array))
                    {
                        return true;
                    }

                    continue;
                }

                if (expectedIsNumeric)
                {
                    if (rendered is "string" or "bool" or "object"
                        || node.Kind is Il2CppTypeGraph.SzArray or Il2CppTypeGraph.Array)
                    {
                        continue;
                    }

                    if (rendered is not null && CSharpCoercion.IsNumericName(rendered))
                    {
                        if (isConstant
                            || rendered == argName
                            || (argIsNumeric && NumericWidens(argName, rendered)))
                        {
                            return true;
                        }

                        continue;
                    }

                    if (rendered is null
                        || node.Kind is Il2CppTypeGraph.ValueType or Il2CppTypeGraph.Class or Il2CppTypeGraph.GenericInstance or Il2CppTypeGraph.Var or Il2CppTypeGraph.MVar)
                    {
                        return true;
                    }

                    continue;
                }

                // 引用上行 / 值类型隐式转换位：存在另一个接受不同且可能兼容实参的可适用重载时才保留显式转型。
                if (node.Kind is Il2CppTypeGraph.SzArray or Il2CppTypeGraph.Array)
                {
                    if (argIsArray)
                    {
                        return true;
                    }

                    continue;
                }

                if (rendered is "bool" or "char" or "string" && argName != rendered)
                {
                    continue;
                }

                if (rendered is not null && CSharpCoercion.IsNumericName(rendered) && !argIsNumeric)
                {
                    continue;
                }

                return true;
            }
        }

        return false;
    }

    private bool AllPositionsCompatible(
        MetadataMethodMember candidate,
        string[]? classArguments,
        string[]? methodArguments,
        ImmutableArray<TypeConstraint> argumentTypes,
        int skipPosition,
        int limit)
    {
        for (var i = 0; i < limit; i++)
        {
            if (i == skipPosition)
            {
                continue;
            }

            var argType = argumentTypes[i];
            if (argType is TypeConstraint.Unknown or TypeConstraint.Conflict)
            {
                continue;
            }

            if (Parameter(candidate, i) is not { } node)
            {
                continue;
            }

            if (node.Kind is Il2CppTypeGraph.Var or Il2CppTypeGraph.MVar or ObjectKind)
            {
                continue;
            }

            var rendered = Render(node, classArguments, methodArguments);
            if (string.IsNullOrEmpty(rendered) || rendered == "object")
            {
                continue;
            }

            var argName = CSharpTypeRenderer.RenderName(argType);
            if (string.IsNullOrEmpty(argName) || argName == rendered || argName == "object")
            {
                continue;
            }

            // 两个不同数值类型：仅当存在隐式数值加宽时兼容。
            var candIsNumeric = CSharpCoercion.IsNumericName(rendered);
            var argIsNumeric = CSharpCoercion.IsNumericName(argName);
            if (candIsNumeric && argIsNumeric)
            {
                if (!NumericWidens(argName, rendered))
                {
                    return false;
                }

                continue;
            }

            // string 只能隐式转给 string / object / 少数内置接口（不含 IFormatProvider 等）。
            if (argName == "string")
            {
                if (candIsNumeric
                    || rendered is "bool" or "char" or "System.IFormatProvider"
                    || node.Kind is Il2CppTypeGraph.ValueType or Il2CppTypeGraph.SzArray or Il2CppTypeGraph.Array)
                {
                    return false;
                }

                continue;
            }

            // 数值不能隐式转给 string / bool / 数组 / 枚举。
            if (argIsNumeric)
            {
                if (rendered is "string" or "bool"
                    || node.Kind is Il2CppTypeGraph.SzArray or Il2CppTypeGraph.Array
                    || (node.Kind == Il2CppTypeGraph.ValueType
                        && node.TypeDefinitionIndex is { } enumDef
                        && _model.TypeAt(enumDef) is { IsEnum: true }))
                {
                    return false;
                }

                continue;
            }

            // 两个不同值类型（含枚举与结构体）：既不是同型也无用户定义隐式转换时不兼容；
            // 值类型/枚举也不能隐式转给无关具体类（如 BombType → ArtifactItem），只可能装箱给 object/ValueType/Enum/接口。
            if (argType is TypeConstraint.Enum or TypeConstraint.ManagedValue)
            {
                if (candIsNumeric || rendered is "string" or "bool" or "char")
                {
                    return false;
                }

                if (node.Kind == Il2CppTypeGraph.Class
                    && node.TypeDefinitionIndex is { } candClsIdx
                    && _model.TypeAt(candClsIdx) is { } candClsDef
                    && (candClsDef.Flags & TypeInterface) == 0
                    && rendered is not ("object" or "System.Object" or "System.ValueType" or "System.Enum"))
                {
                    return false;
                }

                if (node.Kind is Il2CppTypeGraph.ValueType or Il2CppTypeGraph.GenericInstance
                    && node.TypeDefinitionIndex is { } candValIdx
                    && _model.TypeAt(candValIdx) is { IsValueType: true } candValDef)
                {
                    if (candValDef.IsEnum || argType is TypeConstraint.Enum)
                    {
                        return false;
                    }

                    // 两个不同结构体且无用户定义隐式转换时不兼容（如 BombType vs ArtifactItem）。
                    if (BuildTypeKey(candValIdx, node.Arguments, classArguments, methodArguments) is { } candKey
                        && !HasImplicitConversion(argType, new TypeConstraint.ManagedValue(candKey, argType.Evidence)))
                    {
                        return false;
                    }
                }
            }
        }

        return true;
    }

    private Il2CppTypeNode? Parameter(MetadataMethodMember method, int position)
    {
        var index = method.ParameterStart + position;
        return index >= 0 && index < _model.Parameters.Length
            ? _decode(_model.Parameters[index].TypeIndex)
            : null;
    }

    /// <summary>
    /// 形参在某一位上的形态：不含方法类型形参（-1），或者就是第 k 个方法类型形参本身。
    /// 嵌套在别的类型里（<c>IEnumerable&lt;T&gt;</c>、<c>T[]</c>、<c>Func&lt;T&gt;</c>）给 null：
    /// 那要走 C# 推断的结构化分支，这里不去复刻。
    /// </summary>
    private InferenceSlot? Slot(MetadataMethodMember method, int position)
    {
        var index = method.ParameterStart + position;
        if (index < 0
            || index >= _model.Parameters.Length
            || _decode(_model.Parameters[index].TypeIndex) is not { } node)
        {
            return null;
        }

        if (node.Kind == Il2CppTypeGraph.MVar)
        {
            return GenericNumber(node) is { } number
                ? new InferenceSlot(number, node.ByRef)
                : null;
        }

        return MentionsMethodParameter(node) ? null : InferenceSlot.Closed;
    }

    private static bool MentionsMethodParameter(Il2CppTypeNode node) =>
        node.Kind == Il2CppTypeGraph.MVar
        || node.Element is { } element && MentionsMethodParameter(element)
        || node.Arguments.Any(MentionsMethodParameter);

    private int? GenericNumber(Il2CppTypeNode node) => GenericNumber(_model, node);

    private static int? GenericNumber(MetadataMemberModel model, Il2CppTypeNode node) =>
        node.GenericParameterIndex is { } parameter
        && parameter >= 0
        && parameter < model.GenericParameters.Length
            ? model.GenericParameters[parameter].Number
            : null;

    /// <summary>
    /// 把声明类型写成 C# 类型名，类型形参代入调用的实参。写法与发射端的类型名一致
    /// （命名空间全称、基元写关键字、<c>Nullable&lt;X&gt;</c> 写 <c>X?</c>）；拿不准的结构给 null。
    /// </summary>
    private string? Render(Il2CppTypeNode node, string[]? classArguments, string[]? methodArguments)
    {
        if (node.ByRef)
        {
            return null;
        }

        switch (node.Kind)
        {
            case Il2CppTypeGraph.SzArray:
                return node.Element is { } single
                    && Render(single, classArguments, methodArguments) is { } element
                        ? element + "[]"
                        : null;
            case Il2CppTypeGraph.Array:
                return node.Element is { } multi
                    && Render(multi, classArguments, methodArguments) is { } inner
                        ? $"{inner}[{new string(',', Math.Max(node.ArrayRank, 1) - 1)}]"
                        : null;
            case Il2CppTypeGraph.Var:
                return GenericNumber(node) is { } classSlot
                    && classArguments is not null
                    && classSlot >= 0
                    && classSlot < classArguments.Length
                        ? classArguments[classSlot]
                        : null;
            case Il2CppTypeGraph.MVar:
                return GenericNumber(node) is { } methodSlot
                    && methodArguments is not null
                    && methodSlot >= 0
                    && methodSlot < methodArguments.Length
                        ? methodArguments[methodSlot]
                        : null;
            case Il2CppTypeGraph.GenericInstance:
                if (node.TypeDefinitionIndex is not { } definition
                    || _model.TypeAt(definition) is not { } generic
                    || InGenericOuter(definition))
                {
                    return null;
                }

                var arguments = node.Arguments
                    .Select(argument => Render(argument, classArguments, methodArguments))
                    .ToArray();
                if (arguments.Length == 0 || arguments.Any(argument => argument is null))
                {
                    return null;
                }

                if (generic.FullName == "System.Nullable`1")
                {
                    return arguments.Length == 1 ? arguments[0] + "?" : null;
                }

                return _naming.DefinitionName(definition, withNamespace: true, withGenerics: false)
                    + "<" + string.Join(", ", arguments) + ">";
            case Il2CppTypeGraph.Class or Il2CppTypeGraph.ValueType:
                return node.TypeDefinitionIndex is { } plain
                    && _model.TypeAt(plain) is { } type
                    && ContainerCount(type.GenericContainerIndex) == 0
                    && !InGenericOuter(plain)
                        ? _naming.Render(node)
                        : null;
            default:
                return PrimitiveKinds.Contains(node.Kind) ? _naming.Render(node) : null;
        }
    }

    /// <summary>嵌套在泛型外层里的类型：实参分属哪一层的写法两边未必一致，不比。</summary>
    private bool InGenericOuter(int definition)
    {
        var current = definition;
        for (var depth = 0; depth < 32 && _model.DeclaringTypes.TryGetValue(current, out var outer); depth++)
        {
            if (outer == current
                || _model.TypeAt(outer) is not { } type
                || ContainerCount(type.GenericContainerIndex) > 0)
            {
                return true;
            }

            current = outer;
        }

        return false;
    }

    private string[]? ClassArguments(int type, TypeKey key)
    {
        var count = _model.TypeAt(type) is { } definition
            ? ContainerCount(definition.GenericContainerIndex)
            : 0;
        if (count == 0)
        {
            return [];
        }

        return key.Arguments.Length == count
            ? [.. key.Arguments.Select(CSharpTypeRenderer.RenderName)]
            : null;
    }

    private static string[]? MethodArguments(MethodKey method) =>
        method.IsConstructed
            ? [.. method.Arguments.Select(CSharpTypeRenderer.RenderName)]
            : method.GenericArity == 0 ? [] : null;

    private int Arity(MetadataMethodMember method) => ContainerCount(method.GenericContainerIndex);

    private int ContainerCount(int container) =>
        container >= 0 && container < _model.GenericContainers.Length
            ? Math.Max(_model.GenericContainers[container].TypeArgumentCount, 0)
            : 0;

    /// <summary>按实参定了型的泛型调用，方法名里带着类型实参（<c>SetSyncVar&lt;Vector3&gt;</c>）；元数据里的名字没有。</summary>
    private static string DeclaredName(string name) =>
        name.IndexOf('<', StringComparison.Ordinal) is > 0 and var generic ? name[..generic] : name;

    private IEnumerable<MetadataMethodMember> Methods(int type, string name)
    {
        name = DeclaredName(name);
        if (_model.TypeAt(type) is not { } definition)
        {
            yield break;
        }

        for (var index = definition.Methods.Start; index < definition.Methods.End; index++)
        {
            if (index >= 0
                && index < _model.Methods.Length
                && string.Equals(_model.Methods[index].Name, name, StringComparison.Ordinal))
            {
                yield return _model.Methods[index];
            }
        }
    }

    private bool HasNonMethodMember(int type, string name)
    {
        if (_model.TypeAt(type) is not { } definition)
        {
            return true;
        }

        for (var index = definition.Fields.Start; index < definition.Fields.End; index++)
        {
            if (index >= 0 && index < _model.Fields.Length && _model.Fields[index].Name == name)
            {
                return true;
            }
        }

        for (var index = definition.Properties.Start; index < definition.Properties.End; index++)
        {
            if (index >= 0 && index < _model.Properties.Length && _model.Properties[index].Name == name)
            {
                return true;
            }
        }

        for (var index = definition.Events.Start; index < definition.Events.End; index++)
        {
            if (index >= 0 && index < _model.Events.Length && _model.Events[index].Name == name)
            {
                return true;
            }
        }

        for (var slot = definition.NestedTypes.Start; slot < definition.NestedTypes.End; slot++)
        {
            if (slot >= 0
                && slot < _model.NestedTypeIndices.Length
                && _model.TypeAt(_model.NestedTypeIndices[slot]) is { } nested
                && MetadataTypeNaming.Simple(nested.Name) == name)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 类型自己加各级基类；有一级解不出来就给 null。接口没有基类，成员查找连同各级基接口一起找
    /// （<c>ICmpSdk : ISpSdk</c>：<c>CMP.Instance.Initialize(…)</c> 绑的是 ISpSdk 上声明的 Initialize）。
    /// </summary>
    private List<int>? Chain(int type) =>
        ChainWithArguments(type, null)?.Select(item => item.TypeIndex).Distinct().ToList();

    private List<(int TypeIndex, string[]? ClassArguments)>? ChainWithArguments(int type, string[]? rootArguments)
    {
        if (_model.TypeAt(type) is { } root && (root.Flags & TypeInterface) != 0)
        {
            return BaseInterfacesWithArguments(type, rootArguments);
        }

        var chain = new List<(int TypeIndex, string[]? ClassArguments)>();
        var seen = new HashSet<int>();
        var current = type;
        var currentArgs = rootArguments;
        while (current >= 0 && chain.Count < 64)
        {
            if (!seen.Add(current) || _model.TypeAt(current) is not { } definition)
            {
                return null;
            }

            chain.Add((current, currentArgs));
            if (definition.ParentTypeIndex < 0)
            {
                return chain;
            }

            // System.Object 在签名里按 IL2CPP_TYPE_OBJECT 编码，没有 typeDefinition 下标。它的成员
            // 只有 ObjectMethods 那几个名字，调用方已经排除。
            var node = _decode(definition.ParentTypeIndex);
            if (node is { Kind: ObjectKind })
            {
                return chain;
            }

            if (node is not { TypeDefinitionIndex: { } parent })
            {
                return null;
            }

            currentArgs = PropagateArguments(node, currentArgs, parent);
            current = parent;
        }

        return null;
    }

    private string[]? PropagateArguments(Il2CppTypeNode node, string[]? currentArgs, int targetDefIndex)
    {
        if (node.Kind == Il2CppTypeGraph.GenericInstance && !node.Arguments.IsDefaultOrEmpty)
        {
            var next = new string[node.Arguments.Length];
            for (var i = 0; i < node.Arguments.Length; i++)
            {
                if (Render(node.Arguments[i] with { ByRef = false }, currentArgs, null) is not { } rendered)
                {
                    return null;
                }

                next[i] = rendered;
            }

            return next;
        }

        return _model.TypeAt(targetDefIndex) is { } def && ContainerCount(def.GenericContainerIndex) == 0
            ? []
            : null;
    }

    /// <summary>接口自己加它继承的全部接口（逐级展开、去重）；有一个解不出来就给 null。</summary>
    private List<(int TypeIndex, string[]? ClassArguments)>? BaseInterfacesWithArguments(int type, string[]? rootArguments)
    {
        var result = new List<(int TypeIndex, string[]? ClassArguments)> { (type, rootArguments) };
        var seen = new HashSet<string>(StringComparer.Ordinal)
        {
            $"{type}:{(rootArguments is null ? "?" : string.Join(',', rootArguments))}"
        };
        for (var at = 0; at < result.Count && result.Count < 64; at++)
        {
            var (currentIndex, currentArgs) = result[at];
            if (_model.TypeAt(currentIndex) is not { } definition)
            {
                return null;
            }

            for (var slot = definition.Interfaces.Start; slot < definition.Interfaces.End; slot++)
            {
                if (slot < 0
                    || slot >= _model.InterfaceTypeIndices.Length
                    || _decode(_model.InterfaceTypeIndices[slot]) is not { TypeDefinitionIndex: { } inherited } ifaceNode)
                {
                    return null;
                }

                var nextArgs = PropagateArguments(ifaceNode, currentArgs, inherited);
                var key = $"{inherited}:{(nextArgs is null ? "?" : string.Join(',', nextArgs))}";
                if (seen.Add(key))
                {
                    result.Add((inherited, nextArgs));
                }
            }
        }

        return result;
    }

    private TypeKey? BuildTypeKey(
        int typeIndex,
        ImmutableArray<Il2CppTypeNode> argNodes,
        string[]? classArguments,
        string[]? methodArguments,
        int depth = 0)
    {
        if (depth > 8 || _model.TypeAt(typeIndex) is not { } def)
        {
            return null;
        }

        var assembly = _typeAssembly.GetValueOrDefault(typeIndex, string.Empty);
        var parts = new List<string> { def.Name };
        var cursor = typeIndex;
        var rootNs = def.Namespace;
        for (var i = 0; i < 16 && _model.DeclaringTypes.TryGetValue(cursor, out var outerIdx); i++)
        {
            if (outerIdx == cursor || _model.TypeAt(outerIdx) is not { } outerDef)
            {
                return null;
            }

            parts.Add(outerDef.Name);
            rootNs = outerDef.Namespace;
            cursor = outerIdx;
        }

        parts.Reverse();
        var fullName = string.Join(".", parts);
        if (argNodes.IsDefaultOrEmpty)
        {
            return new TypeKey(assembly, rootNs, fullName);
        }

        var genericArgs = ImmutableArray.CreateBuilder<TypeKey>(argNodes.Length);
        foreach (var argNode in argNodes)
        {
            if (Render(argNode with { ByRef = false }, classArguments, methodArguments) is { } rendered)
            {
                genericArgs.Add(CSharpTypeRenderer.FromPrintedName(assembly, rendered));
                continue;
            }

            if (argNode.TypeDefinitionIndex is { } innerIdx
                && BuildTypeKey(innerIdx, argNode.Arguments, classArguments, methodArguments, depth + 1) is { } innerKey)
            {
                genericArgs.Add(innerKey);
                continue;
            }

            return null;
        }

        return new TypeKey(assembly, rootNs, fullName, genericArgs.MoveToImmutable());
    }

    /// <summary>委托：类型自己或某一级基类是 System.MulticastDelegate（ECMA-335 II.14.6）；类型或基类链解不出来为 null。</summary>
    internal bool? IsDelegate(TypeKey key)
    {
        if (TypeIndex(key) is not { } index || Chain(index) is not { } chain)
        {
            return null;
        }

        return chain.Exists(link => _model.TypeAt(link) is { Namespace: "System", Name: "MulticastDelegate" });
    }

    /// <summary>委托的 <c>Invoke</c> 方法的形参个数。</summary>
    internal int? InvokeParameterCount(TypeKey key)
    {
        if (IsDelegate(key) != true || TypeIndex(key) is not { } index || _model.TypeAt(index) is not { } type)
        {
            return null;
        }

        for (var method = type.Methods.Start; method < type.Methods.Start + type.Methods.Count; method++)
        {
            if (method >= 0 && method < _model.Methods.Length && _model.Methods[method] is { Name: "Invoke" } invoke)
            {
                return invoke.ParameterCount;
            }
        }

        return null;
    }

    public bool? HasInstanceMember(TypeKey declaringType, string name)
    {
        if (string.IsNullOrEmpty(name)
            || TypeIndex(declaringType) is not { } start
            || Chain(start) is not { } chain)
        {
            return null;
        }

        foreach (var typeIndex in chain)
        {
            if (_model.TypeAt(typeIndex) is not { } type)
            {
                return null;
            }

            if (Methods(typeIndex, name).Any())
            {
                return true;
            }

            for (var f = type.Fields.Start; f < type.Fields.Start + type.Fields.Count && f < _model.Fields.Length; f++)
            {
                if (f >= 0 && string.Equals(_model.Fields[f].Name, name, StringComparison.Ordinal))
                {
                    return true;
                }
            }

            for (var p = type.Properties.Start; p < type.Properties.Start + type.Properties.Count && p < _model.Properties.Length; p++)
            {
                if (p >= 0 && string.Equals(_model.Properties[p].Name, name, StringComparison.Ordinal))
                {
                    return true;
                }
            }

            for (var e = type.Events.Start; e < type.Events.Start + type.Events.Count && e < _model.Events.Length; e++)
            {
                if (e >= 0 && string.Equals(_model.Events[e].Name, name, StringComparison.Ordinal))
                {
                    return true;
                }
            }
        }

        return name is "ToString" or "Equals" or "GetHashCode" or "GetType" or "MemberwiseClone";
    }

    private int? TypeIndex(TypeKey key)
    {
        var name = CanonicalName(key);
        if (name is null || !_typesByName.TryGetValue(name, out var list))
        {
            return null;
        }

        var candidates = list;
        if (candidates.Count > 1 && !string.IsNullOrEmpty(key.Assembly))
        {
            var assemblyMatches = candidates
                .Where(index => _typeAssembly.TryGetValue(index, out var asm) && TypeKey.SameAssemblyOrCoreLib(asm, key.Assembly))
                .ToList();
            if (assemblyMatches.Count == 1)
            {
                return assemblyMatches[0];
            }

            if (assemblyMatches.Count > 1)
            {
                candidates = assemblyMatches;
            }
        }

        if (candidates.Count == 1)
        {
            return candidates[0];
        }

        // 同名只差泛型元数的几个定义（Task 与 Task`1、Action 与 Action`1）：按键上的元数挑唯一的那个；说不出元数、挑不出唯一的照旧放弃。
        if (Arity(key) is not { } arity)
        {
            return null;
        }

        var matching = candidates.Where(index => GenericArity(index) == arity).ToList();
        return matching.Count == 1 ? matching[0] : null;
    }

    /// <summary>键上的泛型元数：实参个数，或名字末尾的 <c>`n</c>；都没有是 0。名字里带尖括号写法的说不清。</summary>
    private static int? Arity(TypeKey key)
    {
        if (!key.Arguments.IsDefaultOrEmpty)
        {
            return key.Arguments.Length;
        }

        if (key.Name.Contains('<', StringComparison.Ordinal))
        {
            return null;
        }

        var tick = key.Name.LastIndexOf('`');
        return tick < 0 ? 0 : int.TryParse(key.Name[(tick + 1)..], System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var count) ? count : null;
    }

    private int GenericArity(int type) =>
        _model.TypeAt(type) is { GenericContainerIndex: >= 0 and var container } && container < _model.GenericContainers.Length
            ? _model.GenericContainers[container].TypeArgumentCount
            : 0;

    /// <summary>
    /// <see cref="TypeKey"/> 的定义名写成 metadata 那一侧的形状：<c>命名空间.外层.内层</c>，
    /// 每段去掉反引号 arity、尖括号换成下划线（与 <see cref="MetadataTypeNaming.Simple"/> 一致），
    /// 逐段剥除末尾的泛型实参（<c>Outer&lt;int&gt;+Inner&lt;string&gt;</c>），按顶层 <c>.</c> / <c>+</c> 分隔。
    /// </summary>
    internal static string? CanonicalName(TypeKey key)
    {
        var name = key.Name ?? string.Empty;
        if (name.Length == 0)
        {
            return null;
        }

        var segments = new List<string>();
        if (!string.IsNullOrEmpty(key.Namespace))
        {
            AddCanonicalSegments(key.Namespace, segments);
        }

        AddCanonicalSegments(name, segments);
        return segments.Count == 0 ? null : string.Join(".", segments);
    }

    private static void AddCanonicalSegments(string value, List<string> segments)
    {
        var angleDepth = 0;
        var bracketDepth = 0;
        var start = 0;
        for (var i = 0; i < value.Length; i++)
        {
            switch (value[i])
            {
                case '<':
                    angleDepth++;
                    break;
                case '>':
                    if (angleDepth > 0)
                    {
                        angleDepth--;
                    }

                    break;
                case '[':
                    bracketDepth++;
                    break;
                case ']':
                    if (bracketDepth > 0)
                    {
                        bracketDepth--;
                    }

                    break;
                case '.' or '+' when angleDepth == 0 && bracketDepth == 0:
                    if (i > start)
                    {
                        segments.Add(CanonicalSegment(value[start..i]));
                    }

                    start = i + 1;
                    break;
            }
        }

        if (start < value.Length)
        {
            segments.Add(CanonicalSegment(value[start..]));
        }
    }

    private static string CanonicalSegment(string segment)
    {
        if (segment.EndsWith('>'))
        {
            var depth = 0;
            for (var i = segment.Length - 1; i >= 0; i--)
            {
                if (segment[i] == '>')
                {
                    depth++;
                }
                else if (segment[i] == '<')
                {
                    depth--;
                    if (depth == 0)
                    {
                        if (i > 0)
                        {
                            segment = segment[..i];
                        }

                        break;
                    }
                }
            }
        }

        return MetadataTypeNaming.Simple(segment);
    }
}
