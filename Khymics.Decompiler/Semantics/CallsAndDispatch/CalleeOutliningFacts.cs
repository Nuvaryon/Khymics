using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 元数据里的一个成员（字段或方法）：真实声明类型 + 访问掩码。
/// IR 里的 <see cref="FieldKey"/> 常写成接收者的静态类型（<c>FoodObject._interactionDelay</c>），
/// 比对与访问判定一律按这里的定义下标，不按键上的名字。
/// </summary>
/// <param name="DeclaringType">声明类型的 typeDefinition 下标。</param>
/// <param name="Index">字段或方法定义下标。</param>
/// <param name="AccessMask"><c>FieldAttributes</c> / <c>MethodAttributes</c> 的低三位（ECMA-335 II.23.1.5 / II.23.1.10）。</param>
/// <param name="Slot">虚方法的 vtable 槽（metadata <c>slot</c>）；非虚为 null。</param>
public sealed record OutliningMember(
    int DeclaringType,
    int Index,
    bool IsMethod,
    int AccessMask,
    string Name,
    int? Slot = null,
    bool IsInitOnly = false)
{
    public string Identity => (IsMethod ? "m:" : "f:") + Index.ToString(System.Globalization.CultureInfo.InvariantCulture);

    /// <summary>
    /// 虚 / 接口分发的调用按槽比：分发折叠按接收者静态类型给覆写起名（基类体里叫 <c>Base.M</c>，
    /// 派生类里的内联副本叫 <c>Derived.M</c>），同一接收者上同槽同名就是同一次分发。
    /// </summary>
    public string? VirtualIdentity => Slot is { } slot
        ? "v:" + slot.ToString(System.Globalization.CultureInfo.InvariantCulture) + ":" + Name
        : null;
}

/// <summary>
/// 一个可写回的被调方法：从调用方可访问、在二进制里有代码。
/// </summary>
/// <param name="Method">写回调用用的方法键；声明类型尽量取接收者的实例化。</param>
/// <param name="Address">模板体的代码地址（泛型时是选中的那份实例化）。</param>
/// <param name="IsOverridable">virtual 且非 final、声明类型也非 sealed：写回时只能对 this 发 <c>base.M()</c>。</param>
/// <param name="AggressiveInlining"><c>MethodImplAttributes.AggressiveInlining</c>（iflags 0x0100）。</param>
public sealed record OutliningCandidate(
    MethodKey Method,
    OutliningMember Member,
    ulong Address,
    bool IsStatic,
    bool IsOverridable,
    bool AggressiveInlining,
    int CodeBytes,
    ImmutableArray<TypeConstraint> ParameterTypes,
    bool HasSameArityOverload = false);

/// <summary>
/// 反内联需要的全部外部事实。判据只来自元数据（访问掩码、标志位、类型关系）与
/// 被调方法在同一二进制里自己的代码；实现不得按类型名 / 方法名做判断。
/// </summary>
public interface ICalleeOutliningFacts
{
    /// <summary>IR 字段引用对应的元数据字段（沿接收者类型链找回真实声明类型）；查不到返回 null。</summary>
    OutliningMember? ResolveField(FieldKey field);

    /// <summary>IR 调用目标对应的元数据方法；查不到返回 null。</summary>
    OutliningMember? ResolveMethod(MethodKey method);

    /// <summary>
    /// 按 ECMA-335 II.8.5.3.2 判断调用方方法的声明类型能否访问 <paramref name="member"/>。
    /// 判不出返回 null（当作可访问：不触发）。
    /// </summary>
    bool? IsAccessible(MethodKey caller, OutliningMember member);

    /// <summary>调用方的声明类型能否用这个类型（各层外层的可见性、最外层 internal 要同程序集）；判不出返回 null。</summary>
    bool? IsTypeAccessible(MethodKey caller, TypeKey type) => null;

    /// <summary>
    /// 调用方的源码写得了这个字段吗：访问不到的写不了，<c>readonly</c> 字段只有声明类型自己的构造写得了。写不了却写了，就是内联进来的构造。
    /// </summary>
    bool? IsWritable(MethodKey caller, OutliningMember member) => IsAccessible(caller, member);

    /// <summary>调用方的声明类型是否严格派生自 <paramref name="typeIndex"/>（<c>base.M()</c> 的前提）。</summary>
    bool IsStrictSubclass(MethodKey caller, int typeIndex);

    /// <summary>
    /// 从调用方的声明类型写 <c>base.M()</c> 时解析到的正是 <paramref name="candidate"/>：从直接基类往上，
    /// 第一个声明了同名同槽方法的类型就是候选的声明类型（中间没有别的覆写）。
    /// </summary>
    bool IsNearestBaseImplementation(MethodKey caller, OutliningMember candidate);

    /// <summary>
    /// 触发成员的候选：成员声明类型（以及接收者静态类型到它的继承链）上从调用方可访问、
    /// 有代码指针的小方法，按 AggressiveInlining 优先、代码体积升序。<paramref name="receiver"/>
    /// 是触发访问的接收者表达式（静态成员为 null），用来定接收者的静态类型与泛型实参。
    /// </summary>
    IReadOnlyList<OutliningCandidate> Candidates(
        MethodKey caller,
        OutliningMember trigger,
        SemanticExpression? receiver);

    /// <summary>
    /// 有返回值的候选（给表达式级的写回 <see cref="Structuring.StructuredInlinedValueMethodPass"/>）：范围同 <see cref="Candidates"/>，
    /// 只要有返回值、不可覆写（可覆写的写回去绑定的可能是派生类的实现）的小方法。
    /// </summary>
    IReadOnlyList<OutliningCandidate> ReturningMethods(MethodKey caller, OutliningMember trigger, SemanticExpression? receiver) => [];

    /// <summary>
    /// 静态触发方法的转发包装候选：触发方法声明类型上从调用方可访问、有代码指针的小静态方法，有返回值。
    /// 只给体恰是一句 <c>return 触发方法(形参…)</c> 的包装用；同名重载不在这里排除，写回时按实参静态类型定。
    /// </summary>
    IReadOnlyList<OutliningCandidate> Forwarders(MethodKey caller, OutliningMember trigger) => [];

    /// <summary>
    /// 触发方法可能的公开包装：同一类型上的方法，或同程序集同命名空间里的静态方法（扩展方法 <c>WriteUInt(this NetworkWriter, uint)</c>），从调用方可访问、元数相同（实例方法的 this 算一个）、有代码指针的小方法。
    /// </summary>
    IReadOnlyList<OutliningCandidate> PublicWrappers(MethodKey caller, OutliningMember trigger) => [];

    /// <summary>
    /// 类型 <paramref name="type"/> 上从调用方可访问、有代码指针的实例构造函数：分配之后看不到构造调用（被内联了）时的候选。
    /// 同元数的构造重载并存时不给（写成 <c>new T(args)</c> 可能绑到另一个）。
    /// </summary>
    IReadOnlyList<OutliningCandidate> Constructors(MethodKey caller, TypeKey type) => [];

    /// <summary>
    /// 字段 <paramref name="field"/> 的声明类型上名字对得上的公开取值器（<c>_array</c> / <c>m_Array</c> → <c>get_Array</c>，类型相同）：
    /// 总被内联的取值器不在方法表里，没有体可比，访问不到的字段只能按名字写回。没有时为 null。
    /// </summary>
    MethodKey? NamedGetter(MethodKey caller, OutliningMember field, TypeKey owner) => null;

    /// <summary>类型是抽象类或接口（<c>new</c> 不出来）。</summary>
    bool IsAbstractType(TypeKey type) => false;

    /// <summary>
    /// 类型 <paramref name="type"/> 上从调用方可访问的实例构造函数的形参名（不要求有代码指针：总被内联的构造不在方法表里，<c>KeyValuePair&lt;K, V&gt;(key, value)</c>）。
    /// </summary>
    IReadOnlyList<ImmutableArray<string>> DeclaredConstructorParameters(MethodKey caller, TypeKey type) => [];

    /// <summary>类型 <paramref name="type"/> 的直接基类（metadata 的 parent，泛型基类落回定义）；没有或查不到返回 null。</summary>
    TypeKey? BaseType(TypeKey type) => null;

    /// <summary>
    /// 类型 <paramref name="type"/> 上从调用方可访问、有代码指针的小静态方法（有返回值，没有 ref 形参，不是泛型）：
    /// 纯值函数按被调方自己的体反内联（<see cref="Structuring.ValueFunctionTemplates"/>）时的候选。同名重载不在这里排除，
    /// 写回时实参的静态类型与模板的形参类型一样，按 C# 的重载决议落到的就是它。
    /// </summary>
    IReadOnlyList<OutliningCandidate> StaticFunctions(MethodKey caller, TypeKey type) => [];

    /// <summary>值类型 <paramref name="type"/> 上同样的小实例方法（<c>Matrix4x4.MultiplyPoint3x4</c>）：接收者只是又一个形参。不可覆写，也不会被派生类型藏起来。</summary>
    IReadOnlyList<OutliningCandidate> ValueMethods(MethodKey caller, TypeKey type) => [];

    /// <summary>
    /// O(1) 预过滤纯值函数模板候选（在昂贵的语义提升 <see cref="Body"/> 之前）：
    /// 按元数据返回类型（仅 <c>float</c>/<c>double</c> 或全同宽浮点字段值类型）与原生 AArch64 单基本块预判
    /// 快速排除注定被 <see cref="Structuring.ValueFunctionTemplates.Extract"/> 拒绝的方法。
    /// </summary>
    bool MayBeValueFunctionTemplate(OutliningCandidate candidate) => true;

    /// <summary>
    /// O(1) 元数据返回类型预检：在调用昂贵的语义提升 <see cref="Body"/> 之前，
    /// 排除声明返回类型明显不可能匹配目标值类型 <paramref name="expectedValueType"/> 的静态/实例候选方法
    /// （泛型参数 <c>VAR/MVAR</c> 与元数据缺失时保守放行）。
    /// </summary>
    bool MatchesMetadataReturnType(OutliningCandidate candidate, TypeKey expectedValueType) => true;

    /// <summary>
    /// O(1) 通用返回类型兼容性预检：根据元数据返回种类排除明显不兼容的候选
    /// （如期望 <c>Vector3</c>/<c>float</c>/<c>bool</c> 却去完整提升返回 <c>string</c>/<c>Quaternion</c> 的方法），
    /// 泛型形参、byref 返回与未知类型保守放行。
    /// </summary>
    bool IsMetadataReturnCompatible(OutliningCandidate candidate, TypeConstraint expectedType) => true;

    /// <summary>
    /// 类型 <paramref name="owner"/> 上无形参、返回 <paramref name="result"/>、机器码只有一条 <c>ret</c> 的实例方法（<c>ParticleSystem.main</c> 的体是 <c>return new MainModule(this)</c>，
    /// 单字段的值类型就在 x0 里，什么都不用做；同样的几个取值器折叠到同一个地址，只能按返回类型认）。不唯一或没有时为 null。
    /// </summary>
    OutliningCandidate? IdentityGetter(MethodKey caller, TypeKey owner, TypeKey result) => null;

    /// <summary>候选自己的函数体（同一会话惰性提升，按地址缓存；失败返回 null）。</summary>
    SemanticMethod? Body(OutliningCandidate candidate);

    /// <summary>方法成员自己的提升体（不要求从调用方可访问）：私有方法和公开方法的体完全相同时，调用方写的只能是公开的那个。拿不到时为 null。</summary>
    SemanticMethod? MemberBody(OutliningMember method) => null;

    /// <summary>候选结构化之后的体。带分支的返回值方法（<c>return a &amp;&amp; b;</c>）只有到这一层才是一个式子。拿不到时为 null。</summary>
    Structuring.StructuredStatement.Block? StructuredBody(OutliningCandidate candidate) => null;

    /// <summary>
    /// 调用目标若是纯读取器（体里只有读、没有写 / 调用 / 分配 / 抛出），返回它读到的字段；
    /// 否则 null。纯读取器的调用按“读”对待，不算有序副作用。
    /// </summary>
    ImmutableArray<OutliningMember>? PureReads(SemanticExpression.Call invocation);
}
