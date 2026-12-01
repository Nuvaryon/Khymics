using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 内联访问器折回前的两道闸，事实来自 metadata 与访问器自己的机器码：
///
/// 1. 直接写字段在当前类型里能否编译。能，就不折——源码在声明类型（及其嵌套类型、
///    可见 protected / internal 的地方）本来就写字段，折成访问器只会多出一次"调用"。
/// 2. 访问器本体是否恰好是一次 <c>return this.f</c>（setter：<c>this.f = value</c>）。
///    不是就不折：按名字词干 / 唯一同型字段配出来的方法可能在做别的计算
///    （混淆 SDK 结构体的 <c>GetDecrypted</c>），折过去就把一次字段读写成了别的语义。
/// </summary>
public interface IInlinedAccessorPolicy
{
    /// <summary>
    /// 在 <paramref name="context"/> 类型的方法体里写 <c>receiver.field</c> 能否编译（C# 可访问性）。
    /// 查不到事实时返回 <see langword="false"/>：照旧折回访问器。
    /// </summary>
    bool CanAccessFieldDirectly(FieldKey field, TypeKey context, TypeConstraint? receiverType);

    /// <summary>
    /// 访问器本体核验为单次实例字段读（<paramref name="setter"/> 时为单次写入形参）。
    /// 核验做不了（没有可提升的本体）时实现方自行决定；做了但对不上必须返回 <see langword="false"/>。
    /// </summary>
    bool IsTrivialAccessor(MethodKey accessor, FieldKey field, bool setter);

    /// <summary>
    /// 名字 / 唯一同型配不上（<c>GameTime =&gt; time</c>、<c>IsPurchaseInProgress =&gt; purchaseInProgress</c>）、
    /// 或配上的那个不是单次读写时，按本体在 <paramref name="field"/> 的声明类型上找：同静态性、
    /// 无参返回同型（setter：单参 void）、提升后恰好一次读这个字段（setter：一次把形参写进去）的访问器。
    /// 几个都是（<c>Rect.x</c> / <c>Rect.xMin</c> 都读 m_XMin）时语义都一样，按非虚、名字对得上、token 小取一个。
    /// 没有、或做不了本体核验时返回 <see langword="null"/>。
    /// </summary>
    MethodKey? FindTrivialAccessor(FieldKey field, bool isStatic, bool setter) => null;

    /// <summary>
    /// 实例字段在使用处写不出来、实例访问器也没有时：声明类型上唯一形参就是声明类型自己、本体恰好 <c>return p0.f</c> 的静态取值器
    /// （<c>public static implicit operator int(LayerMask mask) =&gt; mask.m_Mask</c>：trench 剥掉了 get_value，只剩转换运算符）。
    /// 几个都是时取 token 小的；没有、或做不了本体核验时返回 <see langword="null"/>。
    /// </summary>
    MethodKey? FindParameterGetter(FieldKey field) => null;

    /// <summary>
    /// 单字段结构体的唯一字段被写（写它就是写整颗值）时：声明类型上唯一形参是字段类型、返回这个结构体、本体原样返回形参的静态工厂
    /// （<c>implicit operator LayerMask(int intVal)</c>，机器码里是恒等）。没有、或做不了本体核验时返回 <see langword="null"/>。
    /// </summary>
    MethodKey? FindWrappingFactory(FieldKey field) => null;

    /// <summary>
    /// 在 <paramref name="context"/> 类型的方法体里调 <paramref name="callee"/> 能否编译（方法的访问位与声明类型各层的可见性）。
    /// 查不到事实时返回 <see langword="true"/>：照旧写调用。
    /// </summary>
    bool CanCallDirectly(MethodKey callee, TypeKey context, TypeConstraint? receiverType) => true;

    /// <summary>
    /// 调不到的 <paramref name="callee"/> 在源码里只能是经一个调得到的方法转来的——clang 把转发方法内联了
    /// （Mirror 的 <c>reader.ReadVector3()</c> 是 <c>=&gt; reader.ReadBlittable&lt;Vector3&gt;()</c>，ReadBlittable 是 internal；
    /// <c>Yodo1JSON.Serialize(o) =&gt; Serializer.Serialize(o)</c>，Serializer 是私有嵌套类）。按本体找：本体恰好一句把自己的形参
    /// 原样、各用一次转给 callee 的直接调用，非虚、非泛型，<paramref name="context"/> 里调得到；在 callee 的声明类型、它的各层外层、
    /// 以及同程序集里头一个形参就是 callee 声明类型的静态方法（扩展方法）里找。
    /// <paramref name="returnType"/> 是这次调用的返回类型，只用来先筛候选；callee 是虚方法时转发的那次调用要与 <paramref name="dispatch"/> 同样分派。
    /// 没有、或做不了本体核验时返回 <see langword="null"/>。
    /// </summary>
    InlinedForwarder? FindForwarder(MethodKey callee, bool calleeIsStatic, int arguments, TypeConstraint returnType, CallDispatch dispatch, TypeKey context) => null;

    /// <summary>
    /// 不可访问的私有/内部字段找不到「原样赋值」的平凡 setter 时，按本体查找形如
    /// <c>this.f = F(value); return;</c> 的纯变换单参 setter（例如 <c>Ray.set_direction</c> 写成
    /// <c>m_Direction = value.normalized;</c>）。不按名字猜语义，必须从该 setter 自身的提升体抽取模板并在调用点精确合一。
    /// </summary>
    ImmutableArray<InlinedTransformingSetter> FindTransformingSetters(FieldKey field, bool isStatic, TypeKey context) => [];

    /// <summary>
    /// 同一类型里同名、形参更少、在 <paramref name="context"/> 里调得到的非泛型重载，本体恰好一句把自己的形参原样按序转给 <paramref name="callee"/>、
    /// 后面补几个固定实参（常量、无参静态调用 / 静态字段：Unity 的 <c>SmoothDamp(c, t, ref v, smoothTime)</c> 补 <c>Mathf.Infinity, Time.deltaTime</c>）。
    /// 按形参由少到多排；做不了本体核验时为空。
    /// </summary>
    ImmutableArray<InlinedOverload> FindShortOverloads(MethodKey callee, bool calleeIsStatic, int arguments, TypeKey context) => [];
}

/// <summary>经本体核验的单字段纯变换 setter：<c>this.f = ValueTemplate(param0)</c>。</summary>
public sealed record InlinedTransformingSetter(MethodKey Method, SemanticExpression ValueTemplate, TypeConstraint ParameterType);

/// <summary>较短的重载、它补上的那几个固定尾部实参（被调方法里第 <c>形参数</c> 个起），以及它自己各形参的类型（查不到为 default）。</summary>
public sealed record InlinedOverload(MethodKey Method, int Parameters, ImmutableArray<SemanticExpression> Tail, ImmutableArray<TypeConstraint> ParameterTypes = default);

/// <summary>
/// 转发方法与它各形参的来处：<see cref="Sources"/> 第 j 项是转发方法第 j 个形参在被调方法那次调用里的位置
/// （-1 是被调方法的接收者，0 起是被调方法的实参）。实例转发方法的 this 就是被调方法的接收者。
/// </summary>
public sealed record InlinedForwarder(MethodKey Method, bool IsStatic, ImmutableArray<int> Sources);

/// <summary>
/// 内联访问器折叠的共同闸门。<see cref="InlinedGetterFolding"/> 与 <see cref="InlinedSetterFolding"/> 共用。
/// </summary>
public static class InlinedAccessorGate
{
    /// <param name="curated">
    /// 来自 <see cref="WellKnownBclMembers"/> 的 BCL 属性：本体不在本镜像的脚本表里，名单本身就是核验。
    /// </param>
    /// <param name="receiver">实例字段的接收者；静态字段为空。</param>
    public static bool ShouldResugar(
        FieldKey field,
        SemanticExpression? receiver,
        MethodKey accessor,
        MethodKey current,
        object? lookup,
        bool setter,
        bool curated)
    {
        // 声明类型自己（泛型定义相同即可）里，任何访问级别的字段都能直接写。
        if (TypeKey.SameDefinition(field.DeclaringType, current.DeclaringType))
        {
            return false;
        }

        if (lookup is not IInlinedAccessorPolicy policy)
        {
            return true;
        }

        if (policy.CanAccessFieldDirectly(field, current.DeclaringType, receiver?.Type))
        {
            return false;
        }

        return curated || policy.IsTrivialAccessor(accessor, field, setter);
    }

    /// <summary>
    /// 配对不出可用的访问器、字段在当前类型里又写不出来时（源码只能是经访问器读写的），
    /// 按本体找那个访问器（<see cref="IInlinedAccessorPolicy.FindTrivialAccessor"/>）。
    /// </summary>
    public static MethodKey? FindVerified(
        FieldKey field,
        SemanticExpression? receiver,
        MethodKey current,
        object? lookup,
        bool isStatic,
        bool setter)
    {
        if (TypeKey.SameDefinition(field.DeclaringType, current.DeclaringType)
            || lookup is not IInlinedAccessorPolicy policy
            || policy.CanAccessFieldDirectly(field, current.DeclaringType, receiver?.Type))
        {
            return null;
        }

        return policy.FindTrivialAccessor(field, isStatic, setter) is { } found
            && !CallsItself(found, current, receiver)
                ? found
                : null;
    }

    /// <summary>
    /// 字段在当前上下文不可直接写且无平凡 setter 时，查找同一类型上可访问的纯变换 setter 候选（由调用点合一右值模板）。
    /// </summary>
    public static ImmutableArray<InlinedTransformingSetter> FindTransformingSetters(
        FieldKey field,
        SemanticExpression? receiver,
        MethodKey current,
        object? lookup,
        bool isStatic)
    {
        if (TypeKey.SameDefinition(field.DeclaringType, current.DeclaringType)
            || lookup is not IInlinedAccessorPolicy policy
            || policy.CanAccessFieldDirectly(field, current.DeclaringType, receiver?.Type))
        {
            return [];
        }

        var candidates = policy.FindTransformingSetters(field, isStatic, current.DeclaringType);
        if (candidates.IsDefaultOrEmpty)
        {
            return [];
        }

        return [.. candidates.Where(candidate => !CallsItself(candidate.Method, current, receiver))];
    }

    /// <summary>
    /// 字段在这里写不出来时的另两种访问器（<see cref="FindVerified"/> 找不到实例访问器之后）：读 <c>x.f</c> 是静态的形参取值器 <c>M(x)</c>，
    /// 写单字段结构体唯一的字段是静态工厂 <c>x = M(v)</c>（LayerMask 的两个 op_Implicit）。M 在这里也调不到就不折：
    /// 换成另一处访问不到的成员不比字段好。
    /// </summary>
    public static MethodKey? FindParameterAccessor(
        FieldKey field,
        SemanticExpression? receiver,
        MethodKey current,
        object? lookup,
        bool factory)
    {
        if (TypeKey.SameDefinition(field.DeclaringType, current.DeclaringType)
            || lookup is not IInlinedAccessorPolicy policy
            || policy.CanAccessFieldDirectly(field, current.DeclaringType, receiver?.Type))
        {
            return null;
        }

        return (factory ? policy.FindWrappingFactory(field) : policy.FindParameterGetter(field)) is { } found
            && !InlinedAccessorBodies.SameMethod(found, current)
            && policy.CanCallDirectly(found, current.DeclaringType, receiverType: null)
                ? found
                : null;
    }

    /// <summary>
    /// 折回成的调用会不会就是当前方法自己：找到的访问器就是它（同一个方法），或同名而接收者是 this
    /// （当前方法改写 / 隐藏了基类的那个访问器，<c>this.X</c> 会递归）。只是同名、所属类型不同的不算：
    /// 包装属性 <c>public float width =&gt; _rect.width;</c> 里 Rect.get_width 内联后只剩 <c>_rect.m_Width</c>，正该折回。
    /// </summary>
    public static bool CallsItself(MethodKey accessor, MethodKey current, SemanticExpression? receiver) =>
        InlinedAccessorBodies.SameMethod(accessor, current)
        || string.Equals(accessor.Name, current.Name, StringComparison.Ordinal)
            && receiver is SemanticExpression.Parameter { Index: < 0 };
}

/// <summary>
/// 内联访问器折回的读在机器码里只是一次字段读：删掉没人要的那份、复用前一次的结果，
/// 都和对 <see cref="SemanticExpression.Field"/> 做同样的事同账（空接收者的 NRE 也同账）。
/// 不看方法名——<c>get_</c> 前缀说明不了一次真调用有没有副作用。
/// </summary>
public static class InlinedAccessorPurity
{
    public static bool IsPureLoad(SemanticExpression.Call call) =>
        call.InlinedAccessor == InlinedAccessorKind.Getter
        && call.Receiver is not null
        && call.Arguments.IsDefaultOrEmpty
        && call.StructureReturn is null;

    public static bool IsPureLoad(SemanticExpression expression) =>
        expression is SemanticExpression.Call call && IsPureLoad(call);

    /// <summary>
    /// 折回的静态访问器读（<c>Yodo1U3dRewardAd.GetInstance()</c> 读的是 <c>HelperHolder.Helper</c>）同样只是一次静态字段读：
    /// 没人要的那份和没人要的静态 <see cref="SemanticExpression.Field"/> 一样删（clang 把读挪进了 select 的两臂，折回之后两臂各剩一句
    /// <c>GetInstance();</c>，三目也合不回来）。没有接收者，所以不在 <see cref="IsPureLoad(SemanticExpression.Call)"/> 里——那边的用户拿接收者当读的根。
    /// </summary>
    public static bool IsPureStaticLoad(SemanticExpression.Call call) =>
        call.InlinedAccessor == InlinedAccessorKind.Getter && call.Receiver is null;
}

/// <summary>
/// 访问器本体的形状核验：提升后的语义 IR 只剩一句 <c>return this.f</c>
/// （setter：一句 <c>this.f = value</c> 加 <c>return</c>）。跳转、ABI 占位不算语句。
/// </summary>
public static class InlinedAccessorBodies
{
    public static bool IsTrivialGetter(SemanticMethod body, string fieldName)
    {
        ArgumentNullException.ThrowIfNull(body);
        if (body.IsStatic || string.IsNullOrEmpty(fieldName))
        {
            return false;
        }

        SemanticExpression? returned = null;
        foreach (var statement in Statements(body))
        {
            if (statement is SemanticStatement.Return { Value: { } value } && returned is null)
            {
                returned = value;
                continue;
            }

            return false;
        }

        return returned is not null
            && PeelConversions(returned) is var loaded
            && (IsThisField(loaded, fieldName) || IsUnnamedThisLoad(loaded));
    }

    public static bool IsTrivialSetter(SemanticMethod body, string fieldName)
    {
        ArgumentNullException.ThrowIfNull(body);
        if (body.IsStatic || string.IsNullOrEmpty(fieldName))
        {
            return false;
        }

        var stored = false;
        foreach (var statement in Statements(body))
        {
            switch (statement)
            {
                case SemanticStatement.Assign assign
                    when !stored
                        && IsThisField(assign.Target, fieldName)
                        && PeelConversions(assign.Value) is SemanticExpression.Parameter { Index: 0 }:
                    stored = true;
                    continue;
                case SemanticStatement.Return { Value: null }:
                // 链式 setter 写完返回自己（<c>config.enableUserPrivacyDialog(true)</c>：<c>_f = v; return this;</c>）。
                case SemanticStatement.Return { Value: SemanticExpression.Parameter { Index: < 0 } } when stored:
                    continue;
                default:
                    return false;
            }
        }

        return stored;
    }

    /// <summary>
    /// 本体恰好一句 <c>return this.f</c>（静态访问器：<c>return T.f</c>，T 由调用方核对）时读的那个字段，不是就 null。
    /// 与 <see cref="IsTrivialGetter"/> 不同，不认没名字的 <c>load(this, 常数)</c>：这里要靠本体自己说出是哪个字段。
    /// </summary>
    public static FieldKey? TrivialGetterField(SemanticMethod body)
    {
        ArgumentNullException.ThrowIfNull(body);
        SemanticExpression? returned = null;
        foreach (var statement in Statements(body))
        {
            if (statement is SemanticStatement.Return { Value: { } value } && returned is null)
            {
                returned = value;
                continue;
            }

            return null;
        }

        return returned is null ? null : OwnField(body, PeelConversions(returned));
    }

    /// <summary>静态本体恰好一句 <c>return p0.f</c>（窄转换不算计算）时读的那个字段，不是就 null。</summary>
    public static FieldKey? ParameterGetterField(SemanticMethod body)
    {
        ArgumentNullException.ThrowIfNull(body);
        return body.IsStatic
            && Statements(body).ToList() is [SemanticStatement.Return { Value: { } value }]
            && PeelConversions(value) is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var key }
            && PeelConversions(receiver) is SemanticExpression.Parameter { Index: 0 }
                ? key
                : null;
    }

    /// <summary>静态本体恰好一句原样返回自己的形参：单字段结构体的工厂（<c>W r; r.f = p0; return r;</c>）编出来就是恒等。</summary>
    public static bool ReturnsItsParameter(SemanticMethod body)
    {
        ArgumentNullException.ThrowIfNull(body);
        return body.IsStatic
            && Statements(body).ToList() is [SemanticStatement.Return { Value: { } value }]
            && PeelConversions(value) is SemanticExpression.Parameter { Index: 0 };
    }

    /// <summary>本体恰好一句 <c>this.f = value</c>（静态：<c>T.f = value</c>）加 <c>return</c> 时写的那个字段，不是就 null。</summary>
    public static FieldKey? TrivialSetterField(SemanticMethod body)
    {
        ArgumentNullException.ThrowIfNull(body);
        FieldKey? stored = null;
        foreach (var statement in Statements(body))
        {
            switch (statement)
            {
                case SemanticStatement.Assign assign
                    when stored is null
                        && OwnField(body, assign.Target) is { } field
                        && PeelConversions(assign.Value) is SemanticExpression.Parameter { Index: 0 }:
                    stored = field;
                    continue;
                case SemanticStatement.Return { Value: null }:
                case SemanticStatement.Return { Value: SemanticExpression.Parameter { Index: < 0 } } when stored is not null:
                    continue;
                default:
                    return null;
            }
        }

        return stored;
    }

    /// <summary>
    /// 从结构化后的 setter 本体（已跑完 <c>StructuredComponentwiseVectorPass</c> 等高阶还原，例如 <c>Ray.set_direction</c>
    /// 把内联的 <c>Vector3.Normalize</c> 折叠成 <c>this.m_Direction = value.normalized</c>）抽取纯变换模板。
    /// 仅接受纯直线 <see cref="Structuring.StructuredStatement.Semantic"/> 序列。
    /// </summary>
    public static SemanticExpression? TransformingSetterTemplate(Structuring.StructuredMethod body, string fieldName)
    {
        ArgumentNullException.ThrowIfNull(body);
        if (string.IsNullOrEmpty(fieldName) || body.Body is not Structuring.StructuredStatement.Block root)
        {
            return null;
        }

        var flat = new List<SemanticStatement>();
        foreach (var stmt in root.Statements)
        {
            if (stmt is not Structuring.StructuredStatement.Semantic { Statement: var inner })
            {
                return null;
            }

            if (inner is not SemanticStatement.Branch && !SemanticAbi.IsPlaceholderStatement(inner))
            {
                flat.Add(inner);
            }
        }

        return ExtractTransformingSetterTemplate(flat, body.IsStatic, fieldName);
    }

    /// <summary>
    /// 从单参 setter 提升体抽取纯变换模板 <c>this.f = F(param0)</c>：
    /// 允许前面存在无副作用、且被后续同字段写无条件覆盖的溢出写（例如 clang 跨 metadata_init 借 <c>this.m_Direction = value</c> 暂存后再写 <c>this.m_Direction = value.normalized</c>）。
    /// 模板必须严格只引用一次 <c>param0</c>、不含 <c>this</c> 或未绑定局部，且不能退化为裸 <c>param0</c>（那属于平凡 setter）。
    /// </summary>
    public static SemanticExpression? TransformingSetterTemplate(SemanticMethod body, string fieldName)
    {
        ArgumentNullException.ThrowIfNull(body);
        if (string.IsNullOrEmpty(fieldName))
        {
            return null;
        }

        return ExtractTransformingSetterTemplate(Statements(body), body.IsStatic, fieldName);
    }

    private static SemanticExpression? ExtractTransformingSetterTemplate(
        IEnumerable<SemanticStatement> statements,
        bool isStatic,
        string fieldName)
    {
        var locals = new Dictionary<int, SemanticExpression>();
        SemanticExpression? stored = null;
        foreach (var statement in statements)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                    when !locals.ContainsKey(local.Id):
                    locals[local.Id] = ExpandSetterExpression(value, locals, isStatic, fieldName, stored);
                    continue;
                case SemanticStatement.Assign { Target: var target, Value: var value }
                    when OwnField(isStatic, target) is { } written
                        && string.Equals(written.Name, fieldName, StringComparison.Ordinal):
                    // 前一次同字段写若是无副作用值（如跨初始化暂存的 param0），允许被当前写覆盖。
                    if (stored is not null && !IsPureOverwritableValue(stored))
                    {
                        return null;
                    }

                    stored = ExpandSetterExpression(value, locals, isStatic, fieldName, stored);
                    continue;
                case SemanticStatement.Return { Value: null }:
                case SemanticStatement.Return { Value: SemanticExpression.Parameter { Index: < 0 } } when stored is not null:
                    continue;
                default:
                    return null;
            }
        }

        if (stored is null || PeelConversions(stored) is SemanticExpression.Parameter { Index: 0 })
        {
            return null;
        }

        var paramUses = 0;
        foreach (var node in SemanticExpressionWalk.All(stored))
        {
            switch (node)
            {
                case SemanticExpression.Parameter { Index: 0 }:
                    paramUses++;
                    break;
                case SemanticExpression.Parameter:
                case SemanticExpression.Local:
                case SemanticExpression.Unknown:
                    return null;
                case SemanticExpression.RuntimeIntrinsic { Name: var name }
                    when name.StartsWith("load.", StringComparison.Ordinal) || name.StartsWith("store.", StringComparison.Ordinal):
                    return null;
            }
        }

        return paramUses == 1 ? stored : null;
    }

    private static FieldKey? OwnField(bool isStatic, SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: < 0 }, Key: var key }
                when !isStatic => key,
            SemanticExpression.Field { IsStatic: true, Receiver: null, Key: var key } when isStatic => key,
            _ => null
        };

    private static SemanticExpression ExpandSetterExpression(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> locals,
        bool isStatic,
        string fieldName,
        SemanticExpression? currentFieldValue)
    {
        return SemanticExpressionRewrite.Expression(expression, node =>
        {
            if (node is SemanticExpression.Local { Id: var id } && locals.TryGetValue(id, out var bound))
            {
                return bound;
            }

            if (currentFieldValue is not null
                && OwnField(isStatic, node) is { } read
                && string.Equals(read.Name, fieldName, StringComparison.Ordinal))
            {
                return currentFieldValue;
            }

            return node;
        });
    }

    private static bool IsPureOverwritableValue(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(node => node is SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Unary
            or SemanticExpression.Binary
            or SemanticExpression.Field);

    /// <summary>
    /// 把调用点字段赋值的右值 <paramref name="actual"/> 与 setter 模板 <paramref name="template"/> 做结构合一，
    /// 抽取绑定到 <c>Parameter(0)</c> 的原始实参 <paramref name="matchedArgument"/>。
    /// </summary>
    public static bool TryUnifyParameterTemplate(
        SemanticExpression template,
        SemanticExpression actual,
        out SemanticExpression matchedArgument)
    {
        SemanticExpression? captured = null;
        if (!Match(template, actual, ref captured) || captured is null)
        {
            matchedArgument = null!;
            return false;
        }

        matchedArgument = captured;
        return true;

        static bool Match(SemanticExpression pattern, SemanticExpression candidate, ref SemanticExpression? bound)
        {
            var p = PeelConversions(pattern);
            if (p is SemanticExpression.AddressOf pAddr)
            {
                p = PeelConversions(pAddr.Target);
            }

            var a = PeelConversions(candidate);
            if (a is SemanticExpression.AddressOf aAddr)
            {
                a = PeelConversions(aAddr.Target);
            }

            if (p is SemanticExpression.Parameter { Index: 0 })
            {
                if (bound is not null)
                {
                    return false;
                }

                bound = a;
                return true;
            }

            switch (p, a)
            {
                case (SemanticExpression.Call pCall, SemanticExpression.Call aCall):
                    if (pCall.Dispatch != aCall.Dispatch
                        || pCall.Arguments.Length != aCall.Arguments.Length
                        || (pCall.Receiver is null) != (aCall.Receiver is null)
                        || !SameCallTarget(pCall, aCall))
                    {
                        return false;
                    }

                    if (pCall.Receiver is not null && !Match(pCall.Receiver, aCall.Receiver!, ref bound))
                    {
                        return false;
                    }

                    for (var i = 0; i < pCall.Arguments.Length; i++)
                    {
                        if (!Match(pCall.Arguments[i], aCall.Arguments[i], ref bound))
                        {
                            return false;
                        }
                    }

                    return true;

                case (SemanticExpression.Binary pBin, SemanticExpression.Binary aBin):
                    return string.Equals(pBin.Operator, aBin.Operator, StringComparison.Ordinal)
                        && Match(pBin.Left, aBin.Left, ref bound)
                        && Match(pBin.Right, aBin.Right, ref bound);

                case (SemanticExpression.Unary pUn, SemanticExpression.Unary aUn):
                    return string.Equals(pUn.Operator, aUn.Operator, StringComparison.Ordinal)
                        && Match(pUn.Operand, aUn.Operand, ref bound);

                case (SemanticExpression.Field pField, SemanticExpression.Field aField):
                    if (pField.IsStatic != aField.IsStatic
                        || !FieldKey.SameDefinition(pField.Key, aField.Key)
                        || (pField.Receiver is null) != (aField.Receiver is null))
                    {
                        return false;
                    }

                    return pField.Receiver is null || Match(pField.Receiver, aField.Receiver!, ref bound);

                case (SemanticExpression.NewObject pNew, SemanticExpression.NewObject aNew):
                    if (!TypeKey.SameDefinition(pNew.ObjectType, aNew.ObjectType)
                        || pNew.Arguments.Length != aNew.Arguments.Length)
                    {
                        return false;
                    }

                    for (var i = 0; i < pNew.Arguments.Length; i++)
                    {
                        if (!Match(pNew.Arguments[i], aNew.Arguments[i], ref bound))
                        {
                            return false;
                        }
                    }

                    return true;

                case (SemanticExpression.RuntimeIntrinsic pIntr, SemanticExpression.RuntimeIntrinsic aIntr):
                    if (!string.Equals(pIntr.Name, aIntr.Name, StringComparison.Ordinal)
                        || pIntr.Arguments.Length != aIntr.Arguments.Length)
                    {
                        return false;
                    }

                    for (var i = 0; i < pIntr.Arguments.Length; i++)
                    {
                        if (!Match(pIntr.Arguments[i], aIntr.Arguments[i], ref bound))
                        {
                            return false;
                        }
                    }

                    return true;

                case (SemanticExpression.Constant pConst, SemanticExpression.Constant aConst):
                    return ConstantsEqual(pConst, aConst);

                default:
                    return false;
            }
        }

        static bool SameCallTarget(SemanticExpression.Call left, SemanticExpression.Call right) =>
            left.Method is { } lm && right.Method is { } rm
                ? SameMethod(lm, rm)
                : string.Equals(left.DisplayName, right.DisplayName, StringComparison.Ordinal);

        static bool ConstantsEqual(SemanticExpression.Constant left, SemanticExpression.Constant right)
        {
            if (Equals(left.Value, right.Value))
            {
                return true;
            }

            if (SemanticConstants.TryInt64(left, out var li) && SemanticConstants.TryInt64(right, out var ri))
            {
                return li == ri;
            }

            if (left.Value is float lf && right.Value is float rf)
            {
                return BitConverter.SingleToInt32Bits(lf) == BitConverter.SingleToInt32Bits(rf);
            }

            if (left.Value is double ld && right.Value is double rd)
            {
                return BitConverter.DoubleToInt64Bits(ld) == BitConverter.DoubleToInt64Bits(rd);
            }

            return false;
        }
    }

    /// <summary>
    /// 本体恰好一句把自己的形参原样转给 <paramref name="callee"/> 的调用（<c>return callee(…)</c>；void 时 <c>callee(…); return;</c>）时，
    /// 本体 <paramref name="parameters"/> 个形参各自在那次调用里的位置（见 <see cref="InlinedForwarder.Sources"/>）。
    /// 接收者与实参只能是形参（窄转换不算计算），每个形参恰好用一次；实例本体的 this 要正是 callee 的接收者
    /// （callee 是静态的就没处安放 this，不认）。<paramref name="dispatch"/> 非空时那次调用要这样分派（虚方法），为空时怎么分派都行（非虚方法几样一个意思）。
    /// 不是就 null。
    /// </summary>
    public static ImmutableArray<int>? ForwardedSources(SemanticMethod body, MethodKey callee, bool calleeIsStatic, int parameters, CallDispatch? dispatch = null)
    {
        ArgumentNullException.ThrowIfNull(body);
        SemanticExpression.Call? forwarded = null;
        foreach (var statement in Statements(body))
        {
            switch (statement)
            {
                case SemanticStatement.Return { Value: SemanticExpression.Call call } when forwarded is null:
                    forwarded = call;
                    continue;
                case SemanticStatement.Expression { Value: SemanticExpression.Call call } when forwarded is null:
                    forwarded = call;
                    continue;
                case SemanticStatement.Return { Value: null }:
                    continue;
                default:
                    return null;
            }
        }

        if (forwarded is not { Method: { } target, StructureReturn: null }
            || dispatch is { } required && forwarded.Dispatch != required
            || !SameMethod(target, callee)
            || forwarded.Receiver is null != calleeIsStatic
            || !body.IsStatic && forwarded.Receiver is not SemanticExpression.Parameter { Index: < 0 })
        {
            return null;
        }

        var sources = Enumerable.Repeat(int.MinValue, parameters).ToArray();
        bool Claim(SemanticExpression value, int position)
        {
            if (PeelConversions(value) is not SemanticExpression.Parameter parameter)
            {
                return false;
            }

            if (parameter.Index < 0)
            {
                return position < 0;
            }

            if (parameter.Index >= parameters || sources[parameter.Index] != int.MinValue)
            {
                return false;
            }

            sources[parameter.Index] = position;
            return true;
        }

        if (forwarded.Receiver is { } receiver && !Claim(receiver, -1))
        {
            return null;
        }

        for (var index = 0; index < forwarded.Arguments.Length; index++)
        {
            if (!Claim(forwarded.Arguments[index], index))
            {
                return null;
            }
        }

        return sources.All(source => source != int.MinValue) ? [.. sources] : null;
    }

    /// <summary>
    /// 本体恰好一句转给 <paramref name="callee"/> 的调用（<c>return callee(…)</c>；void 时 <c>callee(…); return;</c>），头 <paramref name="parameters"/> 个实参
    /// 正是自己的形参、按序原样（实例本体的接收者是 this），其余实参都是固定值时，那几个固定值；不是就 null。
    /// 固定值：常量、无参静态调用、静态字段、实参都是固定值的分配（<c>new AudioClipSettings()</c>）。调用之前可以先把固定值放进局部
    /// （Unity 的 <c>float deltaTime = Time.deltaTime; return SmoothDamp(…, Mathf.Infinity, deltaTime);</c>），每个局部在尾部恰好读一次；
    /// 有副作用的那几个（调用、分配）求值次序要和实参次序一样。
    /// </summary>
    public static ImmutableArray<SemanticExpression>? OverloadTail(SemanticMethod body, MethodKey callee, bool calleeIsStatic, int parameters)
    {
        ArgumentNullException.ThrowIfNull(body);
        SemanticExpression.Call? forwarded = null;
        var held = new Dictionary<int, (SemanticExpression Value, int Order)>();
        foreach (var statement in Statements(body))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                    when forwarded is null && IsFixedValue(value) && held.TryAdd(local.Id, (value, held.Count)):
                    continue;
                case SemanticStatement.Return { Value: SemanticExpression.Call call } when forwarded is null:
                    forwarded = call;
                    continue;
                case SemanticStatement.Expression { Value: SemanticExpression.Call call } when forwarded is null:
                    forwarded = call;
                    continue;
                case SemanticStatement.Return { Value: null }:
                    continue;
                default:
                    return null;
            }
        }

        if (forwarded is not { Method: { } target, StructureReturn: null }
            || !SameMethod(target, callee)
            || forwarded.Receiver is null != calleeIsStatic
            || !calleeIsStatic && forwarded.Receiver is not SemanticExpression.Parameter { Index: < 0 }
            || forwarded.Arguments.Length <= parameters)
        {
            return null;
        }

        for (var index = 0; index < parameters; index++)
        {
            if (PeelConversions(forwarded.Arguments[index]) is not SemanticExpression.Parameter { Index: var source } || source != index)
            {
                return null;
            }
        }

        var tail = ImmutableArray.CreateBuilder<SemanticExpression>();
        var effected = -1;
        foreach (var argument in forwarded.Arguments[parameters..])
        {
            var value = argument;
            if (PeelConversions(argument) is SemanticExpression.Local { Id: var id } && held.Remove(id, out var known))
            {
                if (known.Value is SemanticExpression.Call or SemanticExpression.NewObject)
                {
                    if (known.Order < effected)
                    {
                        return null;
                    }

                    effected = known.Order;
                }

                value = known.Value;
            }

            if (!IsFixedValue(value))
            {
                return null;
            }

            tail.Add(value);
        }

        return held.Count == 0 ? tail.ToImmutable() : null;
    }

    /// <summary>不依赖任何形参与局部的值：常量、无参静态调用、静态字段、实参都是固定值的分配。</summary>
    private static bool IsFixedValue(SemanticExpression value) =>
        PeelConversions(value) switch
        {
            SemanticExpression.Constant or SemanticExpression.Call { Receiver: null, Arguments.IsEmpty: true } or SemanticExpression.Field { IsStatic: true } => true,
            SemanticExpression.NewObject allocation => allocation.Arguments.All(IsFixedValue),
            _ => false
        };

    /// <summary>
    /// 同一个方法（同一实例化）：两边都有 token 时按 token、名字与程序集认（嵌套类型的键各处拼法不一），否则按名字与类型定义；泛型实参逐个相同。
    /// </summary>
    internal static bool SameMethod(MethodKey left, MethodKey right) =>
        string.Equals(left.Name, right.Name, StringComparison.Ordinal)
        && (left.Token is { } first && right.Token is { } second
            ? first == second && SameAssembly(left.DeclaringType.Assembly, right.DeclaringType.Assembly)
            : TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType))
        && left.Arguments.AsSpan().SequenceEqual(right.Arguments.AsSpan());

    private static bool SameAssembly(string? left, string? right) =>
        string.IsNullOrEmpty(left)
        || string.IsNullOrEmpty(right)
        || string.Equals(StripDll(left), StripDll(right), StringComparison.OrdinalIgnoreCase);

    private static string StripDll(string name) =>
        name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? name[..^4] : name;

    /// <summary>
    /// 实例本体读写的 <c>this.f</c>；静态本体读写的 <c>T.f</c>——T 不必是本体自己的类型（外层类型转出私有嵌套类的字段），
    /// 是不是要找的那个字段由调用方按声明类型核对。
    /// </summary>
    private static FieldKey? OwnField(SemanticMethod body, SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: < 0 }, Key: var key }
                when !body.IsStatic => key,
            SemanticExpression.Field { IsStatic: true, Receiver: null, Key: var key } when body.IsStatic => key,
            _ => null
        };

    private static IEnumerable<SemanticStatement> Statements(SemanticMethod body)
    {
        var reachable = SemanticReachability.StatementReachable(body);
        var statements = body.Blocks
            .Where(block => reachable.Contains(block.Id))
            .SelectMany(block => block.Statements)
            .Where(statement => statement is not SemanticStatement.Branch
                && !SemanticAbi.IsPlaceholderStatement(statement))
            .ToList();
        var unread = WriteOnlyValueLocals(statements);
        return unread.Count == 0
            ? statements
            : statements.Where(statement => !IsWriteOnlyFieldStore(statement, unread));
    }

    /// <summary>
    /// 只写不读的值类型局部：sret 槽上重叠写剩下的那几个字段（<c>t.speedUp = this.m_Settings.speedUp</c>），
    /// 返回的却已经是整颗字段。这些写观察不到，不算语句。
    /// </summary>
    private static HashSet<int> WriteOnlyValueLocals(List<SemanticStatement> statements)
    {
        var written = new HashSet<int>();
        var read = new HashSet<int>();
        foreach (var statement in statements)
        {
            var reads = SemanticExpressionWalk.All(statement);
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field target } assign
                && FieldRoot(target) is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } root)
            {
                written.Add(root.Id);
                reads = SemanticExpressionWalk.All(assign.Value);
            }

            foreach (var item in reads)
            {
                if (item is SemanticExpression.Local local)
                {
                    read.Add(local.Id);
                }
            }
        }

        written.ExceptWith(read);
        return written;
    }

    private static bool IsWriteOnlyFieldStore(SemanticStatement statement, HashSet<int> unread) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var value }
        && FieldRoot(target) is SemanticExpression.Local root
        && unread.Contains(root.Id)
        && SemanticExpressionWalk.All(value).All(item => item is SemanticExpression.Field
            or SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant);

    private static SemanticExpression FieldRoot(SemanticExpression.Field field)
    {
        SemanticExpression current = field;
        while (current is SemanticExpression.Field { Receiver: { } receiver })
        {
            current = receiver;
        }

        return current;
    }

    /// <summary>降层把隐式 <c>this</c> 记成下标 -1 的形参，用户形参从 0 起。</summary>
    private static bool IsThisField(SemanticExpression expression, string fieldName) =>
        expression is SemanticExpression.Field
        {
            IsStatic: false,
            Receiver: SemanticExpression.Parameter { Index: < 0 }
        } field
        && string.Equals(field.Key.Name, fieldName, StringComparison.Ordinal);

    /// <summary>
    /// 共享泛型的本体（提升的是脚本表里随便哪一个实例）常认不出字段名，只剩
    /// <c>load(this, 常数)</c>：仍是一次对 <c>this</c> 的读、没有别的计算。名字配对那一步已经定了字段。
    /// </summary>
    private static bool IsUnnamedThisLoad(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments: [SemanticExpression.Parameter { Index: < 0 }, SemanticExpression.Constant]
        };

    /// <summary>窄字段读进 W / S 寄存器时的宽度转换不算第二次计算。</summary>
    internal static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            switch (expression)
            {
                case SemanticExpression.Unary { Operator: "cast" or "truncate" } unary:
                    expression = unary.Operand;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "abi.return_cast",
                    Arguments: [var converted]
                }:
                    expression = converted;
                    continue;
            }

            break;
        }

        return expression;
    }
}
