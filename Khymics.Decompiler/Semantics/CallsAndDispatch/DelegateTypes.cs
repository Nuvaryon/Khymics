using Khymics.Decompiler.Model;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>委托类型的元数据事实（ECMA-335 II.14.6：委托派生自 System.MulticastDelegate，调用签名就是它的 <c>Invoke</c> 方法）。</summary>
public interface IDelegateTypeLookup
{
    /// <summary>是不是委托类型；元数据里查不到这个类型时为 null。</summary>
    bool? IsDelegate(TypeKey type);

    /// <summary><c>Invoke</c> 的形参个数；不是委托或查不到时为 null。</summary>
    int? InvokeParameterCount(TypeKey type);
}

/// <summary>仅为取得可信元数据及编译布局的运行时委托提供 ABI 事实。</summary>
internal interface IRuntimeDelegateLookup : IDelegateTypeLookup
{
    bool IsRuntimeDelegateMethod(MethodKey method);
    string? MethodInfoMember(long offset, int bytes);
    EvidenceRef? DelegateForwarder(ulong target, RuntimeOperation operation) => null;
}

internal static class DelegateAsyncCall
{
    // 已由调用方核验 Runtime 委托和整段参数准备/取回协议，这里只解析本调用点，不把猜测传播到全镜像。
    public static SemanticExpression.RuntimeIntrinsic Resolve(
        SemanticExpression.RuntimeIntrinsic call, IRuntimeDelegateLookup runtime, RuntimeOperation operation, MethodKey method)
    {
        if (call.Arguments.Length != HelperWrapperBinder.CanonicalArity(operation))
        {
            return call;
        }
        if (call.Operation == operation)
        {
            return call.Name == "call.unknown" ? call with { Name = operation.IntrinsicName() } : call;
        }
        if (call is not { Name: "call.unknown", Operation: null, DirectCallSite: { } site }
            || call.Evidence.Items.Where(item => item is { RuleId: "call.target", SourceKind: EvidenceSourceKind.Instruction,
                Confidence: EvidenceConfidence.Fact }).ToArray() is not [{ AddressStart: { } target }] || target != site.Target
            || runtime.DelegateForwarder(site.Target, operation) is not { } proof)
        {
            return call;
        }
        return call with
        {
            Operation = operation,
            Name = operation.IntrinsicName(),
            Evidence = call.Evidence.Add(proof with { MetadataToken = method.Token })
        };
    }
}

/// <summary>
/// 判断委托类型的唯一入口。以前按名字：一张 BCL / Unity / DOTween 委托名单加「名字以 Callback / Delegate 结尾」，
/// game_9 的元数据里 339 处委托声明漏掉 53 种（MatchEvaluator、PropertyChangedEventHandler、NotifyCollectionChangedEventHandler…），
/// 又把 Gen2GcCallback、QueueUserWorkItemCallback、IDeserializationCallback（接口）、SafeDelegate 当成委托；UnityEvent 是普通类也在名单里。
/// 现在问元数据：调用方给了查表接口就用它（发射端的 ParameterDefaults），否则用流水线分析这个方法时设好的线程上下文（<see cref="Enter"/>）。
/// 两者都答不上（单元测试的桩、元数据之外的类型）时只认框架里定义死的委托（带命名空间），不按名字后缀猜。
/// </summary>
public static class DelegateTypes
{
    private static readonly AsyncLocal<IDelegateTypeLookup?> s_current = new();

    public static IDelegateTypeLookup? Enter(IDelegateTypeLookup? lookup)
    {
        var previous = s_current.Value;
        s_current.Value = lookup;
        return previous;
    }

    public static void Leave(IDelegateTypeLookup? previous) => s_current.Value = previous;

    public static bool IsDelegate(TypeKey type, IDelegateTypeLookup? facts = null) =>
        (facts ?? s_current.Value)?.IsDelegate(type) ?? FrameworkInvokeParameterCount(type) is not null;

    public static int? InvokeParameterCount(TypeKey type, IDelegateTypeLookup? facts = null) =>
        (facts ?? s_current.Value)?.IsDelegate(type) is { } known
            ? known ? (facts ?? s_current.Value)!.InvokeParameterCount(type) : null
            : FrameworkInvokeParameterCount(type);

    /// <summary>
    /// 框架里定义死的委托（命名空间 + 名字 + 元数）的 <c>Invoke</c> 形参个数：System.Action / Func / Predicate / Comparison / Converter / EventHandler /
    /// AsyncCallback、System.Threading 的几个、UnityEngine.Events.UnityAction、DOTween 的 TweenCallback / DOGetter / DOSetter。不是这些为 null。
    /// </summary>
    private static int? FrameworkInvokeParameterCount(TypeKey type)
    {
        var tick = type.Name.IndexOf('`', StringComparison.Ordinal);
        var name = tick < 0 ? type.Name : type.Name[..tick];
        var arity = !type.GenericArguments.IsDefaultOrEmpty
            ? type.GenericArguments.Length
            : tick >= 0 && int.TryParse(type.Name[(tick + 1)..], out var declared) ? declared : 0;
        return (type.Namespace, name) switch
        {
            ("System", "Action") or ("UnityEngine.Events", "UnityAction") => arity,
            ("System", "Func") when arity >= 1 => arity - 1,
            ("System", "Predicate") or ("System", "Converter") or ("System", "AsyncCallback") => 1,
            ("System", "Comparison") or ("System", "EventHandler") => 2,
            ("System.Threading", "ThreadStart") => 0,
            ("System.Threading", "ParameterizedThreadStart" or "WaitCallback" or "TimerCallback" or "SendOrPostCallback") => 1,
            ("DG.Tweening", "TweenCallback") => arity,
            ("DG.Tweening.Core", "DOGetter") => 0,
            ("DG.Tweening.Core", "DOSetter") => 1,
            _ => null
        };
    }
}
