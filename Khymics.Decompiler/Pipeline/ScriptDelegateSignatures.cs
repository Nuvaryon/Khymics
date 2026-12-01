using System.Collections.Immutable;
using Khymics.Decompiler.Benchmarking;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 从 script.json 的 C++ 签名取委托 <c>Invoke</c> 的形参类型。
///
/// 委托的 <c>Invoke</c>/<c>BeginInvoke</c>/<c>EndInvoke</c> 是 runtime-implemented：调用走
/// il2cpp 生成的 C++ 代码，不经过反射，所以 metadata 的形参表里没有它们的条目（实测
/// <c>parameterCount</c> 为 0，从 Unity 2020 到 6000 都如此）。但 il2cpp 生成的函数签名本身
/// 带着完整形参，dump 出来就在 script.json 里：
///
/// <code>void AdsSystem_AdsCallBack__Invoke (AdsSystem_AdsCallBack_o* __this, bool result,
/// const MethodInfo* method)</code>
///
/// 解析复用 <see cref="ScriptSignatureTypeModel.TryParse"/>——<c>__this</c> 和尾部的
/// <c>MethodInfo*</c> 它已经剥掉了。
///
/// 名字这边要绕一下：script.json 写的是外层限定名（<c>AdsSystem.AdsCallBack$$Invoke</c>），
/// 而语义层拿到的委托 <see cref="TypeKey"/> 只有嵌套类型自己的名字。所以按简单名认，同名的
/// 撞上多个就当认不出——宁可不填，也不能填错一个委托的签名。
///
/// 上面说 metadata 里没有 <c>Invoke</c> 的形参，实测不对：trench（6000.0）的
/// <c>InitializeDelegate.Invoke(bool success, Yodo1U3dAdError error)</c>、game_3（2022.3）的
/// <c>AdsCallBack.Invoke(bool result)</c> 在 metadata 里形参、返回类型都齐。转储没有 C++ 签名（只有方法表的 script.json）
/// 或撞名认不出时，按 metadata 的 <c>Invoke</c> 定义取（<paramref name="metadata"/>，泛型委托已代换实参）；
/// 返回类型只从那里取——自定义委托返回 float / Vector3 时，返回值在 v0–v3 上，类型不填就接不回来。
/// </summary>
internal sealed class ScriptDelegateSignatures : IDelegateSignatureLookup
{
    private readonly Dictionary<string, ImmutableArray<TypeConstraint>?> _cache =
        new(StringComparer.Ordinal);
    private readonly Dictionary<TypeKey, (ImmutableArray<TypeConstraint> Parameters, TypeConstraint? Return)?> _metadataCache = [];
    private readonly ILookup<string, ScriptMethodRecord> _invokes;
    private readonly Func<TypeKey, (ImmutableArray<TypeConstraint> Parameters, TypeConstraint? Return)?>? _metadata;

    public ScriptDelegateSignatures(
        IEnumerable<ScriptMethodRecord> methods,
        Func<TypeKey, (ImmutableArray<TypeConstraint> Parameters, TypeConstraint? Return)?>? metadata = null)
    {
        ArgumentNullException.ThrowIfNull(methods);
        _invokes = methods
            .Where(method => SimpleOwner(method.Name) is not null)
            .ToLookup(method => SimpleOwner(method.Name)!, StringComparer.Ordinal);
        _metadata = metadata;
    }

    public ImmutableArray<TypeConstraint> InvokeParameterTypes(TypeKey delegateType) => Parameters(delegateType) ?? [];

    public TypeConstraint? InvokeReturnType(TypeKey delegateType) => Metadata(delegateType)?.Return;

    public int? InvokeArity(TypeKey delegateType) => Parameters(delegateType)?.Length;

    /// <summary>
    /// metadata 的定义说得全时用它：C++ 名字里按值传的结构体（<c>UnityEngine_Vector3_o</c>）解出来是 Unknown，形参类型不全就绑不了寄存器，
    /// <c>(Vector3, int)</c> 退回按位置排成 <c>(x1, v0)</c>。泛型委托和只有 C++ 签名说得出形参的才看 script.json。
    /// </summary>
    private ImmutableArray<TypeConstraint>? Parameters(TypeKey delegateType)
    {
        if (!_cache.TryGetValue(delegateType.Name, out var resolved))
        {
            resolved = Resolve(delegateType.Name);
            _cache[delegateType.Name] = resolved;
        }

        return Metadata(delegateType)?.Parameters is { } declared && (declared.Length > 0 || resolved is null) ? declared : resolved;
    }

    private (ImmutableArray<TypeConstraint> Parameters, TypeConstraint? Return)? Metadata(TypeKey delegateType)
    {
        if (_metadata is null)
        {
            return null;
        }

        if (!_metadataCache.TryGetValue(delegateType, out var signature))
        {
            signature = _metadata(delegateType);
            _metadataCache[delegateType] = signature;
        }

        return signature;
    }

    private ImmutableArray<TypeConstraint>? Resolve(string name)
    {
        var candidates = _invokes[name].ToArray();
        if (candidates.Length != 1
            || !ScriptSignatureTypeModel.TryParse(candidates[0], Evidence(), out var signature))
        {
            return null;
        }

        return [.. signature.Parameters.Select(parameter => parameter.Type)];
    }

    /// <summary>
    /// <c>外层.委托名$$Invoke</c> 里那个委托名。不是 <c>Invoke</c> 就返回
    /// <see langword="null"/>。
    /// </summary>
    private static string? SimpleOwner(string name)
    {
        const string separator = "$$";
        var at = name.LastIndexOf(separator, StringComparison.Ordinal);
        if (at <= 0
            || !string.Equals(
                name[(at + separator.Length)..],
                "Invoke",
                StringComparison.Ordinal))
        {
            return null;
        }

        var owner = name[..at];
        var dot = owner.LastIndexOf('.');
        return dot >= 0 ? owner[(dot + 1)..] : owner;
    }

    private static EvidenceSet Evidence() =>
        new([
            new EvidenceRef(
                EvidenceSourceKind.Metadata,
                EvidenceConfidence.Fact,
                "script.delegate",
                "script.json 里 Invoke 的 C++ 签名")
        ]);
}
