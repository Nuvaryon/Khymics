using System.Globalization;
using Khymics.Decompiler.Binary;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Benchmarking;

/// <summary>
/// <c>bl PLT</c> 按 ELF 导入符号收成 <c>Mathf</c>/<c>MathF</c>/<c>Math</c>。
///
/// IL2CPP 把 <c>Mathf.Log10</c> 编成对 <c>log10f</c> 的直接调用；包装方法本身还带着
/// cctor 检查，<see cref="ScriptBranchThunks"/> 认的「入口第一条就是 <c>b PLT</c>」
/// 对不上。这是 ELF + libm + AAPCS64（浮点从 v0 起）的约定。
/// </summary>
public sealed class ElfPltMathCallResolver(
    IReadOnlyDictionary<ulong, string> pltSymbols,
    ICallTargetResolver fallback,
    TypeKey? unityMathf = null,
    TargetAbiSpec? abiSpec = null,
    string coreLibAssembly = "mscorlib.dll",
    IBinaryImage? image = null) : ICallTargetResolver
{
    private readonly IReadOnlyDictionary<ulong, string> _pltSymbols =
        pltSymbols ?? throw new ArgumentNullException(nameof(pltSymbols));
    private readonly ICallTargetResolver _fallback =
        fallback ?? throw new ArgumentNullException(nameof(fallback));
    private readonly TargetAbiSpec _abiSpec = abiSpec ?? TargetAbiSpec.Aapcs64;
    private readonly string _coreLibAssembly = string.IsNullOrWhiteSpace(coreLibAssembly) ? "mscorlib.dll" : coreLibAssembly;
    private readonly IBinaryImage? _image = image;

    public ProvenFact<CallTargetBinding>? ResolveCall(
        SsaMethod method,
        SsaOperation operation)
    {
        if (operation.Attributes?.TryGetValue("target", out var text) == true
            && TryAddress(text, out var address))
        {
            if (!_pltSymbols.TryGetValue(address, out var symbol) && _image is not null)
            {
                var peeled = VeneerResolver.ResolveTarget(_image, address);
                if (peeled != address)
                {
                    _pltSymbols.TryGetValue(peeled, out symbol);
                }
            }

            if (symbol is not null
                && LibmMathBindings.TryBind(symbol, unityMathf, operation.Evidence, out var binding, _coreLibAssembly, _abiSpec))
            {
                var proof = new EvidenceSet(
                [
                    new EvidenceRef(
                        EvidenceSourceKind.Derived,
                        EvidenceConfidence.Fact,
                        "elf.plt-libm",
                        $"PLT 导入 {symbol} 对应 {binding.DisplayName}",
                        AddressStart: address,
                        AddressEnd: address)
                ]);
                return new ProvenFact<CallTargetBinding>(
                    binding,
                    EvidenceConfidence.Fact,
                    operation.Evidence.Union(proof));
            }
        }

        return _fallback.ResolveCall(method, operation);
    }

    private static bool TryAddress(string value, out ulong address)
    {
        var text = value.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? value[2..]
            : value;
        return ulong.TryParse(
            text,
            NumberStyles.AllowHexSpecifier,
            CultureInfo.InvariantCulture,
            out address);
    }
}
