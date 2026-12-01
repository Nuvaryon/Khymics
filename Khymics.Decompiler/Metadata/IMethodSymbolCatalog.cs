using System.Collections.Immutable;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Metadata;

/// <summary>
/// 与来源无关的规范方法符号目录契约（统一独立 <c>global-metadata.dat</c> 模式与兼容 <c>script.json</c> 模式），
/// 消除核心管线对 <c>Benchmarking/Script*</c> 的耦合与 <c>GenericArity</c> 分叉。
/// </summary>
public readonly record struct MethodSymbolEntry(
    ulong Address,
    MethodKey Method,
    string ImageName,
    int GenericArity,
    int? MethodDefinitionIndex = null,
    ImmutableArray<int> ClassArguments = default,
    ImmutableArray<int> MethodArguments = default);

public interface IMethodSymbolCatalog
{
    IReadOnlyList<MethodSymbolEntry> FindByAddress(ulong address);

    MethodSymbolEntry? FindByImageAndToken(string imageName, uint token);

    /// <summary>从权威元数据查询方法的真实泛型元数（独立模式与 script.json 模式完全一致）。</summary>
    int ResolveGenericArity(MethodKey method);
}

/// <summary>基于 <see cref="FactDb"/> 与原生地址映射实现的权威方法符号目录。</summary>
public sealed class FactDbMethodSymbolCatalog : IMethodSymbolCatalog
{
    private readonly FactDb _facts;
    private readonly Dictionary<ulong, List<MethodSymbolEntry>> _byAddress = [];
    private readonly Dictionary<(string Image, uint Token), MethodSymbolEntry> _byImageToken = [];

    public FactDbMethodSymbolCatalog(FactDb facts, IEnumerable<MethodSymbolEntry>? entries = null)
    {
        ArgumentNullException.ThrowIfNull(facts);
        _facts = facts;
        if (entries is null)
        {
            return;
        }

        foreach (var entry in entries)
        {
            if (entry.Address != 0)
            {
                if (!_byAddress.TryGetValue(entry.Address, out var list))
                {
                    _byAddress[entry.Address] = list = [];
                }

                list.Add(entry);
            }

            if (entry.Method.Token is { } token)
            {
                _byImageToken.TryAdd((NormalizeImage(entry.ImageName), token), entry);
            }
        }
    }

    public IReadOnlyList<MethodSymbolEntry> FindByAddress(ulong address) =>
        _byAddress.TryGetValue(address, out var list) ? list : [];

    public MethodSymbolEntry? FindByImageAndToken(string imageName, uint token) =>
        _byImageToken.TryGetValue((NormalizeImage(imageName), token), out var entry) ? entry : null;

    public int ResolveGenericArity(MethodKey method)
    {
        if (method.GenericArity > 0)
        {
            return method.GenericArity;
        }

        foreach (var definition in _facts.FindMethods(method.Token, method.Name))
        {
            if (definition.Value.GenericArity > 0)
            {
                return definition.Value.GenericArity;
            }
        }

        return 0;
    }

    private static string NormalizeImage(string image) =>
        image.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? image[..^4] : image;
}
