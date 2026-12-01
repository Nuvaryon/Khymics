using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Pipeline;

/// <summary>
/// 用 <c>.plt</c> 桩地址到导入符号名的映射回答调用名查询。
/// 表由 <see cref="Binary.ElfPltSymbols"/> 从 <c>.rela.plt</c> 建好，这里只做查表。
/// </summary>
internal sealed class PltImportedSymbolResolver(IReadOnlyDictionary<ulong, string> symbols)
    : IImportedSymbolResolver
{
    private readonly IReadOnlyDictionary<ulong, string> _symbols =
        symbols ?? throw new ArgumentNullException(nameof(symbols));

    public bool TryGetName(ulong address, out string name) =>
        _symbols.TryGetValue(address, out name!);
}
