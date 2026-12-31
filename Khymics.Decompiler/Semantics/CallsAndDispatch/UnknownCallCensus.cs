using System.Collections.Concurrent;
using System.Globalization;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 全镜像范围内没认出名字的直接调用目标的普查。stripped 的 libil2cpp.so 里 <c>il2cpp_codegen_*</c> 一类 helper
/// 没有符号，每个方法各自猜形状认不完；但同一个目标地址会被成百上千个调用点调到——按地址汇总调用点的
/// 证据，一个地址定一次名，整个镜像生效。
///
/// 降层时记录未知目标，方法体定稿后按语法节点归因。最终产物经类型壳和编译修复后单独复核。
/// </summary>
public sealed class UnknownCallCensus
{
    public sealed class Entry
    {
        private int _sites;
        private int _residual;
        private int _resultUsed;
        private readonly ConcurrentDictionary<string, byte> _callers = new(StringComparer.Ordinal);
        private readonly ConcurrentDictionary<string, byte> _residualCallers = new(StringComparer.Ordinal);
        private readonly ConcurrentDictionary<int, int> _arities = new();

        public int Sites => _sites;

        public int Residual => _residual;

        public int ResultUsed => _resultUsed;

        public IReadOnlyCollection<string> Callers => _callers.Keys.ToArray();

        public IReadOnlyCollection<string> ResidualCallers => _residualCallers.Keys.ToArray();

        public IReadOnlyDictionary<int, int> Arities => _arities;

        internal void Record(string caller, int arity, bool resultUsed)
        {
            Interlocked.Increment(ref _sites);
            if (resultUsed)
            {
                Interlocked.Increment(ref _resultUsed);
            }

            _callers.TryAdd(caller, 0);
            _arities.AddOrUpdate(arity, 1, (_, count) => count + 1);
        }

        internal void RecordResidual(string caller)
        {
            Interlocked.Increment(ref _residual);
            _residualCallers.TryAdd(caller, 0);
        }
    }

    private readonly ConcurrentDictionary<ulong, Entry> _entries = new();
    private const string Annotation = "Khymics.DirectCall";
    private static readonly AsyncLocal<UnknownCallCensus?> Active = new();

    /// <summary>当前进程里正在导出的镜像的普查表；单方法反编译时为 null，不记。</summary>
    public static UnknownCallCensus? Current { get => Active.Value; set => Active.Value = value; }

    public IReadOnlyDictionary<ulong, Entry> Entries => _entries;

    public void Record(
        ulong target,
        string caller,
        int arity,
        bool resultUsed)
    {
        _entries.GetOrAdd(target, _ => new Entry()).Record(caller, arity, resultUsed);
    }

    internal static SyntaxAnnotation Annotate(ulong target, string caller) =>
        new(Annotation, target.ToString("X16", CultureInfo.InvariantCulture) + caller);

    public void RecordBody(SyntaxNode root)
    {
        foreach (var call in root.GetAnnotatedNodes(Annotation).OfType<InvocationExpressionSyntax>())
        {
            if (call.ArgumentList.Arguments.FirstOrDefault()?.Expression is LiteralExpressionSyntax literal
                && literal.Token.ValueText == "call.unknown"
                && call.GetAnnotations(Annotation).FirstOrDefault()?.Data is { Length: > 16 } data
                && ulong.TryParse(data.AsSpan(0, 16), NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var target))
            {
                _entries.GetOrAdd(target, _ => new Entry()).RecordResidual(data[16..]);
            }
        }
    }

    /// <summary>按残留数、再按调用点数降序的一份文本报告。</summary>
    public string Render(int top = 80)
    {
        var lines = new List<string>
        {
            $"未识别的直接调用目标：{_entries.Count} 个地址，{_entries.Values.Sum(entry => entry.Sites)} 个调用点，"
            + $"方法体已归因残留 {_entries.Values.Sum(entry => entry.Residual)} 处"
        };
        foreach (var (address, entry) in _entries
                     .OrderByDescending(pair => pair.Value.Residual)
                     .ThenByDescending(pair => pair.Value.Sites)
                     .ThenBy(pair => pair.Key)
                     .Take(top))
        {
            var arities = string.Join(
                ",",
                entry.Arities.OrderByDescending(pair => pair.Value).ThenBy(pair => pair.Key).Select(pair => $"{pair.Key}×{pair.Value}"));
            lines.Add(
                $"0x{address:X}  残留 {entry.Residual}（{entry.ResidualCallers.Count} 方法）  调用点 {entry.Sites}  方法 {entry.Callers.Count}"
                + $"  结果被读 {entry.ResultUsed}  实参个数 {arities}");
            var residual = entry.ResidualCallers.ToHashSet(StringComparer.Ordinal);
            foreach (var caller in entry.Callers.Union(residual, StringComparer.Ordinal).Order(StringComparer.Ordinal))
                lines.Add($"  {(residual.Contains(caller) ? "方法体残留" : "分析调用者")} {caller}");
        }

        return string.Join('\n', lines);
    }
}
