using System.Collections.Concurrent;
using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 全镜像范围内没认出名字的直接调用目标的普查。stripped 的 libil2cpp.so 里 <c>il2cpp_codegen_*</c> 一类 helper
/// 没有符号，每个方法各自猜形状认不完；但同一个目标地址会被成百上千个调用点调到——按地址汇总调用点的
/// 证据，一个地址定一次名，整个镜像生效。
///
/// 两级计数：lowering 时每个落成 <c>call.unknown</c> 的直接调用记一次"调用点"；产物发射时仍以
/// <c>Il2CppIntrinsics.Invoke("call.unknown", …)</c> 形式留在 C# 里的再记一次"残留"。后者才是读者看得见的
/// 伤害——中间被形状趟收掉的调用不算。导出结束时写成文本供 helper 识别引擎与人工核对。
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
    private readonly ConcurrentDictionary<ulong, (ulong Target, string Caller)> _sites = new();

    /// <summary>当前进程里正在导出的镜像的普查表；单方法反编译时为 null，不记。</summary>
    public static UnknownCallCensus? Current { get; set; }

    public IReadOnlyDictionary<ulong, Entry> Entries => _entries;

    /// <param name="siteAddresses">调用指令地址；产物里残留的 intrinsic 凭它对回目标地址。</param>
    public void Record(
        ulong target,
        string caller,
        int arity,
        bool resultUsed,
        IEnumerable<ulong> siteAddresses)
    {
        _entries.GetOrAdd(target, _ => new Entry()).Record(caller, arity, resultUsed);
        foreach (var site in siteAddresses)
        {
            _sites.TryAdd(site, (target, caller));
        }
    }

    /// <summary>产物里仍以占位调用形式留下的一处 <c>call.unknown</c>。</summary>
    public void RecordResidual(EvidenceSet evidence)
    {
        foreach (var address in SiteAddresses(evidence))
        {
            if (_sites.TryGetValue(address, out var site))
            {
                _entries.GetOrAdd(site.Target, _ => new Entry()).RecordResidual(site.Caller);
                return;
            }
        }
    }

    public static IEnumerable<ulong> SiteAddresses(EvidenceSet evidence) =>
        evidence.Items
            .Where(item => item.AddressStart is not null)
            .Select(item => item.AddressStart!.Value)
            .Distinct();

    /// <summary>按残留数、再按调用点数降序的一份文本报告。</summary>
    public string Render(int top = 80)
    {
        var lines = new List<string>
        {
            $"未识别的直接调用目标：{_entries.Count} 个地址，{_entries.Values.Sum(entry => entry.Sites)} 个调用点，"
            + $"产物残留 {_entries.Values.Sum(entry => entry.Residual)} 处"
        };
        foreach (var (address, entry) in _entries
                     .OrderByDescending(pair => pair.Value.Residual)
                     .ThenByDescending(pair => pair.Value.Sites)
                     .Take(top))
        {
            var arities = string.Join(
                ",",
                entry.Arities.OrderByDescending(pair => pair.Value).Select(pair => $"{pair.Key}×{pair.Value}"));
            lines.Add(
                $"0x{address:X}  残留 {entry.Residual}（{entry.ResidualCallers.Count} 方法）  调用点 {entry.Sites}  方法 {entry.Callers.Count}"
                + $"  结果被读 {entry.ResultUsed}  实参个数 {arities}");
        }

        return string.Join('\n', lines);
    }
}
