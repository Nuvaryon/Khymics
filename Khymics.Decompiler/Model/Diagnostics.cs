using Khymics.Decompiler.Evidence;

namespace Khymics.Decompiler.Model;

public enum DiagnosticSeverity
{
    Info,
    Warning,
    Error
}

public sealed record DecompilerDiagnostic(
    string Code,
    DiagnosticSeverity Severity,
    string Message,
    ulong? Address = null,
    EvidenceSet? Evidence = null);

public sealed class DiagnosticBag
{
    private readonly Lock _gate = new();
    private readonly List<DecompilerDiagnostic> _items = [];

    public IReadOnlyList<DecompilerDiagnostic> Items
    {
        get
        {
            lock (_gate)
            {
                return _items.Count == 0 ? [] : _items.ToArray();
            }
        }
    }

    public bool HasErrors
    {
        get
        {
            lock (_gate)
            {
                return _items.Any(item => item.Severity == DiagnosticSeverity.Error);
            }
        }
    }

    public void Add(DecompilerDiagnostic item)
    {
        lock (_gate)
        {
            _items.Add(item);
        }
    }

    /// <summary>当前条数；配合 <see cref="RollBackTo"/> 撤掉一次作废的尝试（如要重建的 SSA）留下的诊断。</summary>
    public int Count
    {
        get
        {
            lock (_gate)
            {
                return _items.Count;
            }
        }
    }

    public void RollBackTo(int count)
    {
        lock (_gate)
        {
            if (count >= 0 && count < _items.Count)
            {
                _items.RemoveRange(count, _items.Count - count);
            }
        }
    }

    public void Info(string code, string message, ulong? address = null) =>
        Add(new DecompilerDiagnostic(code, DiagnosticSeverity.Info, message, address));

    public void Warn(string code, string message, ulong? address = null) =>
        Add(new DecompilerDiagnostic(code, DiagnosticSeverity.Warning, message, address));

    public void Error(string code, string message, ulong? address = null) =>
        Add(new DecompilerDiagnostic(code, DiagnosticSeverity.Error, message, address));
}
