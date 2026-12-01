using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Pipeline;

public sealed class DefaultStructuringStage(
    StructuringOptions? options = null,
    ControlFlowStructurer? structurer = null) : IStructuringStage
{
    private readonly StructuringOptions _options = options ?? StructuringOptions.Default;
    private readonly ControlFlowStructurer _structurer = structurer ?? new ControlFlowStructurer();

    public StructuredMethod Structure(
        SemanticMethod semantic,
        CancellationToken cancellationToken)
    {
        cancellationToken.ThrowIfCancellationRequested();
        return _structurer.Structure(
            semantic,
            cancellationToken.CanBeCanceled
                ? _options with { CancellationToken = cancellationToken }
                : _options);
    }
}
