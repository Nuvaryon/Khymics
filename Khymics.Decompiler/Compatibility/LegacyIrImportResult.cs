using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;

namespace Khymics.Decompiler.Compatibility;

public sealed record LegacyIrImportResult(
    SemanticMethod Semantic,
    StructuredMethod Structured);
