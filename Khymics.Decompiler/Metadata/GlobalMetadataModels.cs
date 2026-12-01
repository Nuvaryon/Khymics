using System.Collections.Immutable;

namespace Khymics.Decompiler.Metadata;

public sealed record GlobalMetadataTable(
    int Index,
    string Name,
    int Offset,
    int Size,
    ImmutableArray<int> ExtraFields)
{
    public int End => checked(Offset + Size);
}

public enum StringLiteralLayout
{
    LengthAndOffset8,
    OffsetOnly4
}
