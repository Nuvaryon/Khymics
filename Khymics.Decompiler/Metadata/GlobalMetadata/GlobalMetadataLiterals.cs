using System.Text;

namespace Khymics.Decompiler.Metadata;

public sealed partial class GlobalMetadata
{
    private static readonly UTF8Encoding StrictUtf8 = new(false, true);
    private static readonly UTF8Encoding PermissiveUtf8 = new(false, false);
    private readonly Lock _literalLayoutGate = new();
    private volatile bool _literalLayoutChecked;
    private StringLiteralLayout? _literalLayout;

    public StringLiteralLayout? LiteralLayout
    {
        get
        {
            EnsureLiteralLayout();
            return _literalLayout;
        }
    }

    public int StringLiteralCount
    {
        get
        {
            var width = LiteralWidth;
            if (width == 0 || !_tablesByName.TryGetValue("stringLiteral", out var literals))
            {
                return 0;
            }

            var rawEntries = literals.Size / width;
            if (width == 4
                && rawEntries > 0
                && _tablesByName.TryGetValue("stringLiteralData", out var data)
                && HasTrailingOffsetSentinel(literals, data, rawEntries))
            {
                return rawEntries - 1;
            }

            return rawEntries;
        }
    }

    public string? StringLiteralAt(int index)
    {
        if (!TryGetStringLiteralBytes(index, out var bytes))
        {
            return null;
        }

        try
        {
            return StrictUtf8.GetString(bytes.Span);
        }
        catch (DecoderFallbackException)
        {
            // C# 源码允许孤立 UTF-16 代理项（如 "\uD800"），IL2CPP 会以非标准 UTF-8/WTF-8 落盘；
            // 退回替换解码而非整条返回 null。
            return PermissiveUtf8.GetString(bytes.Span);
        }
    }

    public bool TryGetStringLiteralBytes(int index, out ReadOnlyMemory<byte> bytes)
    {
        var width = LiteralWidth;
        if (width == 0
            || index < 0
            || !_tablesByName.TryGetValue("stringLiteral", out var literals)
            || index >= StringLiteralCount
            || !_tablesByName.TryGetValue("stringLiteralData", out var data)
            || !TryGetLiteralRange(index, width, literals, data, out var offset, out var length))
        {
            bytes = default;
            return false;
        }

        bytes = _view.SliceMemory(
            checked((ulong)(data.Offset + offset)),
            checked((ulong)length),
            $"字符串字面量[{index}]");
        return true;
    }

    /// <summary>
    /// v39+（Unity 6000.3+）4 字节仅偏移布局在 <c>stringLiteral</c> 表尾附带一项值为 <c>stringLiteralData.size</c> 的哨兵偏移，
    /// 使 <c>GetStringLiteralFromIndex</c> 无需边界分支即可计算 <c>next->dataIndex - curr->dataIndex</c>。
    /// 识别并扣除该哨兵，避免 <see cref="StringLiteralCount"/> 多计 1 且把哨兵误暴露为空字符串。
    /// </summary>
    private bool HasTrailingOffsetSentinel(
        GlobalMetadataTable literals,
        GlobalMetadataTable data,
        int rawEntries)
    {
        if (rawEntries <= 0)
        {
            return false;
        }

        var lastEntry = checked((ulong)(literals.Offset + (rawEntries - 1) * 4));
        var lastOffset = _view.U32(lastEntry, "字符串字面量尾项偏移");
        if (lastOffset != (uint)data.Size)
        {
            return false;
        }

        // 目录条数明确少 1（count == rawEntries - 1），或 v39+ 标准尾哨兵布局（且非单条空数据非哨兵夹具）。
        return (!literals.ExtraFields.IsDefaultOrEmpty && literals.ExtraFields[0] == rawEntries - 1)
            || (Version >= 39 && (rawEntries > 1 || data.Size == 0));
    }

    private int LiteralWidth =>
        LiteralLayout switch
        {
            StringLiteralLayout.LengthAndOffset8 => 8,
            StringLiteralLayout.OffsetOnly4 => 4,
            _ => 0
        };

    private void EnsureLiteralLayout()
    {
        if (_literalLayoutChecked)
        {
            return;
        }

        lock (_literalLayoutGate)
        {
            if (_literalLayoutChecked)
            {
                return;
            }

            ComputeLiteralLayoutLocked();
            _literalLayoutChecked = true;
        }
    }

    private void ComputeLiteralLayoutLocked()
    {
        if (!_tablesByName.TryGetValue("stringLiteral", out var literals)
            || !_tablesByName.TryGetValue("stringLiteralData", out var data)
            || literals.Size == 0)
        {
            return;
        }

        var widths = new List<int> { 8, 4 };
        if (!literals.ExtraFields.IsDefaultOrEmpty && literals.ExtraFields[0] > 0)
        {
            var count = literals.ExtraFields[0];
            if (Version >= 38
                && literals.Size == ((long)count + 1) * 4
                && HasTrailingOffsetSentinel(literals, data, checked(count + 1)))
            {
                // v39+ stringLiterals 表带 1 条尾哨兵偏移，count 为有效字符串数、size == (count + 1) * 4（含 count == 1 时 size == 8 的情形）。
                widths.Remove(4);
                widths.Insert(0, 4);
            }
            else if (literals.Size % count == 0)
            {
                var hinted = literals.Size / count;
                if (hinted is 4 or 8)
                {
                    widths.Remove(hinted);
                    widths.Insert(0, hinted);
                }
            }
        }

        var matches = new List<int>(2);
        foreach (var width in widths)
        {
            if (ValidateLiteralLayout(width, literals, data))
            {
                matches.Add(width);
            }
        }

        if (matches.Count == 1)
        {
            _literalLayout = matches[0] == 8
                ? StringLiteralLayout.LengthAndOffset8
                : StringLiteralLayout.OffsetOnly4;
            return;
        }

        // 若三字段目录给出了明确的条数提示且该提示宽度通过结构校验，优先采用目录提示宽度。
        if (matches.Count == 2
            && !literals.ExtraFields.IsDefaultOrEmpty
            && literals.ExtraFields[0] > 0)
        {
            var count = literals.ExtraFields[0];
            if (Version >= 38
                && literals.Size == ((long)count + 1) * 4
                && matches.Contains(4)
                && HasTrailingOffsetSentinel(literals, data, checked(count + 1)))
            {
                _literalLayout = StringLiteralLayout.OffsetOnly4;
                return;
            }

            if (literals.Size % count == 0
                && literals.Size / count is var hintedWidth
                && matches.Contains(hintedWidth))
            {
                _literalLayout = hintedWidth == 8
                    ? StringLiteralLayout.LengthAndOffset8
                    : StringLiteralLayout.OffsetOnly4;
                return;
            }
        }

        if (matches.Count == 2)
        {
            var preferredWidth = Version >= 38 ? 4 : 8;
            _literalLayout = preferredWidth == 8
                ? StringLiteralLayout.LengthAndOffset8
                : StringLiteralLayout.OffsetOnly4;
            Diagnostics.Info(
                "METADATA_LITERAL_LAYOUT_TIE",
                $"字符串字面量表同时满足 4B 与 8B 校验，按 metadata v{Version} 选择 {(preferredWidth == 8 ? "8B(length+dataIndex)" : "4B(offset)")} 布局。");
            return;
        }

        Diagnostics.Warn(
            "METADATA_LITERAL_LAYOUT",
            "字符串字面量表不满足 8 字节或 4 字节布局约束；不返回猜测结果。");
    }

    private bool ValidateLiteralLayout(
        int width,
        GlobalMetadataTable literals,
        GlobalMetadataTable data)
    {
        if (literals.Size % width != 0)
        {
            return false;
        }

        var count = literals.Size / width;
        var invalidUtf8 = 0;
        // 容忍极少数含孤立 UTF-16 代理项（WTF-8）或原始二进制字符串的合法表，绝不因单条字符串作废全游戏所有字面量；
        // 但若结构越界或大量乱码则立即拒绝错误布局。
        var maxInvalidUtf8 = Math.Max(4, count / 100);
        for (var index = 0; index < count; index++)
        {
            if (!TryGetLiteralRange(
                    index,
                    width,
                    literals,
                    data,
                    out var offset,
                    out var length))
            {
                return false;
            }

            var bytes = _view.Slice(
                checked((ulong)(data.Offset + offset)),
                checked((ulong)length),
                $"字符串字面量[{index}]");
            try
            {
                _ = StrictUtf8.GetCharCount(bytes);
            }
            catch (DecoderFallbackException)
            {
                invalidUtf8++;
                if (invalidUtf8 > maxInvalidUtf8)
                {
                    return false;
                }
            }
        }

        return true;
    }

    private bool TryGetLiteralRange(
        int index,
        int width,
        GlobalMetadataTable literals,
        GlobalMetadataTable data,
        out int offset,
        out int length)
    {
        var entry = checked((ulong)(literals.Offset + index * width));
        if (width == 8)
        {
            var rawLength = _view.U32(entry, "字符串字面量 length");
            offset = _view.I32(entry + 4, "字符串字面量 dataIndex");
            if (rawLength > int.MaxValue)
            {
                length = 0;
                return false;
            }

            length = checked((int)rawLength);
        }
        else
        {
            var rawOffset = _view.U32(entry, "字符串字面量 dataIndex");
            if (rawOffset > int.MaxValue)
            {
                offset = 0;
                length = 0;
                return false;
            }

            offset = checked((int)rawOffset);
            var count = literals.Size / width;
            int following;
            if (index + 1 < count)
            {
                var rawFollowing = _view.U32(entry + 4, "下一字符串字面量 dataIndex");
                if (rawFollowing > int.MaxValue)
                {
                    length = 0;
                    return false;
                }

                following = checked((int)rawFollowing);
            }
            else
            {
                following = data.Size;
            }

            if (following < offset)
            {
                length = 0;
                return false;
            }

            length = following - offset;
        }

        return offset >= 0 && length >= 0 && offset <= data.Size && length <= data.Size - offset;
    }
}
