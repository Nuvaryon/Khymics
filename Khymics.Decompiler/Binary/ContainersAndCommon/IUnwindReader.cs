namespace Khymics.Decompiler.Binary;

/// <summary>
/// 格式无关的函数边界/展开表读取器（ELF <c>.eh_frame</c>、PE <c>.pdata</c>、Mach-O <c>LC_FUNCTION_STARTS</c>/<c>__eh_frame</c>）。
/// </summary>
public interface IUnwindReader
{
    IReadOnlyDictionary<ulong, ulong> ReadFunctionBounds(IBinaryImage image);
}

public sealed class BinaryUnwindReader : IUnwindReader
{
    public IReadOnlyDictionary<ulong, ulong> ReadFunctionBounds(IBinaryImage image)
    {
        ArgumentNullException.ThrowIfNull(image);
        var result = new Dictionary<ulong, ulong>();
        foreach (var bounds in image.EnumerateFunctionBounds())
        {
            if (bounds.EndAddress <= bounds.StartAddress)
            {
                continue;
            }

            if (!result.TryGetValue(bounds.StartAddress, out var existing) || bounds.EndAddress > existing)
            {
                result[bounds.StartAddress] = bounds.EndAddress;
            }
        }

        return result;
    }
}
