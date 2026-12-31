using Khymics.Decompiler.Binary;

namespace Khymics.Decompiler.Benchmarking;

/// <summary>
/// il2cpp 的 icall / PInvoke 包装经常是一条无条件 <c>b</c> 跳到 PLT。
/// 调用方编译器会把 <c>bl 包装</c> 收成直接 <c>bl PLT</c>，script.json 里却仍记着
/// 包装入口。按「唯一一条入口指令跳到该 PLT」把名字找回来。
/// 目标本身已是某方法入口时不收录——那是方法间跳板，<c>bl</c> 会写那个入口。
/// </summary>
public static class ScriptBranchThunks
{
    public static IReadOnlyDictionary<ulong, ScriptMethodRecord> FromImage(
        IBinaryImage image,
        IEnumerable<ScriptMethodRecord> records)
    {
        ArgumentNullException.ThrowIfNull(image);
        ArgumentNullException.ThrowIfNull(records);
        var methods = records
            .Where(record => record.Address != 0)
            .ToArray();
        var entries = methods
            .Select(record => record.Address)
            .ToHashSet();
        var destinations = new Dictionary<ulong, List<ScriptMethodRecord>>();
        foreach (var record in methods)
        {
            if (!TryBranchTarget(image, record.Address, out var target)
                || entries.Contains(target))
            {
                continue;
            }

            if (!destinations.TryGetValue(target, out var owners))
            {
                owners = [];
                destinations[target] = owners;
            }

            owners.Add(record);
        }

        return destinations
            .Where(pair => pair.Value.Count == 1)
            .ToDictionary(pair => pair.Key, pair => pair.Value[0]);
    }

    internal static bool TryBranchTarget(IBinaryImage image, ulong address, out ulong target)
    {
        var resolved = VeneerResolver.ResolveTarget(image, address);
        if (resolved != address && VeneerResolver.IsValidExecutableTarget(image, resolved))
        {
            target = resolved;
            return true;
        }

        return BinaryTargetFactory.BranchThunkDecoder(image.Architecture)
            .TryDecodeBranchTarget(image, address, out target);
    }
}
