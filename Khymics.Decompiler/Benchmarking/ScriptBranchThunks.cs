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
    private const uint UnconditionalBranch = 0b000101;
    private const uint BtiMask = 0xFFFFFF3F;
    private const uint BtiEncoding = 0xD503241F;
    private const uint PaciaspEncoding = 0xD503233F;
    private const uint PacibspEncoding = 0xD503237F;
    private const uint NopEncoding = 0xD503201F;

    public static IReadOnlyDictionary<ulong, ScriptMethodRecord> FromImage(
        ElfImage image,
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

    internal static bool TryBranchTarget(ElfImage image, ulong address, out ulong target)
    {
        target = 0;
        var cursor = address;
        // 跳过现代 Clang/LLD 在函数入口发射的 BTI / PAC 前导指令（最多 2 条）
        for (var skip = 0; skip < 2; skip++)
        {
            if (!image.TryReadUInt32(cursor, out var prefix))
            {
                return false;
            }

            if ((prefix & BtiMask) == BtiEncoding
                || prefix is PaciaspEncoding or PacibspEncoding or NopEncoding)
            {
                cursor += 4;
                continue;
            }

            break;
        }

        if (!image.TryReadUInt32(cursor, out var word))
        {
            return false;
        }

        if (word >> 26 == UnconditionalBranch)
        {
            var imm26 = (int)(word & 0x3FFFFFF);
            if ((imm26 & (1 << 25)) != 0)
            {
                imm26 |= unchecked((int)~0x3FFFFFF);
            }

            target = unchecked((ulong)((long)cursor + ((long)imm26 << 2)));
            return target != address;
        }

        // 识别 LLD / 链接器生成的 AArch64 远跳 veneer：
        // adrp x16/x17, page; add x16/x17, x16/x17, #lo12; br x16/x17 (或 ldr x16, [x16, #off]; br x16)
        if ((word & 0x9F000000U) == 0x90000000U
            && image.TryReadUInt32(cursor + 4, out var second)
            && image.TryReadUInt32(cursor + 8, out var third))
        {
            var rd = word & 0x1FU;
            if (rd is 16 or 17)
            {
                var immlo = (long)((word >> 29) & 0x3U);
                var immhi = (long)((word >> 5) & 0x7FFFFU);
                var pageDelta = (immhi << 2) | immlo;
                if ((pageDelta & (1L << 20)) != 0)
                {
                    pageDelta |= ~((1L << 21) - 1);
                }

                var page = unchecked((ulong)((long)(cursor & ~0xFFFUL) + (pageDelta << 12)));
                // br xN / braaz xN / brabz xN
                var isBr = third == (0xD61F0000U | (rd << 5))
                    || third == (0xD61F081FU | (rd << 5))
                    || third == (0xD61F0C1FU | (rd << 5));
                if (!isBr)
                {
                    return false;
                }

                // add xN, xN, #imm12
                if ((second & 0xFFC00000U) == 0x91000000U
                    && (second & 0x1FU) == rd
                    && ((second >> 5) & 0x1FU) == rd)
                {
                    var imm12 = (ulong)((second >> 10) & 0xFFFU);
                    var shift = ((second >> 22) & 1U) != 0 ? 12 : 0;
                    target = checked(page + (imm12 << shift));
                    return target != address;
                }

                // ldr xN, [xN, #imm12*8]（GOT 间接跳板）
                if ((second & 0xFFC00000U) == 0xF9400000U
                    && (second & 0x1FU) == rd
                    && ((second >> 5) & 0x1FU) == rd)
                {
                    var imm12 = (ulong)((second >> 10) & 0xFFFU);
                    var slot = checked(page + (imm12 << 3));
                    if (image.TryGetRelocationTarget(slot, out var gotTarget) && gotTarget != 0)
                    {
                        target = gotTarget;
                        return target != address;
                    }
                }
            }
        }

        return false;
    }
}
