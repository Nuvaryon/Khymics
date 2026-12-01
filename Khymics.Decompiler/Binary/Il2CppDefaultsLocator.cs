using Khymics.Decompiler.Disassembly;

namespace Khymics.Decompiler.Binary;

/// <summary>
/// 找 <c>il2cpp_defaults</c> 这张全局表的地址。它不在导出表里，但导出的 API
/// <c>il2cpp_get_corlib()</c> 在 2020–6000 的 libil2cpp 里都是
/// <c>return Image::GetCorlib();</c>，而 <c>Image::GetCorlib()</c> 就是 <c>return il2cpp_defaults.corlib;</c>。
/// 所以顺着这个导出函数（跟进开头的 <c>b</c>）在几条指令内模拟 <c>adrp / add / ldr</c>：
/// 写进 <c>x0</c> 的那次 <c>ldr</c> 的地址就是 <c>&amp;il2cpp_defaults.corlib</c>；
/// 中间那次 <c>ldr</c> 落在重定位槽（GOT）上时，读出的值取重定位目标。
/// 再减去画像量出的 corlib 位移，就是表的起点。哪一步对不上都返回空，不猜。
/// </summary>
public static class Il2CppDefaultsLocator
{
    public static ulong? Find(ElfImage image, IInstructionDecoder decoder, long corlibOffset)
    {
        var entry = image.DynamicSymbols.FirstOrDefault(symbol => symbol.Name == "il2cpp_get_corlib" && symbol.Value != 0);
        if (entry is null)
        {
            return null;
        }

        var address = entry.Value;
        var registers = new Dictionary<int, ulong>();
        for (var step = 0; step < 12; step++)
        {
            DecodedInstruction instruction;
            try
            {
                var decoded = decoder.Decode(image.ReadBytes(address, 4).Span, address, 1);
                if (!decoded.Success || decoded.Instructions.IsDefaultOrEmpty)
                {
                    return null;
                }

                instruction = decoded.Instructions[0];
            }
            catch (InvalidDataException)
            {
                return null;
            }

            var mnemonic = instruction.NormalizedMnemonic;
            var operands = instruction.Operands;
            switch (mnemonic)
            {
                case "bti" or "paciasp" or "pacibsp" or "hint" or "nop":
                    break;
                case "b" when instruction.BranchTarget is { } target:
                    address = target;
                    registers.Clear();
                    continue;
                case "adrp" when operands is [{ Register: { } page }, { Immediate: { } value }]:
                    registers[page.Index] = unchecked((ulong)value);
                    break;
                case "add" when operands is [{ Register: { } target }, { Register: { } source }, { Immediate: { } addend }]
                                && registers.TryGetValue(source.Index, out var sourceValue):
                    registers[target.Index] = unchecked(sourceValue + (ulong)addend);
                    break;
                case "ldr" when operands is [{ Register: { } target }, { Memory: { Base: { } basis, Index: null } memory }]
                                && registers.TryGetValue(basis.Index, out var baseValue):
                {
                    var slot = unchecked(baseValue + (ulong)memory.Displacement);
                    // 若槽位带重定位目标（无论是否有节头、GotRanges 是否为空，或是否写回 x0），
                    // 说明这是一步 GOT 间接取址（il2cpp_defaults.corlib 本身在 .bss 中永不带重定位）。
                    if (image.TryGetRelocationTarget(slot, out var gotTarget))
                    {
                        registers[target.Index] = gotTarget;
                        break;
                    }

                    if (target.Index == 0 && target.Class == RegisterClass.GeneralPurpose)
                    {
                        // 写 x0 的这次读：地址就是 &il2cpp_defaults.corlib。
                        return unchecked(slot - (ulong)corlibOffset);
                    }

                    return null;
                }

                case "ret" or "retaa" or "retab":
                    return null;
                default:
                    return null;
            }

            address = instruction.NextAddress;
        }

        return null;
    }
}
