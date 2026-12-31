using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 初始化块同一性分不出的那一类：同一个类的几个静态属性 getter（<c>Vector3.zero</c> / <c>one</c> / <c>right</c>……）初始化块都只初始化那个类的
/// TypeInfo、都不读实参、除初始化 helper 外不调别的，按初始化块与直接调用比都是一样的。它们的不同只在初始化之后读进返回寄存器的是
/// 类静态存储（<c>klass-&gt;static_fields</c>）的哪几格：<c>ldr x8, [slot]; ldr x8, [x8, #static_fields]; ldp s0, s1, [x8, #K]; ldr s2, [x8, #K + 8]; ret</c>。
/// 两份代码（表里那份经 GOT 取 TypeInfo 槽、副本用 adrp + add；寄存器、标志字节各不相同）在这一点上一字不差。
/// 这里把那几次读归一成（目标寄存器、usage 槽、类结构里的位移、静态存储里的位移、宽度），按返回寄存器排好，作为指纹。
/// 函数体里出现初始化块之外的别的跳转、别的调用，或返回寄存器的值不全来自这种读时不出指纹。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    private string? StaticResultSignatureForTarget(
        ulong start,
        Func<ulong, uint?> read,
        Func<ulong, ulong?>? gotTarget,
        Func<ulong, bool> isUsageSlot) =>
        _abiDescriptor.Architecture == TargetArchitecture.Arm64
            ? StaticResultSignature(start, read, gotTarget, isUsageSlot)
            : null;

    internal static string? StaticResultSignature(
        ulong start,
        Func<ulong, uint?> read,
        Func<ulong, ulong?>? gotTarget,
        Func<ulong, bool> isUsageSlot)
    {
        // 寄存器的抽象值：页、地址（usage 槽或别的全局）、类指针（槽里读出的 TypeInfo）、类结构里的一格（klass + D 处读出的指针）。
        var pages = new ulong?[32];
        var addresses = new ulong?[32];
        var klasses = new ulong?[32];
        var parts = new (ulong Slot, long Displacement)?[32];
        var results = new Dictionary<string, string>();
        var sawInitializationCall = false;

        void Forget(int register)
        {
            pages[register] = null;
            addresses[register] = null;
            klasses[register] = null;
            parts[register] = null;
            results.Remove("x" + register);
        }

        void ReadInto(string register, int baseRegister, long offset, int width)
        {
            results.Remove(register);
            if (parts[baseRegister] is var (slot, displacement))
            {
                results[register] = $"{slot:X}+{displacement}:{offset}/{width}";
            }
        }

        for (var index = 0; index < InitializationScanLimit; index++)
        {
            var address = start + (ulong)index * 4;
            if (read(address) is not { } word)
            {
                return null;
            }

            var rd = (int)(word & 31);
            var rn = (int)((word >> 5) & 31);
            var rt2 = (int)((word >> 10) & 31);
            if ((word & 0x9F000000u) == 0x90000000u)
            {
                // ADRP
                var immediate = (long)((((word >> 5) & 0x7FFFFu) << 2) | ((word >> 29) & 3u));
                immediate = immediate << 43 >> 43;
                Forget(rd);
                pages[rd] = (address & ~0xFFFUL) + (ulong)(immediate << 12);
                continue;
            }

            if ((word & 0xFF800000u) == 0x91000000u)
            {
                // ADD (immediate, 64 位)
                var page = pages[rn];
                var shift = (word & 0x00400000u) != 0 ? 12 : 0;
                Forget(rd);
                if (page is { } basePage)
                {
                    addresses[rd] = basePage + ((ulong)((word >> 10) & 0xFFFu) << shift);
                }

                continue;
            }

            if ((word & 0xFFC00000u) == 0xF9400000u)
            {
                // LDR Xt, [Xn, #imm]：页上一格是 GOT 项；槽里读出类指针；类指针上读出类结构里的一格
                var offset = (long)((word >> 10) & 0xFFFu) * 8;
                var page = pages[rn];
                var slot = addresses[rn];
                var klass = klasses[rn];
                Forget(rd);
                if (page is { } basePage && gotTarget?.Invoke(basePage + (ulong)offset) is { } relocated)
                {
                    addresses[rd] = relocated;
                }
                else if (slot is { } held && offset == 0 && isUsageSlot(held))
                {
                    klasses[rd] = held;
                }
                else if (klass is { } owner)
                {
                    parts[rd] = (owner, offset);
                }

                continue;
            }

            if ((word & 0x3F400000u) == 0x3D400000u)
            {
                // LDR Bt / Ht / St / Dt / Qt（无符号偏移）
                var size = (int)(word >> 30);
                var width = (word & 0x00800000u) != 0 && size == 0 ? 16 : 1 << size;
                ReadInto(VectorName(rd), rn, (long)((word >> 10) & 0xFFFu) * width, width);
                continue;
            }

            if ((word & 0x3FC00000u) == 0x2D400000u)
            {
                // LDP St / Dt / Qt（有符号偏移）
                var width = 4 << (int)(word >> 30);
                var offset = ((long)((word >> 15) & 0x7Fu) << 57 >> 57) * width;
                ReadInto(VectorName(rd), rn, offset, width);
                ReadInto(VectorName(rt2), rn, offset + width, width);
                continue;
            }

            if ((word & 0xFFC00000u) == 0xB9400000u)
            {
                // LDR Wt, [Xn, #imm]
                var offset = (long)((word >> 10) & 0xFFFu) * 4;
                var source = parts[rn];
                Forget(rd);
                if (source is not null)
                {
                    ReadInto("x" + rd, rn, offset, 4);
                }

                continue;
            }

            if ((word & 0xFFC00000u) == 0x39400000u)
            {
                // LDRB：初始化标志
                Forget(rd);
                continue;
            }

            if ((word & 0x7F000000u) is 0x35000000u or 0x37000000u && !sawInitializationCall)
            {
                // CBNZ / TBNZ（标志已置就跳过初始化块）
                continue;
            }

            if ((word & 0xFC000000u) == 0x94000000u)
            {
                // BL：只容初始化 helper（实参是 usage 槽）出现一次
                if (sawInitializationCall || addresses[0] is not { } slot || !isUsageSlot(slot))
                {
                    return null;
                }

                sawInitializationCall = true;
                for (var register = 0; register <= 18; register++)
                {
                    Forget(register);
                }

                continue;
            }

            if ((word & 0xFFFFFC1Fu) == 0xD65F0000u)
            {
                // RET：只看返回寄存器（x0 / x1、v0–v3），里面得有从类静态存储读来的值
                var returned = results
                    .Where(pair => pair.Key is "x0" or "x1" or "v0" or "v1" or "v2" or "v3")
                    .OrderBy(pair => pair.Key, StringComparer.Ordinal)
                    .Select(pair => $"{pair.Key}={pair.Value}")
                    .ToList();
                return returned.Count == 0 ? null : string.Join(";", returned);
            }

            if ((word & 0xFC000000u) == 0x14000000u
                || (word & 0xFF000010u) == 0x54000000u
                || (word & 0x7E000000u) is 0x34000000u or 0x36000000u
                || (word & 0xFFFFFC1Fu) is 0xD61F0000u or 0xD63F0000u)
            {
                // 别的跳转：不是这种直线 getter
                return null;
            }

            if ((word & 0x7FC00000u) == 0x29400000u || (word & 0x7FC00000u) == 0x28C00000u || (word & 0x7FC00000u) == 0x29C00000u)
            {
                // LDP Wt / Xt（序言尾声里恢复 callee-saved）
                Forget(rd);
                Forget(rt2);
                continue;
            }

            if ((word & 0x7FE0FFE0u) == 0x2A0003E0u || (word & 0xFFE0FC00u) == 0x52800000u || (word & 0x7F800000u) == 0x52800000u)
            {
                // MOV / MOVZ
                Forget(rd);
                continue;
            }

            // 存储只容序言 / 尾声里的栈上存取（基址 sp）与初始化标志（基址是页）：别的写是副作用，那就不是 getter。
            if ((word & 0x3A000000u) is 0x38000000u or 0x28000000u)
            {
                if ((word & 0x00400000u) == 0 && rn != 31 && pages[rn] is null)
                {
                    return null;
                }

                if ((word & 0x00400000u) != 0)
                {
                    // 别的形式的读（前 / 后变址、未缩放位移）：目标寄存器不再是原来的值
                    Forget(rd);
                }

                continue;
            }

            Forget(rd);
        }

        return null;

        static string VectorName(int register) => "v" + register;
    }
}
