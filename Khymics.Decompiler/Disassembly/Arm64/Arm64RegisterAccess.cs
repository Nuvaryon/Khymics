namespace Khymics.Decompiler.Disassembly;

/// <summary>一条指令之后控制流往哪走。</summary>
internal enum Arm64RegisterFlow
{
    /// <summary>接着下一条。</summary>
    Next,

    /// <summary><c>b</c>：无条件跳到目标。</summary>
    Jump,

    /// <summary><c>bl</c>：调用目标，回来接着下一条。</summary>
    Call,

    /// <summary><c>b.cond</c> / <c>cbz</c> / <c>tbz</c>：目标或下一条。</summary>
    ConditionalJump,

    /// <summary><c>br</c>：目标不知道。</summary>
    IndirectJump,

    /// <summary><c>blr</c>：被调方不知道。</summary>
    IndirectCall,

    Return,

    /// <summary><c>brk</c> / <c>udf</c>：路到此为止。</summary>
    Trap,

    /// <summary>不认识的编码：读写了什么都不知道。</summary>
    Unknown
}

/// <summary>
/// 一条 A64 指令读、写了哪些寄存器：通用寄存器位 i = xi（编码 31 的 sp / zr 不记），向量寄存器位 i = vi（标量 b/h/s/d 与 q 记同一颗）。
/// 只按编码判，AArch64 编码是固定的，与 Unity 版本、编译器无关。
///
/// 两个集合的含义不对称，用它的数据流都靠这一点保守：读可以多报（没认细的向量运算算读了所有向量寄存器）；
/// 写只报「整颗被换掉、与原值无关」的——只改一部分的（<c>movk</c>、<c>bfm</c>、<c>ins</c>）同时算读。
/// 认不出的编码交 <see cref="Arm64RegisterFlow.Unknown"/>，那时两个集合没有意义。
/// </summary>
internal readonly record struct Arm64RegisterAccess(
    uint GeneralReads,
    uint GeneralWrites,
    uint VectorReads,
    uint VectorWrites,
    Arm64RegisterFlow Flow,
    ulong Target = 0)
{
    private const uint AllVectors = 0xFFFFFFFF;

    private static readonly Arm64RegisterAccess Unknown = new(0, 0, 0, 0, Arm64RegisterFlow.Unknown);

    private static uint G(int register) => register == 31 ? 0u : 1u << register;

    private static uint V(int register) => 1u << register;

    private static Arm64RegisterAccess General(uint reads, uint writes) => new(reads, writes, 0, 0, Arm64RegisterFlow.Next);

    private static Arm64RegisterAccess Vector(uint reads, uint writes) => new(0, 0, reads, writes, Arm64RegisterFlow.Next);

    public static Arm64RegisterAccess Classify(uint word, ulong address)
    {
        var rd = (int)(word & 0x1F);
        var rn = (int)((word >> 5) & 0x1F);
        var rm = (int)((word >> 16) & 0x1F);
        var ra = (int)((word >> 10) & 0x1F);
        return ((word >> 25) & 0xF) switch
        {
            0b1000 or 0b1001 => Immediate(word, rd, rn, rm),
            0b1010 or 0b1011 => BranchOrSystem(word, address, rd, rn),
            0b0100 or 0b0110 or 0b1100 or 0b1110 => LoadStore(word, rd, rn, rm, ra),
            0b0101 or 0b1101 => Register(word, rd, rn, rm, ra),
            0b0111 or 0b1111 => FloatOrSimd(word, rd, rn, rm, ra),
            // udf：编译器给走不到的地方留的陷阱。
            _ => word >> 16 == 0 ? new Arm64RegisterAccess(0, 0, 0, 0, Arm64RegisterFlow.Trap) : Unknown
        };
    }

    /// <summary>数据处理（立即数）。</summary>
    private static Arm64RegisterAccess Immediate(uint word, int rd, int rn, int rm)
    {
        var opc = (word >> 29) & 0x3;
        switch ((word >> 23) & 0x7)
        {
            case 0b000 or 0b001:
                // adr / adrp。
                return General(0, G(rd));
            case 0b010 or 0b100:
                // 加减、逻辑。
                return General(G(rn), G(rd));
            case 0b101 when opc != 0b01:
                // movn / movz 整颗写；movk 只改 16 位，其余位来自原值。
                return General(opc == 0b11 ? G(rd) : 0, G(rd));
            case 0b110 when opc != 0b11:
                // sbfm / ubfm 整颗写；bfm 把一段插进原值。
                return General(G(rn) | (opc == 0b01 ? G(rd) : 0), G(rd));
            case 0b111 when opc == 0b00 && (word & (1u << 21)) == 0:
                // extr。
                return General(G(rn) | G(rm), G(rd));
            default:
                return Unknown;
        }
    }

    /// <summary>分支、异常、系统。</summary>
    private static Arm64RegisterAccess BranchOrSystem(uint word, ulong address, int rt, int rn)
    {
        if ((word & 0x7C000000) == 0x14000000)
        {
            var target = unchecked(address + (ulong)((long)(int)(word << 6) >> 4));
            return new Arm64RegisterAccess(0, 0, 0, 0, (word & 0x80000000) != 0 ? Arm64RegisterFlow.Call : Arm64RegisterFlow.Jump, target);
        }

        if ((word & 0xFF000000) == 0x54000000)
        {
            // b.cond / bc.cond。
            return new Arm64RegisterAccess(0, 0, 0, 0, Arm64RegisterFlow.ConditionalJump, Relative19(word, address));
        }

        if ((word & 0x7E000000) == 0x34000000)
        {
            // cbz / cbnz。
            return new Arm64RegisterAccess(G(rt), 0, 0, 0, Arm64RegisterFlow.ConditionalJump, Relative19(word, address));
        }

        if ((word & 0x7E000000) == 0x36000000)
        {
            // tbz / tbnz。
            var target = unchecked(address + (ulong)((long)(int)(word << 13) >> 16 & ~3L));
            return new Arm64RegisterAccess(G(rt), 0, 0, 0, Arm64RegisterFlow.ConditionalJump, target);
        }

        if ((word & 0xFF000000) == 0xD4000000)
        {
            // brk 是陷阱；svc / hvc / smc 进内核，读什么不知道。
            return (word & 0xFFE0001F) == 0xD4200000
                ? new Arm64RegisterAccess(0, 0, 0, 0, Arm64RegisterFlow.Trap)
                : Unknown;
        }

        if ((word & 0xFFC00000) == 0xD5000000)
        {
            if ((word & 0xFFFFF01F) == 0xD503201F)
            {
                // 系统提示空间（CRm:op2 = (word >> 5) & 0x7F）：
                // nop/yield/wfe/wfi/sev/sevl/dgh/esb/psb/tsb/csdb/bti 不碰通用寄存器；
                // paciaz/paciasp/pacibz/pacibsp/autiaz/autiasp/autibz/autibsp/xpaclri 原地改写 x30（同时算读和写）；
                // pacia1716/pacib1716/autia1716/autib1716 读 x16|x17 并原地改写 x17。
                var hint = (word >> 5) & 0x7F;
                return hint switch
                {
                    <= 6 or 16 or 17 or 18 or 20 or 32 or 34 or 36 or 38 => General(0, 0),
                    7 or (>= 24 and <= 31) => General(G(30), G(30)),
                    8 or 10 or 12 or 14 => General(G(16) | G(17), G(17)),
                    _ => General(G(16) | G(17) | G(30), G(17) | G(30))
                };
            }

            if ((word & 0xFFFFF01F) == 0xD503301F)
            {
                // 内存屏障。
                return General(0, 0);
            }

            return (word & 0xFFF80000) switch
            {
                // mrs 写 Rt；msr、sys（`dc zva, x0`）读 Rt。
                0xD5300000 or 0xD5380000 => General(0, G(rt)),
                0xD5100000 or 0xD5180000 or 0xD5080000 => General(G(rt), 0),
                _ => Unknown
            };
        }

        if ((word & 0xFE000000) == 0xD6000000)
        {
            // br / blr / ret，以及带指针认证的几种（修饰寄存器在 Rd 位）。
            if ((word & 0xFFFFFC1F) == 0xD61F0000 || (word & 0xFFFFF81F) == 0xD61F081F)
            {
                return new Arm64RegisterAccess(G(rn), 0, 0, 0, Arm64RegisterFlow.IndirectJump);
            }

            if ((word & 0xFFFFF800) == 0xD71F0800)
            {
                return new Arm64RegisterAccess(G(rn) | G(rt), 0, 0, 0, Arm64RegisterFlow.IndirectJump);
            }

            if ((word & 0xFFFFFC1F) == 0xD63F0000 || (word & 0xFFFFF81F) == 0xD63F081F)
            {
                return new Arm64RegisterAccess(G(rn), 0, 0, 0, Arm64RegisterFlow.IndirectCall);
            }

            if ((word & 0xFFFFF800) == 0xD73F0800)
            {
                return new Arm64RegisterAccess(G(rn) | G(rt), 0, 0, 0, Arm64RegisterFlow.IndirectCall);
            }

            if ((word & 0xFFFFFC1F) == 0xD65F0000)
            {
                return new Arm64RegisterAccess(G(rn), 0, 0, 0, Arm64RegisterFlow.Return);
            }

            if (word is 0xD65F0BFF or 0xD65F0FFF)
            {
                // retaa / retab 的 Rn 编码为 31（sp），但隐式认证并读取链接寄存器 x30。
                return new Arm64RegisterAccess(G(30), 0, 0, 0, Arm64RegisterFlow.Return);
            }
        }

        return Unknown;
    }

    private static ulong Relative19(uint word, ulong address) =>
        unchecked(address + (ulong)((long)(int)(word << 8) >> 11 & ~3L));

    /// <summary>访存。</summary>
    private static Arm64RegisterAccess LoadStore(uint word, int rt, int rn, int rm, int rt2)
    {
        var vector = (word & (1u << 26)) != 0;
        var size = word >> 30;
        if ((word & 0x3B000000) == 0x18000000)
        {
            // 读字面量：ldr / ldrsw / prfm。
            return vector
                ? size == 0b11 ? Unknown : Vector(0, V(rt))
                : General(0, size == 0b11 ? 0 : G(rt));
        }

        if ((word & 0x38000000) == 0x28000000)
        {
            // ldp / stp（不分配、前后变址、带位移）。
            var form = (word >> 23) & 0x3;
            var load = (word & (1u << 22)) != 0;
            var writeBack = form is 0b01 or 0b11 ? G(rn) : 0;
            if (vector)
            {
                return size == 0b11
                    ? Unknown
                    : new Arm64RegisterAccess(G(rn), writeBack, load ? 0 : V(rt) | V(rt2), load ? V(rt) | V(rt2) : 0, Arm64RegisterFlow.Next);
            }

            // 64 / 32 位的一对；01 只认 ldpsw（存的那一边是带标签的 stgp）。
            return size == 0b11 || size == 0b01 && !load
                ? Unknown
                : General(G(rn) | (load ? 0 : G(rt) | G(rt2)), writeBack | (load ? G(rt) | G(rt2) : 0));
        }

        if ((word & 0x3F200000) == 0x08000000)
        {
            // 独占 / 有序访存的单寄存器形：ldxr / ldaxr / ldar 读进 Rt；stxr / stlxr 把成败写进 Rs；stlr 只存（它的 Rs 位全 1）。
            return (word & (1u << 22)) != 0
                ? General(G(rn), G(rt))
                : General(G(rn) | G(rt), G(rm));
        }

        if ((word & 0x3FA07C00) == 0x08A07C00)
        {
            // cas / casa / casl / casal（ARMv8.1 LSE；outline-atomics 的 __aarch64_cas* 就是它）：拿 Rs 与内存比，相等则存 Rt，
            // 内存里原来的值读回 Rs——Rs 先读后整颗换掉。
            return General(G(rn) | G(rm) | G(rt), G(rm));
        }

        if ((word & 0xBFA07C00) == 0x08207C00)
        {
            // casp 一族：比较 / 存入的都是相邻的一对寄存器（Rs:Rs+1、Rt:Rt+1，编号必须是偶数）。
            return (rm & 1) != 0 || (rt & 1) != 0
                ? Unknown
                : General(G(rn) | G(rm) | G(rm + 1) | G(rt) | G(rt + 1), G(rm) | G(rm + 1));
        }

        if ((word & 0x3FE00000) == 0x08200000)
        {
            // 成对独占访存（ldxp / ldaxp / stxp / stlxp）：bit22=1 为 load（读 Rn，写 Rt|Rt2），bit22=0 为 store（读 Rn|Rt|Rt2，写状态 Rs）。
            var pairRt2 = (int)((word >> 10) & 0x1F);
            return (word & (1u << 22)) != 0
                ? General(G(rn), G(rt) | G(pairRt2))
                : General(G(rn) | G(rt) | G(pairRt2), G(rm));
        }

        if ((word & 0x38000000) != 0x38000000)
        {
            // Advanced SIMD 多结构 / 单结构访存（ld1..ld4 / ld1r..ld4r / st1..st4）。
            if (TrySimdStructureLoadStore(word, rt, rn, rm, out var simdMem))
            {
                return simdMem;
            }

            return Unknown;
        }

        uint address;
        uint writes = 0;
        if ((word & (1u << 24)) != 0)
        {
            // 无符号位移。
            address = G(rn);
        }
        else if ((word & (1u << 21)) == 0)
        {
            // 不缩放位移、非特权、前后变址（后两种回写基址）。
            address = G(rn);
            writes = ((word >> 10) & 0x3) is 0b01 or 0b11 ? G(rn) : 0;
        }
        else if (((word >> 10) & 0x3) == 0b10)
        {
            // 寄存器位移。
            address = G(rn) | G(rm);
        }
        else if (!vector && ((word >> 10) & 0x3) == 0b00 && (word & (1u << 24)) == 0)
        {
            // 原子内存操作（ARMv8.1 LSE；outline-atomics 的 __aarch64_ldadd* / ldclr / ldeor / ldset / swp）：
            // 内存里原来的值读进 Rt（Rt 是 zr 时就是 st* 的别名，不写），内存与 Rs 运算后存回。Rs、Rn 读，Rt 整颗换掉。
            // o3（位 15）= 0 时 opc 八种都是 ld*；o3 = 1 只认 opc = 000 的 swp 与 Rs 全 1 的 ldapr（按地址读进 Rt）。
            var o3 = (word >> 15) & 1;
            var operation = (word >> 12) & 0x7;
            if (o3 == 0 || operation == 0b000)
            {
                return General(G(rn) | G(rm), G(rt));
            }

            return operation == 0b100 && rm == 31 && (word & 0x00C00000) == 0x00800000
                ? General(G(rn), G(rt))
                : Unknown;
        }
        else if (!vector && (word & 0xFF200400) == 0xF8200400)
        {
            // ARMv8.3 PAC 带认证 64 位加载（ldraa / ldrab）：W（位 11）置位时回写基址 Rn。
            var writeBack = (word & (1u << 11)) != 0 ? G(rn) : 0u;
            return General(G(rn), G(rt) | writeBack);
        }
        else
        {
            return Unknown;
        }

        var opc = (word >> 22) & 0x3;
        if (vector)
        {
            // 00 / 01 按 size 存、取；10 / 11 是 128 位的存、取（size 必须是 00）。
            if (opc >= 0b10 && size != 0b00)
            {
                return Unknown;
            }

            var loads = (opc & 1) != 0;
            return new Arm64RegisterAccess(address, writes, loads ? 0 : V(rt), loads ? V(rt) : 0, Arm64RegisterFlow.Next);
        }

        return opc switch
        {
            0b00 => General(address | G(rt), writes),
            0b01 => General(address, writes | G(rt)),
            // prfm 不写；其余是带符号扩展到 64 位的读。
            0b10 => General(address, size == 0b11 ? writes : writes | G(rt)),
            // 带符号扩展到 32 位的读（只有字节、半字）。
            _ => size <= 0b01 ? General(address, writes | G(rt)) : Unknown
        };
    }

    /// <summary>数据处理（寄存器）。</summary>
    private static Arm64RegisterAccess Register(uint word, int rd, int rn, int rm, int ra)
    {
        if ((word & 0x1F000000) == 0x0A000000
            || (word & 0x1F000000) == 0x0B000000
            || (word & 0x1FE0FC00) == 0x1A000000
            || (word & 0x1FE00C00) == 0x1A800000
            || (word & 0x1FE00C00) == 0x1A800400
            || (word & 0x5FE00000) == 0x1AC00000)
        {
            // 逻辑 / 加减（移位、扩展寄存器）、adc / sbc、条件选择、双源运算。
            return General(G(rn) | G(rm), G(rd));
        }

        if ((word & 0x1FE00410) == 0x1A400000)
        {
            // ccmp / ccmn：只写标志；第 11 位分寄存器 / 立即数。
            return General(G(rn) | ((word & (1u << 11)) == 0 ? G(rm) : 0), 0);
        }

        if ((word & 0x5FFF0000) == 0x5AC00000)
        {
            // 单源运算（rbit / rev / clz）；opcode2 不为零的是指针认证，改的是 Rd 自己，不在这里。
            return General(G(rn), G(rd));
        }

        if ((word & 0xFFFFE000) == 0xDAC10000)
        {
            // ARMv8.3 寄存器 PAC（pacia / pacib / pacda / pacdb / aut* / xpaci / xpacd）：原地修改 Rd（Z=0 时并读 Rn）。
            return General(G(rd) | G(rn), G(rd));
        }

        if ((word & 0xFFE0FC00) == 0x9AC03000)
        {
            // ARMv8.3 pacga Xd, Xn, Xm。
            return General(G(rn) | G(rm), G(rd));
        }

        if ((word & 0x1F000000) == 0x1B000000)
        {
            // madd / msub / smull……
            return General(G(rn) | G(rm) | G(ra), G(rd));
        }

        return Unknown;
    }

    /// <summary>标量浮点与 Advanced SIMD。这一组里碰通用寄存器的只有整数互转、<c>fmov</c> 与拷贝组，别的全在向量寄存器上。</summary>
    private static Arm64RegisterAccess FloatOrSimd(uint word, int rd, int rn, int rm, int ra)
    {
        if ((word & 0x7F200000) == 0x1E200000)
        {
            switch ((word >> 10) & 0x3)
            {
                case 0b01:
                    // fccmp。
                    return Vector(V(rn) | V(rm), 0);
                case 0b10 or 0b11:
                    // 双源运算、fcsel。
                    return Vector(V(rn) | V(rm), V(rd));
            }

            if ((word & (1u << 12)) != 0)
            {
                // fmov #imm。
                return Vector(0, V(rd));
            }

            if ((word & (1u << 13)) != 0)
            {
                // fcmp；与零比时 Rm 位不是寄存器。
                return Vector(V(rn) | ((word & 0x8) != 0 ? 0 : V(rm)), 0);
            }

            if ((word & (1u << 14)) != 0)
            {
                // 单源运算：fmov / fabs / fneg / fsqrt / fcvt / frint。
                return Vector(V(rn), V(rd));
            }

            if ((word & (1u << 15)) != 0)
            {
                return Unknown;
            }

            // 与整数互转。
            var rmode = (word >> 19) & 0x3;
            return ((word >> 16) & 0x7) switch
            {
                // scvtf / ucvtf。
                0b010 or 0b011 => new Arm64RegisterAccess(G(rn), 0, 0, V(rd), Arm64RegisterFlow.Next),
                // fmov 通用 → 浮点；rmode 01 写的是 v.d[1]，低半还是原值。
                0b111 => new Arm64RegisterAccess(G(rn), 0, rmode == 0b00 ? 0 : V(rd), V(rd), Arm64RegisterFlow.Next),
                // fcvt* / fmov 浮点 → 通用 / fjcvtzs。
                _ => new Arm64RegisterAccess(0, G(rd), V(rn), 0, Arm64RegisterFlow.Next)
            };
        }

        if ((word & 0x7F200000) == 0x1E000000)
        {
            // 与定点互转。
            return ((word >> 16) & 0x7) switch
            {
                0b010 or 0b011 => new Arm64RegisterAccess(G(rn), 0, 0, V(rd), Arm64RegisterFlow.Next),
                0b000 or 0b001 => new Arm64RegisterAccess(0, G(rd), V(rn), 0, Arm64RegisterFlow.Next),
                _ => Unknown
            };
        }

        if ((word & 0xFF000000) == 0x1F000000)
        {
            // fmadd / fmsub / fnmadd / fnmsub。
            return Vector(V(rn) | V(rm) | V(ra), V(rd));
        }

        if ((word & 0x9FE08400) == 0x0E000400)
        {
            // 拷贝组。
            if ((word & (1u << 29)) != 0)
            {
                // ins（元素）。
                return Vector(V(rn) | V(rd), V(rd));
            }

            return ((word >> 11) & 0xF) switch
            {
                // dup（元素）。
                0b0000 => Vector(V(rn), V(rd)),
                // dup（通用）。
                0b0001 => new Arm64RegisterAccess(G(rn), 0, 0, V(rd), Arm64RegisterFlow.Next),
                // ins（通用）。
                0b0011 => new Arm64RegisterAccess(G(rn), 0, V(rd), V(rd), Arm64RegisterFlow.Next),
                // smov / umov。
                0b0101 or 0b0111 => new Arm64RegisterAccess(0, G(rd), V(rn), 0, Arm64RegisterFlow.Next),
                _ => Unknown
            };
        }

        if ((word & 0xFFE0FC00) == 0x5E000400)
        {
            // 标量 dup（`mov s0, v1.s[1]`）。
            return Vector(V(rn), V(rd));
        }

        if ((word & 0x9FF80400) == 0x0F000400)
        {
            // 立即数组：movi / mvni / fmov 整颗写；orr / bic（cmode 0xx1、10x1）改原值。
            var cmode = (word >> 12) & 0xF;
            var merges = (cmode & 0b1001) == 0b0001 || (cmode & 0b1101) == 0b1001;
            return Vector(merges ? V(rd) : 0, V(rd));
        }

        if ((word & 0x9F200400) == 0x0E200400)
        {
            // 三同组：结果整颗写；累加、按位选择一类还读 Rd——没逐个核过的操作码一律算读。
            var unsigned = (word & (1u << 29)) != 0;
            var pure = ((word >> 11) & 0x1F) switch
            {
                // and / bic / orr / orn；U=1 只有 eor（size 00），bsl / bit / bif 按 Rd 选。
                0b00011 => !unsigned || ((word >> 22) & 0x3) == 0b00,
                // add / sub、cmtst / cmeq、mul / pmul、比较、最大最小。
                0b10000 or 0b10001 or 0b10011 or 0b00110 or 0b00111 or 0b01100 or 0b01101 => true,
                // fadd / fsub / faddp / fabd、fmulx / fmul、fcm*、fmax / fmin、frecps / fdiv / frsqrts。
                0b11010 or 0b11011 or 0b11100 or 0b11110 or 0b11111 => true,
                _ => false
            };
            return Vector(V(rn) | V(rm) | (pure ? 0 : V(rd)), V(rd));
        }

        if ((word & 0xDF200400) == 0x5E200400)
        {
            // 标量三同组（`fabd s0, s1, s2`、`cmeq d0, d1, d2`）：没有往 Rd 上累加的。
            return Vector(V(rn) | V(rm), V(rd));
        }

        if ((word & 0x9F3E0C00) == 0x0E200800 || (word & 0xDF3E0C00) == 0x5E200800)
        {
            // 双寄存器杂项（向量、标量：`scvtf s0, s0`、`fneg`、`xtn`）：结果整颗写；累加、写高半的（`sadalp`、`xtn2`）还读 Rd，不细分。
            return Vector(V(rn) | V(rd), V(rd));
        }

        if ((word & 0x9F3E0C00) == 0x0E300800 || (word & 0xDF3E0C00) == 0x5E300800)
        {
            // 跨元素归约（`addv`）与标量成对运算（`faddp s0, v0.2s`）。
            return Vector(V(rn), V(rd));
        }

        if ((word & 0x9F000400) == 0x0F000000 || (word & 0xDF000400) == 0x5F000000)
        {
            // 乘某一个元素（`fmul s0, s1, v2.s[1]`）：16 位元素时 Rm 只有 4 位、第 20 位算下标，两种读法都算读；fmla / mla 一类还往 Rd 上累加。
            return Vector(V(rn) | V(rm) | V(rm & 0xF) | V(rd), V(rd));
        }

        if ((word & 0xBF208400) == 0x2E000000)
        {
            // Advanced SIMD ext Vd, Vn, Vm, #imm。
            return Vector(V(rn) | V(rm), V(rd));
        }

        if ((word & 0xBF208C00) == 0x0E000800)
        {
            // Advanced SIMD permute（zip1/zip2/uzp1/uzp2/trn1/trn2）。
            return Vector(V(rn) | V(rm), V(rd));
        }

        if ((word & 0xBF209C00) == 0x0E000000)
        {
            // Advanced SIMD tbl / tbx Vd, {Vn..Vn+len}, Vm。
            var tableCount = (int)((word >> 13) & 0x3) + 1;
            var tableMask = 0u;
            for (var step = 0; step < tableCount; step++)
            {
                tableMask |= V((rn + step) & 31);
            }

            var isTbx = (word & (1u << 12)) != 0;
            return Vector(tableMask | V(rm) | (isTbx ? V(rd) : 0u), V(rd));
        }

        if (((word & 0x9F800400) == 0x0F000400 || (word & 0xDF800400) == 0x5F000400)
            && ((word >> 19) & 0xF) != 0)
        {
            // Advanced SIMD 立即数移位（向量与标量：shl / sshr / ushr / sli / sri / usra / ssra / sshll / ushll / shrn 等）。
            var opcode = (word >> 11) & 0x1F;
            var isVectorHighNarrow = (word & (1u << 28)) == 0
                && (word & (1u << 30)) != 0
                && opcode is 0b10000 or 0b10001 or 0b10010 or 0b10011;
            var isRmw = opcode is 0b00010 or 0b00110 or 0b01000 or 0b01010 || isVectorHighNarrow;
            return Vector(V(rn) | (isRmw ? V(rd) : 0u), V(rd));
        }

        // 其余 Advanced SIMD（向量、标量两种编码与 SHA512 / SM3 那一组）：只在向量寄存器上，
        // 写目标必为 V(rd)（绝不返回 VectorWrites = 0 造成下游误证寄存器未被改写）。
        return (word & 0x9E000000) == 0x0E000000 || (word & 0xDE000000) == 0x5E000000 || (word & 0xFF000000) == 0xCE000000
            ? Vector(AllVectors, V(rd))
            : Unknown;
    }

    private static bool TrySimdStructureLoadStore(
        uint word,
        int rt,
        int rn,
        int rm,
        out Arm64RegisterAccess access)
    {
        access = Unknown;
        // 多结构访存：ld1/ld2/ld3/ld4 / st1/st2/st3/st4（含后变址）。
        if ((word & 0xBFBF0000) == 0x0C000000 || (word & 0xBFA00000) == 0x0C800000)
        {
            var count = ((word >> 12) & 0xF) switch
            {
                0b0000 or 0b0010 => 4,
                0b0100 or 0b0110 => 3,
                0b1000 or 0b1010 => 2,
                0b0111 => 1,
                _ => 0
            };
            if (count == 0)
            {
                return false;
            }

            var loads = (word & (1u << 22)) != 0;
            var postIndex = (word & (1u << 23)) != 0;
            var regs = ConsecutiveVectors(rt, count);
            access = new Arm64RegisterAccess(
                G(rn) | (postIndex ? G(rm) : 0u),
                postIndex ? G(rn) : 0u,
                loads ? 0u : regs,
                loads ? regs : 0u,
                Arm64RegisterFlow.Next);
            return true;
        }

        // 单结构访存：ld1..ld4 {v}[lane] / ld1r..ld4r / st1..st4 {v}[lane]（含后变址）。
        if ((word & 0xBF9F0000) == 0x0D000000 || (word & 0xBF800000) == 0x0D800000)
        {
            var loads = (word & (1u << 22)) != 0;
            var rBit = (word >> 21) & 1;
            var opcode = (word >> 13) & 0x7;
            var isReplicating = opcode is 0b110 or 0b111;
            if (isReplicating && !loads)
            {
                return false;
            }

            var count = (opcode & 1) == 0
                ? (rBit == 0 ? 1 : 2)
                : (rBit == 0 ? 3 : 4);
            var postIndex = (word & (1u << 23)) != 0;
            var regs = ConsecutiveVectors(rt, count);
            // 单元素 load（非 ldNr）保留其余 lane，因此同时读与写目的向量寄存器。
            var vectorReads = loads ? (isReplicating ? 0u : regs) : regs;
            var vectorWrites = loads ? regs : 0u;
            access = new Arm64RegisterAccess(
                G(rn) | (postIndex ? G(rm) : 0u),
                postIndex ? G(rn) : 0u,
                vectorReads,
                vectorWrites,
                Arm64RegisterFlow.Next);
            return true;
        }

        return false;
    }

    private static uint ConsecutiveVectors(int start, int count)
    {
        var mask = 0u;
        for (var i = 0; i < count; i++)
        {
            mask |= V((start + i) & 31);
        }

        return mask;
    }
}
