using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Disassembly;

internal static partial class Arm64LiftSemantics
{
    public static MachineOperation Lift(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        ImmutableArray<Arm64ControlFlowEdge> outgoing)
    {
        var mnemonic = instruction.NormalizedMnemonic;
        if (IsLoad(mnemonic) || IsStore(mnemonic))
        {
            return LiftMemory(context, instruction, mnemonic);
        }

        if (IsAtomicRmwOrExclusiveStore(mnemonic))
        {
            return LiftAtomicRmw(context, instruction, mnemonic);
        }

        if (Arm64InstructionClassifier.Classify(instruction) != Arm64FlowInstructionKind.Normal)
        {
            return LiftControlFlow(context, instruction, outgoing);
        }

        return mnemonic switch
        {
            "nop" => CreateSimple(context, instruction, MachineOpcode.Nop, "nop"),
            // `ins vd.s[i], vn.s[j]` 与 `mov vd.s[i], vn.s[j]` 是同一条 lane 插入。
            "mov" or "ins" => CreateMove(context, instruction),
            "dup" or "umov" or "smov" => CreateVectorMove(context, instruction),
            "fmov" => CreateFloatMove(context, instruction),
            "movz" or "movn" or "movk" =>
                CreateMoveWide(context, instruction),
            "adr" or "adrp" => CreateData(
                context, instruction, MachineOpcode.Address, "address"),
            "add" or "adds" => CreateData(
                context,
                instruction,
                MachineOpcode.Add,
                "add",
                writesFlags: mnemonic == "adds"),
            "sub" or "subs" => CreateData(
                context,
                instruction,
                MachineOpcode.Subtract,
                "subtract",
                writesFlags: mnemonic == "subs"),
            "neg" or "negs" => CreateData(
                context,
                instruction,
                MachineOpcode.Subtract,
                "negate",
                writesFlags: mnemonic == "negs",
                implicitZero: true),
            "mul" or "madd" or "smaddl" or "umaddl" => CreateData(
                context,
                instruction,
                MachineOpcode.Multiply,
                mnemonic is "madd" or "smaddl" or "umaddl" ? "madd" : "multiply"),
            // 32×32→64 的有/无符号长乘法。C# 编译器把常数除法收成 smull + 移位，
            // 按普通乘法落下之后强度削弱反演才能看见 n * magic。
            "smull" or "umull" => CreateData(
                context, instruction, MachineOpcode.Multiply, mnemonic),
            "msub" or "smsubl" or "umsubl" => CreateData(
                context, instruction, MachineOpcode.MultiplySubtract, mnemonic),
            "mneg" or "smnegl" or "umnegl" => CreateData(
                context, instruction, MachineOpcode.MultiplySubtract, mnemonic),
            "adc" or "adcs" or "sbc" or "sbcs" or "ngc" or "ngcs" => CreatePureOpaque(
                context,
                instruction,
                "carry-arithmetic",
                readsFlags: true,
                writesFlags: mnemonic is "adcs" or "sbcs" or "ngcs",
                implicitZero: mnemonic is "ngc" or "ngcs"),
            "sdiv" => CreateData(
                context, instruction, MachineOpcode.SignedDivide, "signed-divide"),
            "udiv" => CreateData(
                context, instruction, MachineOpcode.UnsignedDivide, "unsigned-divide"),
            // `bic v0.4h, #0xff, lsl #8`：向量与移位立即数，目的寄存器也是源。
            "bic" or "orr" when IsVectorLogicImmediate(instruction) => CreateVectorLogicImmediate(context, instruction, mnemonic == "bic"),
            "and" or "ands" or "bic" or "bics" => CreateData(
                context,
                instruction,
                MachineOpcode.And,
                "logical-and",
                writesFlags: mnemonic is "ands" or "bics",
                invertRight: mnemonic is "bic" or "bics"),
            // `mvn xd, xm` / `not vd.T, vn.T` 就是 `orn xd, xzr, xm`，也就是 `~xm`。
            "orr" or "orn" or "mvn" or "not" => CreateData(
                context,
                instruction,
                MachineOpcode.Or,
                "logical-or",
                invertRight: mnemonic is "orn" or "mvn" or "not",
                implicitZero: mnemonic is "mvn" or "not"),
            "eor" or "eon" => CreateData(
                context,
                instruction,
                MachineOpcode.Xor,
                "logical-xor",
                invertRight: mnemonic == "eon"),
            "lsl" => CreateData(
                context, instruction, MachineOpcode.ShiftLeft, "shift-left"),
            "lsr" => CreateData(
                context, instruction, MachineOpcode.LogicalShiftRight, "logical-shift-right"),
            "asr" => CreateData(
                context, instruction, MachineOpcode.ArithmeticShiftRight, "arithmetic-shift-right"),
            "sxtb" or "sxth" or "sxtw" => CreateData(
                context, instruction, MachineOpcode.SignExtend, "sign-extend"),
            "uxtb" or "uxth" or "uxtw" => CreateData(
                context, instruction, MachineOpcode.ZeroExtend, "zero-extend"),
            "cmp" or "cmn" => CreateCompare(
                context, instruction, "integer-compare", mnemonic == "cmn"),
            // `ccmp w, #imm, #nzcv, cond`：条件成立才比较，否则把 NZCV 立即数写进标志。
            // 和 fccmp 同一套，编译器用来做 `a == 0 || a == 5`。2020–6000 的 A64 都有这条。
            "ccmp" or "ccmpe" or "ccmn" or "ccmne" => CreateIntegerConditionalCompare(context, instruction),
            "tst" => CreateCompare(
                context, instruction, "bit-test"),
            "csel" => CreateSelect(
                context, instruction, "conditional-select"),
            "cset" or "csetm" => CreateConditionSet(
                context, instruction),
            "csinc" or "csinv" or "csneg" => CreateSelect(
                context,
                instruction,
                "conditional-select",
                falseTransform: Transform(mnemonic)),
            "cinc" or "cinv" or "cneg" => CreateConditionalTransform(
                context, instruction, Transform(mnemonic)),
            // IEEE 754 `fneg` 是精确符号位翻转（保留 -0.0 与 sNaN 位型），绝不按 `0.0 - x` 抬升。
            "fneg" => CreateData(
                context,
                instruction,
                MachineOpcode.FloatNegate,
                "float-negate"),
            // 内存屏障（dmb/dsb/isb）与独占监视器清除（clrex）绝不能退化为 Nop 或 ClobberAll：显式接入 MemoryInput/MemoryOutput 并标记 memory.fence。
            "dmb" or "dsb" or "isb" or "clrex" => CreateMemoryFence(context, instruction, mnemonic),
            "prfm" or "yield" or "bti" or "paciasp" or "pacibsp" or "autiasp" or "autibsp"
                or "wfe" or "wfi" or "sev" or "sevl" or "dgh" or "csdb" or "esb" => CreateSimple(
                context, instruction, MachineOpcode.Nop, mnemonic),
            "fadd" => CreateData(
                context, instruction, MachineOpcode.FloatAdd, "float-add"),
            "fsub" => CreateData(
                context, instruction, MachineOpcode.FloatSubtract, "float-subtract"),
            "fmul" or "fnmul" => CreateData(
                context, instruction, MachineOpcode.FloatMultiply, mnemonic == "fnmul" ? "float-nmul" : "float-multiply"),
            "fdiv" => CreateData(
                context, instruction, MachineOpcode.FloatDivide, "float-divide"),
            "fabs" or "fsqrt" or "fmin" or "fmax" or "fminnm" or "fmaxnm"
                or "fmadd" or "fmsub" or "fnmadd" or "fnmsub"
                or "frinta" or "frinti" or "frintm" or "frintn" or "frintp" or "frintx" or "frintz"
                or "frint32z" or "frint32x" or "frint64z" or "frint64x"
                or "fabd" or "faddp" or "fmaxp" or "fminp" or "fmaxnmp" or "fminnmp"
                or "fmaxv" or "fminv" or "fmaxnmv" or "fminnmv"
                or "frecpe" or "frsqrte" or "frecps" or "frsqrts" or "frecpx" or "fmulx" or "fcadd" =>
                CreatePureFloatOpaque(context, instruction, $"float-{mnemonic}"),
            "smulh" or "umulh" or "smin" or "smax" or "umin" or "umax"
                or "crc32b" or "crc32h" or "crc32w" or "crc32x"
                or "crc32cb" or "crc32ch" or "crc32cw" or "crc32cx"
                or "pacga" =>
                CreatePureOpaque(context, instruction, $"int-{mnemonic}"),
            "fcmp" or "fcmpe" => CreateFloatCompare(context, instruction),
            "fccmp" or "fccmpe" => CreateFloatConditionalCompare(context, instruction),
            "fcvt" or "scvtf" or "ucvtf" or "fcvtzs" or "fcvtzu"
                or "fcvtas" or "fcvtau" or "fcvtms" or "fcvtmu"
                or "fcvtns" or "fcvtnu" or "fcvtps" or "fcvtpu" => CreateData(
                context, instruction, MachineOpcode.FloatConvert, "float-convert"),
            // ARMv8.3 fjcvtzs 除写 Wd 外还按转换精确度写 NZCV（Z=1 表示精确），必须显式输出 flags。
            "fjcvtzs" => CreateData(
                context, instruction, MachineOpcode.FloatConvert, "float-convert", writesFlags: true),
            // NEON 浮点窄化 / 宽化（fcvtn 2×f64→2×f32、fcvtl 2×f32→2×f64）：纯寄存器逐 lane 转换，
            // 绝不落成 ClobberAll 的未实现指令；fcvtn2 保留目的低 64 位故需读目的寄存器。
            "fcvtn" or "fcvtl" or "fcvtl2" =>
                CreatePureOpaque(context, instruction, "simd-float-convert"),
            "fcvtn2" =>
                CreatePureOpaque(context, instruction, "simd-float-convert", readDestination: true),
            "fcsel" => CreateSelect(context, instruction, "float-select"),
            // SIMD 比较写的是掩码寄存器，不是 NZCV。Mathf.Min/Max/Clamp 与向量条件选择
            // 就是 fcm*/cm* + bif/bsl/bit，2020–6000 同一套 NEON。
            "fcmgt" or "fcmge" or "fcmlt" or "fcmle" or "fcmeq"
                or "cmeq" or "cmgt" or "cmge" or "cmlt" or "cmle" or "cmhi" or "cmhs" or "cmtst" =>
                CreatePureOpaque(context, instruction, "simd-compare"),
            // 向量移位、置换、抽取、窄化/宽化、归约与位计数：全部是纯寄存器运算（memory.effects=none），
            // 绝不落成默认 Opaque 阻断跨越它们的字段/栈转发。
            "shl" or "sshr" or "ushr" or "srshr" or "urshr" or "ushl" or "sshl"
                or "sqshl" or "uqshl" or "srshl" or "urshl" or "sqshlu"
                or "sshll" or "ushll" or "sshll2" or "ushll2" or "sxtl" or "sxtl2" or "uxtl" or "uxtl2"
                or "shrn" or "rshrn" or "sqshrn" or "uqshrn" or "sqrshrn" or "uqrshrn" or "sqshrun" or "sqrshrun"
                or "xtn" or "sqxtn" or "uqxtn" or "sqxtun"
                or "zip1" or "zip2" or "uzp1" or "uzp2" or "trn1" or "trn2" or "ext"
                or "abs" or "sqabs" or "sqneg" or "cnt"
                or "addp" or "addv" or "saddlv" or "uaddlv"
                or "smaxv" or "sminv" or "umaxv" or "uminv"
                or "smaxp" or "sminp" or "umaxp" or "uminp"
                or "sabd" or "uabd"
                or "saddl" or "saddl2" or "uaddl" or "uaddl2" or "ssubl" or "ssubl2" or "usubl" or "usubl2"
                or "saddw" or "saddw2" or "uaddw" or "uaddw2" or "ssubw" or "ssubw2" or "usubw" or "usubw2"
                or "smull2" or "umull2" or "pmul" or "pmull" or "pmull2"
                or "sqdmulh" or "sqrdmulh" or "sqdmull" or "sqdmull2"
                or "shadd" or "uhadd" or "srhadd" or "urhadd" or "shsub" or "uhsub"
                or "sqadd" or "uqadd" or "sqsub" or "uqsub"
                or "addhn" or "subhn" or "raddhn" or "rsubhn"
                or "eor3" or "bcax" or "rax1" or "xar" or "sha1h" =>
                CreatePureOpaque(context, instruction, $"simd-{mnemonic}"),
            // 查表指令（tbl / tbx）：ReadOperands 已解析 `{v1.16b, ...}` 列表，tbx 额外保留目的寄存器读。
            "tbl" => CreatePureOpaque(context, instruction, "simd-tbl"),
            "tbx" => CreatePureOpaque(context, instruction, "simd-tbx", readDestination: true),
            // 向量乘加 / 乘减（mla / mls / fmla / fmls）：目的寄存器 Vd 同时是累加输入，不读会静默丢失累加器。
            "mla" or "mls" or "fmla" or "fmls" =>
                CreatePureOpaque(context, instruction, "simd-mac", readDestination: true),
            // 纯寄存器 RMW 指令（累加 / 写高半 / 加密 / 寄存器 PAC）：目的寄存器同时是输入，必须 readDestination=true。
            "sli" or "sri" or "ssra" or "usra" or "srsra" or "ursra"
                or "saba" or "uaba" or "sabal" or "sabal2" or "uabal" or "uabal2" or "sadalp" or "uadalp"
                or "smlal" or "smlal2" or "umlal" or "umlal2" or "smlsl" or "smlsl2" or "umlsl" or "umlsl2"
                or "sqdmlal" or "sqdmlal2" or "sqdmlsl" or "sqdmlsl2" or "sqrdmlah" or "sqrdmlsh"
                or "sdot" or "udot" or "usdot" or "sudot" or "fcmla" or "fmlal" or "fmlal2" or "fmlsl" or "fmlsl2"
                or "xtn2" or "sqxtn2" or "uqxtn2" or "sqxtun2"
                or "shrn2" or "rshrn2" or "sqshrn2" or "uqshrn2" or "sqrshrn2" or "uqrshrn2" or "sqshrun2" or "sqrshrun2"
                or "addhn2" or "subhn2" or "raddhn2" or "rsubhn2"
                or "aese" or "aesd" or "aesmc" or "aesimc"
                or "sha1c" or "sha1p" or "sha1m" or "sha1su0" or "sha1su1"
                or "sha256h" or "sha256h2" or "sha256su0" or "sha256su1"
                or "sha512h" or "sha512h2" or "sha512su0" or "sha512su1"
                or "sm3partw1" or "sm3partw2" or "sm3ss1" or "sm3tt1a" or "sm3tt1b" or "sm3tt2a" or "sm3tt2b"
                or "sm4e" or "sm4ekey"
                or "pacia" or "pacib" or "pacda" or "pacdb" or "paciaz" or "pacibz" or "pacdaz" or "pacdbz"
                or "autia" or "autib" or "autda" or "autdb" or "autiaz" or "autibz" or "autdaz" or "autdbz"
                or "xpaci" or "xpacd" =>
                CreatePureOpaque(context, instruction, $"simd-rmw-{mnemonic}", readDestination: true),
            "pacia1716" or "pacib1716" or "autia1716" or "autib1716" or "xpaclri" =>
                CreateImplicitPacOp(context, instruction, mnemonic),
            "bsl" or "bif" or "bit" =>
                CreatePureOpaque(context, instruction, "simd-select", readDestination: true),
            // 仅写 NZCV 的标志操作指令（绝不把源寄存器当目的覆盖）与系统寄存器读写。
            "setf8" or "setf16" or "rmif" or "cfinv" or "axflag" or "xaflag" or "msr" or "mrs" =>
                CreateFlagOrSystemOp(context, instruction, mnemonic),
            // 缓存清零（dc zva）、系统调用（svc/hvc/smc）与 ARMv8.8 MOPS 内存指令：显式建内存边与寄存器破坏。
            "dc" => CreateDataCacheOp(context, instruction),
            "svc" or "hvc" or "smc" => CreateSupervisorCallOp(context, instruction, mnemonic),
            var mops when IsMopsMemoryMnemonic(mops) => CreateMopsMemoryOp(context, instruction, mops),
            // 栈上 struct 的 default / 清零：il2cpp 用 movi v0.2d, #0 再 stp q0。
            // 绝不能当 Opaque 去 ClobberAll，否则 this（x19）和 sp 一起死。
            "movi" or "mvni" => CreateVectorImmediate(context, instruction),
            // `ld1 {v0.s}[1], [x8]` 把内存里的一个 float 写进向量的某一条 lane，
            // 其余 lane 保持。欧拉角转弧度就是给 y 分量补这一下。整条当不透明指令
            // 会丢掉目的向量，后面的乘法只剩 x。2020–6000 的 NEON 都是这个编码。
            "ld1" => CreateVectorElementLoad(context, instruction)
                ?? CreateVectorStructureMemory(context, instruction, isLoad: true)
                ?? CreateOpaque(context, instruction, "未实现的 ARM64 指令族"),
            "ld1r" => CreateReplicatingLoad(context, instruction)
                ?? CreateVectorStructureMemory(context, instruction, isLoad: true)
                ?? CreateOpaque(context, instruction, "未实现的 ARM64 指令族"),
            // `st1 {v5.s}[1], [x8]` 把向量的一条 lane 写进内存。和 ld1 对称，
            // 是 4 字节标量存储，不是整颗 q。2020–6000 的 NEON 都是这个编码。
            "st1" => CreateVectorElementStore(context, instruction)
                ?? CreateVectorStructureMemory(context, instruction, isLoad: false)
                ?? CreateOpaque(context, instruction, "未实现的 ARM64 指令族"),
            // NEON 多寄存器交织访存（ld2/ld3/ld4/ld2r/ld3r/ld4r/st2/st3/st4）：精确建模读写的向量寄存器、基址与写回寄存器，
            // 避免落成 ClobberAll 破坏整段循环中的 x19–x28 与 sp。
            "ld2" or "ld3" or "ld4" or "ld2r" or "ld3r" or "ld4r" =>
                CreateVectorStructureMemory(context, instruction, isLoad: true)
                ?? CreateOpaque(context, instruction, "未实现的 ARM64 指令族"),
            "st2" or "st3" or "st4" =>
                CreateVectorStructureMemory(context, instruction, isLoad: false)
                ?? CreateOpaque(context, instruction, "未实现的 ARM64 指令族"),
            // 位域插入只改目的寄存器的一段位，其余位来自它的旧值：
            // `bfi x0, x24, #32, #32` 是「x0 低字保留、高字换成 x24」——两个 int
            // 字段挤进一个返回寄存器就是这条。不读旧值就丢了第一个字段。
            "bfi" or "bfxil" or "bfc" or "bfm" => CreateBitfield(
                context, instruction, readDestination: true),
            "ubfiz" or "ubfx" or "sbfiz" or "sbfx" or "ubfm" or "sbfm" or "extr"
                or "rbit" or "rev" or "rev16" or "rev32" or "rev64" or "clz" or "cls"
                => CreateBitfield(context, instruction, readDestination: false),
            "ror" => CreateRotateRight(context, instruction),
            _ => CreateOpaque(context, instruction, "未实现的 ARM64 指令族")
        };
    }

    /// <summary>
    /// 位域 / 位翻转一族是纯寄存器运算，只是还没按位逐条建模。仍以助记符
    /// （<c>arm64.bfi</c>、<c>arm64.ubfiz</c>…）落成不透明运算给后面的折叠认，
    /// 但标上不碰内存：默认的 Opaque 会当成读写未知堆，把跨过它的字段
    /// 加载 / 存储转发全部拦掉。
    /// </summary>
    private static MachineOperation CreateBitfield(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        bool readDestination)
    {
        var operation = CreateData(
            context,
            instruction,
            MachineOpcode.Opaque,
            "bitfield",
            readDestination: readDestination);
        return operation with
        {
            Attributes = operation.Attributes
                .SetItem("memory.effects", "none")
                .SetItem("reads-destination", readDestination ? "true" : "false")
        };
    }

    private static MachineOperation CreateRotateRight(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var operation = CreateData(
            context,
            instruction,
            MachineOpcode.RotateRight,
            "rotate-right",
            readDestination: false);
        return operation with
        {
            Attributes = operation.Attributes
                .SetItem("memory.effects", "none")
        };
    }

    private static MachineOperation CreateSimple(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        MachineOpcode opcode,
        string family)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, family);
        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            opcode,
            attributes: Attributes(instruction, family),
            evidence: evidence);
    }

    /// <summary>
    /// <c>mov sd, vn.s[i]</c> 是 SIMD lane 抽取，不是整寄存器改名。
    /// Copy 传播会把 y 收成整颗 v0；Subpiece 按字节切出那个 float。
    /// <c>mov vd.s[i], vn.s[j]</c> 是插入：必须读整颗目的，不能 Copy 毁掉其它 lane。
    /// CanonicalName 仍是 <c>vN</c>。
    /// </summary>
    private static MachineOperation CreateMove(
        Arm64LiftContext context,
        DecodedInstruction instruction) =>
        TryLaneExtract(context, instruction)
        ?? TryLaneInsert(context, instruction)
        ?? CreateData(context, instruction, MachineOpcode.Copy, "move");

    private static MachineOperation CreateVectorMove(
        Arm64LiftContext context,
        DecodedInstruction instruction) =>
        TryLaneExtract(context, instruction)
        ?? TryGeneralRegisterSplat(context, instruction)
        ?? TryVectorSelfSplat(context, instruction)
        ?? CreateOpaque(context, instruction, "未建模的 SIMD dup/umov");

    /// <summary>
    /// <c>dup Vd.&lt;T&gt;, Vn.&lt;T&gt;</c>：源是**整颗同元素宽的向量、不带下标**。
    /// ARM64 手册里 DUP (element) 的寄存器源默认取**第 0 条** lane，再把这一条铺满整颗。
    /// 前两条路（抽 lane / 通用寄存器广播）都要求源带下标或是通用寄存器，这种形态会掉进
    /// "未建模的 SIMD dup/umov" ⇒ 之后每一条 lane 提取都变成 invoke
    /// （实测链：`dup v1.2s, v0.2s` ← `scvtf` ← `smax`，读 lane 时只能落成 load.compound_part）。
    /// 判据只有 ARM64 的指令语义，与脚本、类型名、Unity 版本无关。
    /// </summary>
    private static MachineOperation? TryVectorSelfSplat(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        if (instruction.NormalizedMnemonic != "dup"
            || instruction.Operands.Length < 2
            || instruction.Operands[0].Register is not { } destination
            || instruction.Operands[1].Register is not { } source
            || destination.Class != RegisterClass.Vector
            || source.Class != RegisterClass.Vector
            || source.ElementIndex is not null)
        {
            return null;
        }

        var elementWidth = source.ElementWidth;
        if (elementWidth <= 0
            || destination.ElementWidth != elementWidth
            || destination.Width <= elementWidth)
        {
            return null;
        }

        var evidence = Arm64LiftContext.EvidenceFor(instruction, "vector-lane");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "vector-lane");
        attributes["vector-lane"] = "0";
        attributes["offset"] = "0";
        attributes["vector-splat"] = "true";
        attributes["element-width"] = elementWidth.ToString(CultureInfo.InvariantCulture);
        if (destination.Width is 64 or 128)
        {
            attributes["vector-width"] = destination.Width.ToString(CultureInfo.InvariantCulture);
        }

        if (destination.ElementCount is > 1 and var lanes)
        {
            attributes["simd-lanes"] = lanes.ToString(CultureInfo.InvariantCulture);
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Subpiece,
            [
                context.ReadRegister(source, evidence),
                context.Constant(0UL, 32, evidence)
            ],
            context.WriteRegisters([destination], operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    /// <summary>
    /// <c>dup Vd.2S, Wn</c> / <c>dup Vd.4S, wzr</c> / <c>dup Vd.16B, Wn</c> 把通用寄存器（含零寄存器）复制进每一条 lane。
    /// 不是从向量里抽一条。2020–6000 的 AArch64 都用它做常量/零/±Inf 通道广播。
    /// </summary>
    private static MachineOperation? TryGeneralRegisterSplat(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        if (instruction.NormalizedMnemonic != "dup"
            || instruction.Operands.Length < 2
            || instruction.Operands[0].Register is not { } destination
            || instruction.Operands[1].Register is not { } source
            || destination.Class != RegisterClass.Vector
            || source.Class is not (RegisterClass.GeneralPurpose or RegisterClass.Zero)
            || !((destination.ElementWidth == 8 && destination.ElementCount is 8 or 16)
                || (destination.ElementWidth == 16 && destination.ElementCount is 4 or 8)
                || (destination.ElementWidth == 32 && destination.ElementCount is 2 or 4)
                || (destination.ElementWidth == 64 && destination.ElementCount == 2)))
        {
            return null;
        }

        var evidence = Arm64LiftContext.EvidenceFor(instruction, "vector-splat");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "vector-splat");
        attributes["vector-splat"] = "true";
        attributes["simd-lanes"] = destination.ElementCount.ToString(CultureInfo.InvariantCulture);
        attributes["element-width"] = destination.ElementWidth.ToString(CultureInfo.InvariantCulture);
        if (destination.Width is 64 or 128)
        {
            attributes["vector-width"] = destination.Width.ToString(CultureInfo.InvariantCulture);
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Copy,
            [context.ReadRegister(source, evidence)],
            context.WriteRegisters([destination], operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    private static MachineOperation? TryLaneExtract(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        if (instruction.Operands.Length < 2)
        {
            return null;
        }

        var destination = instruction.Operands[0].Register;
        var source = instruction.Operands[1].Register;
        if (destination is null
            || destination.ElementIndex is not null
            || source is not { ElementIndex: int lane, ElementWidth: > 0 })
        {
            return null;
        }

        // `mov s1, v0.s[i]` 目的宽度就是元素宽度。
        // `dup v1.4s, v0.s[i]` 目的是整向量：每一条 lane 都是同一个元素。
        // `umov w10, v4.h[i]` / `umov w10, v4.b[i]` 按 ARM64 语义把 8 / 16 位 lane 零扩展进 32 位通用寄存器。
        // HFA 传参只读 lane 0，但 EXT / 向量乘会读全部 lane，不能把广播收成标量。
        var splat = string.Equals(instruction.NormalizedMnemonic, "dup", StringComparison.Ordinal)
            && destination.Class == RegisterClass.Vector
            && destination.Width > source.ElementWidth;
        var narrowUmov = string.Equals(instruction.NormalizedMnemonic, "umov", StringComparison.Ordinal)
            && destination.Class == RegisterClass.GeneralPurpose
            && destination.Width == 32
            && source.ElementWidth is 8 or 16;
        var isSmov = string.Equals(instruction.NormalizedMnemonic, "smov", StringComparison.Ordinal)
            && destination.Class == RegisterClass.GeneralPurpose
            && destination.Width is 32 or 64
            && source.ElementWidth is 8 or 16 or 32
            && source.ElementWidth < destination.Width;
        if (destination.Width != source.ElementWidth
            && destination.Class != RegisterClass.Vector
            && !narrowUmov
            && !isSmov)
        {
            return null;
        }

        var bytes = source.ElementWidth / 8;
        if (bytes <= 0 || lane < 0)
        {
            return null;
        }

        var offset = lane * bytes;
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "vector-lane");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "vector-lane");
        attributes["vector-lane"] = lane.ToString();
        attributes["offset"] = offset.ToString();
        attributes["element-width"] = source.ElementWidth.ToString(CultureInfo.InvariantCulture);
        if (isSmov)
        {
            attributes["sign-extend"] = "true";
        }
        if (splat)
        {
            attributes["vector-splat"] = "true";
            if (destination.ElementCount is > 1 and var lanes)
            {
                attributes["simd-lanes"] = lanes.ToString(CultureInfo.InvariantCulture);
            }
        }
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Subpiece,
            [
                context.ReadRegister(source, evidence),
                context.Constant((ulong)offset, 32, evidence)
            ],
            context.WriteRegisters([destination], operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    /// <summary>
    /// <c>mov v0.s[1], v1.s[0]</c> 把源 lane 写进目的的指定元素，其它元素保持。
    /// 当成 Copy 会把整颗 v0 收成 v1，HFA 实参打包里的 x 就没了。
    /// 两个输入：旧的整颗目的 + 源寄存器。不要走 movk 的 16 位槽。
    /// </summary>
    /// <summary>
    /// Capstone 把 <c>{v0.s}[1]</c> 收成一段原文，不是带 lane 下标的寄存器。
    /// 只认单寄存器、单元素。多寄存器的 <c>ld1 {v0.4s}</c> 仍留给不透明指令。
    /// </summary>
    private static bool TryParseElementList(
        DecodedInstruction instruction,
        out Register register,
        out int lane)
    {
        register = null!;
        lane = -1;
        var listOperand = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.RegisterList);
        if (listOperand is { RegisterList: { Length: 1 } list }
            && list[0].ElementIndex is int parsedLane
            && list[0].ElementWidth is 8 or 16 or 32 or 64)
        {
            register = new Register(
                list[0].CanonicalName,
                list[0].Width > 0 ? list[0].Width : 128,
                RegisterClass.Vector,
                list[0].Index,
                parsedLane,
                list[0].ElementWidth);
            lane = parsedLane;
            return true;
        }

        var text = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.Other)
            ?.Text;
        if (string.IsNullOrWhiteSpace(text)
            || text.Contains(',', StringComparison.Ordinal))
        {
            return false;
        }

        var open = text.IndexOf('{');
        var dot = text.IndexOf('.', open + 1);
        var close = text.IndexOf('}', dot + 1);
        var bracket = text.IndexOf('[', close + 1);
        var bracketEnd = text.IndexOf(']', bracket + 1);
        if (open < 0
            || dot <= open
            || close <= dot
            || bracket <= close
            || bracketEnd <= bracket
            || !int.TryParse(text[(bracket + 1)..bracketEnd], out lane)
            || lane < 0)
        {
            return false;
        }

        var name = text[(open + 1)..dot];
        if (name.Length < 2 || (name[0] != 'v' && name[0] != 'V'))
        {
            return false;
        }

        if (!int.TryParse(name[1..], out var index) || index < 0)
        {
            return false;
        }

        var elementWidth = text[(dot + 1)..close] switch
        {
            "b" or "B" => 8,
            "h" or "H" => 16,
            "s" or "S" => 32,
            "d" or "D" => 64,
            _ => 0
        };
        if (elementWidth == 0)
        {
            return false;
        }

        register = new Register(name, 128, RegisterClass.Vector, index, lane, elementWidth);
        return true;
    }

    /// <summary>
    /// <c>ld1 {vt.s}[i], [xn]</c>：从内存读一个元素，插进目的向量的第 i 条 lane。
    /// 第二输入是地址，不是已经在寄存器里的标量；降层时再收成 <c>load</c>。
    /// </summary>
    private static MachineOperation? CreateVectorElementLoad(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        if (!TryParseElementList(instruction, out var laneRegister, out var lane))
        {
            return null;
        }

        var memory = instruction.Operands
            .Select(operand => operand.Memory)
            .FirstOrDefault(item => item is not null);
        if (memory?.Base is not { } baseRegister)
        {
            return null;
        }

        var evidence = Arm64LiftContext.EvidenceFor(instruction, "vector-element-load");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "vector-element-load");
        attributes["vector-lane"] = lane.ToString();
        attributes["vector-insert"] = "true";
        attributes["memory-element"] = "true";
        attributes["element-width"] = laneRegister.ElementWidth.ToString();
        if (memory.Displacement != 0)
        {
            attributes["displacement"] = memory.Displacement.ToString();
        }

        var whole = laneRegister with { ElementIndex = null };
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        inputs.Add(context.ReadRegister(whole, evidence));
        inputs.Add(context.ReadRegister(baseRegister, evidence));
        if (memory.Index is { } index)
        {
            attributes["indexInput"] = "2";
            attributes["index-shift"] = memory.Shift.ToString();
            if (memory.ExtendKind != OperandShiftKind.None)
            {
                attributes["index-extend"] = memory.ExtendKind.ToString().ToLowerInvariant();
            }

            inputs.Add(context.ReadRegister(index, evidence));
        }

        // 后变址单元素 NEON 读（`ld1 {v0.s}[1], [x8], #4` / `[x8], x9`）：内存操作数之后的步长立即数或寄存器。
        var memoryOperandIndex = Enumerable.Range(0, instruction.Operands.Length)
            .FirstOrDefault(index => instruction.Operands[index].Kind == OperandKind.Memory, -1);
        var postOperand = memoryOperandIndex >= 0 && memoryOperandIndex + 1 < instruction.Operands.Length
            ? instruction.Operands[memoryOperandIndex + 1]
            : null;
        var postReg = postOperand is { Kind: OperandKind.Register, Register.Class: RegisterClass.GeneralPurpose }
            ? postOperand.Register
            : null;
        var postImm = postOperand is { Kind: OperandKind.Immediate }
            ? postOperand.Immediate
            : null;
        if (postReg is not null)
        {
            attributes["post-index-reg-input"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
            inputs.Add(context.ReadRegister(postReg, evidence));
        }
        else if (postImm is { } step)
        {
            attributes["post-index-step"] = step.ToString(CultureInfo.InvariantCulture);
            attributes["writeback-offset"] = step.ToString(CultureInfo.InvariantCulture);
        }

        var destination = ImmutableArray.CreateBuilder<Register>();
        destination.Add(whole);
        if (HasWriteBack(instruction) || postReg is not null || postImm is not null)
        {
            attributes["writeback"] = "true";
            if (postReg is null && postImm is null)
            {
                var defaultStep = (laneRegister.ElementWidth / 8).ToString(CultureInfo.InvariantCulture);
                attributes["post-index-step"] = defaultStep;
                attributes["writeback-offset"] = defaultStep;
            }

            if (HasWriteBack(instruction))
            {
                AddWriteBackRegister(instruction, destination);
            }
            else if (!destination.Any(existing => existing.CanonicalName == baseRegister.CanonicalName))
            {
                destination.Add(baseRegister);
            }
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Piece,
            inputs.ToImmutable(),
            context.WriteRegisters(destination.ToImmutable(), operation, evidence),
            memoryInput: context.Memory,
            memoryOutput: null,
            memoryRegion: Arm64LiftContext.GetMemoryRegion(instruction),
            attributes: attributes,
            evidence: evidence);
    }

    private static MachineOperation CreateMemoryFence(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string mnemonic)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "memory-fence");
        var attributes = Attributes(instruction, "memory-fence");
        attributes["memory.fence"] = mnemonic;
        return MachineOperation.Create(
            context.NextOperation(),
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Opaque,
            memoryInput: context.Memory,
            memoryOutput: context.AdvanceMemory(),
            memoryRegion: MemoryRegion.UnknownHeap,
            attributes: attributes,
            evidence: evidence);
    }

    private static MachineOperation CreatePureFloatOpaque(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string family)
    {
        var op = CreatePureOpaque(context, instruction, family);
        var attributes = op.Attributes.ToBuilder();
        var dict = new Dictionary<string, string>(StringComparer.Ordinal);
        AnnotateFloatSourceWidth(instruction.Operands.Skip(1), dict);
        foreach (var pair in dict)
        {
            attributes[pair.Key] = pair.Value;
        }

        return op with { Attributes = attributes.ToImmutable() };
    }

    /// <summary>
    /// <c>ld1r {vt.2s}, [xn]</c> / <c>ld1r {vt.4s}, [xn], #4</c> / <c>ld1r {vt.4s}, [xn], xm</c>：
    /// 从内存读一个元素，复制进目的向量的每一条 lane，并完整保留立即数/寄存器后变址基址写回。
    /// </summary>
    private static MachineOperation? CreateReplicatingLoad(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        if (!TryParseArrangedList(instruction, out var register, out var lanes, out var elementWidth))
        {
            return null;
        }

        var memoryOperandIndex = Enumerable.Range(0, instruction.Operands.Length)
            .FirstOrDefault(index => instruction.Operands[index].Kind == OperandKind.Memory, -1);
        var memory = memoryOperandIndex >= 0 ? instruction.Operands[memoryOperandIndex].Memory : null;
        if (memory?.Base is not { } baseRegister
            || memory.Index is not null
            || memory.WriteBack
            || memory.Displacement != 0)
        {
            return null;
        }

        var postOperand = memoryOperandIndex + 1 < instruction.Operands.Length
            ? instruction.Operands[memoryOperandIndex + 1]
            : null;
        var postReg = postOperand is { Kind: OperandKind.Register, Register.Class: RegisterClass.GeneralPurpose }
            ? postOperand.Register
            : null;
        var postImm = postOperand is { Kind: OperandKind.Immediate }
            ? postOperand.Immediate
            : null;
        var hasPostIndex = memory.PostIndexed || postReg is not null || postImm is not null;

        var evidence = Arm64LiftContext.EvidenceFor(instruction, "load");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "load");
        attributes["addressInput"] = "0";
        attributes["base-register"] = baseRegister.CanonicalName;
        attributes["size"] = (elementWidth / 8).ToString(CultureInfo.InvariantCulture);
        attributes["displacement"] = "0";
        attributes["vector-splat"] = "true";
        attributes["simd-lanes"] = lanes.ToString(CultureInfo.InvariantCulture);
        attributes["element-width"] = elementWidth.ToString(CultureInfo.InvariantCulture);
        attributes["vector-width"] = register.Width.ToString(CultureInfo.InvariantCulture);

        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        inputs.Add(context.ReadRegister(baseRegister, evidence));
        var destinations = ImmutableArray.CreateBuilder<Register>();
        destinations.Add(register);
        if (hasPostIndex)
        {
            attributes["writeback"] = "true";
            if (postReg is not null)
            {
                attributes["post-index-reg-input"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
                inputs.Add(context.ReadRegister(postReg, evidence));
            }
            else
            {
                var step = postImm ?? (elementWidth / 8);
                attributes["post-index-step"] = step.ToString(CultureInfo.InvariantCulture);
                attributes["writeback-offset"] = step.ToString(CultureInfo.InvariantCulture);
            }

            if (destinations.All(existing => existing.CanonicalName != baseRegister.CanonicalName))
            {
                destinations.Add(baseRegister);
            }
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Load,
            inputs.ToImmutable(),
            context.WriteRegisters(destinations.ToImmutable(), operation, evidence),
            context.Memory,
            null,
            Arm64LiftContext.GetMemoryRegion(instruction),
            attributes,
            evidence);
    }

    /// <summary>
    /// 带排列的单寄存器列表 <c>{ v2.2s }</c> / <c>{v0.4s}</c> / <c>{v0.8b}</c> 等：Capstone 给的是一段原文。
    /// </summary>
    private static bool TryParseArrangedList(
        DecodedInstruction instruction,
        out Register register,
        out int lanes,
        out int elementWidth)
    {
        register = null!;
        lanes = 0;
        elementWidth = 0;
        var listOperand = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.RegisterList);
        if (listOperand is { RegisterList: { Length: 1 } list }
            && list[0] is { ElementIndex: null, ElementWidth: > 0, ElementCount: > 0 } single)
        {
            lanes = single.ElementCount;
            elementWidth = single.ElementWidth;
            register = new Register(
                single.CanonicalName,
                lanes * elementWidth,
                RegisterClass.Vector,
                single.Index,
                null,
                0);
            return true;
        }

        var text = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.Other)
            ?.Text;
        if (string.IsNullOrWhiteSpace(text) || text.Contains(',', StringComparison.Ordinal) || text.Contains('[', StringComparison.Ordinal))
        {
            return false;
        }

        var inner = text.Trim().TrimStart('{').TrimEnd('}').Trim();
        var dot = inner.IndexOf('.');
        if (dot < 2
            || (inner[0] != 'v' && inner[0] != 'V')
            || !int.TryParse(inner[1..dot], NumberStyles.None, CultureInfo.InvariantCulture, out var index)
            || index is < 0 or > 31)
        {
            return false;
        }

        (lanes, elementWidth) = inner[(dot + 1)..].ToLowerInvariant() switch
        {
            "8b" => (8, 8),
            "16b" => (16, 8),
            "4h" => (4, 16),
            "8h" => (8, 16),
            "2s" => (2, 32),
            "4s" => (4, 32),
            "1d" => (1, 64),
            "2d" => (2, 64),
            _ => (0, 0)
        };
        if (lanes == 0)
        {
            return false;
        }

        register = new Register(
            $"v{index}",
            lanes * elementWidth,
            RegisterClass.Vector,
            index,
            ElementWidth: elementWidth,
            ElementCount: lanes);
        return true;
    }

    /// <summary>
    /// <c>st1 {vt.s}[i], [xn]</c> / <c>st1 {vt.s}[i], [xn], #4</c> / <c>st1 {vt.s}[i], [xn], xm</c>：
    /// 把源向量的第 i 条 lane 写成内存里的一个元素，访问宽度是元素宽，并完整保留后变址写回。
    /// </summary>
    private static MachineOperation? CreateVectorElementStore(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        if (!TryParseElementList(instruction, out var laneRegister, out var lane)
            || laneRegister.ElementWidth is not (8 or 16 or 32 or 64))
        {
            return null;
        }

        var memoryOperandIndex = Enumerable.Range(0, instruction.Operands.Length)
            .FirstOrDefault(index => instruction.Operands[index].Kind == OperandKind.Memory, -1);
        var memory = memoryOperandIndex >= 0 ? instruction.Operands[memoryOperandIndex].Memory : null;
        if (memory?.Base is not { } baseRegister || memory.WriteBack)
        {
            return null;
        }

        var postOperand = memoryOperandIndex + 1 < instruction.Operands.Length
            ? instruction.Operands[memoryOperandIndex + 1]
            : null;
        var postReg = postOperand is { Kind: OperandKind.Register, Register.Class: RegisterClass.GeneralPurpose }
            ? postOperand.Register
            : null;
        var postImm = postOperand is { Kind: OperandKind.Immediate }
            ? postOperand.Immediate
            : null;
        var hasPostIndex = memory.PostIndexed || postReg is not null || postImm is not null;

        var evidence = Arm64LiftContext.EvidenceFor(instruction, "vector-element-store");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "store");
        attributes["vector-lane"] = lane.ToString(CultureInfo.InvariantCulture);
        attributes["element-width"] = laneRegister.ElementWidth.ToString(CultureInfo.InvariantCulture);
        attributes["valueInput"] = "0";
        attributes["addressInput"] = "1";
        attributes["size"] = (laneRegister.ElementWidth / 8).ToString(CultureInfo.InvariantCulture);
        attributes["displacement"] = memory.Displacement.ToString(CultureInfo.InvariantCulture);
        attributes["base-register"] = baseRegister.CanonicalName;
        if (memory.Index is not null)
        {
            attributes["indexInput"] = "2";
            attributes["index-shift"] = memory.Shift.ToString(CultureInfo.InvariantCulture);
            if (memory.ExtendKind != OperandShiftKind.None)
            {
                attributes["index-extend"] = memory.ExtendKind.ToString().ToLowerInvariant();
            }
        }

        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        var whole = laneRegister with { ElementIndex = null };
        inputs.Add(context.ReadRegister(whole, evidence));
        inputs.Add(context.ReadRegister(baseRegister, evidence));
        if (memory.Index is { } index)
        {
            inputs.Add(context.ReadRegister(index, evidence));
        }

        if (memory.Displacement != 0)
        {
            inputs.Add(context.Constant(unchecked((ulong)memory.Displacement), 64, evidence));
        }

        var destinations = ImmutableArray.CreateBuilder<Register>();
        if (hasPostIndex)
        {
            attributes["writeback"] = "true";
            if (postReg is not null)
            {
                attributes["post-index-reg-input"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
                inputs.Add(context.ReadRegister(postReg, evidence));
            }
            else
            {
                var step = postImm ?? (laneRegister.ElementWidth / 8);
                attributes["post-index-step"] = step.ToString(CultureInfo.InvariantCulture);
                attributes["writeback-offset"] = step.ToString(CultureInfo.InvariantCulture);
            }

            destinations.Add(baseRegister);
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Store,
            inputs.ToImmutable(),
            context.WriteRegisters(destinations.ToImmutable(), operation, evidence),
            context.Memory,
            context.AdvanceMemory(),
            Arm64LiftContext.GetMemoryRegion(instruction),
            attributes,
            evidence);
    }

    /// <summary>
    /// 建模 NEON 整向量/多寄存器交织访存（<c>ld1..ld4</c> / <c>ld2r..ld4r</c> / <c>st1..st4</c>）：
    /// 解析花括号内所有向量寄存器（兼容逗号列表与 <c>v0.4s - v3.4s</c> 区间记法）以及基址与后变址写回，
    /// 发出带精确输入输出与内存效应的 <c>Opaque</c> 节点，绝不退回 <c>ClobberAll</c> 污染全部 callee-saved/sp 寄存器。
    /// </summary>
    private static MachineOperation? CreateVectorStructureMemory(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        bool isLoad)
    {
        var registers = ParseVectorRegisterList(instruction);
        if (registers.IsDefaultOrEmpty)
        {
            return null;
        }

        var memory = instruction.Operands
            .Select(operand => operand.Memory)
            .FirstOrDefault(item => item is not null);
        if (memory?.Base is not { } baseRegister)
        {
            return null;
        }

        var family = isLoad ? "vector-structure-load" : "vector-structure-store";
        var evidence = Arm64LiftContext.EvidenceFor(instruction, family);
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, family);
        attributes["base-register"] = baseRegister.CanonicalName;
        attributes["vector-count"] = registers.Length.ToString(CultureInfo.InvariantCulture);

        var isElementList = registers.All(r => r.ElementIndex is not null)
            || instruction.Operands.FirstOrDefault(o => o.Kind == OperandKind.Other)?.Text?.Contains('[') == true;
        var totalBytes = isElementList
            ? registers.Sum(r => Math.Max(1, (r.ElementWidth > 0 ? r.ElementWidth : 32) / 8))
            : registers.Sum(r => Math.Max(8, r.Width) / 8);
        attributes["size"] = totalBytes.ToString(CultureInfo.InvariantCulture);

        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        if (!isLoad)
        {
            foreach (var reg in registers)
            {
                inputs.Add(context.ReadRegister(reg, evidence));
            }
        }
        else if (isElementList)
        {
            // 按元素写入的多结构 load（如 ld2 {v0.s, v1.s}[0], [x0]）保留目标向量其余 lane，需先读旧值。
            foreach (var reg in registers)
            {
                inputs.Add(context.ReadRegister(reg, evidence));
            }
        }

        attributes["addressInput"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
        var baseValue = context.ReadRegister(baseRegister, evidence);
        inputs.Add(baseValue);
        if (memory.Index is { } indexReg)
        {
            attributes["indexInput"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
            inputs.Add(context.ReadRegister(indexReg, evidence));
        }

        // 后变址寄存器增量（如 `ld2 {v0.4s, v1.4s}, [x0], x1` 或 `[x0], #32`）。
        var postReg = instruction.Operands.Length >= 3 ? instruction.Operands[^1].Register : null;
        var postImm = instruction.Operands.Length >= 3 && instruction.Operands[^1].Kind == OperandKind.Immediate
            ? instruction.Operands[^1].Immediate
            : null;
        ValueId? postRegValue = null;
        if (postReg is not null)
        {
            postRegValue = context.ReadRegister(postReg, evidence);
            attributes["post-index-reg-input"] = inputs.Count.ToString(CultureInfo.InvariantCulture);
            inputs.Add(postRegValue.Value);
        }

        var outputs = ImmutableArray.CreateBuilder<Register>();
        if (isLoad)
        {
            outputs.AddRange(registers);
        }

        var hasPostUpdate = postImm is not null || postRegValue is not null;
        if (HasWriteBack(instruction) || hasPostUpdate)
        {
            attributes["writeback"] = "true";
            if (postImm is not null)
            {
                attributes["writeback-offset"] = postImm.Value.ToString(CultureInfo.InvariantCulture);
                attributes["post-index-step"] = postImm.Value.ToString(CultureInfo.InvariantCulture);
            }
            else if (!hasPostUpdate)
            {
                outputs.Add(baseRegister);
            }
        }

        var memIn = context.Memory;
        MemoryId? memOut = isLoad ? null : context.AdvanceMemory();
        var writtenOutputs = context.WriteRegisters(outputs.ToImmutable(), operation, evidence);

        if (postImm is not null)
        {
            var postOp = context.NextOperation();
            var step = context.Constant((ulong)postImm.Value, baseRegister.Width, evidence);
            context.EmitPostOperation(MachineOperation.Create(
                postOp,
                instruction.Address,
                0,
                instruction.Mnemonic,
                MachineOpcode.Add,
                [baseValue, step],
                context.WriteRegisters([baseRegister], postOp, evidence),
                attributes: ImmutableDictionary<string, string>.Empty.Add("synthetic", "post-index-writeback"),
                evidence: evidence));
        }
        else if (postRegValue is not null)
        {
            var postOp = context.NextOperation();
            context.EmitPostOperation(MachineOperation.Create(
                postOp,
                instruction.Address,
                0,
                instruction.Mnemonic,
                MachineOpcode.Add,
                [baseValue, postRegValue.Value],
                context.WriteRegisters([baseRegister], postOp, evidence),
                attributes: ImmutableDictionary<string, string>.Empty.Add("synthetic", "post-index-writeback"),
                evidence: evidence));
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Opaque,
            inputs.ToImmutable(),
            writtenOutputs,
            memIn,
            memOut,
            Arm64LiftContext.GetMemoryRegion(instruction),
            attributes,
            evidence);
    }

    private static ImmutableArray<Register> ParseVectorRegisterList(DecodedInstruction instruction)
    {
        var listOperand = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.RegisterList
                && !operand.RegisterList.IsDefaultOrEmpty);
        if (listOperand is not null)
        {
            return listOperand.RegisterList;
        }

        var text = instruction.Operands
            .FirstOrDefault(operand => operand.Kind == OperandKind.Other
                && !string.IsNullOrWhiteSpace(operand.Text)
                && operand.Text.Contains('{', StringComparison.Ordinal))
            ?.Text;
        return ParseVectorRegisterListFromText(text);
    }

    internal static ImmutableArray<Register> ParseVectorRegisterListFromText(string? text)
    {
        if (string.IsNullOrWhiteSpace(text))
        {
            return [];
        }

        var open = text.IndexOf('{');
        var close = open >= 0 ? text.IndexOf('}', open + 1) : -1;
        if (open < 0 || close <= open + 1)
        {
            return [];
        }

        var inner = text[(open + 1)..close];
        var result = ImmutableArray.CreateBuilder<Register>();
        if (inner.Contains('-', StringComparison.Ordinal))
        {
            var bounds = inner.Split('-', 2, StringSplitOptions.TrimEntries);
            if (bounds.Length == 2
                && TryParseVectorRegisterToken(bounds[0], out var first)
                && TryParseVectorRegisterToken(bounds[1], out var last))
            {
                var count = ((last.Index - first.Index) & 31) + 1;
                if (count is >= 1 and <= 4)
                {
                    for (var step = 0; step < count; step++)
                    {
                        var idx = (first.Index + step) & 31;
                        result.Add(first with { Name = $"v{idx}", Index = idx });
                    }
                }
            }
        }
        else
        {
            foreach (var part in inner.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries))
            {
                if (!TryParseVectorRegisterToken(part, out var reg))
                {
                    return [];
                }

                result.Add(reg);
            }
        }

        return result.ToImmutable();
    }

    private static bool TryParseVectorRegisterToken(string token, out Register register)
    {
        register = null!;
        var dot = token.IndexOf('.');
        var name = dot > 0 ? token[..dot].Trim() : token.Trim();
        if (name.Length < 2 || name[0] is not ('v' or 'V') || !int.TryParse(name[1..], out var index) || index is < 0 or > 31)
        {
            return false;
        }

        var arrangement = dot > 0 ? token[(dot + 1)..].Trim().ToLowerInvariant() : string.Empty;
        var (width, elemWidth, elemCount) = arrangement switch
        {
            "8b" => (64, 8, 8),
            "16b" => (128, 8, 16),
            "4h" => (64, 16, 4),
            "8h" => (128, 16, 8),
            "2s" => (64, 32, 2),
            "4s" => (128, 32, 4),
            "1d" => (64, 64, 1),
            "2d" => (128, 64, 2),
            "b" => (128, 8, 1),
            "h" => (128, 16, 1),
            "s" => (128, 32, 1),
            "d" => (128, 64, 1),
            _ => (128, 0, 0)
        };
        register = new Register($"v{index}", width, RegisterClass.Vector, index, null, elemWidth, elemCount);
        return true;
    }

    private static MachineOperation? TryLaneInsert(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        if (instruction.Operands.Length < 2)
        {
            return null;
        }

        var destination = instruction.Operands[0].Register;
        var source = instruction.Operands[1].Register;
        if (destination is not { ElementIndex: int lane, ElementWidth: > 0 }
            || source is null
            || lane < 0)
        {
            return null;
        }

        var evidence = Arm64LiftContext.EvidenceFor(instruction, "vector-insert");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "vector-insert");
        attributes["vector-lane"] = lane.ToString();
        attributes["vector-insert"] = "true";
        // lane 宽随目的寄存器的元素（`ins v4.s[1], v1.s[1]` 是 32 位、`mov v0.d[1], v1.d[0]` 是 64 位）：
        // 插入值的类型照抄源寄存器整体，分不出是哪一种。
        attributes["element-width"] = destination.ElementWidth.ToString(CultureInfo.InvariantCulture);
        if (source.ElementIndex is int sourceLane && sourceLane >= 0)
        {
            attributes["source-lane"] = sourceLane.ToString();
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Piece,
            [
                context.ReadRegister(destination, evidence),
                context.ReadRegister(source, evidence)
            ],
            context.WriteRegisters([destination], operation, evidence),
            attributes: attributes,
            evidence: evidence);
    }

    private static MachineOperation CreateData(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        MachineOpcode opcode,
        string family,
        bool writesFlags = false,
        bool readsFlags = false,
        bool readDestination = false,
        bool implicitZero = false,
        bool invertRight = false)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, family);
        var operation = context.NextOperation();
        var destination = DestinationRegisters(instruction, 1);
        var inputBuilder = ImmutableArray.CreateBuilder<ValueId>();
        if (implicitZero)
        {
            inputBuilder.Add(context.Constant(0, destination.FirstOrDefault()?.Width ?? 64, evidence));
        }

        if (readDestination && destination.Length > 0)
        {
            inputBuilder.Add(context.ReadRegister(destination[0], evidence));
        }

        var sourceBase = inputBuilder.Count;
        var immediateWidth = destination.FirstOrDefault()?.Width is int dstWidth and > 0 ? dstWidth : 64;
        inputBuilder.AddRange(context.ReadOperands(instruction.Operands.Skip(1), evidence, immediateWidth: immediateWidth));
        if (readsFlags)
        {
            inputBuilder.Add(context.ReadFlags(evidence));
        }

        var outputBuilder = ImmutableArray.CreateBuilder<ValueId>();
        outputBuilder.AddRange(context.WriteRegisters(destination, operation, evidence));
        if (writesFlags)
        {
            outputBuilder.Add(context.WriteFlags(operation, evidence));
        }

        var attributes = Attributes(instruction, family);
        AnnotateSimd(instruction, destination, sourceBase, attributes);
        if (opcode is MachineOpcode.FloatAdd or MachineOpcode.FloatSubtract or MachineOpcode.FloatNegate
            or MachineOpcode.FloatMultiply or MachineOpcode.FloatDivide or MachineOpcode.FloatConvert)
        {
            AnnotateFloatSourceWidth(instruction.Operands.Skip(1), attributes);
        }

        if (invertRight)
        {
            attributes["invert-rhs"] = "true";
        }

        if (Arm64LiftContext.HasImmediateShift(instruction.Operands))
        {
            attributes["immediate-shift"] = "true";
        }

        if (writesFlags)
        {
            attributes["writes-flags"] = "true";
        }

        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            opcode,
            inputBuilder,
            outputBuilder,
            attributes: attributes,
            evidence: evidence,
            inputModifier: Arm64LiftContext.ExtractRegisterModifier(instruction.Operands));
    }

    /// <summary>
    /// 纯寄存器 SIMD：默认 Opaque 会标成未知堆读写，把后面的字段转发全拦掉。
    /// <paramref name="readDestination"/> 给 BSL/BIF/BIT——目的寄存器的旧值
    /// 是掩码或其中一臂，不读就丢了 <c>Clamp</c> 的那个界。
    /// </summary>
    private static MachineOperation CreatePureOpaque(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string family,
        bool readDestination = false,
        bool readsFlags = false,
        bool writesFlags = false,
        bool implicitZero = false)
    {
        var operation = CreateData(
            context,
            instruction,
            MachineOpcode.Opaque,
            family,
            writesFlags: writesFlags,
            readsFlags: readsFlags,
            readDestination: readDestination,
            implicitZero: implicitZero);
        return operation with
        {
            Attributes = operation.Attributes.SetItem("memory.effects", "none")
        };
    }

    private static MachineOperation CreateImplicitPacOp(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string mnemonic)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "pac-implicit");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "pac-implicit");
        attributes["memory.effects"] = "none";
        var x16 = new Register("x16", 64, RegisterClass.GeneralPurpose, 16);
        var x17 = new Register("x17", 64, RegisterClass.GeneralPurpose, 17);
        var x30 = new Register("x30", 64, RegisterClass.GeneralPurpose, 30);
        var inputs = mnemonic == "xpaclri"
            ? ImmutableArray.Create(context.ReadRegister(x30, evidence))
            : ImmutableArray.Create(context.ReadRegister(x17, evidence), context.ReadRegister(x16, evidence));
        var outputs = mnemonic == "xpaclri"
            ? context.WriteRegisters([x30], operation, evidence)
            : context.WriteRegisters([x17], operation, evidence);
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Opaque,
            inputs,
            outputs,
            attributes: attributes,
            evidence: evidence);
    }

    private static MachineOperation CreateFlagOrSystemOp(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string mnemonic)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "flags-system");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "flags-system");
        attributes["memory.effects"] = "none";
        if (mnemonic == "mrs")
        {
            var dst = DestinationRegisters(instruction, 1);
            var sysreg = instruction.Operands.Length > 1 ? instruction.Operands[1].Text?.Trim() : null;
            if (!string.IsNullOrWhiteSpace(sysreg))
            {
                attributes["sysreg"] = sysreg.ToLowerInvariant();
            }

            var readsNzcv = instruction.Operands.Skip(1).Any(op =>
                string.Equals(op.Text?.Trim(), "nzcv", StringComparison.OrdinalIgnoreCase)
                || op.Register?.Class == RegisterClass.Flags);
            ImmutableArray<ValueId> mrsInputs = readsNzcv ? [context.ReadFlags(evidence)] : [];
            return MachineOperation.Create(
                operation,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Opaque,
                mrsInputs,
                context.WriteRegisters(dst, operation, evidence),
                attributes: attributes,
                evidence: evidence);
        }

        if (mnemonic == "msr")
        {
            var writesNzcv = instruction.Operands.Length > 0 && (
                string.Equals(instruction.Operands[0].Text?.Trim(), "nzcv", StringComparison.OrdinalIgnoreCase)
                || instruction.Operands[0].Register?.Class == RegisterClass.Flags);
            var msrInputs = context.ReadOperands(instruction.Operands.Skip(1), evidence);
            ImmutableArray<ValueId> msrOutputs = writesNzcv ? [context.WriteFlags(operation, evidence)] : [];
            if (writesNzcv)
            {
                attributes["writes-flags"] = "true";
            }

            return MachineOperation.Create(
                operation,
                instruction.Address,
                instruction.Size,
                instruction.Mnemonic,
                MachineOpcode.Opaque,
                msrInputs,
                msrOutputs,
                attributes: attributes,
                evidence: evidence);
        }

        // setf8/setf16 读源寄存器并仅写 NZCV；rmif/cfinv/axflag/xaflag 读（及可能操作数）并写 NZCV。
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        if (mnemonic is "rmif" or "cfinv" or "axflag" or "xaflag")
        {
            inputs.Add(context.ReadFlags(evidence));
        }

        inputs.AddRange(context.ReadOperands(instruction.Operands, evidence));
        attributes["writes-flags"] = "true";
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Opaque,
            inputs.ToImmutable(),
            [context.WriteFlags(operation, evidence)],
            attributes: attributes,
            evidence: evidence);
    }

    private static MachineOperation CreateDataCacheOp(
        Arm64LiftContext context,
        DecodedInstruction instruction)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "cache-memory");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "cache-memory");
        var inputs = context.ReadOperands(instruction.Operands, evidence);
        var memIn = context.Memory;
        var memOut = context.AdvanceMemory();
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Opaque,
            inputs,
            [],
            memIn,
            memOut,
            MemoryRegion.UnknownHeap,
            attributes,
            evidence);
    }

    private static MachineOperation CreateSupervisorCallOp(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string mnemonic)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, mnemonic);
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, mnemonic);
        attributes["clobbers"] = "x0-x18,x30,v0-v7,v16-v31,nzcv,memory";
        var inputs = ImmutableArray.CreateBuilder<ValueId>();
        inputs.AddRange(context.ReadCallArguments(evidence, out var speculativeMask));
        inputs.AddRange(context.ReadOperands(instruction.Operands, evidence));
        var memIn = context.Memory;
        var memOut = context.AdvanceMemory();
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Opaque,
            inputs.ToImmutable(),
            context.ClobberCallerSaved(operation, evidence),
            memIn,
            memOut,
            MemoryRegion.UnknownHeap,
            attributes,
            evidence,
            speculativeInputMask: speculativeMask);
    }

    private static bool IsMopsMemoryMnemonic(string mnemonic) =>
        mnemonic.StartsWith("cpy", StringComparison.Ordinal)
        || mnemonic is "setp" or "setm" or "sete" or "setpn" or "setmn" or "seten"
            or "setpt" or "setmt" or "setet" or "setptn" or "setmtn" or "setetn"
            or "setgp" or "setgm" or "setge" or "setgpn" or "setgmn" or "setgen"
            or "setgpt" or "setgmt" or "setget" or "setgptn" or "setgmtn" or "setgetn";

    private static MachineOperation CreateMopsMemoryOp(
        Arm64LiftContext context,
        DecodedInstruction instruction,
        string mnemonic)
    {
        var evidence = Arm64LiftContext.EvidenceFor(instruction, "mops-memory");
        var operation = context.NextOperation();
        var attributes = Attributes(instruction, "mops-memory");
        attributes["writeback"] = "true";
        attributes["writes-flags"] = "true";
        var inputs = context.ReadOperands(instruction.Operands, evidence);
        var destBuilder = ImmutableArray.CreateBuilder<Register>();
        foreach (var op in instruction.Operands)
        {
            if (op.Memory?.Base is { } memBase && destBuilder.All(r => r.CanonicalName != memBase.CanonicalName))
            {
                destBuilder.Add(memBase);
            }
            else if (op.Register is { Class: RegisterClass.GeneralPurpose } reg
                && !mnemonic.StartsWith("set", StringComparison.Ordinal)
                && destBuilder.All(r => r.CanonicalName != reg.CanonicalName))
            {
                destBuilder.Add(reg);
            }
            else if (op.Register is { Class: RegisterClass.GeneralPurpose } setReg
                && mnemonic.StartsWith("set", StringComparison.Ordinal)
                && op == instruction.Operands[^1]
                && destBuilder.All(r => r.CanonicalName != setReg.CanonicalName))
            {
                // set* [Xd]!, Xn!, Xs — 仅 Xd 与 Xn 被原地修改（Xs 是填充字节值不被改写）。
                continue;
            }
            else if (op.Register is { Class: RegisterClass.GeneralPurpose } countReg
                && mnemonic.StartsWith("set", StringComparison.Ordinal)
                && destBuilder.All(r => r.CanonicalName != countReg.CanonicalName))
            {
                destBuilder.Add(countReg);
            }
        }

        var outputs = ImmutableArray.CreateBuilder<ValueId>();
        outputs.AddRange(context.WriteRegisters(destBuilder, operation, evidence));
        outputs.Add(context.WriteFlags(operation, evidence));
        var memIn = context.Memory;
        var memOut = context.AdvanceMemory();
        return MachineOperation.Create(
            operation,
            instruction.Address,
            instruction.Size,
            instruction.Mnemonic,
            MachineOpcode.Opaque,
            inputs,
            outputs.ToImmutable(),
            memIn,
            memOut,
            MemoryRegion.UnknownHeap,
            attributes,
            evidence);
    }

}
