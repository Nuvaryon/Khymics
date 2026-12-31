using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

internal sealed partial class SemanticLoweringSession
{
    private SemanticExpression LowerAddress(SsaOperation operation)
    {
        var usage = _resolvers.MetadataUsages?.ResolveUsage(_source, operation);
        if (usage is { CanRewrite: true })
        {
            var evidence = operation.Evidence.Union(usage.Evidence);
            if (usage.Value.Kind == MetadataUsageKind.StringLiteral)
            {
                return new SemanticExpression.Constant(
                    usage.Value.Constant,
                    StringType(evidence),
                    evidence);
            }

            // adrp + add 算的是槽地址；ldr 读出来的才是槽里的值（LowerLoad 同名）。
            var lowered = UsageExpression(operation, usage, evidence);
            return lowered is SemanticExpression.RuntimeIntrinsic slot
                ? slot with { IsSlotAddress = true }
                : lowered;
        }

        if (usage is { Confidence: EvidenceConfidence.Candidate })
        {
            return Intrinsic(
                operation,
                $"metadata.candidate:{usage.Value.DisplayName}",
                usage.Evidence);
        }

        var got = _resolvers.Got?.ResolveGot(_source, operation);
        if (got is { CanRewrite: true })
        {
            return Intrinsic(operation, $"got.{got.Value.DisplayName}", got.Evidence);
        }

        if (got is { Confidence: EvidenceConfidence.Candidate })
        {
            return Intrinsic(
                operation,
                $"got.candidate:{got.Value.DisplayName}",
                got.Evidence);
        }

        return Intrinsic(operation, "address.unknown");
    }

    /// <summary>
    /// usage 槽的 intrinsic 名字。只写 kind 的话，读者面对 <c>metadata.method(0x61EE000)</c>
    /// 无从判断这一步取的是谁——而它往往正是紧随其后那次调用要打的靶子。名字已经落地
    /// （<c>CanRewrite</c> 要求它落地）就一并写出来。
    ///             Type 类 usage 已经带着实例化后的 <see cref="TypeKey"/>（含泛型实参），写到
    /// intrinsic 的 <c>Type</c> 上，后面 <c>object_new</c> 才能折成
    /// <c>new List&lt;OreEntity&gt;</c>。方法 inst 恰好一个 T 时同样挂上，
    /// <c>GetComponent&lt;T&gt;</c> 才能从 usage 拿到返回类型；<c>Singleton&lt;T&gt;.Instance</c>
    /// 的 T 在 class_inst，也走同一条通道。
    /// </summary>
    private SemanticExpression UsageExpression(
        SsaOperation operation,
        ProvenFact<MetadataUsageBinding> usage,
        EvidenceSet evidence)
    {
        if (usage.Value.Kind == MetadataUsageKind.Type && usage.Value.Type is { } type)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                UsageName(usage.Value),
                Inputs(operation),
                new TypeConstraint.ManagedReference(type, evidence),
                evidence) { UsageType = type };
        }

        // Unity 2021.2–6000 kIl2CppMetadataUsageFieldRva（fieldData[n]）：
        // libil2cpp GlobalMetadata.cpp 把静态 HasFieldRVA 字段的数据指针直接填进 GOT 槽；
        // Load 操作解引用槽得到 void* 数据指针，语义上等价于取该静态字段存储地址。
        if (usage.Value.Kind == MetadataUsageKind.Field
            && usage.Value.Field is { } usageField
            && usage.Value.DisplayName.StartsWith("fieldData[", StringComparison.Ordinal))
        {
            if (operation.Opcode == MachineOpcode.Load)
            {
                return new SemanticExpression.RuntimeIntrinsic(
                    "metadata.field_data",
                    [],
                    new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence),
                    evidence)
                {
                    UsageField = usageField
                };
            }

            return Intrinsic(operation, UsageName(usage.Value), usage.Evidence) with
            {
                UsageField = usageField
            };
        }

        // 方法 usage 说的实例（MethodSpec 的声明类型实参、方法实参）跟着值走：名字里只有方法定义（见 RuntimeIntrinsic.UsageMethod）。
        // 值本身是 MethodInfo*（运行时结构）：以前恰好一个类型实参的实例把那个实参写进类型格（`ref T`），降层与字段解析按 T 的布局读它，
        // 泛型虚派发前奏的 `M->slot` 成了 `T.某字段`（MoreMountains FindAutomatedTarget<MMWiggle>）。调用要的那个实参改从 UsageMethod 取
        // （SharedGenericUseFolding.UsageInstantiationArgument）。
        var instance = usage.Value.Method is { } spec && (spec.IsConstructed || spec.DeclaringType.IsConstructed) ? spec : (MethodKey?)null;
        var lowered = Intrinsic(operation, UsageName(usage.Value), usage.Evidence) with { UsageMethod = instance };
        return instance is not null && lowered.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
            ? lowered with { Type = new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence) }
            : lowered;
    }

    private static string UsageName(MetadataUsageBinding usage)
    {
        var kind = usage.Kind.ToString().ToLowerInvariant();
        return string.IsNullOrWhiteSpace(usage.DisplayName)
            ? $"metadata.{kind}"
            : $"metadata.{kind}:{usage.DisplayName}";
    }

    /// <summary>
    /// 只读段上读进浮点寄存器的 4 / 8 个字节，又被标量浮点指令当同样宽的操作数：那就是一颗 float / double 字面量。
    /// 判据是机器语义——标量浮点算术、比较、转换（ARM ARM C7.2 的 f* 指令，s / d 寄存器形式）按 IEEE 解释操作数——不看数值「像不像」
    /// 源码里会写的数（<c>(double)float.MaxValue</c> 有 17 位有效数字，照样是字面量）。只被整格存走 / 搬走的读（两颗 float 并成一次
    /// <c>ldr d</c>）不在此列：那几个字节是什么由存去的地方定。
    /// </summary>
    private bool TryLowerScalarFloatLiteral(SsaOperation operation, out SemanticExpression expression)
    {
        expression = null!;
        var size = AccessSize(operation);
        if (operation.Opcode != MachineOpcode.Load
            || operation.Outputs.Length != 1
            || size is not (4 or 8)
            || _resolvers.Constants is not { } constants
            || TryRodataAddress(operation.Outputs[0]) is not { } address
            || !constants.IsReadOnly(address, size)
            || ConsumersOf(operation.Outputs[0]) is not { } consumers
            || !consumers.Any(consumer => ReadsScalarFloat(consumer, size))
            || !constants.TryRead(address, size, out var data)
            || data.Length != size)
        {
            return false;
        }

        // 这颗字面量没经过常量池那一趟就定下了：来源记在证据里，那一趟据此知道本方法读过常量池（ConstantPoolFolding.LoweredLiteralRule）。
        // 不带地址：证据上的地址区间指的是指令，只读段的数据地址不往里放。
        var evidence = operation.Evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Instruction,
            EvidenceConfidence.Fact,
            ConstantPoolFolding.LoweredLiteralRule,
            "只读段上的字节被标量浮点指令当操作数"));
        expression = size == 8
            ? new SemanticExpression.Constant(BitConverter.ToDouble(data, 0), new TypeConstraint.Float(64, operation.Evidence), evidence)
            : new SemanticExpression.Constant(BitConverter.ToSingle(data, 0), new TypeConstraint.Float(32, operation.Evidence), evidence);
        return true;
    }

    /// <summary>
    /// 这条指令是不是标量浮点运算、源操作数是 <paramref name="size"/> 字节宽的浮点寄存器（8 → <c>d</c>，4 → <c>s</c>）。
    /// <c>fmov</c> / <c>fcsel</c> 只搬位不解释，不算；向量形式（<c>v0.2d</c>）不算。比较指令没有目的操作数，其余的第一个操作数是目的。
    /// </summary>
    private static bool ReadsScalarFloat(SsaOperation consumer, int size)
    {
        if (consumer.Attributes is not { } attributes
            || !attributes.TryGetValue("mnemonic", out var mnemonic)
            || mnemonic.Length < 3
            || mnemonic[0] != 'f'
            || mnemonic is "fmov" or "fcsel"
            || !attributes.TryGetValue("operand-text", out var text))
        {
            return false;
        }

        var operands = text.Split(',', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries);
        if (operands.Any(operand => operand.Length >= 2 && operand[0] is 'v' or '[' && (operand[0] == '[' || char.IsAsciiDigit(operand[1]))))
        {
            return false;
        }

        var view = size == 8 ? 'd' : 's';
        var first = mnemonic is "fcmp" or "fcmpe" or "fccmp" or "fccmpe" ? 0 : 1;
        for (var index = first; index < operands.Length; index++)
        {
            var operand = operands[index];
            if (operand.Length >= 2 && operand[0] == view && operand.AsSpan(1).IndexOfAnyExceptInRange('0', '9') < 0)
            {
                return true;
            }
        }

        return false;
    }

    private SemanticExpression LowerLoad(SsaOperation operation)
    {
        var usage = _resolvers.MetadataUsages?.ResolveUsage(_source, operation);
        if (usage is { CanRewrite: true })
        {
            var evidence = operation.Evidence.Union(usage.Evidence);
            if (usage.Value.Kind == MetadataUsageKind.StringLiteral)
            {
                return new SemanticExpression.Constant(
                    usage.Value.Constant,
                    StringType(evidence),
                    evidence);
            }

            // ldr 落在 GOT 槽上读到的是 usage 槽地址（IsSlotAddress），落在 usage 槽上才是槽值。
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_USAGE") == "1")
            {
                Console.Error.WriteLine(
                    $"[usage] {_source.Method} op={operation.SourceOperation}"
                    + $" off={(TryAttributeInt(operation, "displacement", out var usageOffset) ? usageOffset : -1)}"
                    + $" kind={usage.Value.Kind} slot={usage.Value.IsSlotAddress}"
                    + $" conf={usage.Confidence}/{usage.Evidence.Confidence}"
                    + $" asm={operation.Attributes?.GetValueOrDefault("operand-text")}");
            }

            var loaded = UsageExpression(operation, usage, evidence);
            return usage.Value.IsSlotAddress && loaded is SemanticExpression.RuntimeIntrinsic slot
                ? slot with { IsSlotAddress = true }
                : loaded;
        }

        if (usage is { Confidence: EvidenceConfidence.Candidate })
        {
            return Intrinsic(
                operation,
                $"metadata.candidate:{usage.Value.DisplayName}",
                usage.Evidence);
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_USAGE") == "1"
            && operation.Opcode == MachineOpcode.Load)
        {
            Console.Error.WriteLine(
                $"[usage-miss] {_source.Method} op={operation.SourceOperation}"
                + $" off={(TryAttributeInt(operation, "displacement", out var missOffset) ? missOffset : -1)}"
                + $" asm={operation.Attributes?.GetValueOrDefault("operand-text")}");
        }

        if (TryLowerScalarFloatLiteral(operation, out var literal))
        {
            return literal;
        }

        var binding = _resolvers.Fields?.ResolveField(_source, operation);
        if (binding is { CanRewrite: true }
            && TryCreateField(operation, binding.Value, binding.Evidence, out var field)
            // 枚举只有唯一的 `value__` 字段、不存在紧随其后的相邻字段：比 `value__` 更宽的访存（如 8 字节 `ldr x8, [x8]`
            // 落在曾存过 4 字节枚举的复用栈槽指针上）说明基址是指针而非枚举值，绝不能按宽读折成 `.value__`。
            && !(field.Key.Name == "value__"
                && AccessSize(operation) is > 0 and var enumAccess
                && binding.Value.StoredWidth is > 0 and var enumStored
                && enumAccess > enumStored))
        {
            // 读比字段宽（相邻字段并成一次读，含 ldrh 一次读走相邻两个 bool/byte）：宽度和起点记进证据，同宽的那次写或 lane 读据此还原相邻字段。
            if (AccessSize(operation) is 2 or 4 or 8 or 16 && binding.Value.StoredWidth is > 0 and var stored && stored < AccessSize(operation))
            {
                return field with { Evidence = WideAccessEvidence.Tag(field.Evidence, AccessSize(operation), binding.Value.Offset) };
            }

            var leaf = NarrowToAccessedLeaf(field, AccessSize(operation));
            if (ReferenceEquals(leaf, field)
                && field.Type is TypeConstraint.ManagedValue
                && AccessSize(operation) is 1 or 2 or 4
                && TruncatedLeadingScalar(
                    field,
                    AccessSize(operation),
                    operation.Attributes?.GetValueOrDefault("mnemonic") is "ldrsb" or "ldrsh" or "ldursb" or "ldursh" or "ldrsw" or "ldursw") is { } truncated)
            {
                return truncated;
            }

            return ReferenceEquals(leaf, field)
                && AccessSize(operation) is (8 or 16) and var partialBytes
                && binding.Value.StoredWidth > partialBytes
                && field.Type is TypeConstraint.ManagedValue
                ? field with { Evidence = PartialReadEvidence.Tag(field.Evidence, partialBytes) }
                : leaf;
        }

        // 数组长度没有字段定义可查（它是运行时头部的一部分），只能按布局认。
        if (TryLowerArrayLength(operation, out var length))
        {
            return length;
        }

        if (TryLowerArrayElementViaAddress(operation, out var element))
        {
            return element;
        }

        // smaddl / umaddl / madd：arr + i * klass->element_size。值类型元素宽
        // 不是 2 次幂、或编译器选了有符号长乘时，不会发 lsl。
        if (TryLowerArrayElementViaScaledProduct(operation, out element))
        {
            return element;
        }

        // 基址来自数组分配、偏移是常量：读的是元素里的某个字段。
        if (TryLowerArrayAllocationSlot(operation, out var readSlot))
        {
            return readSlot;
        }

        // 基址的类型已经是数组（字段、参数、铺过类型的局部）、偏移是常量：写死下标的元素读。
        if (TryLowerTypedArrayElement(operation, out var typedElement))
        {
            return typedElement;
        }

        // 偏移落在某个值类型字段内部：`this.pos.x` 这种嵌套读。
        if (binding is not { CanRewrite: true } && TryNestedValueField(operation, out var nestedRead))
        {
            return nestedRead;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LOADOP") == "1")
        {
            var observed = TryAttributeInt(operation, "addressInput", out var traceIndex)
                && traceIndex >= 0
                && traceIndex < operation.Inputs.Length
                    ? Value(operation.Inputs[traceIndex])
                    : null;
            Console.Error.WriteLine(
                $"[loadop] {operation.SourceOperation} off="
                + $"{(TryAttributeInt(operation, "displacement", out var tracedOffset) ? tracedOffset : -1)}"
                + $" size={AccessSize(operation)}"
                + $" inferred={(_inferred.Count)}"
                + $" recvType={observed?.Type}"
                + $" recvKind={observed?.GetType().Name}"
                + $" intrinName={(observed as SemanticExpression.RuntimeIntrinsic)?.Name ?? "-"}");
            // 归因用：基址这个 SSA 值是**谁定义的**。没有这条，只能猜"局部为什么没类型"；
            // 有了它就能按来源分类（槽重载 / 调用结果 / 字段读 / csel / φ …）。
            if (TryAttributeInt(operation, "addressInput", out var provenanceIndex)
                && provenanceIndex >= 0
                && provenanceIndex < operation.Inputs.Length)
            {
                var addressId = operation.Inputs[provenanceIndex];
                _source.Values.TryGetValue(addressId, out var addressValue);
                var definition = Definition(addressId);
                var definitionInputs = definition is null
                    ? "-"
                    : string.Join(
                        ",",
                        definition.Inputs.Select(input =>
                            Definition(input)?.Opcode.ToString() ?? "入口值"));
                Console.Error.WriteLine(
                    $"[loadop-def] {operation.SourceOperation}"
                    + $" defOp={definition?.Opcode.ToString() ?? "无(入口值)"}"
                    + $" var={addressValue?.Variable ?? "-"}#{addressValue?.Version ?? -1}"
                    + $" w={addressValue?.Width ?? -1}"
                    + $" defIns=[{definitionInputs}]"
                    + $" defAttrs={(definition?.Attributes is { Count: > 0 } attributes
                        ? string.Join(";", attributes.Select(pair => $"{pair.Key}={pair.Value}"))
                        : "-")}");
            }
        }

        // ldr q 是 16 字节。收成 load.unknown 会被常量池按首个 float 折掉，
        // 同一颗 q 里后面的相邻字段字面量就没了。
        // 诊断（默认关，IL2CPP_TRACE_TYPEINFO=1）：klass 布局偏移（184/224）的接收者到底是什么。
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEINFO") == "1"
            && TryAttributeInt(operation, "displacement", out var klassProbeOffset)
            && klassProbeOffset is 184 or 224
            && TryAttributeInt(operation, "addressInput", out var klassProbeIndex)
            && klassProbeIndex >= 0
            && klassProbeIndex < operation.Inputs.Length)
        {
            var probeValue = operation.Inputs[klassProbeIndex];
            var probeExpression = Value(probeValue);
            var probeDefinition = Definition(probeValue);
            var probeKind = probeExpression.GetType().Name;
            var probeName = (probeExpression as SemanticExpression.RuntimeIntrinsic)?.Name ?? "-";
            var definitionKind = probeDefinition?.Opcode.ToString() ?? "-";
            var definitionText = probeDefinition is null ? "-" : string.Join(",", probeDefinition.Inputs.Select(input =>
                (Value(input) as SemanticExpression.RuntimeIntrinsic)?.Name ?? Value(input).GetType().Name));
            var definingUsage = probeDefinition is null
                ? null
                : _resolvers.MetadataUsages?.ResolveUsage(_source, probeDefinition);
            var usageText = definingUsage is { } resolvedUsage
                ? $"{resolvedUsage.Value.Kind}/{(resolvedUsage.CanRewrite ? "fact" : "cand")}/{resolvedUsage.Value.DisplayName}"
                : "none";
            Console.Error.WriteLine(
                $"[typeinfo] {_source.Method} off={klassProbeOffset} recvExpr={probeKind} recvName={probeName}"
                + $" recvType={probeExpression.Type}"
                + $" defOp={definitionKind} defUsage={usageText} defInputs={definitionText}");
        }

        var access = AccessSize(operation);

        // 宽读只用了 s 视图：`ldr q1, [sp, #32]` 把跨调用按 q 溢出的 float 读回，读出的值只给 `fadd s1, s1, s0` 用——
        // 用到的只是低 4 字节（ARM ARM 的 SIMD&FP 寄存器视图），其余 12 字节没人读，按 4 字节的 float 读降。
        // 按 16 字节读的话，这段帧被栈着色分给了另外几颗 float，帧变量恢复认不出「只取首 lane」，留下
        // `num2 = (float)load.compound(num2, 0) + …`（g3 WaveformGenerator.Generate）。与写方向的 WithZeroUpperLane 对称。
        if (access is 8 or 16 && ScalarViewOnly(operation))
        {
            return new SemanticExpression.RuntimeIntrinsic(
                LoadUnknownTrace.Name("LowerLoad"),
                Inputs(operation),
                new TypeConstraint.Float(32, operation.Evidence),
                operation.Evidence)
            {
                AccessWidth = 4
            };
        }

        var name = access >= 16 ? "load.compound" : LoadUnknownTrace.Name("LowerLoad");
        // 宽访存的语义载荷：解析结果挂在名字旁边。字段宽度取不到就给 0——0 永不等于访问宽度，
        // "宽度自洽"的谓词对所有消费者保持不命中，所以装载荷这一步在构造上零行为差异。
        var payload = access >= 16 && binding is { } bound
            ? new ResolvedAccess(bound.Value.Field, bound.Value.StoredWidth, access)
            : (ResolvedAccess?)null;

        // 宽访存整体取用：判据只有一条——候选字段的【元数据存储宽度】与访问宽度相等。
        // 宽度相等是这条安全的原因，也是它不可能是"按形状补规则"的原因：它问的是
        // (声明类型, 位移) → 字段 → 布局宽度 这个三元，与脚本、类型名、指令形状都无关。
        // 上一季那次全程序同偏移假命中（XmlElement 上命中 4 字节的 m_underlineColorStack）
        // 在这里被宽度直接挡掉。
        if (payload is { } whole
            && whole.FieldWidth > 0
            && whole.FieldWidth == whole.AccessWidth
            && binding is { } wholeBinding
            && TryCreateField(operation, wholeBinding.Value, wholeBinding.Evidence, out var wholeField))
        {
            return wholeField;
        }

        if (access >= 16
            && Environment.GetEnvironmentVariable("IL2CPP_TRACE_RESIDUE") == "1")
        {
            // 宽访存为什么没解析出来：绑定的状态、偏移、接收者当时的类型。
            Console.Error.WriteLine(
                $"[wide] size={access}"
                + $" binding={(binding is { } wideBinding ? wideBinding.Confidence.ToString() : "null")}"
                + $" field={binding?.Value.Field.ToString() ?? "-"}"
                + $" off={(TryAttributeInt(operation, "displacement", out var wideOffset) ? wideOffset : -1)}"
                + $" recv={(Receiver(operation)?.Type.ToString() ?? "-")}"
                // 归因用：**宿主类型认不认得出来**。binding=null 时它决定下一步是去补类型
                // （宿主未知 ⇒ 类型层）还是去补字段表（宿主已知 ⇒ 解析层）。
                + $" owner={DescribeOwnerForTrace(Receiver(operation))}");
        }
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FIELD") == "1"
            && TryAttributeInt(operation, "displacement", out var traceOffset)
            && traceOffset is >= 180 and <= 250)
        {
            Console.Error.WriteLine(
                $"[load] {operation.SourceOperation} off={traceOffset} -> {name}");
        }
        // `ldr s` 的目的寄存器在 SSA 里常还是 Unknown。不标成 float，
        // Vector3 起点那一读就分不清是 .x 还是整颗 HFA。
        if (ScalarFloatAccess(operation, access) is { } scalar
            && OutputType(operation) is TypeConstraint.Unknown)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                name,
                Inputs(operation),
                scalar,
                operation.Evidence)
            {
                AccessWidth = access
            };
        }

        // `ldr d` 是两个 4 字节字面量或一颗 double，不是通用寄存器上的指针。
        // 标成 float64 之后，常量池才不会只取前 4 字节把后一半丢掉。
        // 访问宽度同样要带着：按 12 字节 Vector3 整颗读只读段时，读了几格由它定（x/y 是一个 ldr d，z 另读另存）。
        if (access == 8
            && IsSimdPairLoad(operation)
            && OutputType(operation) is TypeConstraint.Unknown)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                name,
                Inputs(operation),
                new TypeConstraint.Float(64, operation.Evidence),
                operation.Evidence)
            {
                AccessWidth = access
            };
        }

        return Intrinsic(operation, name) with { Access = payload };
    }

    /// <summary>
    /// <c>ldr s</c> 的访问宽度是 4，目的名仍是 <c>vN</c>。<c>ldr w</c> 也是 4 字节，
    /// 但是通用寄存器，不能标成 float。8 字节的 <c>ldr d</c> 是 xy 对，不收成 double。
    /// </summary>
    private static TypeConstraint? ScalarFloatAccess(SsaOperation operation, int access)
    {
        if (access != 4
            || operation.Outputs.Length != 1
            || operation.Attributes?.GetValueOrDefault("pair") == "true"
            || !IsScalarFloatOperand(operation.Attributes?.GetValueOrDefault("operand-text")))
        {
            return null;
        }

        return new TypeConstraint.Float(32, operation.Evidence);
    }

    /// <summary><c>ldr d0, [xN, #off]</c> 的目的寄存器是向量，不是 <c>x</c>/<c>w</c>。</summary>
    private static bool IsSimdPairLoad(SsaOperation operation)
    {
        var text = operation.Attributes?.GetValueOrDefault("operand-text");
        if (string.IsNullOrWhiteSpace(text))
        {
            return false;
        }

        var head = text.TrimStart();
        return head.Length >= 2 && head[0] is 'd' or 'q' or 'v' && char.IsDigit(head[1]);
    }

    /// <summary><c>ldr s0, [xN, xM]</c> 的操作数文本以 <c>s</c> 寄存器开头。</summary>
    private static bool IsScalarFloatOperand(string? text)
    {
        if (string.IsNullOrWhiteSpace(text))
        {
            return false;
        }

        var head = text.TrimStart();
        return head.Length >= 2 && head[0] == 's' && char.IsDigit(head[1]);
    }

    private void LowerStore(
        SsaOperation operation,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        // 栈槽上的 lane 一致性：存进去的是"每条 lane 同值"的标量时记下来，
        // 之后从同一个槽读回来时装回值上（同时处理 stp 第二条 lane 与重叠字节区间失效）。
        var isPairStore = TryAttributeInt(operation, "addressInput", out var storeAddrIdx)
            && storeAddrIdx == 2
            && operation.Inputs.Length >= 3;
        if (isPairStore)
        {
            NoteSlotBroadcast(operation, Value(operation.Inputs[0]), Value(operation.Inputs[1]));
        }
        else if (ValueInput(operation) is { } broadcastValue)
        {
            NoteSlotBroadcast(operation, Value(broadcastValue));
        }
        else
        {
            NoteSlotBroadcast(operation, null);
        }

        if (TraceArrayStores)
        {
            TraceArrayState(operation, "pre");
        }

        if (operation.Attributes?.GetValueOrDefault("compound") == "true")
        {
            // 载荷只能顺手记：这里再调一次 ResolveField 会改动解析器的内部状态
            // （实测 g1 残差 212→216），所以宽存储的载荷留到解析侧统一补。

            // 基址来自数组分配、偏移是常量：一条成对存储写的是元素里连续的两个字段。
            if (TryLowerArrayAllocationSlots(operation, out var elementSlots))
            {
                foreach (var assignment in elementSlots)
                {
                    statements.Add(assignment);
                }

                return;
            }

            // `str q0, [arr, x21, lsl #4]`：16 字节元素的下标寻址，和标量的下标写是同一回事——下标按指令移位、先减掉 32 字节的数组头
            // （`arr[x21 - 2]`）。落成 store.compound 时下标寄存器顶在位移的位置上、移位丢了，后面折成 `arr[x21]`，整段错开两个元素
            // （PopShaderEffectManager.LateUpdate 清零的循环写成了 `for (i = 2; i - 2 < shaderPopData.Length; i++) shaderPopData[i] = …`）。
            if (TryLowerArrayElementStoreIndexed(operation, out var indexedCompound))
            {
                statements.Add(indexedCompound);
                return;
            }

            // 同一条 `str q0, [p, xi, lsl #4]`，p 却是数组之外的派生地址（循环外提的 `&arr[K]` = arr + K·16 + 32，g3 MeshUtility.MakeDoublesidedHalf
            // 的 `tangents[half + i] = tangents[i]`）：和标量的下标写一样把移位留在 store.unknown 里按字节位移去折。退成 store.compound 时
            // 下标顶在位移的位置上、移位丢了，元素号与字节位移混在一起（写成 `(num4 + tangents)[num]`）。
            if (TryLowerScaledIndexStore(operation, out var scaledCompound))
            {
                statements.Add(scaledCompound);
                return;
            }

            if (!isPairStore
                && StoresLoadedValue(operation)
                && _resolvers.Fields?.ResolveField(_source, operation) is { CanRewrite: true } wideCopyBinding
                && wideCopyBinding.Value.ValueInputIndex is { } wideCopyValIdx
                && TryInput(operation, wideCopyValIdx, out var wideCopyVal)
                && TryCreateField(operation, wideCopyBinding.Value, wideCopyBinding.Evidence, out var wideCopyField)
                && TrySplitWideFieldCopy(
                    operation,
                    wideCopyBinding.Value,
                    wideCopyValIdx,
                    wideCopyField,
                    wideCopyVal,
                    operation.Evidence.Union(wideCopyBinding.Evidence),
                    statements) is { } wideCopies)
            {
                foreach (var copy in wideCopies)
                {
                    statements.Add(copy);
                }

                return;
            }

            // 这里退成 intrinsic 不只是「暂时认不出」：下游有 pass 按 compound 的形状认东西
            // （<c>CollectionCountFolding</c> 剥 <c>List&lt;T&gt;.Clear()</c> 内联留下的
            // <c>Array.Clear</c> 就是一例）。把成对存储拆成两条字段赋值试过一次——判据本身
            // 是安全的（偏移精确压在字段起点才折），但语句形态一变，那些 pass 的匹配就失效，
            // 反而放出了错误的 <c>Array.Clear</c>。要动这条路得先把依赖 compound 形状的
            // pass 一起改。
            var compoundArguments = WithZeroUpperLane(operation, ExpandReplicatedVectors(NarrowPairFloatSlots(operation), AccessSize(operation)));
            statements.Add(new SemanticStatement.StoreIntrinsic(
                "store.compound",
                compoundArguments,
                PairStrideEvidence(operation))
            {
                AccessWidth = AccessSize(operation),
                ValueCount = StoredValueCount(operation, compoundArguments.Length),
                ZeroFrom = ZeroFromOf(operation)
            });
            return;
        }

        // 元素赋值先认：下标寻址的地址不属于任何字段，交给字段解析只会落成 unknown。
        if (TryLowerArrayElementStoreIndexed(operation, out var indexedStore))
        {
            statements.Add(indexedStore);
            return;
        }

        if (TryLowerArrayElementStore(operation, out var elementStore))
        {
            statements.Add(elementStore);
            return;
        }

        if (TryLowerArrayElementStoreViaScaledProduct(operation, out elementStore))
        {
            statements.Add(elementStore);
            return;
        }

        // 基址还不是托管数组时，str [buf, i, lsl #k] 仍要留下移位。
        // 字段解析会把这次写收成偏移 0 的字段（NativeArray.m_Buffer 就是这样）。
        // 移位留在 store.unknown 里，后面按元素宽收成 buf[i] = v。
        if (TryLowerScaledIndexStore(operation, out var scaledStore))
        {
            statements.Add(scaledStore);
            return;
        }

        // 基址来自数组分配、偏移是常量：写的是元素里的某个字段。
        if (TryAttributeInt(operation, "valueInput", out var slotValueIndex)
            && TryInput(operation, slotValueIndex, out var slotValue)
            && TryLowerArrayAllocationSlot(operation, out var writtenSlot))
        {
            statements.Add(new SemanticStatement.Assign(
                writtenSlot,
                StoredLane(operation, slotValue),
                operation.Evidence));
            return;
        }

        // 基址的类型已经是数组、偏移是常量：写死下标的元素写。
        if (TryAttributeInt(operation, "valueInput", out var typedValueIndex)
            && TryInput(operation, typedValueIndex, out var typedValue)
            && TryLowerTypedArrayElement(operation, out var typedTarget))
        {
            statements.Add(new SemanticStatement.Assign(
                typedTarget,
                StoredLane(operation, typedValue),
                operation.Evidence));
            return;
        }

        // 诊断（IL2CPP_TRACE_ARRAY=1）：到达字段解析前仍未被元素写路径认领的 store，
        // 重放 TryLowerTypedArrayElement 的判定链，打印每一步结果找拒绝点。
        if (TraceArrayStores)
        {
            TraceArrayState(operation, "post");
        }

        var binding = _resolvers.Fields?.ResolveField(_source, operation);
        if (TraceArrayStores)
        {
            Console.Error.WriteLine(
                $"[arr] field {operation.SourceOperation}\t"
                + (binding is null
                    ? "null"
                    : $"{binding.Confidence}:{binding.Value.Field}"));
        }
        if (binding is { CanRewrite: true }
            && binding.Value.ValueInputIndex is { } valueIndex
            && TryInput(operation, valueIndex, out var value)
            && TryCreateField(operation, binding.Value, binding.Evidence, out var field))
        {
            var evidence = operation.Evidence.Union(binding.Evidence);
            if (TrySplitPackedByteStores(operation, binding.Value, field, value, evidence)
                is { } split)
            {
                foreach (var statement in split)
                {
                    statements.Add(statement);
                }

                return;
            }

            // ldr d / str d 一次搬两个相邻 int，再 smax v.2s。只写成第一个字段会丢掉下一个。
            if (TrySplitVectorIntegerClamp(operation, binding.Value, field, value, evidence, statements)
                is { } clamps)
            {
                foreach (var statement in clamps)
                {
                    statements.Add(statement);
                }

                return;
            }

            // 同宽的一次读、一次写整段搬运横跨好几个相邻字段（clang 把相邻字段的拷贝并成 ldr d / str d、ldr q / str q）：
            // 只写成第一个字段会丢掉后面的。
            if (TrySplitWideFieldCopy(operation, binding.Value, valueIndex, field, value, evidence, statements)
                is { } copies)
            {
                foreach (var statement in copies)
                {
                    statements.Add(statement);
                }

                return;
            }

            if (TrySplitInstanceImageStore(operation, binding.Value, field, value, evidence) is { } literals)
            {
                foreach (var statement in literals)
                {
                    statements.Add(statement);
                }

                return;
            }

            if (TrySplitWideFieldStore(operation, binding.Value, field, value, evidence) is { } pieces)
            {
                foreach (var statement in pieces)
                {
                    statements.Add(statement);
                }

                return;
            }

            if (TrySplitStaticImageStore(operation, binding.Value, field, value, evidence) is { } statics)
            {
                foreach (var statement in statics)
                {
                    statements.Add(statement);
                }

                return;
            }

            if (TryValueImageFieldStore(operation, NarrowToAccessedLeaf(field, AccessSize(operation)), value, evidence) is { } image)
            {
                foreach (var statement in image)
                {
                    statements.Add(statement);
                }

                return;
            }

            // 一次清零比起点字段宽、又盖到后面字段的一部分（clang 把相邻字段的清零并成不按字段边界对齐的宽写，
            // `stur xzr, [x19, #0x34]` 盖 int 的 position 和引用 target 的低半）：只写成起点字段会把后面几个字节的清零悄悄丢掉。
            // 留成原样，由 UnknownStoreFolding 把同一对象上的一串清零按字节区间合起来对回字段。
            if (IsIntegerZero(value) && OverrunsIntoAnotherField(operation, binding.Value, field))
            {
                statements.Add(new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    StoredLaneArguments(operation),
                    evidence)
                {
                    AccessWidth = AccessSize(operation),
                    ValueCount = StoredValueCount(operation, operation.Inputs.Length)
                });
                return;
            }

            if (TrySplitPartialAggregateLaneStore(operation, field, value, evidence) is { } lanes)
            {
                foreach (var statement in lanes)
                {
                    statements.Add(statement);
                }

                return;
            }

            // 上面哪种拆法都不认、写又比起点字段宽、盖到了后面的字段（`ldr d0, [rodata]; stur d0, [static_fields, #0xa4]` 一次写两个
            // 相邻静态 int）：值在这里常常还说不清（寄存器要等代入、常量池才落成字面量），写成起点字段就把后面字段的写悄悄丢了。
            // 留成原样，由 UnknownStoreFolding 按字节区间对回字段；对不回就是看得见的残留，不是丢掉的写。
            if (OverrunsIntoAnotherField(operation, binding.Value, field))
            {
                statements.Add(new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    StoredLaneArguments(operation),
                    evidence)
                {
                    AccessWidth = AccessSize(operation),
                    ValueCount = StoredValueCount(operation, operation.Inputs.Length)
                });
                return;
            }

            var accessed = NarrowToAccessedLeaf(field, AccessSize(operation));
            TraceNarrowWrite(operation, accessed, value);
            // 写比落点上的值类型字段窄、又不是正好盖住它开头的某一层（`str x8, [this, #12]` 写 12 字节 { float x, y, z } 的前 8 字节）：
            // 不是整颗赋值，写成整颗就把宽度丢了——后面只能猜它是首字段还是整颗（g1 FoodObjectSerializationData..ctor 的 FoodRotEuler 丢了 y）。
            // 留成原样（带宽度），由 UnknownStoreFolding 按字节区间逐叶子对回字段。
            if (WritesPartOfAnAggregate(operation, accessed, value))
            {
                statements.Add(new SemanticStatement.StoreIntrinsic(
                    "store.unknown",
                    StoredLaneArguments(operation),
                    evidence)
                {
                    AccessWidth = AccessSize(operation),
                    ValueCount = StoredValueCount(operation, operation.Inputs.Length)
                });
                return;
            }

            statements.Add(new SemanticStatement.Assign(
                accessed,
                StoredLane(operation, value),
                evidence));
            return;
        }

        // 偏移落在某个值类型字段内部：`this.pos.x = v` 这种嵌套写。
        if (binding is not { CanRewrite: true }
            && TryAttributeInt(operation, "valueInput", out var nestedValueIndex)
            && TryInput(operation, nestedValueIndex, out var nestedValue)
            && TryNestedValueField(operation, out var nestedTarget))
        {
            // 落在嵌套值类型里的 `stur d3, [_bounds.m_Extents]` 也只写两条 lane，和直接字段同一条判据：整颗赋值后面补 0，先写好的 z 就被清了。
            if (nestedTarget is SemanticExpression.Field nestedField
                && TrySplitPartialAggregateLaneStore(operation, nestedField, nestedValue, operation.Evidence) is { } nestedLanes)
            {
                foreach (var statement in nestedLanes)
                {
                    statements.Add(statement);
                }

                return;
            }

            TraceNarrowWrite(operation, nestedTarget, nestedValue, nested: true);
            statements.Add(new SemanticStatement.Assign(
                nestedTarget,
                StoredLane(operation, nestedValue),
                operation.Evidence));
            return;
        }

        // 诊断（默认关，IL2CPP_TRACE_STORE=1）：store 兜底的现场。
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STORE") == "1")
        {
            Console.Error.WriteLine(
                $" [store] {_source.Method} size={AccessSize(operation)}"
                + $" lane={operation.Attributes?.GetValueOrDefault("vector-lane") ?? "-"}"
                + $" ins={operation.Inputs.Length}"
                + $" bound={(binding is null ? "no" : "yes")}");
        }

        var evidenceUnknown = binding is null
            ? operation.Evidence
            : operation.Evidence.Union(binding.Evidence);
        statements.Add(new SemanticStatement.StoreIntrinsic(
            "store.unknown",
            StoredLaneArguments(operation),
            evidenceUnknown)
        {
            AccessWidth = AccessSize(operation),
            ValueCount = StoredValueCount(operation, operation.Inputs.Length)
        });
    }

    /// <summary>
    /// 写下去的值在实参表里占前几个：地址之前的输入个数（<c>addressInput</c>，写指令内存操作数之前的数据寄存器数；<c>str</c> 1、<c>stp</c> 2），
    /// 实参表按 lane 展开过时多出来的也是值。量不出为 0。
    /// </summary>
    private static int StoredValueCount(SsaOperation operation, int arguments) =>
        TryAttributeInt(operation, "addressInput", out var address) && address > 0 && address <= operation.Inputs.Length
            ? Math.Max(0, arguments - (operation.Inputs.Length - address))
            : 0;

    private static readonly bool TraceArrayStores =
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_ARRAY") == "1";

    /// <summary>
    /// 诊断（IL2CPP_TRACE_ARRAY=1）：重放数组元素写路径的判定链。
    /// <c>pre</c> 在各数组路径尝试之前、<c>post</c> 在全部拒绝之后；同一 store 的
    /// 前后两行与成功样本的一行一对照，就能看出是哪一步（属性缺失 / 类型没铺到 /
    /// 元素认不出）把它推给了字段解析。
    /// </summary>
    private void TraceArrayState(SsaOperation operation, string phase)
    {
        if (operation.Opcode != MachineOpcode.Store)
        {
            return;
        }

        var receiverIndex = TryAttributeInt(operation, "addressInput", out var addressInput)
            ? addressInput
            : 0;
        if (receiverIndex < 0 || receiverIndex >= operation.Inputs.Length)
        {
            return;
        }

        var valueIndex = TryAttributeInt(operation, "valueInput", out var configured)
            ? configured
            : -1;
        var displacement = TryAttributeInt(operation, "displacement", out var offset)
            ? offset
            : -1;
        var baseExpression = Value(operation.Inputs[receiverIndex]);
        var single = ManagedArrayType.IsSingleDimensional(baseExpression.Type);
        var allocated = AllocatedArrayBase(operation.Inputs[receiverIndex], operation.Evidence);
        var effective = allocated ?? baseExpression;
        var hasElement = ManagedArrayType.TryElement(effective.Type, out var element);
        var stride = hasElement ? ElementStride(element) : null;
        var attrs = operation.Attributes is { Count: > 0 } map
            ? string.Join(",", map.Select(pair => $"{pair.Key}={pair.Value}"))
            : "-";
        Console.Error.WriteLine(
            $"[arr] {phase} {operation.SourceOperation}\tdisp={displacement}\tvi={valueIndex}"
            + $"\tbaseIdx={receiverIndex}\tsingle={single}"
            + $"\talloc={(allocated is not null ? "yes" : "no")}"
            + $"\tbaseType={FormatTraceType(baseExpression.Type)}"
            + $"\teffType={FormatTraceType(effective.Type)}"
            + $"\telem={(hasElement ? FormatTraceType(element) : "-")}"
            + $"\tstride={(stride is { } s ? s.ToString(CultureInfo.InvariantCulture) : "-")}"
            + $"\tattrs={attrs}");
    }

    /// <summary>归因用：这次宽访存的宿主类型（实例字段表按它查）。</summary>
    private string DescribeOwnerForTrace(SemanticExpression? receiver)
    {
        if (receiver is null)
        {
            return "-";
        }

        var current = receiver;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current.Type is TypeConstraint.ManagedReference { Type: { } reference })
            {
                return reference.Name;
            }

            if (current.Type is TypeConstraint.ManagedValue { Type: { } value })
            {
                return "val " + value.Name;
            }

            if (current is SemanticExpression.Local local
                && _knownValues.TryGetValue(new SsaValueId(local.Id), out var defined))
            {
                current = defined;
                continue;
            }

            break;
        }

        return "?" + current.Type.GetType().Name;
    }

    private static string FormatTraceType(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } reference } => $"ref {reference.Name}",
        TypeConstraint.ManagedByRef { Type: { } byRef } => $"byref {byRef.Name}",
        TypeConstraint.ManagedValue { Type: { } value } => $"val {value.Name}",
        TypeConstraint.Integer { Width: var width, Signedness: var signed } =>
            $"i{width}/{signed}",
        TypeConstraint.Unknown => "?",
        _ => type.GetType().Name
    };

    /// <summary>
    /// <c>st1 {v.s}[i], [addr]</c> 的值输入是整颗向量。写出去的只有第 i 条 lane。
    /// </summary>
    private SemanticExpression StoredLane(SsaOperation operation, SemanticExpression value)
    {
        if (operation.Attributes?.GetValueOrDefault("vector-lane") is not { } text
            || !int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out var lane)
            || lane < 0)
        {
            return value;
        }

        var bits = operation.Attributes.GetValueOrDefault("element-width") is { } widthText
            && int.TryParse(widthText, NumberStyles.None, CultureInfo.InvariantCulture, out var parsed)
            && parsed is 8 or 16 or 32 or 64
                ? parsed
                : 32;
        TypeConstraint type = bits >= 32
            ? new TypeConstraint.Float(bits, operation.Evidence)
            : new TypeConstraint.Integer(bits, Signedness.Unknown, operation.Evidence);
        return new SemanticExpression.RuntimeIntrinsic(
            LoadUnknownTrace.Name("StoredLane", "load.compound_part"),
            [
                value,
                new SemanticExpression.Constant(
                    (long)lane,
                    new TypeConstraint.Integer(32, Signedness.Signed, operation.Evidence),
                    operation.Evidence)
            ],
            type,
            operation.Evidence);
    }

    private ImmutableArray<SemanticExpression> StoredLaneArguments(SsaOperation operation)
    {
        var arguments = Inputs(operation);
        if (operation.Attributes?.ContainsKey("vector-lane") != true
            || !TryAttributeInt(operation, "valueInput", out var index)
            || index < 0
            || index >= arguments.Length)
        {
            return arguments;
        }

        return arguments.SetItem(index, StoredLane(operation, arguments[index]));
    }

    /// <summary>
    /// <c>stp</c> 两条寄存器等宽。值的语义类型经常比寄存器窄
    /// （<c>mov s</c> 只改低 lane，后面仍按 <c>q</c> 存），步长必须以指令宽度为准。
    /// </summary>
    private static EvidenceSet PairStrideEvidence(SsaOperation operation)
    {
        var evidence = operation.Evidence;
        if (operation.Attributes?.GetValueOrDefault("pair") != "true")
        {
            return evidence;
        }

        var size = AccessSize(operation);
        if (size is not (8 or 16 or 32))
        {
            return evidence;
        }

        return evidence.Add(new EvidenceRef(
            EvidenceSourceKind.Derived,
            EvidenceConfidence.Fact,
            "abi.pair-stride",
            (size / 2).ToString(CultureInfo.InvariantCulture)));
    }

    /// <summary>
    /// <c>dup</c> / <c>movi</c> / <c>mvni</c> 的多通道结果再整寄存器存出去。
    /// 两条 float lane 是 <c>new Vector2(s, s)</c>，四条是 <c>Vector4</c>。
    /// 存不下全部通道的窄写保持原样，标量读取仍能剥回这一条。
    /// </summary>
    private static ImmutableArray<SemanticExpression> ExpandReplicatedVectors(
        ImmutableArray<SemanticExpression> arguments,
        int storeBytes)
    {
        if (storeBytes < 8)
        {
            return arguments;
        }

        var changed = false;
        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            if (ReplicatedVector(builder[index], storeBytes) is { } vector)
            {
                builder[index] = vector;
                changed = true;
            }
        }

        return changed ? builder.ToImmutable() : arguments;
    }

    private static SemanticExpression? ReplicatedVector(SemanticExpression value, int storeBytes)
    {
        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.lane_splat" or "arm64.dup",
                Arguments: [var scalar]
            })
        {
            return null;
        }

        var lanes = value.Type is TypeConstraint.Float { Width: >= 128 } ? 4
            : value.Type is TypeConstraint.Float { Width: >= 64 } ? 2
            : 0;
        if (lanes == 0 || storeBytes < lanes * 4)
        {
            return null;
        }

        scalar = FloatLane(scalar);
        if (scalar.Type is not TypeConstraint.Float { Width: <= 32 })
        {
            return null;
        }

        var name = lanes == 2 ? "Vector2" : "Vector4";
        var key = new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", name);
        var components = ImmutableArray.CreateBuilder<SemanticExpression>(lanes);
        for (var lane = 0; lane < lanes; lane++)
        {
            components.Add(scalar);
        }

        return new SemanticExpression.NewObject(
            key,
            components.ToImmutable(),
            new TypeConstraint.ManagedValue(key, value.Evidence),
            value.Evidence);
    }

    private static SemanticExpression FloatLane(SemanticExpression scalar)
    {
        if (scalar.Type is TypeConstraint.Float { Width: <= 32 }
            || scalar is SemanticExpression.Constant { Value: float })
        {
            return scalar;
        }

        if (scalar is SemanticExpression.Constant constant
            && ConstantPoolFolding.TryIntegerBitsForEmit(constant.Value) is { } bits
            && ConstantPoolFolding.TryNiceFloat(bits) is { } nice)
        {
            return new SemanticExpression.Constant(
                nice,
                new TypeConstraint.Float(32, scalar.Evidence),
                scalar.Evidence);
        }

        return scalar;
    }

    /// <summary>
    /// <c>str dN</c> / <c>str qN</c> 写 8 / 16 字节，而 vN 的每个到达定义都只写了 s 视图（<c>ldr s0, [x26, #52]</c>、<c>fmov s0, #-1.5</c>、标量浮点运算）：
    /// 写 SIMD&amp;FP 寄存器的标量视图时 32 位以上清零（ARM ARM），这一句写下的就是「这颗 float，其余字节全是 +0f」——
    /// clang 拿它一句造出 <c>new Vector2(z, 0f)</c>（bdg BrickModel.AddMonster：<c>fmov s0, #-1.5</c> / <c>ldr s0</c> 汇合后 <c>str q0, [sp, #16]</c>）。
    /// 只记成一颗 f32 的话，其余字节没有来历，帧变量恢复把这一格认成 Vector2 后写不进去，留下 <c>store.compound(z, vector2, 0)</c>（dev130 起）。
    /// 写成与 <c>stp s0, s_zero</c> 同形的多路（值、0f…，每路 4 字节）。调用的返回值不算：AAPCS64 只规定 s0，高位未定义（<see cref="UpperZeroAtEveryDefinition"/>）。
    /// </summary>
    private ImmutableArray<SemanticExpression> WithZeroUpperLane(SsaOperation operation, ImmutableArray<SemanticExpression> arguments)
    {
        // IL2CPP_TRACE_ZEROLANE=1：d / q 寄存器的单寄存器写逐条报判据（操作数文本、值的位置、高位是否处处清零、各来源的指令）。
        if (TraceZeroLane && operation.Attributes?.GetValueOrDefault("operand-text") is ['d' or 'q', ..] && operation.Attributes?.GetValueOrDefault("pair") != "true")
        {
            var hasValue = TryAttributeInt(operation, "valueInput", out var probe) && probe >= 0 && probe < operation.Inputs.Length;
            Console.Error.WriteLine(
                $"[zerolane] {_source.Method} asm={operation.Attributes?.GetValueOrDefault("operand-text")} access={AccessSize(operation)} valueInput={(hasValue ? probe : -1)}"
                + $" upperZero={(hasValue && UpperZeroAtEveryDefinition(operation.Inputs[probe]))}"
                + $" sources=[{(hasValue && PhiWeb.Sources(operation.Inputs[probe], Definition) is { IsDefault: false } sources ? string.Join(" | ", sources.Select(source => Definition(source)?.Attributes?.GetValueOrDefault("operand-text") ?? "?")) : "")}]");
        }

        // 只认 d 寄存器（8 字节 = 这颗 float 加一条 0f）。q 寄存器的写多半是跨调用把标量按整条寄存器溢出（`fsqrt s3; str q3, [sp]`），
        // 高 12 字节是填充：写成三条 0f 就成了这段帧上「四个 float 的一颗值」的类型证据，与同一段栈先后装的别的值
        // （`str d0` 放下的 pos.xy）搅在一起（bdg BulletBase.OnUpdate、TranslateMoveAction.OnUpdate）。读回那一侧另按 s 视图窄化（ScalarViewOnly）。
        var lanes = operation.Attributes?.GetValueOrDefault("operand-text")?.TrimStart() switch
        {
            ['d', var digit, ..] when char.IsAsciiDigit(digit) => 2,
            _ => 0
        };
        if (lanes == 0
            || operation.Attributes?.GetValueOrDefault("pair") == "true"
            || AccessSize(operation) != lanes * 4
            || !TryAttributeInt(operation, "valueInput", out var first)
            || first < 0
            || first >= operation.Inputs.Length
            || first >= arguments.Length
            || !UpperZeroAtEveryDefinition(operation.Inputs[first]))
        {
            return arguments;
        }

        var evidence = operation.Evidence;
        var low = arguments[first].Type is TypeConstraint.Float { Width: 32 }
            ? arguments[first]
            : LowFloatLane(arguments[first], evidence);
        if (low.Type is not TypeConstraint.Float { Width: 32 })
        {
            return arguments;
        }

        return arguments
            .SetItem(first, low)
            .InsertRange(first + 1, Enumerable.Range(1, lanes - 1)
                .Select(_ => (SemanticExpression)new SemanticExpression.Constant(0f, new TypeConstraint.Float(32, evidence), evidence)));
    }

    private static readonly bool TraceZeroLane = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ZEROLANE") == "1";

    /// <summary>
    /// <c>str q</c>（单寄存器、16 字节）写的寄存器每个到达定义都只写了 s 视图：第 4 个字节起都是 0（<see cref="SemanticStatement.StoreIntrinsic.ZeroFrom"/>）。
    /// 不像 d 寄存器那样展开成几路（<see cref="WithZeroUpperLane"/>）：高 12 字节多半是溢出的填充，写成三条 0f 就成了类型证据。
    /// </summary>
    private int ZeroFromOf(SsaOperation operation) =>
        operation.Attributes?.GetValueOrDefault("pair") != "true"
        && AccessSize(operation) == 16
        && operation.Attributes?.GetValueOrDefault("operand-text")?.TrimStart() is ['q', var digit, ..]
        && char.IsAsciiDigit(digit)
        && TryAttributeInt(operation, "valueInput", out var first)
        && first >= 0
        && first < operation.Inputs.Length
        && UpperZeroAtEveryDefinition(operation.Inputs[first])
            ? 4
            : 0;

    /// <summary>
    /// 单寄存器的 d / q 读（<c>ldr q1</c>、<c>ldr d1</c>），读出的值的使用者里有只读 s 视图的（标量浮点指令，升层记的 <c>fp-source-width</c> 是 32；
    /// 或 4 字节的 <c>str s</c>），其余都是这种、或调用 / 返回 / 间接跳转的 ABI 寄存器快照。φ、按 d / q / 向量读它的指令都不算——那里可能用到更宽的部分。
    /// </summary>
    private bool ScalarViewOnly(SsaOperation operation)
    {
        if (operation.Outputs.Length != 1
            || operation.Attributes?.GetValueOrDefault("pair") == "true"
            || operation.Attributes?.GetValueOrDefault("operand-text")?.TrimStart() is not ['d' or 'q', var digit, ..]
            || !char.IsAsciiDigit(digit)
            || ConsumersOf(operation.Outputs[0]) is not { Count: > 0 } consumers)
        {
            return false;
        }

        bool ScalarReader(SsaOperation consumer, SsaValueId value) =>
            FloatSourceWidth(consumer) == 32
            || consumer.Opcode == MachineOpcode.Store
                && AccessSize(consumer) == 4
                && consumer.Attributes?.GetValueOrDefault("pair") != "true"
                && consumer.Attributes?.GetValueOrDefault("operand-text")?.TrimStart() is ['s', var view, ..]
                && char.IsAsciiDigit(view)
                && TryAttributeInt(consumer, "valueInput", out var valueInput)
                && valueInput >= 0
                && valueInput < consumer.Inputs.Length
                && consumer.Inputs[valueInput] == value
                && consumer.Inputs.Count(input => input == value) == 1;

        // 调用 / 返回 / 间接跳转按 ABI 抄下整排寄存器（TranslateMoveAction.OnUpdate：`ldr q1` 读回的 float 比完之后还活到一次虚调用前）：
        // 它们真读这颗值时也只按它本身的类型读——一颗值不会既当 float（那个 s 视图的使用者）又当 double / 向量。
        // 汇合处的 φ（这条路上寄存器没变、在汇合点与别处的同一寄存器合流）按它的使用者接着看。至少要有一个确定只读 s 视图的使用者。
        var seen = new HashSet<SsaValueId>();
        var scalarReaders = 0;
        bool OnlyScalar(SsaValueId value)
        {
            if (!seen.Add(value) || seen.Count > 64)
            {
                return seen.Count <= 64;
            }

            if (ConsumersOf(value) is not { } readers)
            {
                return true;
            }

            foreach (var consumer in readers)
            {
                if (ScalarReader(consumer, value))
                {
                    scalarReaders++;
                    continue;
                }

                if (consumer.Opcode is MachineOpcode.Call or MachineOpcode.TailCall or MachineOpcode.Return or MachineOpcode.IndirectBranch)
                {
                    continue;
                }

                if (consumer.Opcode != MachineOpcode.Phi || !consumer.Outputs.All(OnlyScalar))
                {
                    return false;
                }
            }

            return true;
        }

        return OnlyScalar(operation.Outputs[0]) && scalarReaders > 0;
    }

    /// <summary>
    /// 到达这颗值的每个机器定义都把 v 寄存器 32 位以上清零：写 <c>sN</c> / <c>hN</c> 的标量浮点指令（含 <c>ldr s</c>、<c>fmov s, w</c>、<c>fmov s, s</c>），
    /// 或常数 0。调用（返回 float 的 s0 之上未定义）、按 lane 改写的 <c>ins</c> / <c>mov v.s[k]</c>、整颗向量搬运都不算。
    /// </summary>
    private bool UpperZeroAtEveryDefinition(SsaValueId id) =>
        PhiWeb.All(
            id,
            Definition,
            (source, definition) =>
                _source.Values.TryGetValue(source, out var value)
                && (value.Constant is 0UL
                    || definition is not null
                        && definition.Opcode is not (MachineOpcode.Call or MachineOpcode.TailCall)
                        && ScalarFloatDestinationWidth(definition) is 32 or 16));

    /// <summary>
    /// <c>stp s, s</c> 一次写 8 字节，两个操作数各 4 字节。s 寄存器是所在 v 寄存器的
    /// lane 0；SSA 里那颗值经常还是整颗 Vector3 / f128。按访问宽度只留低 lane。
    /// </summary>
    private ImmutableArray<SemanticExpression> NarrowPairFloatSlots(SsaOperation operation)
    {
        var arguments = Inputs(operation);
        if (operation.Attributes?.GetValueOrDefault("pair") != "true"
            || AccessSize(operation) != 8
            || !TryAttributeInt(operation, "valueInput", out var first)
            || first < 0
            || first + 1 >= arguments.Length)
        {
            return arguments;
        }

        return arguments
            .SetItem(first, LowFloatLane(arguments[first], operation.Evidence))
            .SetItem(first + 1, LowFloatLane(arguments[first + 1], operation.Evidence));
    }

    private SemanticExpression LowFloatLane(SemanticExpression value, EvidenceSet evidence)
    {
        if (!IsWideFloatSlot(value))
        {
            return value;
        }

        return new SemanticExpression.RuntimeIntrinsic(
            LoadUnknownTrace.Name("LowFloatLane2", "load.compound_part"),
            [
                value,
                new SemanticExpression.Constant(
                    0L,
                    new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                    evidence)
            ],
            new TypeConstraint.Float(32, evidence),
            evidence);
    }

    private bool IsWideFloatSlot(SemanticExpression value)
    {
        if (value.Type is TypeConstraint.Float { Width: > 32 })
        {
            return true;
        }

        if (value.Type is not TypeConstraint.ManagedValue managed)
        {
            return false;
        }

        var context = _source.Method.DeclaringType;
        if (_resolvers.Abi?.Classify(managed) is
            {
                IsHomogeneousFloatingAggregate: true,
                HomogeneousElementKind: Aapcs64TypeKind.Float32
            })
        {
            return true;
        }

        return _resolvers.Fields is IInstanceFieldLookup fields
            && fields.FindInstanceField(managed.Type, 0, context) is { Type: TypeConstraint.Float }
            && fields.UnboxedInstanceSize(managed.Type, context) is > 4;
    }

    /// <summary>
    /// <c>stp x0, x1, [obj, #off]</c> 一次写两个相邻的槽。源码里是两个字段各自赋值，
    /// clang 见它们地址相邻就并成一条成对存储——这是 ARM64 后端的常规做法，
    /// 与 Unity 版本、metadata 版本都无关。
    ///
    /// 整条当成 compound 发出来，两个字段就都成了 <c>store.compound(值, 值, 对象, 偏移)</c>，
    /// 谁被写了完全看不出来。两个槽的偏移是确定的（第一个在 <c>off</c>，第二个在
    /// <c>off + 槽宽</c>），按偏移查回字段即可还原成两条赋值。
    ///
    /// 只认成对指令：<c>str q0</c> 那种单寄存器 16 字节是一个值占两槽，拆开无从表达。
    /// 两个槽都得查到字段，只查到一个就整条退回 compound——宁可留着不可读的 intrinsic，
    /// 也不能只发一半、把另一半的赋值悄悄丢掉。
    /// </summary>
    /// <summary>
    /// <c>strh wzr, [this, #bool]</c> 一次写两个相邻 1 字节字段。il2cpp 常把
    /// <c>a = false; b = false</c> 收成半字清零。访问宽度大于字段宽度时按偏移
    /// 拆开，不能只留第一个字段。
    /// </summary>
    private ImmutableArray<SemanticStatement>? TrySplitPackedByteStores(
        SsaOperation operation,
        FieldOffsetBinding binding,
        SemanticExpression.Field field,
        SemanticExpression value,
        EvidenceSet evidence)
    {
        var accessSize = AccessSize(operation);
        var fieldSize = ByteSize(field.Type);
        if (accessSize <= fieldSize
            || fieldSize != 1
            || !IsIntegerOrBool(field.Type)
            || !IsIntegerZero(value)
            || _resolvers.Fields is not IInstanceFieldLookup lookup)
        {
            return null;
        }

        var owner = binding.Field.DeclaringType;
        var statements = ImmutableArray.CreateBuilder<SemanticStatement>(accessSize);
        for (var index = 0; index < accessSize; index++)
        {
            SemanticExpression.Field target;
            if (index == 0)
            {
                target = field;
            }
            else if (lookup.FindInstanceField(owner, binding.Offset + index, owner)
                    is { Type: { } nextType } next
                && ByteSize(nextType) == 1
                && IsIntegerOrBool(nextType))
            {
                target = new SemanticExpression.Field(
                    next.Key,
                    field.Receiver,
                    false,
                    nextType,
                    evidence);
            }
            else
            {
                return null;
            }

            statements.Add(new SemanticStatement.Assign(
                target,
                new SemanticExpression.Constant(0, target.Type, evidence),
                evidence));
        }

        return statements.Count >= 2 ? statements.ToImmutable() : null;
    }

    /// <summary>这次写在起点字段之后还盖到别的字段的起点（宽于起点字段、后面的字节不全是填充）。</summary>
    private bool OverrunsIntoAnotherField(
        SsaOperation operation,
        FieldOffsetBinding binding,
        SemanticExpression.Field field)
    {
        var accessSize = AccessSize(operation);
        if (_resolvers.Fields is not IInstanceFieldLookup lookup
            || field.IsStatic && _resolvers.Fields is not IStaticFieldLookup)
        {
            return false;
        }

        var owner = binding.Field.DeclaringType;
        var fieldSize = field.Type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
            // 枚举常被建成值类型：体积按 metadata 量。
            TypeConstraint.ManagedValue { Type: var valueType } => lookup.UnboxedInstanceSize(valueType, owner) ?? 0,
            _ => ByteSize(field.Type)
        };
        if (fieldSize <= 0 || accessSize <= fieldSize)
        {
            return false;
        }

        for (var offset = fieldSize; offset < accessSize; offset++)
        {
            // 静态字段同理：klass->static_fields 里相邻的两个字段被并成一次写（LeanTween.LISTENERS_MAX / EVENTS_MAX）。
            if (field.IsStatic
                    ? ((IStaticFieldLookup)lookup).FindStaticField(owner, binding.Offset + offset) is not null
                    : lookup.FindInstanceField(owner, binding.Offset + offset, owner) is not null)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 一次写比起点字段宽（<c>str d0</c> 写两个相邻 float、<c>str x8</c> 写两个相邻 int）：只写成起点字段会把后面字段的写悄悄丢掉。
    /// 按布局把这几个字节分给从起点起依次铺满 [off, off+写宽) 的字段，第 k 个字段拿寄存器里第 k 条同宽 lane（小端：低地址是低位）。
    /// 字段宽度必须一致、恰好铺满；铺不满、宽度不一或寄存器带 lane 号的写（st1）都不拆。
    /// 静态字段同理，按 <c>klass-&gt;static_fields</c> 里的布局找下一个（DOTween TweenManager.PurgePools 的
    /// <c>totTweeners -= totPooledTweeners; totSequences -= totPooledSequences;</c> 并成一次 <c>sub v0.2s</c> / <c>str d0</c>，以前只写出了第一句）。
    /// </summary>
    private ImmutableArray<SemanticStatement>? TrySplitWideFieldStore(
        SsaOperation operation,
        FieldOffsetBinding binding,
        SemanticExpression.Field field,
        SemanticExpression value,
        EvidenceSet evidence)
    {
        var accessSize = AccessSize(operation);
        if (_resolvers.Fields is not IInstanceFieldLookup lookup
            || (field.IsStatic && lookup is not IStaticFieldLookup)
            || FieldBytes(field.Type, lookup) is not int fieldSize
            || fieldSize <= 0
            || accessSize <= fieldSize
            || accessSize % fieldSize != 0
            || operation.Attributes?.ContainsKey("vector-lane") == true)
        {
            return null;
        }

        var owner = binding.Field.DeclaringType;
        var pieces = ImmutableArray.CreateBuilder<SemanticStatement>(accessSize / fieldSize);
        for (var lane = 0; lane < accessSize / fieldSize; lane++)
        {
            SemanticExpression.Field target;
            if (lane == 0)
            {
                target = field;
            }
            else if ((field.IsStatic
                         ? ((IStaticFieldLookup)lookup).FindStaticField(owner, binding.Offset + lane * fieldSize)
                         : lookup.FindInstanceField(owner, binding.Offset + lane * fieldSize, owner)) is { Type: { } nextType } next
                     && FieldBytes(nextType, lookup) == fieldSize)
            {
                target = new SemanticExpression.Field(next.Key, field.IsStatic ? null : field.Receiver, field.IsStatic, nextType, evidence);
            }
            else
            {
                return null;
            }

            pieces.Add(new SemanticStatement.Assign(
                target,
                (SemanticExpression?)ConstantLane(value, lane, fieldSize, target.Type, evidence)
                    ?? new SemanticExpression.RuntimeIntrinsic(
                        "load.compound_part",
                        [
                            value,
                            new SemanticExpression.Constant(
                                (long)lane,
                                new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                                evidence)
                        ],
                        target.Type,
                        evidence)
                    {
                        AccessWidth = fieldSize
                    },
                evidence));
        }

        return pieces.ToImmutable();
    }

    /// <summary>
    /// 一次 8 / 16 字节的 SIMD 寄存器写（<c>str d0</c> / <c>str q0</c>）落在一个更宽的值类型字段的起点
    /// （<c>str d0, [x19, #m_Center]</c>，Bounds.m_Center 是 12 字节的 Vector3）：写到的只是前两 / 四个 4 字节 float，
    /// 不是整颗赋值——写成 <c>m_Center = v0</c> 会连没写到的 z 一起盖掉，紧接着单独写 z 的那条也就排错了先后。
    /// 按 metadata 布局把写到的每个 4 字节 float 叶子各写一条 <c>field.leaf = load.compound_part(v, k)</c>；
    /// 落到的不是 4 字节 float、或布局量不出就不拆。
    /// </summary>
    private ImmutableArray<SemanticStatement>? TrySplitPartialAggregateLaneStore(
        SsaOperation operation,
        SemanticExpression.Field field,
        SemanticExpression value,
        EvidenceSet evidence)
    {
        var access = AccessSize(operation);
        // 寄存器里的值是从内存整颗读进来的一颗值类型（`ldr d0, [Vector3.zero]` 降成 `v0:val Vector3`）的不拆：HFA 打包认得整颗赋值，
        // 拆成 `.x = v0[0]; .y = v0[1]` 之后它会按「只用了两条 lane」把 v0 改定成 Vector2。只拆 SIMD 里算出来的那种——
        // 算出来的值经类型传播同样会定成值类型（`ldur d0, [this, #toInternal]` 之后的 `fsub v0.2s`、`fmul v2.2s`），类型不能当判据：
        // tr LTDescr.setFrom 先 `str s3, [x19, #0x8c]` 写 diffDiv2.z、再 `stur d2, [x19, #0x84]` 写 x、y，以前整颗赋值把刚写好的 z
        // 又盖成了没乘 0.5 的 diff.z（错码，同形状六个输入里 26 处）。
        if (access is not (8 or 16)
            || field.IsStatic
            || value.Type is TypeConstraint.ManagedValue && StoresLoadedValue(operation)
            || operation.Attributes?.ContainsKey("vector-lane") == true
            || operation.Attributes?.GetValueOrDefault("pair") == "true"
            || !StoresSimdRegister(operation)
            || field.Type is not TypeConstraint.ManagedValue { Type: { } type }
            || _resolvers.Fields is not IInstanceFieldLookup lookup
            || lookup.UnboxedInstanceSize(type) is not int size
            || size <= access)
        {
            return null;
        }

        var pieces = ImmutableArray.CreateBuilder<SemanticStatement>(access / 4);
        for (var lane = 0; lane < access / 4; lane++)
        {
            if (FloatLeafAt(field, 4 * lane, lookup, _abi.PointerSize) is not { } leaf)
            {
                return null;
            }

            pieces.Add(new SemanticStatement.Assign(leaf, CompoundLane(value, lane, evidence), evidence));
        }

        return pieces.ToImmutable();
    }

    /// <summary>
    /// 这次写比 <paramref name="target"/> 这颗值类型窄，只写到它开头的一段，写进去的值又没有定成这颗值类型本身。
    /// 定成了它本身的是「首寄存器就是整颗值」的约定（<c>ldr d0, [Vector3.zero]; str d0, [this, #f]</c>、两寄存器结构体的 x0）：整颗赋值，
    /// 后面那一截的写是重复的，HFA 打包和帧拷贝都按这个认。静态字段不走这条：静态 Vector3 上 <c>str d0</c> 的两条算出来的 lane 交给存储折叠会写成
    /// <c>T.f = new Vector2(…); T.f.z = …</c>（g3 CameraFollow.currentPosition），照旧整颗赋值由 HFA 打包并成 <c>new Vector3(…)</c>。
    /// </summary>
    private bool WritesPartOfAnAggregate(SsaOperation operation, SemanticExpression.Field target, SemanticExpression value) =>
        !target.IsStatic
        && AccessSize(operation) is > 0 and var accessSize
        && target.Type is TypeConstraint.ManagedValue { Type: var type }
        && !(value.Type is TypeConstraint.ManagedValue { Type: var held } && TypeKey.SameDefinition(held, type))
        && _resolvers.Fields is IInstanceFieldLookup lookup
        && !(lookup.ValueTypeInstanceFields(type, _source.Method.DeclaringType) is [{ Key.Name: "value__" }])
        && lookup.UnboxedInstanceSize(type) is int size
        && size > accessSize;

    private static readonly bool s_traceNarrowWrite = Environment.GetEnvironmentVariable("IL2CPP_TRACE_NARROW") == "1";

    /// <summary>诊断（IL2CPP_TRACE_NARROW=1）：比目标值类型窄的写收成了整颗赋值。后面补 0 就把别的分量清了（<c>x.y = a; x = new Vector2(b, 0f)</c>）。</summary>
    private void TraceNarrowWrite(SsaOperation operation, SemanticExpression target, SemanticExpression value, bool nested = false)
    {
        if (s_traceNarrowWrite
            && target.Type is TypeConstraint.ManagedValue { Type: var type }
            && _resolvers.Fields is IInstanceFieldLookup lookup
            && lookup.UnboxedInstanceSize(type) is int size
            && size > AccessSize(operation))
        {
            Console.Error.WriteLine($"[narrow-write] {_source.Method} {type.Name} size={size} access={AccessSize(operation)} value={value.Type.GetType().Name}{(nested ? " nested" : "")}{(operation.Attributes?.GetValueOrDefault("pair") == "true" ? " pair" : "")} {operation.Attributes?.GetValueOrDefault("operand-text")}");
        }
    }

    /// <summary>值类型 <paramref name="whole"/> 里相对起点 <paramref name="offset"/> 处那个 4 字节 float 叶子（逐层往嵌套值类型里找）。</summary>
    private static SemanticExpression.Field? FloatLeafAt(SemanticExpression.Field whole, int offset, IInstanceFieldLookup lookup, int pointerSize = 8)
    {
        var current = whole;
        var relative = offset;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: { } type }
                || lookup.ValueTypeInstanceFields(type) is not { } fields)
            {
                return null;
            }

            var containing = fields.FirstOrDefault(candidate =>
                candidate.Offset <= relative
                && FieldWidth(candidate.Type, lookup, pointerSize) is { } width
                && relative < candidate.Offset + width);
            if (containing is null)
            {
                return null;
            }

            var next = new SemanticExpression.Field(containing.Key, current, false, containing.Type, current.Evidence);
            if (containing.Type is TypeConstraint.Float { Width: 32 })
            {
                return containing.Offset == relative ? next : null;
            }

            relative -= containing.Offset;
            current = next;
        }

        return null;
    }

    /// <summary>写的是一整颗 d / q 寄存器（指令文本里第一个操作数是 <c>dN</c> / <c>qN</c>）。</summary>
    /// <summary>写进去的寄存器值就是一次内存读的结果，不是 SIMD 运算算出来的。</summary>
    private bool StoresLoadedValue(SsaOperation operation) =>
        ValueInput(operation) is { } input && Definition(input) is { Opcode: MachineOpcode.Load };

    private static bool StoresSimdRegister(SsaOperation operation)
    {
        if (operation.Attributes?.GetValueOrDefault("operand-text") is not { Length: > 1 } text)
        {
            return false;
        }

        var end = text.IndexOf(',', StringComparison.Ordinal);
        var register = (end < 0 ? text : text[..end]).Trim();
        return register.Length > 1
            && register[0] is 'd' or 'q'
            && register[1..].All(char.IsAsciiDigit);
    }

    /// <summary>
    /// 静态存储上一次比起点字段宽的立即数写（静态构造把相邻的 bool / byte / float 初值并成一次
    /// <c>mov x9, #0xff010000; movk x9, #0x3f80, lsl #48; str x9, [static_fields]</c>）：只写成起点字段会把 8 字节塞进一个 bool、
    /// 后面几个字段的初值全丢。按静态存储的完整字段表把立即数的字节（小端）分给它盖住的每个字段，各按类型解字面量
    /// （<see cref="ValueImageDecoding"/>）。字段跨出这一段、不属于字段的字节不是 0、字段表不完整都不拆。
    /// </summary>
    private ImmutableArray<SemanticStatement>? TrySplitStaticImageStore(
        SsaOperation operation,
        FieldOffsetBinding binding,
        SemanticExpression.Field field,
        SemanticExpression value,
        EvidenceSet evidence)
    {
        var access = AccessSize(operation);
        if (!field.IsStatic
            || access is not (2 or 4 or 8)
            || ByteSize(field.Type) is var first && (first <= 0 || first >= access)
            || operation.Attributes?.ContainsKey("vector-lane") == true
            || _resolvers.Fields is not IInstanceFieldLookup lookup
            || _resolvers.Fields is not IStaticFieldLookup statics
            || statics.StaticFieldOffset(field.Key) is not { } start
            || start != binding.Offset
            || !ValueImageDecoding.TryImage(value, out var image, out var defined)
            || defined < access
            || statics.CompleteStaticFields(field.Key.DeclaringType) is not { } layout
            || ValueImageDecoding.Window(layout, (int)start, image.AsSpan(0, access), lookup, null, evidence) is not { Length: > 0 } leaves)
        {
            return null;
        }

        return [
            .. leaves.Select(leaf => (SemanticStatement)new SemanticStatement.Assign(
                leaf.Path.Skip(1).Aggregate(
                    (SemanticExpression)new SemanticExpression.Field(leaf.Path[0].Key, null, true, leaf.Path[0].Type, evidence),
                    (receiver, nested) => new SemanticExpression.Field(nested.Key, receiver, false, nested.Type, evidence)),
                leaf.Value,
                evidence))
        ];
    }

    /// <summary>
    /// 实例字段上一次比起点字段宽的整数立即数写（构造把相邻字段的初值并成一个立即数：
    /// <c>mov x8, #0x3f800000; movk x8, #5, lsl #32; stur x8, [x0, #pointerLoopDelay]</c> 是
    /// <c>pointerLoopDelay = 1f; pointerMoveEase = (Ease)5</c>）：只写成起点字段会把 8 字节塞进一个 float、后面字段的初值全丢。
    /// 立即数的字节（小端）按布局分给从起点起紧挨着的字段，各按类型解字面量（<see cref="ValueImageDecoding.Adjacent"/>：
    /// float 按位型、枚举 / bool / 整数按宽度）；铺不满、位型对不上就不拆。
    /// </summary>
    private ImmutableArray<SemanticStatement>? TrySplitInstanceImageStore(
        SsaOperation operation,
        FieldOffsetBinding binding,
        SemanticExpression.Field field,
        SemanticExpression value,
        EvidenceSet evidence)
    {
        var access = AccessSize(operation);
        if (field.IsStatic
            || access is not (2 or 4 or 8)
            || operation.Attributes?.ContainsKey("vector-lane") == true
            || _resolvers.Fields is not IInstanceFieldLookup lookup
            || FieldBytes(field.Type, lookup) is not { } first
            || first >= access
            || !ValueImageDecoding.TryImage(value, out var image, out var defined)
            || defined < access)
        {
            return null;
        }

        return ValueImageDecoding.Adjacent(field.Key.DeclaringType, binding.Offset, image.AsSpan(0, access), lookup, evidence) is { Length: > 1 } leaves
            ? [
                .. leaves.Select(leaf => (SemanticStatement)new SemanticStatement.Assign(
                    leaf.Path.Skip(1).Aggregate(
                        (SemanticExpression)new SemanticExpression.Field(leaf.Path[0].Key, field.Receiver, false, leaf.Path[0].Type, evidence),
                        (receiver, nested) => new SemanticExpression.Field(nested.Key, receiver, false, nested.Type, evidence)),
                    leaf.Value,
                    evidence))
            ]
            : null;
    }

    /// <summary>
    /// 常量的第 k 条 lane 就是它的第 k 段位（小端：低地址是低位）：<c>str xzr, [x, #off]</c> 清零两个相邻 int，两段都是 0。
    /// 零对任何 lane、任何字段类型都是零；非零只拆整数字段、且只在 64 位常量之内（再往后的位常量里没有）。
    /// </summary>
    private static SemanticExpression.Constant? ConstantLane(
        SemanticExpression value,
        int lane,
        int laneBytes,
        TypeConstraint type,
        EvidenceSet evidence)
    {
        if (!SemanticConstants.TryInt64(value, out var bits))
        {
            return null;
        }

        if (bits == 0)
        {
            return new SemanticExpression.Constant(0L, type, evidence);
        }

        if (type is not TypeConstraint.Integer { Signedness: var signedness } || laneBytes >= 8 || (lane + 1) * laneBytes > 8)
        {
            return null;
        }

        var width = laneBytes * 8;
        var mask = (1UL << width) - 1;
        var piece = (unchecked((ulong)bits) >> (lane * width)) & mask;
        if (signedness == Signedness.Signed && (piece >> (width - 1)) != 0)
        {
            piece |= ~mask;
        }

        return new SemanticExpression.Constant(unchecked((long)piece), type, evidence);
    }

    /// <summary>
    /// <c>movi v.2s, #imm; ldr d; smax v.2s; str d</c> 把两个相邻 int 一起夹到下界。
    /// 访问宽度大于字段宽度，而且夹取的就是刚读出来的这一对。每个字段各写一次
    /// <c>Math.Max</c> / <c>Math.Min</c>。对不齐就不拆，仍按原来的单字段写。
    /// </summary>
    private ImmutableArray<SemanticStatement>? TrySplitVectorIntegerClamp(
        SsaOperation operation,
        FieldOffsetBinding binding,
        SemanticExpression.Field field,
        SemanticExpression value,
        EvidenceSet evidence,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        var accessSize = AccessSize(operation);
        var fieldSize = ByteSize(field.Type);
        if (field.IsStatic
            || fieldSize is not (2 or 4 or 8)
            || accessSize <= fieldSize
            || accessSize % fieldSize != 0
            || accessSize / fieldSize is < 2 or > 4
            || !IsPlainInteger(field.Type, out var bits, out var unsigned)
            || _resolvers.Fields is not IInstanceFieldLookup lookup)
        {
            return null;
        }

        var clamped = DefinedValue(value, statements);
        if (clamped is not SemanticExpression.RuntimeIntrinsic intrinsic
            || ClampMethod(intrinsic.Name, unsigned) is not { } method
            || intrinsic.Arguments.Length < 2
            || DefinedValue(intrinsic.Arguments[0], statements) is not SemanticExpression.Field source
            || !SameField(source, field)
            || !SemanticConstants.TryInt64(DefinedValue(intrinsic.Arguments[1], statements), out var immediate)
            || !FitsInteger(immediate, bits, unsigned))
        {
            return null;
        }

        var laneCount = accessSize / fieldSize;
        var lanes = new SemanticExpression.Field[laneCount];
        lanes[0] = field;
        for (var index = 1; index < laneCount; index++)
        {
            if (lookup.FindInstanceField(
                    field.Key.DeclaringType,
                    binding.Offset + (long)index * fieldSize,
                    field.Key.DeclaringType) is not { } next
                || !SameInteger(next.Type, field.Type))
            {
                return null;
            }

            lanes[index] = new SemanticExpression.Field(
                next.Key,
                field.Receiver,
                false,
                next.Type,
                evidence);
        }

        var math = new TypeKey("mscorlib.dll", "System", "Math");
        var built = ImmutableArray.CreateBuilder<SemanticStatement>(laneCount);
        foreach (var lane in lanes)
        {
            built.Add(new SemanticStatement.Assign(
                lane,
                new SemanticExpression.Call(
                    new MethodKey(math, method),
                    method,
                    null,
                    [lane, FittedConstant(immediate, lane.Type, evidence)],
                    CallDispatch.Direct,
                    lane.Type,
                    evidence),
                evidence));
        }

        return built.ToImmutable();
    }

    /// <summary>
    /// 一次 W 字节写，值就是另一处同样 W 字节的一次读；写的位置上第一个字段比 W 窄。两边的 [偏移, 偏移+W) 都按 metadata 布局
    /// 切成相邻字段，逐个宽度、种类对得上，就是逐字段拷贝 <c>dst.f_i = src.g_i</c>。中途落进字段、宽度或种类对不上就不拆。
    /// </summary>
    private ImmutableArray<SemanticStatement>? TrySplitWideFieldCopy(
        SsaOperation operation,
        FieldOffsetBinding binding,
        int valueIndex,
        SemanticExpression.Field field,
        SemanticExpression value,
        EvidenceSet evidence,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        var accessSize = AccessSize(operation);
        if (accessSize is not (8 or 16)
            || _resolvers.Fields is not IInstanceFieldLookup lookup
            || (field.IsStatic && lookup is not IStaticFieldLookup)
            || FieldBytes(field.Type, lookup) is not { } firstWidth
            || firstWidth >= accessSize
            || valueIndex < 0
            || valueIndex >= operation.Inputs.Length
            || Definition(operation.Inputs[valueIndex]) is not { Opcode: MachineOpcode.Load } load
            || AccessSize(load) != accessSize
            || _resolvers.Fields.ResolveField(_source, load) is not { CanRewrite: true, Value: var sourceBinding }
            || (sourceBinding.IsStatic && lookup is not IStaticFieldLookup)
            || DefinedValue(value, statements) is not SemanticExpression.Field source
            || source.IsStatic != sourceBinding.IsStatic
            || (!source.IsStatic && source.Receiver is null)
            || !string.Equals(source.Key.Name, sourceBinding.Field.Name, StringComparison.Ordinal))
        {
            return null;
        }

        var copies = ImmutableArray.CreateBuilder<SemanticStatement>();
        var covered = 0L;
        while (covered < accessSize)
        {
            var target = field.IsStatic
                ? ((IStaticFieldLookup)lookup).FindStaticField(field.Key.DeclaringType, binding.Offset + covered, field.Key.DeclaringType)
                : lookup.FindInstanceField(field.Key.DeclaringType, binding.Offset + covered, field.Key.DeclaringType);
            var origin = source.IsStatic
                ? ((IStaticFieldLookup)lookup).FindStaticField(source.Key.DeclaringType, sourceBinding.Offset + covered, source.Key.DeclaringType)
                : lookup.FindInstanceField(source.Key.DeclaringType, sourceBinding.Offset + covered, source.Key.DeclaringType);
            if (target is null
                || origin is null
                || FieldBytes(target.Type, lookup) is not { } width
                || FieldBytes(origin.Type, lookup) != width
                || !TypeConstraintShape.Same(target.Type, origin.Type)
                || covered + width > accessSize)
            {
                return null;
            }

            copies.Add(new SemanticStatement.Assign(
                new SemanticExpression.Field(target.Key, field.IsStatic ? null : field.Receiver, field.IsStatic, target.Type, evidence),
                new SemanticExpression.Field(origin.Key, source.IsStatic ? null : source.Receiver, source.IsStatic, origin.Type, evidence),
                evidence));
            covered += width;
        }

        return copies.Count > 1 ? copies.ToImmutable() : null;
    }

    private static int? FieldBytes(TypeConstraint type, IInstanceFieldLookup lookup) => type switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key, key),
        _ => ByteSize(type) is > 0 and var bytes ? bytes : null
    };

    private static SemanticExpression DefinedValue(
        SemanticExpression expression,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        var current = expression;
        for (var depth = 0; depth < 4 && current is SemanticExpression.Local local; depth++)
        {
            SemanticExpression? defined = null;
            for (var index = statements.Count - 1; index >= 0; index--)
            {
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    }
                    && target.Id == local.Id)
                {
                    defined = value;
                    break;
                }
            }

            if (defined is null)
            {
                return current;
            }

            current = defined;
        }

        return current;
    }

    private static string? ClampMethod(string name, bool unsigned) => name switch
    {
        "arm64.smax" when !unsigned => "Max",
        "arm64.smin" when !unsigned => "Min",
        "arm64.umax" when unsigned => "Max",
        "arm64.umin" when unsigned => "Min",
        _ => null
    };

    private static bool IsPlainInteger(TypeConstraint type, out int bits, out bool unsigned)
    {
        if (type is TypeConstraint.Integer integer && integer.Width is 16 or 32 or 64)
        {
            bits = integer.Width;
            unsigned = integer.Signedness == Signedness.Unsigned;
            return true;
        }

        bits = 0;
        unsigned = false;
        return false;
    }

    private static bool SameInteger(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Integer a
        && right is TypeConstraint.Integer b
        && a.Width == b.Width
        && a.Signedness == b.Signedness;

    private static bool SameField(SemanticExpression.Field left, SemanticExpression.Field right) =>
        FieldKey.TokenCompatibleEquals(left.Key, right.Key) && SameReceiver(left.Receiver, right.Receiver);

    private static bool SameReceiver(SemanticExpression? left, SemanticExpression? right)
    {
        if (left is SemanticExpression.Parameter first && right is SemanticExpression.Parameter second)
        {
            return first.Index == second.Index;
        }

        return Equals(left, right);
    }

    private static bool FitsInteger(long bits, int width, bool unsigned)
    {
        if (width >= 64)
        {
            return true;
        }

        if (unsigned)
        {
            return bits >= 0 && (ulong)bits < 1UL << width;
        }

        var limit = 1L << (width - 1);
        return bits >= -limit && bits < limit;
    }

    private static SemanticExpression FittedConstant(long bits, TypeConstraint type, EvidenceSet evidence)
    {
        object value = type is TypeConstraint.Integer { Width: <= 32, Signedness: Signedness.Unsigned }
            ? (uint)bits
            : type is TypeConstraint.Integer { Width: <= 32 }
                ? (int)bits
                : bits;
        return new SemanticExpression.Constant(value, type, evidence);
    }

    private static int AccessSize(SsaOperation operation)
    {
        if (operation.Attributes?.TryGetValue("size", out var text) == true
            && int.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out var size)
            && size > 0)
        {
            return size;
        }

        return 0;
    }

    private static int ByteSize(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer { Width: var width } when width > 0 => Math.Max(1, (width + 7) / 8),
        TypeConstraint.Enum { Underlying.Width: var width } when width > 0 =>
            Math.Max(1, (width + 7) / 8),
        TypeConstraint.Float { Width: var width } when width > 0 => Math.Max(1, (width + 7) / 8),
        _ => 0
    };

    private static bool IsIntegerOrBool(TypeConstraint type) =>
        type is TypeConstraint.Integer or TypeConstraint.Enum;

    private static bool IsIntegerZero(SemanticExpression value) =>
        SemanticConstants.TryInt64(value, out var bits) && bits == 0;

    private bool TryCreateField(
        SsaOperation operation,
        FieldOffsetBinding binding,
        EvidenceSet proof,
        out SemanticExpression.Field field)
    {
        field = default!;
        SemanticExpression? receiver = null;
        if (!binding.IsStatic)
        {
            // 地址链分解出真宿主时用它当接收者：原值可能是"字段指针"局部
            // （`str x0, [x19, #96]!` 的写回结果 x19 = this + 96），而字段是按名字发射的，
            // 名字已经决定地址——继续用那个局部会写出 `x20._tileParts` 这种
            // "指针指向字段而不是对象"的成员访问。
            if (binding.BaseReceiver is { } baseReceiver)
            {
                receiver = Value(baseReceiver);
            }
            else if (binding.ReceiverInputIndex is not { } receiverIndex
                || !TryInput(operation, receiverIndex, out receiver))
            {
                return false;
            }
        }

        field = new SemanticExpression.Field(
            binding.Field,
            receiver,
            binding.IsStatic,
            binding.FieldType ?? FieldTypeFromOperation(operation, binding),
            operation.Evidence.Union(proof));
        return true;
    }

    private TypeConstraint FieldTypeFromOperation(
        SsaOperation operation,
        FieldOffsetBinding binding)
    {
        if (operation.Outputs.Length > 0)
        {
            return OutputType(operation);
        }

        if (binding.ValueInputIndex is { } valueIndex
            && valueIndex >= 0
            && valueIndex < operation.Inputs.Length
            && _source.Values.TryGetValue(operation.Inputs[valueIndex], out var value))
        {
            return value.Type;
        }

        return new TypeConstraint.Unknown(operation.Evidence);
    }

    private void LowerCall(
        SsaOperation operation,
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        _droppedFrameStructureReturn = false;
        _droppedStructureReturn = null;
        // 目标只有一条 ret：调用没有返回值，也没有副作用。寄存器效果已在提升时保留。
        if (operation.Attributes?.GetValueOrDefault("empty-ret") == "true")
        {
            return;
        }

        var target = _resolvers.Calls?.ResolveCall(_source, operation);
        if (target is { CanRewrite: true })
        {
            if (target.Value.LoweredBinaryOperator is { } binaryOp
                && TryCreateLoweredBinaryCall(operation, target.Value, target.Evidence, binaryOp, out var loweredBinary))
            {
                EmitCallResult(operation, loweredBinary, statements);
                return;
            }

            if (TryCreateManagedCall(operation, target.Value, target.Evidence, out var managedCall))
            {
                EmitCallResult(
                    operation,
                    managedCall,
                    statements,
                    viaSharedBuffer: target.Value.SharedGenericReturnInputIndex is not null
                        || target.Value.SharedGenericReturnStackOffset is not null);
                return;
            }
        }

        if (TryResolveHelper(operation, out var helper, out var helperEvidence))
        {
            // 描出的 4×4 浮点乘法不是普通 helper 表达式；形状对不上再退回 unknown call。
            if (helper.Operation == RuntimeOperation.FloatAggregateMultiply)
            {
                if (TryLowerOutlinedFloatMultiply(operation, helper, helperEvidence, out var multiply))
                {
                    EmitCallResult(operation, multiply, statements);
                    return;
                }
            }
            else
            {
                if (helper.Operation == RuntimeOperation.Throw)
                {
                    var proof = operation.Evidence.Union(helperEvidence);
                    var mapped = helper.MapArguments(operation.Inputs);
                    // 抛出 helper 自己造异常（il2cpp_codegen_raise_null_reference_exception）→ `throw new T()`，这才是「运行时抛出」；
                    // 把调用方给的异常对象交给 Raise（il2cpp_codegen_raise_exception(ex, method)）→ `throw ex`，那是源码里的 throw
                    // （或 finally 之后的 RETHROW_IF_UNHANDLED），不论 ex 是怎么算出来的。两种以前都标成运行时抛出，用的地方只好按值的形状猜：
                    // catch 里的 `throw Factory.Create(…, ex)`（值是一次调用）被当成展开残渣剥掉，处理器成了空的 `catch { }`（Newtonsoft 十几处）。
                    var raised = helper.ManagedType is { } exceptionType && (helper.ArgumentCount == 0 || mapped.Length == 0)
                        ? new SemanticExpression.NewObject(
                            exceptionType,
                            ExceptionMessageArguments(helper, proof),
                            new TypeConstraint.ManagedReference(exceptionType, proof),
                            proof)
                        : null;
                    var thrown = raised ?? (mapped.Length > 0 ? Value(mapped[0]) : null);
                    if (thrown is not null)
                    {
                        statements.Add(new SemanticStatement.Throw(thrown, proof, RuntimeRaised: raised is not null));
                        return;
                    }
                }

                // 数组分配按形状降层更准：单维读 (klass, n)，多维（GenArrayNew）回头读帧上的 dims 数组。
                // helper 只告诉我们"这是 array_new"，尺寸还得从调用点读。
                if (helper.Operation == RuntimeOperation.ArrayNew
                    && TryLowerArrayAllocation(operation, out var boundArrayAllocation))
                {
                    EmitCallResult(operation, boundArrayAllocation, statements);
                    return;
                }

                var helperExpression = LowerHelperExpression(
                    operation,
                    helper,
                    helperEvidence);
                EmitCallResult(operation, helperExpression, statements);
                return;
            }
        }

        // 数组分配的 helper 在 stripped 镜像里没有符号，按名字授权的 helper 表绑不上。
        // 它的两个实参已经把「建一个多长的什么数组」说清楚了，不该退化成占位调用。
        if (TryLowerArrayAllocation(operation, out var arrayAllocation))
        {
            EmitCallResult(operation, arrayAllocation, statements);
            return;
        }

        // 间接调用（blr）静态解析不出目标，但它通常是虚方法 / 接口方法分发的内联代码。
        // 用可识别的名字标出、并让 target（methodPtr）留在参数末尾（ArityUnknownArguments
        // 保序、target 是最大索引的输入且必有定义），交给 VirtualDispatchFolding 在拥有完整
        // CFG 的地方识别、命名，并把整段分发内联折叠成一次方法调用。
        if (operation.Attributes?.GetValueOrDefault("indirect") == "true")
        {
            var indirectArguments = ArityUnknownArguments(operation, out var indirectElided);
            var indirectStructureReturn = _droppedStructureReturn;

            EmitCallResult(
                operation,
                new SemanticExpression.RuntimeIntrinsic(
                    "call.indirect",
                    indirectArguments,
                    OutputType(operation),
                    WithElisionNote(operation.Evidence, indirectElided))
                {
                    StructureReturn = indirectStructureReturn,
                    FloatRegisters = _droppedFloatRegisters,
                    ArgumentRegisters = _argumentRegisters,
                    IsTailCall = operation.Opcode == MachineOpcode.TailCall
                },
                statements);
            return;
        }

        if (target is not { Confidence: not EvidenceConfidence.Unknown }
            && _helperBindings.Guarded is { } guards
            && TryInstructionTarget(operation, out var entry) && guards.IsCandidate(entry)
            && _resolvers.Fields is FactDbSemanticAdapters metadata)
        {
            var inputs = EvidenceSet.Empty;
            ulong? Argument(int index)
            {
                if (!TryInput(operation, index, out var value)
                    || !SemanticConstants.TryInt64(value, out var bits)) return null;
                inputs = inputs.Union(value.Evidence);
                return unchecked((ulong)bits);
            }

            if (guards.Resolve(entry, Argument) is { CanRewrite: true, Identity.ManagedType: { } owner } resolved
                && metadata.CanConstructExceptionWithMessage(owner, _source.Method.DeclaringType, out var constructor))
            {
                EmitCallResult(operation, LowerHelperExpression(operation, resolved.Identity,
                    resolved.Evidence.Union(inputs).Union(constructor)), statements);
                return;
            }
        }

        var displayName = CandidateCallName(operation, target);
        var arguments = ArityUnknownArguments(operation, out var elided);
        var unknownStructureReturn = _droppedStructureReturn;
        var unresolvedTarget = displayName.Name == "unknown"
            ? _resolvers.Addresses?.ResolveAddress(_source, operation)
            : null;
        (ulong Target, string Caller)? directSite = null;
        if (displayName.Name == "unknown" && TryInstructionTarget(operation, out var directTarget))
            directSite = (directTarget, _source.Method.ToString());
        else if (unresolvedTarget is { Confidence: not EvidenceConfidence.Unknown } censusTarget)
            directSite = (censusTarget.Value, _source.Method.ToString());

        if (UnknownCallCensus.Current is { } census && directSite is { } site)
        {
            var resultUsed = operation.Outputs.Any(output => _usedValues.Contains(output));
            census.Record(site.Target, site.Caller, arguments.Length, resultUsed);
        }

        // 名字都认出来了还发成占位调用，是最值得追的一类降级：读者看到的不是
        // `x.M()` 而是一句 intrinsic。如实记下卡在哪一步，免得只能靠猜。
        if (displayName.Name != "unknown")
        {
            _source.Diagnostics.Info(
                "SEM_CALL_PLACEHOLDER",
                $"{displayName.Name} 发成占位调用："
                + (target is null
                    ? "只认出名字，没有调用绑定"
                    : $"置信度 {target.Confidence}，接收者寄存器 "
                        + $"{target.Value.ReceiverInputIndex?.ToString() ?? "无"}，实参寄存器 ["
                        + string.Join(",", target.Value.ArgumentInputIndices)
                        + $"]，调用点入参 {operation.Inputs.Length} 个"));
        }

        var callEvidence = WithElisionNote(
            operation.Evidence.Union(displayName.Evidence),
            elided);
        // 目标不在 script.json（描出去的 finally 清理函数就是这样）时把地址留下。
        // 名字仍是 call.unknown，后面的趟才能按函数体把清理调用展开。
        if (unresolvedTarget is { Confidence: not EvidenceConfidence.Unknown, Value: var targetAddress })
        {
            callEvidence = callEvidence.Add(new EvidenceRef(
                EvidenceSourceKind.Instruction,
                unresolvedTarget.Confidence,
                "call.target",
                $"0x{targetAddress:X}",
                targetAddress,
                targetAddress + 4));
        }
        // The decoder's direct branch target is a stronger fact than an
        // address-resolver candidate (which may come from a stripped script
        // row).  Preserve it independently so the native provenance gate can
        // reject the whole-program signature fan-out when the address has no
        // unique managed metadata row.
        if (TryInstructionTarget(operation, out var instructionTarget))
        {
            // The decoder has an exact PC-relative branch destination even when
            // the metadata/address resolver cannot find a script.json row (for
            // example stripped shared-generic entries).  Preserve that native
            // identity on the RuntimeIntrinsic so MethodInfoCallFolding can
            // consult INamedMethodResolver.MethodAt before falling back to the
            // cartesian signature index.  This is instruction-level fact, not
            // an AI guess; MethodAt still requires a unique metadata row and
            // TryMatch must prove the ABI map.
            callEvidence = callEvidence.Add(new EvidenceRef(
                EvidenceSourceKind.Instruction,
                EvidenceConfidence.Fact,
                "call.target",
                $"0x{instructionTarget:X}",
                instructionTarget,
                instructionTarget + 4));
        }

        var nativeArity = NativeImportArity(displayName.Name);
        var nativeOperation = NativeImportOperation(displayName.Name);
        var trimmedArguments = nativeArity is { } arity && arguments.Length > arity ? arguments[..arity] : arguments;
        EmitCallResult(
            operation,
            new SemanticExpression.RuntimeIntrinsic(
                $"call.{displayName.Name}",
                // 签名定死的原生导入（libc 的内存块函数、C++ 异常 ABI）：后面的只是调用前还活着的参数寄存器。
                trimmedArguments,
                OutputType(operation),
                callEvidence,
                nativeOperation)
            {
                DirectCallSite = directSite,
                // 它们也不经 x8 返回：调用前 x8 里留着的帧地址（`sub x8, x29, #224` 当临时用）不是 sret 缓冲。
                // 挂上的话栈槽转发当成被调方从 x29-224 起改写了整段帧，那一段的溢出格都转发不了。
                StructureReturn = displayName.Name is "memcpy" or "memmove" or "memset" ? null : unknownStructureReturn,
                FloatRegisters = nativeArity is null ? _droppedFloatRegisters : default,
                ArgumentRegisters = nativeArity is null && !_argumentRegisters.IsDefault && _argumentRegisters.Length == trimmedArguments.Length
                    ? _argumentRegisters
                    : default
            },
            statements);
    }

    /// <summary>
    /// 签名由平台 ABI 定死的原生导入各收几个实参。libc 的内存块函数三个；Itanium C++ 异常 ABI 的几个入口按它的原型——
    /// <c>__cxa_begin_catch(void* exc)</c> 那一个实参是展开器交给落地点的异常对象指针（x0），不是本方法算出来的值，
    /// 记成零个：留着的话落地点入口上搬 x0 / x1 的拷贝一直有人读，蹦床合不掉，同一个处理器被认成好几个。
    /// </summary>
    private static int? NativeImportArity(string name) =>
        name switch
        {
            "memcpy" or "memmove" or "memset" => 3,
            "__cxa_begin_catch" or "__cxa_end_catch" or "__cxa_rethrow"
                or "__clang_call_terminate" or "_ZSt9terminatev" => 0,
            "__cxa_allocate_exception" or "__cxa_free_exception" or "_Unwind_Resume" => 1,
            "__cxa_throw" => 3,
            _ => null
        };

    private static RuntimeOperation? NativeImportOperation(string name) =>
        name switch
        {
            "_Unwind_Resume" => RuntimeOperation.UnwindResume,
            "__clang_call_terminate" or "_ZSt9terminatev" => RuntimeOperation.Terminate,
            _ => null
        };

    private static bool TryInstructionTarget(SsaOperation operation, out ulong target)
    {
        target = 0;
        if (operation.Attributes?.GetValueOrDefault("target") is not { Length: > 0 } text)
        {
            return false;
        }

        var normalized = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
            ? text[2..]
            : text;
        return ulong.TryParse(
            normalized,
            NumberStyles.AllowHexSpecifier,
            CultureInfo.InvariantCulture,
            out target)
            && target != 0;
    }

    private bool TryCreateLoweredBinaryCall(
        SsaOperation operation,
        CallTargetBinding target,
        EvidenceSet proof,
        string binaryOperator,
        out SemanticExpression.Binary binary)
    {
        binary = default!;
        if (target.ReceiverInputIndex is not null || target.ArgumentInputIndices.Length != 2)
        {
            return false;
        }

        var declared = target.ParameterTypes.IsDefault
            ? ImmutableArray<TypeConstraint>.Empty
            : target.ParameterTypes;
        var arguments = ImmutableArray.CreateBuilder<SemanticExpression>(2);
        for (var index = 0; index < 2; index++)
        {
            var type = index < declared.Length ? declared[index] : null;
            if (!TryArgument(operation, target.ArgumentInputIndices[index], type, out var argument))
            {
                return false;
            }

            arguments.Add(argument);
        }

        binary = new SemanticExpression.Binary(
            binaryOperator,
            arguments[0],
            arguments[1],
            target.ReturnType ?? OutputType(operation),
            operation.Evidence.Union(proof));
        return true;
    }

    private bool TryCreateManagedCall(
        SsaOperation operation,
        CallTargetBinding target,
        EvidenceSet proof,
        out SemanticExpression.Call call)
    {
        call = default!;
        SemanticExpression? receiver = null;
        if (target.ReceiverInputIndex is { } receiverIndex)
        {
            var canReviveSelf = _methodModel.ReceiverValue is { } ownReceiver
                && _knownValues.ContainsKey(ownReceiver)
                && target.Method?.DeclaringType is { } receiverDeclaring
                && (TypeKey.SameDefinition(_source.Method.DeclaringType, receiverDeclaring)
                    || (_resolvers.Fields as IInstanceFieldLookup)?.IsAssignableTo(_source.Method.DeclaringType, receiverDeclaring, _source.Method.DeclaringType) == true);
            if (IsEliminatedArgument(
                    operation,
                    receiverIndex,
                    1,
                    target.Method is { DeclaringType: var declaringType } ? new TypeConstraint.ManagedReference(declaringType, operation.Evidence) : null,
                    allowSelfOnPhi: canReviveSelf))
            {
                receiver = EliminatedReceiver(operation, target);
                if (s_traceEliminated)
                {
                    Console.Error.WriteLine($"[dead-arg]   接收者 {target.Method} 写成 {(receiver is SemanticExpression.Unknown ? "未知" : "this")}");
                }
            }
            else if (!TryInput(operation, receiverIndex, out receiver))
            {
                return false;
            }
        }

        // 形参类型是被调用方的事实，比"这个寄存器看起来是什么"更可靠。传进去以后 `1` 会按
        // bool 写成 `true`、按枚举写成枚举成员，实参局部也能收到被调用方要求的类型。
        var declared = target.ParameterTypes.IsDefault
            ? ImmutableArray<TypeConstraint>.Empty
            : target.ParameterTypes;
        var arguments = ImmutableArray.CreateBuilder<SemanticExpression>();
        for (var index = 0; index < target.ArgumentInputIndices.Length; index++)
        {
            var type = index < declared.Length ? declared[index] : null;
            if (type is not (null or TypeConstraint.Unknown or TypeConstraint.Conflict)
                && TryEliminatedArgument(operation, target.ArgumentInputIndices[index], ArgumentRegisterCount(type), type, out var survivingArgument))
            {
                arguments.Add(survivingArgument ?? new SemanticExpression.RuntimeIntrinsic("Default", [], type, operation.Evidence));
                continue;
            }

            if (!TryArgument(
                    operation,
                    target.ArgumentInputIndices[index],
                    type,
                    out var argument))
            {
                return false;
            }

            arguments.Add(argument);
        }

        var name = string.IsNullOrWhiteSpace(target.DisplayName)
            ? target.Method?.ToString() ?? "unknown"
            : target.DisplayName;
        var instance = ProvenInstance(operation, target);
        var instanceReturn = ProvenInstanceReturn(target, instance);
        SemanticExpression? sharedReturnBuffer = null;
        if (target.SharedGenericReturnInputIndex is { } sharedRetIdx
            && TryInput(operation, sharedRetIdx, out var sharedSlot))
        {
            sharedReturnBuffer = sharedSlot is SemanticExpression.Local && IsFrameAddress(sharedSlot)
                ? FrameAddressExpression(sharedSlot)
                : sharedSlot;
        }
        else if (target.SharedGenericReturnStackOffset is { } sharedRetStack)
        {
            var stackProof = operation.Evidence.Union(proof);
            sharedReturnBuffer = new SemanticExpression.RuntimeIntrinsic(
                "stack.argument",
                [new SemanticExpression.Constant(sharedRetStack, new TypeConstraint.Integer(64, Signedness.Signed, stackProof), stackProof)],
                new TypeConstraint.Integer(64, Signedness.Signed, stackProof),
                stackProof);
        }
        var callName = instance is { IsConstructed: true }
            ? SharedGenericUseFolding.MethodDefinitionName(name)
            : name;
        call = new SemanticExpression.Call(
            WithProvenInstance(target.Method, instance),
            callName,
            receiver,
            arguments.ToImmutable(),
            target.Dispatch,
            (instanceReturn is not null
                && (SameAbiClass(target.ReturnType, instanceReturn)
                    || ClosesDeclaredRegisterValue(target.ReturnType, instanceReturn)
                    || ReferenceOnlyInstanceOfUndeclared(target, instance, instanceReturn)
                    || sharedReturnBuffer is not null)
                    ? instanceReturn
                    : null)
                ?? target.ReturnType
                ?? OutputType(operation),
            operation.Evidence.Union(proof),
            InstanceParameterTypes(declared, instance, arguments.ToImmutable(), target.SharedGenericPointerParamBits))
        {
            StructureReturn = sharedReturnBuffer,
            InstanceValueReturn = (instanceReturn as TypeConstraint.ManagedValue)?.Type,
            ReceiverRead = target.ReceiverInputIndex is { } read ? ReceiverRegisterRead(operation, read) : null,
            IsFullySharedCallee = target.IsFullySharedCallee,
            SharedGenericPointerParamBits = target.SharedGenericPointerParamBits
        };
        if (HiddenMethodTypeArguments(operation, target) is { IsDefaultOrEmpty: false } typeArguments)
        {
            call = MethodInfoCallFolding.WithMethodTypeArguments(call, typeArguments, LiteralReturn(target, instance) ?? instanceReturn);
        }

        if (instance is null && AmbiguousMethodInfo(operation, target) is { } hidden)
        {
            call = call with { HiddenMethodInfo = Value(hidden) };
        }
        else if (instance is null && StatedObjectInstance(operation, target) is { } stated)
        {
            call = call with
            {
                Method = stated,
                DisplayName = SharedGenericUseFolding.StripSharedSuffix(call.DisplayName),
                GenericArgumentsProven = true
            };
        }
        else if (instance is null
            && target.RuntimeMethodStackOffset is { } onStack
            && operation.Opcode != MachineOpcode.TailCall
            && !StackArgumentBinding.DisabledStackPassedInstance)
        {
            // 隐藏的 MethodInfo* 按签名排在出参区里，输入寄存器里找不到它：这次调用的实例等出参区那一格的值认出来再定。
            // 尾调用（b）的出参区是本方法自己的入参区，不在这套坐标里，不记。
            call = call with { RuntimeMethodStackOffset = onStack };
        }

        return true;
    }

    /// <summary>
    /// 被调方的机器码读不读接收者那颗寄存器（<see cref="SemanticExpression.Call.ReceiverRead"/>）。原样带回、调用之后调用方又读的也算读：
    /// 值经被调方流到了结果里。判不出（间接调用、栈上的、没有入口事实）为 null。
    /// </summary>
    private bool? ReceiverRegisterRead(SsaOperation operation, int inputIndex)
    {
        if (inputIndex < 0
            || Disassembly.Aapcs64CallArgumentMap.IsAnyStackInput(inputIndex, out _, out _)
            || CalleeEntryUse(operation) is not { } use
            || ArgumentSlotRegisters(operation, IndirectTargetInputIndex(operation)) is not { } slots
            || inputIndex >= slots.Length)
        {
            return null;
        }

        var slot = slots[inputIndex];
        return use.Reads(slot) || use.Returns(slot) && !use.OnlyPreserves(slot) && ReadsAfterCall(operation, slot);
    }

    /// <summary>IL2CPP_TRACE_DEADARG=1：每个按机器码认成「调用点没给值」的实参（被调方、寄存器、那颗寄存器里留着什么）。</summary>
    private static readonly bool s_traceEliminated = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DEADARG") == "1";

    /// <summary>
    /// 这个实参在机器码里不存在：被调方按它自己的机器码不读这几颗传参寄存器（原样带回的也没人读），调用点上它们里面又不是一颗能当这个实参的值——
    /// 上一次调用留下的寄存器，而那次调用没有结果（写屏障、类初始化、返回 void 的方法）或结果的类型当不了这个形参；或者根本没有值。
    /// 链接时的死实参消除就是这样：定义可见的外部函数里用不到的形参，调用点上不再给它准备值（LLVM DeadArgumentElimination 对非本地函数的做法：
    /// 实参换成 poison）。<c>bl 写屏障; bl GenerateReward</c>：GenerateReward 不碰 this，x0 里是写屏障留下的。照寄存器里的东西去绑，
    /// 接收者就成了「写屏障的返回值」，那次写屏障也因此配不回它的字段写。
    /// 两类不算：调用点上专门算过值的寄存器（上一次调用之后有指令写它）——没开这种优化的构建里那就是源码的实参，被调方读不读都照写；
    /// 上一次调用的结果正好当得了这个实参（<c>GetFoo().Bar()</c>：结果留在 x0 里直接当接收者）——同样照写。
    /// </summary>
    /// <param name="registers">这个形参连着占几颗寄存器（HFA 的各个元素、两寄存器值的两格）：要全都如此。</param>
    /// <param name="needed">这个实参要的类型（接收者是被调方的声明类型）；不知道为 null。</param>
    private bool IsEliminatedArgument(SsaOperation operation, int inputIndex, int registers, TypeConstraint? needed, bool allowSelfOnPhi = false) =>
        TryEliminatedArgument(operation, inputIndex, registers, needed, out _, allowSelfOnPhi);

    private bool TryEliminatedArgument(
        SsaOperation operation,
        int inputIndex,
        int registers,
        TypeConstraint? needed,
        out SemanticExpression? survivingParameter,
        bool allowSelfOnPhi = false)
    {
        survivingParameter = null;
        if (inputIndex < 0
            || registers <= 0
            || Disassembly.Aapcs64CallArgumentMap.IsAnyStackInput(inputIndex, out _, out _)
            || CalleeEntryUse(operation) is not { } use
            || ArgumentSlotRegisters(operation, IndirectTargetInputIndex(operation)) is not { } slots
            || inputIndex + registers > slots.Length
            || inputIndex + registers > operation.Inputs.Length)
        {
            if (s_traceEliminated)
            {
                Console.Error.WriteLine(
                    $"[dead-arg?] {_source.Method} → {operation.Attributes?.GetValueOrDefault("target")} 第 {inputIndex} 路判不了："
                    + $"入口事实={(CalleeEntryUse(operation) is null ? "无" : "有")} 传参寄存器={ArgumentSlotRegisters(operation, IndirectTargetInputIndex(operation))?.Length.ToString(CultureInfo.InvariantCulture) ?? "无"} 输入={operation.Inputs.Length}");
            }

            return false;
        }

        var allLeftOver = true;
        var anyDefinitelyDead = false;
        for (var index = inputIndex; index < inputIndex + registers; index++)
        {
            var slot = slots[index];
            if (use.Reads(slot))
            {
                if (s_traceEliminated)
                {
                    Console.Error.WriteLine($"[dead-arg?] {_source.Method} → {operation.Attributes?.GetValueOrDefault("target")} {slot} 被调方读");
                }

                return false;
            }

            var handedBack = use.Returns(slot) && !use.OnlyPreserves(slot) && ReadsAfterCall(operation, slot);
            if (handedBack)
            {
                if (s_traceEliminated)
                {
                    Console.Error.WriteLine(
                        $"[dead-arg?] {_source.Method} → {operation.Attributes?.GetValueOrDefault("target")} {slot} 被调方不读，照绑：原样带回、调用之后有人读");
                }

                return false;
            }

            if (IsDefinitelyKilledOrUnbound(operation.Inputs[index]))
            {
                anyDefinitelyDead = true;
            }

            if (IsLeftOver(operation.Inputs[index], needed, [], allowSelfOnPhi))
            {
                continue;
            }

            // 被调方不读该寄存器，而到达这里的 Phi 中至少有一臂被调用杀掉或未定义：
            // 合法代码绝不会在被调方真读该寄存器时任由一条路径留下死值。若其余有效臂全部指向同一形参（例如透传的枚举/对象形参），
            // 直接恢复该形参；否则落成 Default(needed)。
            if (registers == 1
                && needed is not null
                && !allowSelfOnPhi
                && TryPartialKilledPhi(operation.Inputs[index], needed, out survivingParameter))
            {
                continue;
            }

            allLeftOver = false;
        }

        // 多寄存器形参（如 2 寄存器 HFA Vector2）：当被调方对全部通道均不读，且至少有一通道是已证被破坏/未绑定的死寄存器时
        // （例如 memcpy 破坏 v0 而 v1 仍留着 0f），调用点显然没有准备该实参（LLVM DAE），整颗实参落成 default。
        if (!allLeftOver && !(registers > 1 && anyDefinitelyDead))
        {
            if (s_traceEliminated)
            {
                Console.Error.WriteLine(
                    $"[dead-arg?] {_source.Method} → {operation.Attributes?.GetValueOrDefault("target")} {slots[inputIndex]} 被调方不读，照绑："
                    + $"里面是值 {SemanticDump.Expression(Value(operation.Inputs[inputIndex]))}");
            }

            return false;
        }

        if (s_traceEliminated)
        {
            Console.Error.WriteLine(
                $"[dead-arg] {_source.Method} → {operation.Attributes?.GetValueOrDefault("target")} {string.Join(",", slots.Skip(inputIndex).Take(registers))}"
                + $" 里是 {SemanticDump.Expression(Value(operation.Inputs[inputIndex]))}");
        }

        return true;
    }

    private bool TryPartialKilledPhi(SsaValueId value, TypeConstraint needed, out SemanticExpression? survivingParameter)
    {
        survivingParameter = null;
        if (Definition(value) is not { Opcode: MachineOpcode.Phi, PhiInputs.Length: > 0 } phi)
        {
            return false;
        }

        var hasDefinitelyDeadArm = false;
        SemanticExpression.Parameter? commonParameter = null;
        var allNonDeadSameParameter = true;
        var visited = new HashSet<SsaValueId> { value };
        var work = new Stack<SsaValueId>();
        foreach (var arm in phi.PhiInputs)
        {
            work.Push(arm.Value);
        }

        while (work.TryPop(out var current))
        {
            if (!visited.Add(current))
            {
                continue;
            }

            if (visited.Count > 64)
            {
                return false;
            }

            if (IsDefinitelyKilledOrUnbound(current))
            {
                hasDefinitelyDeadArm = true;
                continue;
            }

            if (Definition(current) is { Opcode: MachineOpcode.Phi, PhiInputs.Length: > 0 } nested)
            {
                foreach (var arm in nested.PhiInputs)
                {
                    work.Push(arm.Value);
                }

                continue;
            }

            if (IsLeftOver(current, needed, []))
            {
                continue;
            }

            if (Value(current) is SemanticExpression.Parameter { Index: >= 0 } parameter
                && ParameterMatchesNeeded(parameter.Type, needed))
            {
                if (commonParameter is null)
                {
                    commonParameter = parameter;
                }
                else if (commonParameter.Index != parameter.Index)
                {
                    allNonDeadSameParameter = false;
                }
            }
            else
            {
                allNonDeadSameParameter = false;
            }
        }

        if (!hasDefinitelyDeadArm)
        {
            return false;
        }

        survivingParameter = allNonDeadSameParameter ? commonParameter : null;
        return true;
    }

    private static bool IsOwnCompilerHiddenInput(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && (name.StartsWith("runtime.methodinfo", StringComparison.Ordinal)
            || name.StartsWith("runtime.shared_return", StringComparison.Ordinal));

    private bool IsIncompatibleEntryParameterForDeadSlot(TypeConstraint callerParamType, TypeConstraint? needed)
    {
        if (needed is null or TypeConstraint.Unknown or TypeConstraint.Conflict)
        {
            return false;
        }

        return (callerParamType, needed) switch
        {
            (TypeConstraint.ManagedReference, TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum) => true,
            (TypeConstraint.ManagedReference, TypeConstraint.ManagedValue { Type: var valTarget }) =>
                !TypeKey.IsCoreLibAssembly(valTarget.Assembly) || valTarget.Namespace != "System" || valTarget.Name != "Object",
            (TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum, TypeConstraint.ManagedReference { Type: { } refTarget }) =>
                !(TypeKey.IsCoreLibAssembly(refTarget.Assembly)
                  && refTarget.Namespace == "System"
                  && refTarget.Name is "Object" or "ValueType" or "Enum" or "IComparable" or "IFormattable" or "IConvertible"),
            (TypeConstraint.ManagedReference { Type: { } from }, TypeConstraint.ManagedReference { Type: { } to })
                when !string.IsNullOrEmpty(from.Assembly) && !string.IsNullOrEmpty(to.Assembly)
                     && !(TypeKey.IsCoreLibAssembly(from.Assembly) && from.Namespace == "System" && from.Name == "Object")
                     && !(TypeKey.IsCoreLibAssembly(to.Assembly) && to.Namespace == "System" && to.Name == "Object")
                     && !SharedGenericUseFolding.IsTypeParameter(from)
                     && !SharedGenericUseFolding.IsTypeParameter(to) =>
                (_resolvers.Fields as IInstanceFieldLookup) is { } lookup
                && lookup.IsAssignableTo(from, to, _source.Method.DeclaringType) == false
                && lookup.IsAssignableTo(to, from, _source.Method.DeclaringType) == false,
            _ => false
        };
    }

    private bool IsDefinitelyKilledOrUnbound(SsaValueId value)
    {
        if (KilledBy(value) is { } killer)
        {
            return !(ReturnsInTwoGeneralRegisters(killer)
                || killer.Opcode == MachineOpcode.Call && _resolvers.Abi is { } abi && killer.Outputs.Length > 0
                    && abi.TryClassifyValueTypeReturn(ReturnedValueType(killer)) is { IsHomogeneousFloatingAggregate: true });
        }

        return Definition(value) is null
            && (Value(value) is SemanticExpression.Unknown || IsOwnCompilerHiddenInput(Value(value)));
    }

    private static bool ParameterMatchesNeeded(TypeConstraint parameter, TypeConstraint needed) =>
        TypeConstraintShape.Same(parameter, needed)
        || parameter is TypeConstraint.Enum pe && needed is TypeConstraint.Enum ne && pe.Type.Equals(ne.Type)
        || parameter is TypeConstraint.ManagedValue pm && needed is TypeConstraint.Enum ne2 && pm.Type.Equals(ne2.Type)
        || parameter is TypeConstraint.Enum pe2 && needed is TypeConstraint.ManagedValue nm && pe2.Type.Equals(nm.Type);

    /// <summary>
    /// 这颗值当不了类型为 <paramref name="needed"/> 的实参：被一次调用毁掉、又不是那次调用多寄存器结果的一部分的寄存器；
    /// 一次没有结果 / 结果类型对不上的调用留下的结果寄存器；降层自己都给不出值的寄存器（入口上没人给过值，或留着调用方自身的隐藏 MethodInfo* / 共享返回缓冲指针 / 类型不兼容的入口形参）；汇合时各路都如此。
    /// 对于不读 <c>this</c> 的实例方法接收者，循环头 φ 在入口边碰巧仍是 <c>this</c>、回边却是调用残值 / 标量返回值时，
    /// 源码里必为 <c>this</c>（若真需此寄存器，编译器不能在回边将其毁掉）。
    /// </summary>
    private bool IsLeftOver(SsaValueId value, TypeConstraint? needed, HashSet<SsaValueId> joining, bool allowSelfOnPhi = false)
    {
        if (KilledBy(value) is { } killer)
        {
            // x1 是两寄存器返回值的第二格、v1..v3 是 HFA 返回值的后几个元素时，它是那次调用的结果的一部分。
            return !(ReturnsInTwoGeneralRegisters(killer)
                || killer.Opcode == MachineOpcode.Call && _resolvers.Abi is { } abi && killer.Outputs.Length > 0
                    && abi.TryClassifyValueTypeReturn(ReturnedValueType(killer)) is { IsHomogeneousFloatingAggregate: true });
        }

        if (Definition(value) is not { } producer)
        {
            var entryVal = Value(value);
            return entryVal is SemanticExpression.Unknown
                || IsOwnCompilerHiddenInput(entryVal)
                || (entryVal is SemanticExpression.Parameter { Index: >= 0, Type: var entryParamType }
                    && IsIncompatibleEntryParameterForDeadSlot(entryParamType, needed));
        }

        // 运行时结构的句柄不是托管对象：metadata usage 槽里（或槽地址上）的 Il2CppClass* / Il2CppType* / MethodInfo* / FieldInfo* / RGCTX
        // 没有对象头，正确的程序不会把它交给要对象（或值类型实例地址）的形参。被调方不读这颗寄存器、里面是为别的用途刚装进来的句柄时
        // （读静态字段前 `ldr x0, [TypeInfo]`，紧接着 `bl` 一个不碰 this 的实例方法），它是留下来的东西——照绑就成了
        // `((Tutorial)(object)typeof(Tutorial)).GetMaxPilotLevelsSum()`（game_9 Tutorial.TutorialBase，静默错码）。
        if (needed is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
            && producer.Opcode == MachineOpcode.Load
            && _resolvers.MetadataUsages?.ResolveUsage(_source, producer) is
            {
                CanRewrite: true,
                Value.Kind: MetadataUsageKind.Type or MetadataUsageKind.Method or MetadataUsageKind.Field
                    or MetadataUsageKind.RuntimeGenericContext
            })
        {
            return true;
        }

        if (producer.Opcode is MachineOpcode.Call or MachineOpcode.TailCall)
        {
            return !ResultCanBe(producer, needed);
        }

        if (producer.Opcode == MachineOpcode.Phi)
        {
            if (producer.PhiInputs.Length == 0 || joining.Count >= 32)
            {
                return false;
            }

            if (!joining.Add(value))
            {
                return true;
            }

            var allLeftOver = true;
            var anyRealLeftOver = false;
            var allLeftOverOrSelf = allowSelfOnPhi;
            foreach (var input in producer.PhiInputs)
            {
                if (joining.Contains(input.Value))
                {
                    continue;
                }

                if (IsLeftOver(input.Value, needed, joining, allowSelfOnPhi))
                {
                    anyRealLeftOver = true;
                    continue;
                }

                allLeftOver = false;
                if (!allLeftOverOrSelf || Value(input.Value) is not SemanticExpression.Parameter { Index: < 0 })
                {
                    allLeftOverOrSelf = false;
                    break;
                }
            }

            joining.Remove(value);
            return allLeftOver || (allLeftOverOrSelf && anyRealLeftOver);
        }

        return false;
    }

    /// <summary>
    /// 这次调用留在结果寄存器里的东西能不能当一颗 <paramref name="needed"/> 类型的值：没有结果的运行时 helper（写屏障、类 / 元数据初始化、
    /// 数组写检查、内存屏障、不返回的抛出）和返回 void 的方法不能；引用结果要当得了那个引用类型；标量与引用互相当不了。
    /// 目标没解出来、类型说不清的一律当能（保守：照寄存器里的值写）。
    /// </summary>
    private bool ResultCanBe(SsaOperation call, TypeConstraint? needed)
    {
        if (TryResolveHelper(call, out var helper, out _))
        {
            return helper.Operation is not (RuntimeOperation.WriteBarrier
                or RuntimeOperation.ClassInit
                or RuntimeOperation.TypeInit
                or RuntimeOperation.MetadataInit
                or RuntimeOperation.MemoryBarrier
                or RuntimeOperation.ArrayStoreCheck
                or RuntimeOperation.Throw
                or RuntimeOperation.Terminate
                or RuntimeOperation.UnwindResume);
        }

        if (_resolvers.Calls?.ResolveCall(_source, call) is not { CanRewrite: true, Value.ReturnType: { } returned })
        {
            return true;
        }

        if (IsVoid(returned))
        {
            return false;
        }

        return (returned, needed) switch
        {
            (_, null or TypeConstraint.Unknown or TypeConstraint.Conflict) => true,
            (TypeConstraint.Unknown or TypeConstraint.Conflict, _) => true,
            (TypeConstraint.ManagedReference { Type: { } from }, TypeConstraint.ManagedReference { Type: { } to }) =>
                TypeKey.SameDefinition(from, to)
                || (_resolvers.Fields as IInstanceFieldLookup)?.IsAssignableTo(from, to, _source.Method.DeclaringType) != false,
            (TypeConstraint.ManagedReference, TypeConstraint.ManagedReference) => true,
            (TypeConstraint.ManagedReference, _) or (_, TypeConstraint.ManagedReference) => false,
            (TypeConstraint.Float, TypeConstraint.Float) => true,
            (TypeConstraint.Float, _) or (_, TypeConstraint.Float) => false,
            _ => true
        };
    }

    /// <summary>形参按值传时连着占几颗传参寄存器：HFA 每个元素一颗，9–16 字节的非 HFA 值两颗，其余一颗。</summary>
    private int ArgumentRegisterCount(TypeConstraint declared)
    {
        if (HfaValuePacking.HomogeneousCount(declared, _resolvers.Abi) is > 1 and var elements)
        {
            return elements;
        }

        return declared is TypeConstraint.ManagedValue
            && _resolvers.Abi?.TryClassifyValueTypeReturn(declared) is { } aggregate
            && ValueTypeAbiLayout.IsTwoRegisterAggregate(aggregate)
                ? 2
                : 1;
    }

    /// <summary>
    /// 调用点没给值的接收者写什么：被调方不碰 this，哪个非空实例都一样。本方法自己是实例方法、它的类型能当被调方的声明类型用时写 <c>this</c>
    /// （源码里多半就是它：别的接收者调用前要判空，那颗值会留在某个寄存器里）；否则说不出是谁，明写成未知。
    /// </summary>
    private SemanticExpression EliminatedReceiver(SsaOperation operation, CallTargetBinding target)
    {
        var declaring = target.Method?.DeclaringType;
        if (_methodModel.ReceiverValue is { } own
            && _knownValues.TryGetValue(own, out var self)
            && declaring is { } wanted
            && (TypeKey.SameDefinition(_source.Method.DeclaringType, wanted)
                || (_resolvers.Fields as IInstanceFieldLookup)?.IsAssignableTo(_source.Method.DeclaringType, wanted, _source.Method.DeclaringType) == true))
        {
            return self;
        }

        return new SemanticExpression.Unknown(
            DeadReceiverFolding.EliminatedReceiverReason,
            null,
            declaring is { } type ? new TypeConstraint.ManagedReference(type, operation.Evidence) : new TypeConstraint.Unknown(operation.Evidence),
            operation.Evidence);
    }

    /// <summary>
    /// 被调方声明的返回类型里没有类型形参（<c>object GetData&lt;T&gt;(string key)</c>）：返回的就是声明的那个类型，和 T 无关
    /// （<see cref="IMethodReturnTypeLookup.FixedReturnType"/>）。
    /// </summary>
    private TypeConstraint? LiteralReturn(CallTargetBinding target, MethodKey? instance) =>
        (instance ?? target.Method) is { } method
        && (_resolvers.Fields ?? (object?)_resolvers.MetadataUsages) is IMethodReturnTypeLookup returns
            ? returns.FixedReturnType(method)
            : null;

    /// <summary>
    /// 隐藏 <c>MethodInfo*</c> 是常量 usage 槽、写明实例就是 <c>F&lt;object&gt;</c>：这不是擦除，共享代码里的调用走的是 RGCTX，
    /// 常量槽说 object 就是源码写的 object（<c>list.Cast&lt;object&gt;()</c>）。没有实参可推断时裸名字编不过（CS0411）。
    /// </summary>
    private MethodKey? StatedObjectInstance(SsaOperation operation, CallTargetBinding target)
    {
        if (target.Method is not { } method
            || SharedGenericUseFolding.StripSharedSuffix(method.Name) == method.Name)
        {
            return null;
        }

        var used = new HashSet<int>(target.ArgumentInputIndices);
        if (target.ReceiverInputIndex is { } receiver)
        {
            used.Add(receiver);
        }

        var name = SharedGenericUseFolding.MethodDefinitionName(method.Name);
        for (var index = 0; index < operation.Inputs.Length; index++)
        {
            if (!used.Contains(index)
                && TryMethodUsage(operation.Inputs[index]) is { Arguments: [var argument] } usage
                && SharedGenericUseFolding.MethodDefinitionName(usage.Name) == name
                && (SharedGenericUseFolding.IsSystemObject(argument) || SharedGenericUseFolding.IsUnityObject(argument)))
            {
                return method with { Name = SharedGenericUseFolding.StripSharedSuffix(method.Name), GenericArguments = [argument] };
            }
        }

        return null;
    }

    /// <summary>共享实例的调用：非用户实参里那枚隐藏 <c>MethodInfo*</c> 来自 φ，各路是同一方法不同实例的 usage 槽（见 <see cref="SemanticExpression.Call.HiddenMethodInfo"/>）。</summary>
    private SsaValueId? AmbiguousMethodInfo(SsaOperation operation, CallTargetBinding target)
    {
        // 目标是共享实例（名字带 `<object, …>`），或是按隐藏 MethodInfo 认出的泛型方法定义（还没有方法实参：入口是没登记的本地副本）。
        if (target.Method is not { } method
            || SharedGenericUseFolding.StripSharedSuffix(method.Name) == method.Name && !method.GenericArguments.IsDefaultOrEmpty)
        {
            return null;
        }

        var used = new HashSet<int>(target.ArgumentInputIndices);
        if (target.ReceiverInputIndex is { } receiver)
        {
            used.Add(receiver);
        }

        var name = SharedGenericUseFolding.MethodDefinitionName(method.Name);
        for (var index = 0; index < operation.Inputs.Length; index++)
        {
            if (!used.Contains(index)
                && TryMethodUsage(operation.Inputs[index]) is null
                && CarriesMethodUsages(operation.Inputs[index], name))
            {
                return operation.Inputs[index];
            }
        }

        return null;
    }

    /// <summary>
    /// 值的相等网（<see cref="PhiWeb"/>）里每个来源都是这个方法某个实例的 usage（各路的实例可以不同）。拷贝之类原样转手的接着看来源；
    /// 循环里经几颗互为入值的 φ 转手的回边不带新信息（以前按深度递归，环上的那几路到上限就整颗认不出）。
    /// </summary>
    private bool CarriesMethodUsages(SsaValueId id, string name) =>
        PhiWeb.All(
            id,
            Definition,
            (source, _) => TryMethodUsage(source) is { IsConstructed: true } usage
                && SharedGenericUseFolding.MethodDefinitionName(usage.Name) == name,
            (source, operation) => operation is { Inputs.Length: 1 } && TryMethodUsage(source) is null
                ? operation.Inputs[0]
                : null);

    /// <summary>
    /// 隐藏 <c>MethodInfo*</c> 证明了这次调用是哪个实例：调用写成那个实例（<c>ModelBase&lt;TowerModel&gt;.get_Instance</c>，不是共享代码的 <c>ModelBase&lt;object&gt;</c>）。
    /// 所有泛型类、泛型方法都一样，不看名字。
    /// </summary>
    private static MethodKey? WithProvenInstance(MethodKey? method, MethodKey? instance)
    {
        if (method is not { } shared || instance is not { } proven)
        {
            return method;
        }

        if (proven.DeclaringType.IsConstructed)
        {
            shared = shared with { DeclaringType = proven.DeclaringType };
        }

        return proven.IsConstructed
            ? shared with
            {
                Name = SharedGenericUseFolding.MethodDefinitionName(shared.Name),
                GenericArguments = proven.GenericArguments
            }
            : shared;
    }

    /// <summary>
    /// IL2CPP 托管调用最后一格是隐藏 <c>MethodInfo*</c>。用户实参映射会把它丢掉，
    /// 共享泛型的 T 却只在这个 usage 的 method_inst / Singleton class_inst 里。
    /// </summary>
    private ImmutableArray<TypeKey> HiddenMethodTypeArguments(
        SsaOperation operation,
        CallTargetBinding target)
    {
        var used = new HashSet<int>();
        if (target.ReceiverInputIndex is { } receiver
            && receiver >= 0
            && receiver < operation.Inputs.Length)
        {
            used.Add(receiver);
        }

        if (target.SharedGenericReturnInputIndex is { } sharedRet
            && sharedRet >= 0
            && sharedRet < operation.Inputs.Length)
        {
            used.Add(sharedRet);
        }

        foreach (var index in target.ArgumentInputIndices)
        {
            if (index >= 0 && index < operation.Inputs.Length)
            {
                used.Add(index);
            }
        }

        ImmutableArray<TypeKey> found = default;
        for (var index = 0; index < operation.Inputs.Length; index++)
        {
            if (used.Contains(index)
                || TryMethodInstantiations(operation.Inputs[index]) is not { IsDefaultOrEmpty: false } arguments)
            {
                continue;
            }

            if (!found.IsDefaultOrEmpty && !found.SequenceEqual(arguments))
            {
                return default;
            }

            found = arguments;
        }

        return found;
    }

    private ImmutableArray<TypeKey> TryMethodInstantiations(SsaValueId id) =>
        TryMethodUsage(id) is { } method
            ? SharedGenericUseFolding.HiddenInstantiationArguments(method)
            : default;

    /// <summary>
    /// 共享泛型实现的入口地址只说明是哪一份共享代码；隐藏 <c>MethodInfo*</c> 的 usage 才说明这次调用的是哪个
    /// 实例（libil2cpp 的共享方法体靠它区分实例）。声明返回里的 VAR / MVAR 按这个实例代换：
    /// <c>ToList&lt;FieldInfo&gt;</c> 返回 <c>List&lt;FieldInfo&gt;</c>，不是 <c>FieldInfo</c>。
    /// 只在原返回类型是开放的（未知、object、T，或数组元素 / 构造实参里还带着它们：<c>T[]</c> 共享成 <c>object[]</c>）时取用，
    /// 代换不出闭合类型就不动。只在同一个 ABI 类里细化调用的类型（<see cref="SameAbiClass"/>）。
    /// </summary>
    private TypeConstraint? InstanceReturnType(SsaOperation operation, CallTargetBinding target)
    {
        var instance = ProvenInstance(operation, target);
        return ProvenInstanceReturn(target, instance) is { } substituted
            && (SameAbiClass(target.ReturnType, substituted)
                || ClosesDeclaredRegisterValue(target.ReturnType, substituted)
                || ReferenceOnlyInstanceOfUndeclared(target, instance, substituted))
                ? substituted
                : null;
    }

    /// <summary>
    /// 声明返回已经是同一个泛型定义的值类型，只是实参没代换（C++ 签名里的 <c>StyleEnum_T__o</c> 只认得出定义）：补上实例的实参。
    /// 值的形状没变——调用本来就按这个定义的值类型排，实例与共享形布局相同（这是能共享一份代码的前提）。静态方法没有接收者，
    /// 后面按接收者闭合类型定型的那几趟够不着它（UIElements 的 <c>StyleEnum&lt;T&gt;.op_Implicit(T)</c>：返回留成光杆定义，
    /// 转换写成 <c>(StyleEnum&lt;object&gt;)FlexDirection.Row</c>，CS0453 / CS0029）。
    /// 只认按寄存器交回的值：经 x8 交回的结构体另有一套认法（见 <see cref="ReferenceOnlyInstanceOfUndeclared"/>），照旧留给后面。
    /// </summary>
    private bool ClosesDeclaredRegisterValue(TypeConstraint? declared, TypeConstraint substituted) =>
        declared is TypeConstraint.ManagedValue { Type: var open }
        && substituted is TypeConstraint.ManagedValue { Type: { IsConstructed: true } closed }
        && TypeKey.SameDefinition(open, closed)
        && !open.Equals(closed)
        && _resolvers.Abi?.TryClassifyValueTypeReturn(substituted) is { } layout
        && (ValueTypeAbiLayout.IsTwoRegisterAggregate(layout) || ValueTypeAbiLayout.IsSingleRegisterInteger(layout));

    /// <summary>
    /// 共享代码的声明返回类型解不出（Unknown），MethodInfo 证明出的实例返回一颗值类型：实例与共享代码只差引用类型实参（共享时都是 object，
    /// 都是一枚指针），这颗值的布局与共享代码返回的那颗逐位相同、ABI 一样，可以用。不用的话调用按用处定成首个寄存器的类型，
    /// 第二个返回寄存器就没绑上（MoreMountains MMF_TimescaleModifier.AutomaticShakerSetup：`(T, bool) MMFindOrCreateObjectOfType&lt;T&gt;`
    /// 之后 `tbnz w1, #0` 测的是 Item2，以前写成恒假的 `(ulong)(0 &amp; 1UL) != 0`，静默错码）。
    /// </summary>
    private bool ReferenceOnlyInstanceOfUndeclared(CallTargetBinding target, MethodKey? instance, TypeConstraint substituted)
    {
        // 只认按寄存器交回的值（x0 / x1）：Void（构造、setter 的实例「返回类型」）不是值；经 x8 交回的结构体（List<T>.Enumerator）
        // 调用形状另有一套认法（缓冲区、整颗拷贝），在这里定型会把那套抢掉（SupersonicWisdom 的两层 foreach 退成 goto、
        // Newtonsoft 的 IList 包装、g3 RayfireCluster 的 list.Add(cluster.bound)）。
        if (target.ReturnType is not (null or TypeConstraint.Unknown)
            || substituted is not TypeConstraint.ManagedValue { Type: var returned }
            || returned is { Namespace: "System", Name: "Void" }
            || instance is not { } found
            || target.Method is not { } shared
            || _resolvers.Fields as IInstanceFieldLookup is not { } lookup)
        {
            return false;
        }

        // 在非完全共享的引用共享泛型体里（如 DoubleLookupDictionary<object, object, object>），
        // 声明类型/方法实参为 System.Object 的那个位置上的类型形参（T / T1 / T2）在 IL2CPP ABI 中恒为一枚引用指针。
        var enclosingClassArgs = PrintedGenericTypeKeys.Normalize(_source.Method.DeclaringType).Arguments;
        var enclosingMethodArgs = _source.Method.Arguments;
        bool IsReferenceSharedTypeParam(TypeKey key)
        {
            if (!FactDbSemanticAdapters.IsBareTypeParameter(key))
            {
                return false;
            }

            var pos = key.Name == "T"
                ? 0
                : key.Name.Length > 1 && key.Name[0] == 'T' && int.TryParse(key.Name[1..], out var parsed)
                    ? parsed
                    : -1;
            if (pos < 0)
            {
                return false;
            }

            if (pos < enclosingClassArgs.Length)
            {
                return IsObjectPlaceholder(enclosingClassArgs[pos]);
            }

            var methodPos = pos - enclosingClassArgs.Length;
            return methodPos >= 0 && methodPos < enclosingMethodArgs.Length && IsObjectPlaceholder(enclosingMethodArgs[methodPos]);
        }

        static bool IsObjectPlaceholder(TypeKey arg) =>
            arg.Namespace == "System" && arg.Name == "Object" && arg.Arguments.IsEmpty;

        // 每一位实参要么与共享形相同，要么是引用（类 / 接口 / 数组 / 本方法体里确定按引用共享的类型形参）：
        // 它们在共享代码里都按一枚指针排布。共享代码的键上没记实参时，那一层的实参全是共享占位（object），每一位都得是引用。
        bool IsReference(TypeKey key) =>
            ManagedArrayType.IsArray(key)
            || lookup.IsValueType(key, _source.Method.DeclaringType) == false
            || IsReferenceSharedTypeParam(key);
        bool ReferenceOrSame(ImmutableArray<TypeKey> actual, ImmutableArray<TypeKey> placeholder) =>
            placeholder.IsEmpty
                ? actual.All(IsReference)
                : actual.Length == placeholder.Length && actual.Zip(placeholder).All(pair => pair.First.Equals(pair.Second) || IsReference(pair.First));

        if (!ReferenceOrSame(found.Arguments, shared.Arguments)
            || !ReferenceOrSame(found.DeclaringType.Arguments, shared.DeclaringType.Arguments))
        {
            return false;
        }

        // 把返回结构体里已证为引用共享的类型形参代回 System.Object 再按 AAPCS64 分类，避免开放形参让体积查不到。
        TypeKey CloseReferenceShared(TypeKey key)
        {
            if (IsReferenceSharedTypeParam(key))
            {
                return new TypeKey("mscorlib.dll", "System", "Object");
            }

            return key.IsConstructed
                ? key with { GenericArguments = key.Arguments.Select(CloseReferenceShared).ToImmutableArray() }
                : key;
        }

        var abiCandidate = new TypeConstraint.ManagedValue(CloseReferenceShared(returned), substituted.Evidence);
        return (_resolvers.Abi?.TryClassifyValueTypeReturn(substituted) ?? _resolvers.Abi?.TryClassifyValueTypeReturn(abiCandidate)) is { } layout
            && (ValueTypeAbiLayout.IsTwoRegisterAggregate(layout) || ValueTypeAbiLayout.IsSingleRegisterInteger(layout));
    }

    /// <summary>
    /// 共享泛型实现的入口地址只说明是哪一份共享代码，隐藏的 <c>MethodInfo*</c> 实参才说明是哪个实例（libil2cpp 的共享方法体靠它区分实例）。
    /// 调用的非用户实参里唯一的同名方法 usage、且与接收者的闭合类型不矛盾时就是这次调用的实例。
    /// </summary>
    private MethodKey? ProvenInstance(SsaOperation operation, CallTargetBinding target)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INSTANCE_RETURN") == "1")
        {
            Console.Error.WriteLine($"[instret] {target.DisplayName} method={target.Method?.DeclaringType.Namespace}|{target.Method?.DeclaringType.Name}|{target.Method?.DeclaringType.Arguments.Length} receiver={target.ReceiverInputIndex} declared={target.ReturnType?.GetType().Name}:{(target.ReturnType is TypeConstraint.ManagedReference { Type: { } k } ? k + "/" + k.Arguments.Length : "-")} open={(target.ReturnType is { } d ? SharedGenericUseFolding.IsOpenType(d) : true)}");
        }

        // 找实例要扫 usage：只在签名里真有共享实参可代换（返回或某个形参是 object / T / 构造类型里带着它们）时才找。
        // 泛型类上的静态方法例外：签名与类型实参无关时（`EventBase<T>.TypeId()` 返回 long）实例照样决定这次调用怎么写——
        // 没有接收者带出闭合类型，只有隐藏 MethodInfo* 说得出是 `EventBase<ClickEvent>`；不找就留成共享形的 `EventBase<object>.TypeId()`
        // （object 不满足 T 的约束，CS0311；几处不同实例的调用还都写成了同一句）。
        // 实例方法也一样：入口地址上记的声明类型是共享形（实参全是占位），被构造的对象、接收者的类型都从它来——签名里没有 T 也要认实例，
        // 不然经这个类型查到的字段全是占位类型（分不出第几个形参）。
        var onGenericType = target.Method is { DeclaringType: var holder }
            && PrintedGenericTypeKeys.LooksGeneric(holder);
        var isGenericMethod = target.Method is { } calleeMethod
            && (calleeMethod.IsConstructed
                || calleeMethod.Name.Contains('<', StringComparison.Ordinal)
                || calleeMethod.Name.Contains('`', StringComparison.Ordinal));
        if (!onGenericType
                && !isGenericMethod
                && target.ReturnType is { } declared && !SharedGenericUseFolding.MayHoldSharedArgument(declared)
                && !target.ParameterTypes.IsDefault && !target.ParameterTypes.Any(parameter => MayHoldSharedParameter(parameter) || parameter is TypeConstraint.Enum)
            || (_resolvers.Fields ?? (object?)_resolvers.MetadataUsages) is not IMethodReturnTypeLookup returns)
        {
            return null;
        }

        var used = new HashSet<int>(target.ArgumentInputIndices);
        if (target.ReceiverInputIndex is { } receiver)
        {
            used.Add(receiver);
        }

        if (target.SharedGenericReturnInputIndex is { } sharedRet)
        {
            used.Add(sharedRet);
        }

        MethodKey? instance = null;
        for (var index = 0; index < operation.Inputs.Length; index++)
        {
            if (used.Contains(index)
                || TryMethodUsage(operation.Inputs[index]) is not { } method
                || !(method.IsConstructed || method.DeclaringType.IsConstructed)
                || SharedCanonical(method)
                || target.Method is not { } targetMethod
                || SharedGenericUseFolding.MethodDefinitionName(method.Name)
                    != SharedGenericUseFolding.MethodDefinitionName(targetMethod.Name))
            {
                continue;
            }

            if (instance is { } existing && !SameInstance(existing, method))
            {
                return null;
            }

            instance ??= method;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_INSTANCE_RETURN") == "1")
        {
            Console.Error.WriteLine(
                $"[instret]   inputs={string.Join(" ", operation.Inputs.Select((input, index) => $"{input}{(used.Contains(index) ? "*" : string.Empty)}:{TryMethodUsage(input)?.ToString() ?? "-"}"))}");
            var traced = instance is { } usage ? returns.MethodReturnType(usage) : null;
            Console.Error.WriteLine(
                $"[instret]   usage={instance?.ToString() ?? "-"} args={instance?.Arguments.Length} substituted={traced?.GetType().Name}:{(traced is TypeConstraint.ManagedReference { Type: { } t } ? t + "/" + t.Arguments.Length : "-")}"
                + $" open={(traced is null ? "-" : SharedGenericUseFolding.IsOpenType(traced).ToString())} abi={(traced is null ? "-" : SameAbiClass(target.ReturnType, traced).ToString())}"
                + $" receiver={(instance is { } u ? AgreesWithReceiver(operation, target, u).ToString() : "-")}");
        }

        return instance is { } found && AgreesWithReceiver(operation, target, found) ? found : null;
    }

    /// <summary>
    /// 隐藏 <c>MethodInfo*</c> 证明的实例返回的闭合类型（见 <see cref="InstanceReturnType"/>），不论 ABI 类；
    /// 声明返回本来就与类型实参无关时不换。
    /// </summary>
    private TypeConstraint? ProvenInstanceReturn(CallTargetBinding target, MethodKey? instance) =>
        instance is { } found
        && !(target.ReturnType is { } declared && !SharedGenericUseFolding.MayHoldSharedArgument(declared))
        && (_resolvers.Fields ?? (object?)_resolvers.MetadataUsages) is IMethodReturnTypeLookup returns
        && (returns.MethodReturnType(found) ?? returns.MethodReturnTypeInScope(found)) is { } substituted
        && !SharedGenericUseFolding.IsErasedResult(substituted)
            ? substituted
            : null;

    private static bool MayHoldSharedParameter(TypeConstraint parameter) =>
        parameter is TypeConstraint.ManagedByRef { Type: var byRefType }
            ? byRefType is not { } referent || SharedGenericUseFolding.MayHoldSharedArgument(new TypeConstraint.ManagedReference(referent, parameter.Evidence))
            : parameter is TypeConstraint.ManagedReference or TypeConstraint.Unknown or TypeConstraint.ManagedValue or TypeConstraint.Enum
                && SharedGenericUseFolding.MayHoldSharedArgument(parameter);

    /// <summary>
    /// 实例的形参类型细化共享签名里说不清的形参（<c>out T</c> 在 C++ 里是 <c>Il2CppObject**</c>，metadata 也只给到 T）：
    /// 只在同一 ABI 类里换——byref 换成实例的 byref（metadata 的方向：<c>out</c>），共享位置上的引用换成实例的引用。
    /// 实参寄存器的分配按原签名已经排好，不受影响。
    /// </summary>
    /// <param name="bound">已经绑好的实参（与 <paramref name="declared"/> 一一对应时才用）。</param>
    private ImmutableArray<TypeConstraint> InstanceParameterTypes(
        ImmutableArray<TypeConstraint> declared,
        MethodKey? instance,
        ImmutableArray<SemanticExpression> bound = default,
        System.Numerics.BigInteger sharedGenericPointerParamMask = default)
    {
        if (instance is not { } found
            || declared.IsDefaultOrEmpty
            || (_resolvers.Fields ?? (object?)_resolvers.MetadataUsages) is not IMethodReturnTypeLookup lookup)
        {
            return declared;
        }

        // 实例可能实例化在调用方自己的类型形参上（共享方法体经 RGCTX 拿到的 `Array.IndexOf<T>`）：T 在源码里就是那个类型，
        // 形参照它代换——这时「还是共享的」只看擦除（object / 枚举占位），类型形参不算。
        // 值类型那一格本身就是 T 的不换：共享体里那颗值的类型就是占位（`Int32Enum src`），占位对占位不用转换。
        var exact = lookup.MethodParameterTypes(found);
        if ((exact ?? lookup.MethodParameterTypesInScope(found)) is not { } closed
            || closed.Length != declared.Length)
        {
            return declared;
        }

        bool StillShared(TypeConstraint type) =>
            exact is null ? SharedGenericUseFolding.IsErasedResult(type) : SharedGenericUseFolding.MayHoldSharedArgument(type);

        var refined = declared.ToBuilder();
        for (var index = 0; index < declared.Length; index++)
        {
            var isFgsPointerParam = (sharedGenericPointerParamMask & (System.Numerics.BigInteger.One << index)) != 0;
            if (isFgsPointerParam && !StillShared(closed[index]) && closed[index] is not (TypeConstraint.Unknown or TypeConstraint.Conflict))
            {
                // 完全泛型共享被调方的 void* 数据指针形参（如 List<Bubble>.Add(Bubble) / List<int>.Add(int)）：
                // 机器码里实参此时还是临时栈槽地址 sp+off（i64:Unknown），必须直接采用闭合具体类型，
                // 供随后的 FullySharedCallerFolding / FrameVariableRecovery 按准确尺寸解包栈槽！
                refined[index] = closed[index];
                continue;
            }

            if (closed[index] is TypeConstraint.ManagedByRef { Type: { } byRefType } byRef
                    && declared[index] is TypeConstraint.ManagedByRef
                    && MayHoldSharedParameter(declared[index])
                    && !StillShared(new TypeConstraint.ManagedReference(byRefType, byRef.Evidence))
                || closed[index] is TypeConstraint.ManagedReference reference
                    && declared[index] is TypeConstraint.ManagedReference or TypeConstraint.Unknown
                    && SharedGenericUseFolding.MayHoldSharedArgument(declared[index])
                    && !StillShared(reference)
                // 完全共享（<c>WriteBlittable&lt;uint&gt;(T value)</c>）：这一格的实例类型是标量，机器码里传的还是 T 那份共享形参。
                || closed[index] is TypeConstraint.Integer or TypeConstraint.Float
                    && (declared[index] is TypeConstraint.ManagedReference or TypeConstraint.Unknown && SharedGenericUseFolding.MayHoldSharedArgument(declared[index])
                        // 按相同机器码认到的是另一个实例（`RandomData<某枚举>..ctor` 与 `RandomData<int>..ctor` 一份代码）：实例说是整数，形参就不是那个枚举。
                        || declared[index] is TypeConstraint.Enum)
                // 值类型位置上的共享占位（`Int32Enum` 一族，或构造实参里带着占位的 `Nullable<Int32Enum>`、`KeyValuePair<object, Int32Enum>`）：
                // 共享实例之间布局相同，这一格就是实例说的那个值类型（`GetValueOrDefault<AttributeType, float>` 的 TKey）。
                || closed[index] is TypeConstraint.ManagedValue or TypeConstraint.Enum
                    && declared[index] is TypeConstraint.ManagedValue or TypeConstraint.Enum
                    && SharedGenericUseFolding.MayHoldSharedArgument(declared[index])
                    && !StillShared(closed[index])
                // 形参就是类型形参本身（<c>WriteBlittable&lt;T&gt;(T value)</c>），实例给的是值类型：共享签名把 T 当一枚引用，实例里这一格就是那个值类型。
                // 寄存器怎么排已经按实参绑定定了：只在绑上的实参正好就是这个值类型时换（Mirror WriteVector2Int 曾写成 <c>(T)(object)value</c>）。
                || closed[index] is TypeConstraint.ManagedValue { Type: var closedValue }
                    && declared[index] is TypeConstraint.ManagedReference { Type: { IsConstructed: false } parameter }
                    && SharedGenericUseFolding.IsTypeParameter(parameter)
                    && !StillShared(closed[index])
                    && !bound.IsDefault
                    && bound.Length == declared.Length
                    && bound[index].Type is TypeConstraint.ManagedValue { Type: var boundValue }
                    && boundValue.Equals(closedValue))
            {
                refined[index] = closed[index];
            }
        }

        return refined.MoveToImmutable();
    }

    /// <summary>
    /// 同一个方法实例：同名、同一个声明类型（连同类型实参）、同样的方法类型实参。同一次调用里 x1 与搬运它的 x8
    /// 各解出一份 usage 时，一份带 token、一份不带，仍是同一个实例。
    /// </summary>
    private static bool SameInstance(MethodKey left, MethodKey right) =>
        left == right
        || string.Equals(left.Name, right.Name, StringComparison.Ordinal)
            && TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType)
            && left.DeclaringType.Arguments.SequenceEqual(right.DeclaringType.Arguments)
            && left.Arguments.SequenceEqual(right.Arguments);

    /// <summary>
    /// 类型实参全是 <c>System.Object</c> 的 usage 就是按引用类型共享的那一份代码本身（il2cpp 的 RuntimeObject 实例），
    /// 说明不了这次调用是哪个实例（接收者 <c>Dictionary&lt;string, ViewBase&gt;</c> 也会带着 <c>&lt;object, object&gt;</c> 的 usage）。
    /// </summary>
    internal static bool SharedCanonical(MethodKey method)
    {
        var arguments = method.DeclaringType.Arguments.AddRange(method.Arguments);
        return !arguments.IsEmpty
            && arguments.All(argument => argument.Namespace == "System" && argument.Name == "Object" && argument.Arguments.IsEmpty);
    }

    /// <summary>
    /// 只在同一个 ABI 类里细化：引用（x0 里一枚指针）换成更具体的引用。值类型返回走寄存器还是 sret 是按调用点已定的
    /// 降层排的；降层时就把调用定成结构体，会让后面的帧拷贝把 sret 临时量与循环里的枚举器拆成两个变量
    /// （落地点复用那段栈存异常对象时还会被写成字段）。值类型由接收者的闭合类型在后面各趟里定。
    /// </summary>
    private static bool SameAbiClass(TypeConstraint? declared, TypeConstraint substituted) =>
        substituted is TypeConstraint.ManagedReference && declared is not TypeConstraint.ManagedValue;

    /// <summary>
    /// 实例方法的类型实参属于接收者的类：接收者静态类型是同一泛型定义的闭合实例时，usage 的声明类型实参必须与它一致。
    /// 对不上（接收者是 <c>Dictionary&lt;string, ViewBase&gt;</c>，usage 是 <c>&lt;object, object&gt;</c>）就不是这次调用的实例。
    /// </summary>
    private bool AgreesWithReceiver(SsaOperation operation, CallTargetBinding target, MethodKey found) =>
        target.ReceiverInputIndex is not { } receiver
        || receiver >= operation.Inputs.Length
        || ManagedTypeOf(operation.Inputs[receiver]) is not TypeConstraint.ManagedReference { Type: { } receiverType } receiverStatic
        || !TypeKey.SameDefinition(receiverType, found.DeclaringType)
        || receiverType.Arguments.IsEmpty
        || SharedGenericUseFolding.IsOpenType(receiverStatic)
        || receiverType.Arguments.SequenceEqual(found.DeclaringType.Arguments);

    /// <summary>
    /// 共享泛型的方法体从 rgctx 取隐藏实参（<c>ldr x8, [mi, #klass]; ldr x8, [x8, #rgctx_data]; ldr x1, [x8, #slot * 8]</c>）：这一格 metadata 写明了是哪个实例，
    /// 可能实例化在调用方自己的类型形参上（<c>CreateInstance&lt;G&gt;</c>）。这次读的结果只当隐藏实参交出去，降层后就看不见了，所以在这里认。
    /// </summary>
    /// <remarks>
    /// 2022 起类的 RGCTX 是 <c>InitializedTypeInfo(method-&gt;klass)-&gt;rgctx_data[k]</c>：<c>klass</c> 先过一次懒初始化
    /// （位已置就原样用，否则调 <c>InitFromCodegenSlow(klass)</c>），表从两路汇合的那颗值上读；编译器还常把 <c>&amp;method-&gt;klass</c>
    /// 留在写回的基址寄存器里（<c>ldr x0, [x19, #0x20]!</c>，之后每次 <c>ldr x0, [x19]</c> 都是重读 klass）。
    /// 两样都按值的来源认（<see cref="PassThroughOrigin"/>、<see cref="TryRootedAddress"/>）；以前只认三次读首尾直连，
    /// 这样取到的实例全丢了，调用按共享形定型（UIElements <c>PointerEventBase&lt;T&gt;.GetPooled</c> 里 <c>EventBase&lt;T&gt;.GetPooled()</c>
    /// 返回的 T 成了 EventBase，后面的字段一个也解不出）。
    /// </remarks>
    private MethodKey? RgctxMethodSlot(SsaOperation load, SsaValueId value)
    {
        if (_resolvers.Fields is not IStaticFieldLookup lookup
            || lookup.PointerSize is not { } pointer
            || pointer <= 0
            || !IsLoadedValue(load, value)
            || !TryRootedAddress(load, out var tableValue, out var offset)
            || offset < 0
            || offset % pointer != 0
            || offset / pointer > int.MaxValue
            || PassThroughOrigin(tableValue) is var tableOrigin && Definition(tableOrigin) is not { } table
            || !IsLoadedValue(table, tableOrigin)
            || !TryRootedAddress(table, out var owner, out var tableOffset))
        {
            return null;
        }

        var slot = (int)(offset / pointer);
        bool IsMethodInfo(SsaValueId candidate) =>
            _methodModel.RuntimeMethodValue is { } hidden
            && Representative(PassThroughOrigin(candidate)) == Representative(PassThroughOrigin(hidden));
        bool ValidExternalMethod(MethodKey candidate) =>
            RuntimeStructureFolding.AnalysisOpenParametersInScope(candidate.DeclaringType, _source.Method)
            && candidate.Arguments.All(arg => RuntimeStructureFolding.AnalysisOpenParametersInScope(arg, _source.Method));

        var klassOrigin = PassThroughOrigin(owner);
        if (tableOffset == lookup.ClassRgctxDataDisplacement)
        {
            TypeKey? ownerType = null;
            var externalOwner = false;
            if (Definition(klassOrigin) is { } klass
                && IsLoadedValue(klass, klassOrigin)
                && TryRootedAddress(klass, out var methodInfo, out var klassOffset)
                && klassOffset == lookup.MethodInfoKlassDisplacement)
            {
                if (IsMethodInfo(methodInfo))
                {
                    ownerType = _source.Method.DeclaringType;
                }
                else if (TryMethodUsage(methodInfo) is { DeclaringType.IsConstructed: true } extMethod)
                {
                    ownerType = extMethod.DeclaringType;
                    externalOwner = true;
                }
            }
            else if (TryTypeInfoUsage(klassOrigin) is { IsConstructed: true } typeOwner)
            {
                ownerType = typeOwner;
                externalOwner = !typeOwner.Equals(_source.Method.DeclaringType);
            }

            if (ownerType is { } resolvedOwner
                && lookup.FindClassRgctxSlot(resolvedOwner, slot)?.Method is { } classMethod
                && (!externalOwner || ValidExternalMethod(classMethod)))
            {
                return classMethod;
            }
        }

        if (tableOffset == lookup.MethodInfoRgctxDataDisplacement)
        {
            if (IsMethodInfo(owner))
            {
                return lookup.FindRgctxSlot(_source.Method, slot)?.Method;
            }

            if (TryMethodUsage(owner) is { } extMethod
                && (extMethod.IsConstructed || extMethod.DeclaringType.IsConstructed)
                && lookup.FindRgctxSlot(extMethod, slot)?.Method is { } methodSlot
                && ValidExternalMethod(methodSlot))
            {
                return methodSlot;
            }
        }

        return null;
    }

    /// <summary>这条操作是一次普通读（不是写回的那一格地址），<paramref name="value"/> 是读出来的值。</summary>
    private static bool IsLoadedValue(SsaOperation operation, SsaValueId value) =>
        operation.Opcode == MachineOpcode.Load
        && !operation.Outputs.IsDefaultOrEmpty
        && operation.Outputs[0] == value
        && operation.Attributes?.GetValueOrDefault("pair") != "true";

    /// <summary>
    /// 一次访存的地址看成「根 + 位移」：访存自己的位移，加上地址寄存器一路上的纯拷贝和访存写回（ARM 前 / 后变址把基址改成旧值 + 写回量，
    /// 见 lift 记下的 <c>writeback-offset</c>）。带下标寄存器的访存不算。
    /// </summary>
    private bool TryRootedAddress(SsaOperation access, out SsaValueId root, out long offset)
    {
        root = default;
        offset = TryAttributeInt(access, "displacement", out var displacement) ? displacement : 0;
        if (access.Attributes?.ContainsKey("indexInput") == true
            || AddressInput(access) is not { } current)
        {
            return false;
        }

        for (var hops = 0; hops < 8; hops++)
        {
            var definition = Definition(current);
            if (definition is { Opcode: MachineOpcode.Copy, Inputs: [var copied] })
            {
                current = copied;
                continue;
            }

            if (definition is { Opcode: MachineOpcode.Load or MachineOpcode.Store, Outputs.IsDefaultOrEmpty: false } writeback
                && writeback.Outputs[^1] == current
                && writeback.Attributes?.GetValueOrDefault("writeback") == "true"
                && TryAttributeInt(writeback, "writeback-offset", out var step)
                && AddressInput(writeback) is { } previous)
            {
                offset += step;
                current = previous;
                continue;
            }

            break;
        }

        root = current;
        return true;
    }

    /// <summary>
    /// 这颗值的来源：穿过纯拷贝、各路来源相同的 φ、被调方机器码证明原样返回 x0 的调用（<see cref="IRuntimeStructureFacts.CallReturnsFirstArgument"/>：
    /// libil2cpp 的 <c>InitFromCodegenSlow(klass)</c> 返回 klass、<c>InitRgctxFromCodegenSlow(method)</c> 返回 method）。
    /// 懒初始化的快慢两路汇合之后还是进去的那颗值。证不出来就是它自己。
    /// </summary>
    private SsaValueId PassThroughOrigin(SsaValueId value) => PassThroughOrigin(value, [], 0);

    private SsaValueId PassThroughOrigin(SsaValueId value, HashSet<SsaValueId> visiting, int depth)
    {
        if (depth > 12 || !visiting.Add(value))
        {
            return value;
        }

        try
        {
            switch (Definition(value))
            {
                case { Opcode: MachineOpcode.Copy, Inputs: [var copied] }:
                    return PassThroughOrigin(copied, visiting, depth + 1);
                case { Opcode: MachineOpcode.Phi, PhiInputs.IsDefaultOrEmpty: false } phi:
                {
                    // 绕回这个 φ 自己的那几路（循环里重读）不说明来源，只看其余各路。
                    SsaValueId? agreed = null;
                    foreach (var input in phi.PhiInputs)
                    {
                        if (visiting.Contains(input.Value))
                        {
                            continue;
                        }

                        var origin = PassThroughOrigin(input.Value, visiting, depth + 1);
                        if (origin == value || visiting.Contains(origin))
                        {
                            continue;
                        }

                        if (agreed is { } previous && Representative(previous) != Representative(origin))
                        {
                            return value;
                        }

                        agreed = origin;
                    }

                    return agreed ?? value;
                }

                case { Opcode: MachineOpcode.Call } call
                    when IsRegisterOutput(value, "x0")
                         && _resolvers.Fields is IRuntimeStructureFacts facts
                         && EvidenceAddress(call.Evidence) is { } site
                         && facts.CallReturnsFirstArgument(site):
                    foreach (var input in call.Inputs)
                    {
                        if (IsRegisterOutput(input, "x0"))
                        {
                            return PassThroughOrigin(input, visiting, depth + 1);
                        }
                    }

                    return value;
                default:
                    return value;
            }
        }
        finally
        {
            visiting.Remove(value);
        }
    }

    private bool IsRegisterOutput(SsaValueId value, string register) =>
        _source.Values.TryGetValue(value, out var machine) && machine.Variable == register;

    /// <summary>
    /// 这个值装的是哪个方法的 <c>MethodInfo*</c>：usage 槽里读出来的、RGCTX 槽里取的；经拷贝、懒初始化助手（冷路径上 usage 槽先过一次
    /// <c>initialize_runtime_metadata</c> 再当隐藏实参，返回的就是槽里那个）原样转手的接着看来源。
    /// 同一个 usage 在几条路上各取一次再汇合（两条路各自 <c>adrp; ldr x8, [got]; ldr x4, [x8]</c>，调用在汇合点之后）、
    /// 循环里经几颗互为入值的 φ 转手：按相等网（<see cref="PhiWeb"/>）各来源说的是同一个实例时就是它。只认直接读出来的那一种的话，
    /// 汇合过的隐藏 MethodInfo 认不出，调用就按入口地址上记的那个实例定型（相同机器码折到一起的 <c>ValueTuple&lt;bool, 某枚举, 某枚举&gt;..ctor</c>，
    /// 实参被转成那个枚举）。
    /// </summary>
    private readonly HashSet<SsaValueId> _resolvingMethodUsages = [];
    private readonly Dictionary<SsaValueId, MethodKey?> _methodUsageCache = [];

    private MethodKey? TryMethodUsage(SsaValueId id)
    {
        if (_methodUsageCache.TryGetValue(id, out var cached))
        {
            return cached;
        }

        if (!_resolvingMethodUsages.Add(id))
        {
            return null;
        }

        try
        {
            var resolved = PhiWeb.TryAgree<MethodKey>(
                id,
                Definition,
                (value, operation) =>
                {
                    if (operation is null)
                    {
                        return PhiWebStep<MethodKey>.Unknown;
                    }

                    if (_resolvers.MetadataUsages?.ResolveUsage(_source, operation) is { CanRewrite: true, Value.Method: { } method })
                    {
                        return PhiWebStep<MethodKey>.Known(method);
                    }

                    if (RgctxMethodSlot(operation, value) is { } slotted)
                    {
                        return PhiWebStep<MethodKey>.Known(slotted);
                    }

                    if (operation.Inputs.Length == 1)
                    {
                        return PhiWebStep<MethodKey>.SameAs(operation.Inputs[0]);
                    }

                    return !operation.Inputs.IsDefaultOrEmpty
                        && TryResolveHelper(operation, out var helper, out _)
                        && helper.Operation == RuntimeOperation.MetadataInit
                            ? PhiWebStep<MethodKey>.SameAs(operation.Inputs[0])
                            : PhiWebStep<MethodKey>.Unknown;
                },
                SameInstance,
                out var found)
                ? (MethodKey?)found
                : null;
            if (_resolvingMethodUsages.Count == 1)
            {
                _methodUsageCache[id] = resolved;
            }

            return resolved;
        }
        finally
        {
            _resolvingMethodUsages.Remove(id);
        }
    }

    /// <summary>
    /// 9–16 字节的非 HFA 返回值占 x0:x1（AAPCS64）。只读了 x1 的那一半（<c>list[i].texture</c>）时，
    /// x1 绑成「这次返回值的 [8,16)」，引用的是 x0 那颗结果局部——这次调用就必须写成赋值，否则那颗局部从没被赋过。
    /// </summary>
    private bool UpperHalfIsRead(SsaOperation call) =>
        !call.Kills.IsDefaultOrEmpty
        && call.Kills.Any(kill =>
            _usedValues.Contains(kill)
            && _source.Values.TryGetValue(kill, out var killed)
            && killed.Variable is "x1" or "w1")
        && ReturnsInTwoGeneralRegisters(call);

    private void EmitCallResult(
        SsaOperation operation,
        SemanticExpression expression,
        ImmutableArray<SemanticStatement>.Builder statements,
        bool viaSharedBuffer = false)
    {
        if (operation.Opcode == MachineOpcode.TailCall)
        {
            if (IsVoid(_methodModel.ReturnType))
            {
                statements.Add(new SemanticStatement.Expression(expression, operation.Evidence));
                statements.Add(new SemanticStatement.Return(null, operation.Evidence));
            }
            else if (_methodModel.StructureReturnValue is not null && !TailCalleeFillsTheIndirectResult(operation, expression))
            {
                // 结果已经写在入口 x8 指的缓冲里，尾调用只是最后一条语句（`str x19, [x22]; b write_barrier`
                // 或对子结构体字段的嵌套 sret 尾调用 `x8 = entry_x8 + offset(curves); b CurvesSettings.defaultSettings`）：
                // 若尾调用本身是写进宿主子结构体字段的嵌套 sret，显式还原为字段赋值，然后返回整颗外层缓冲。
                if (expression is SemanticExpression.Call nestedTailCall
                    && IsStructureReturn(AbiReturnType(nestedTailCall))
                    && TryResolveIndirectFieldTarget(operation, nestedTailCall, out var tailFieldTarget))
                {
                    statements.Add(new SemanticStatement.Assign(
                        tailFieldTarget!,
                        nestedTailCall with { StructureReturn = null },
                        operation.Evidence));
                }
                else
                {
                    statements.Add(new SemanticStatement.Expression(expression, operation.Evidence));
                }

                statements.Add(new SemanticStatement.Return(ReturnValue(operation), operation.Evidence));
            }
            else
            {
                statements.Add(new SemanticStatement.Return(expression, operation.Evidence));
            }

            return;
        }

        if (!viaSharedBuffer
            && expression is SemanticExpression.Call managedFieldSret
            && managedFieldSret.StructureReturn is null
            && IsStructureReturn(AbiReturnType(managedFieldSret))
            && TryResolveIndirectFieldTarget(operation, managedFieldSret, out var directFieldTarget))
        {
            statements.Add(new SemanticStatement.Assign(
                directFieldTarget!,
                managedFieldSret with { StructureReturn = null },
                operation.Evidence));
            foreach (var output in operation.Outputs)
            {
                if (!_usedValues.Contains(output))
                {
                    continue;
                }

                _source.Values.TryGetValue(output, out var value);
                var type = value?.Type ?? new TypeConstraint.Unknown(operation.Evidence);
                var register = string.IsNullOrEmpty(value?.Variable)
                    ? string.Empty
                    : $" {value.Variable}";
                _clobbered.Add(output);
                statements.Add(new SemanticStatement.Assign(
                    Value(output),
                    new SemanticExpression.Unknown(
                        "调用破坏了 caller-saved 寄存器" + register,
                        EvidenceAddress(operation.Evidence),
                        type,
                        operation.Evidence),
                    operation.Evidence));
            }

            return;
        }

        if (!viaSharedBuffer
            && expression is SemanticExpression.Call managed
            && managed.StructureReturn is null
            && TryInput(
                operation,
                Aapcs64CallArgumentMap.StructureReturnInputIndex,
                out var slot)
            && (IsStructureReturn(AbiReturnType(managed)) || MayHideIndirectReturn(managed.Type) && IsFrameAddress(slot)))
        {
            // 共享泛型的 List<T>.get_Item 在 metadata 里返回 object，此时还不能
            // 凭类型判 sret。AAPCS64 的 x8 若已是栈槽地址，那就是间接结果指针。
            // 缓冲就在帧基址上（`mov x8, sp`）时写成 `sp + 0`：裸局部在 IR 里是「结果写进这个变量」（见 FrameAddressExpression）。
            expression = managed with { StructureReturn = slot is SemanticExpression.Local && IsFrameAddress(slot) ? FrameAddressExpression(slot) : slot };
        }

        var returnRegister = expression.Type is TypeConstraint.Unknown
                             && ReadAfterCall(operation, "v0")
                             && !ReadAfterCall(operation, "x0")
            ? "v0"
            : ReturnRegister(expression is SemanticExpression.Call instanced ? AbiReturnType(instanced) : expression.Type);
        var result = viaSharedBuffer
            ? null
            : operation.Outputs
                .Where(output =>
                    _source.Values.TryGetValue(output, out var value)
                    && value.Variable == returnRegister)
                .Select(output => (SsaValueId?)output)
                .FirstOrDefault();
        if (!viaSharedBuffer)
        {
            result ??= operation.Outputs.Length == 1 ? operation.Outputs[0] : null;
        }
        // 已知返回 void 的调用：x0 里是垃圾，不能写成 `x0 = Foo()`。ret 的返回快照读 x0 会让 SSA 在每个
        // 汇合点给 x0 立 φ，这些版本又被合并成同一个局部——void 调用若也赋给它，局部就被标成 val Void，
        // 同一个局部上真正的调用结果（`if (x0 & 1)`）随后全按 Void 处理。
        if (result is { } resultValue
            && (operation.Outputs.Length == 1 || _usedValues.Contains(resultValue) || UpperHalfIsRead(operation))
            && !IsVoid(expression.Type))
        {
            var target = ValueWithType(resultValue, expression.Type);
            if (HfaCarrier(operation, expression, target) is var (whole, first))
            {
                statements.Add(new SemanticStatement.Assign(whole, expression, operation.Evidence));
                statements.Add(new SemanticStatement.Assign(target, first, operation.Evidence));
            }
            else
            {
                statements.Add(new SemanticStatement.Assign(target, expression, operation.Evidence));
            }
        }
        else if (viaSharedBuffer || IsStructureReturn(expression is SemanticExpression.Call returning ? AbiReturnType(returning) : expression.Type))
        {
            statements.Add(new SemanticStatement.Assign(
                new SemanticExpression.Local(
                    _nextSyntheticLocal++,
                    null,
                    expression.Type,
                    operation.Evidence),
                expression,
                operation.Evidence));
        }
        else
        {
            statements.Add(new SemanticStatement.Expression(expression, operation.Evidence));
        }

        foreach (var output in operation.Outputs)
        {
            if (output == result || !_usedValues.Contains(output))
            {
                continue;
            }

            _source.Values.TryGetValue(output, out var value);
            var type = value?.Type ?? new TypeConstraint.Unknown(operation.Evidence);
            var register = string.IsNullOrEmpty(value?.Variable)
                ? string.Empty
                : $" {value.Variable}";

            // 记下来：这个值按构造不携带任何信息，后面的调用若把它当实参读到，
            // 应当按"未绑定"处理并省略，而不是当成一个已定义的值原样传下去。
            // 寄存器名留给随后的 HFA lane 折叠：v1/v2 常是返回值的后几个分量，
            // 不是真正的垃圾。
            _clobbered.Add(output);
            statements.Add(new SemanticStatement.Assign(
                Value(output),
                new SemanticExpression.Unknown(
                    "调用破坏了 caller-saved 寄存器" + register,
                    EvidenceAddress(operation.Evidence),
                    type,
                    operation.Evidence),
                operation.Evidence));
        }
    }

    /// <summary>
    /// 调用输出里承载返回值的那一枚寄存器。AAPCS64：HFA 走 <c>v0</c>，
    /// 大于 16 字节的聚合走 sret <c>x8</c>，其余（含 ≤8 字节值类型、事实不足）走 <c>x0</c>。
    /// 不能把所有非 HFA 值类型都当成 sret——≤8 字节的句柄/小结构在 <c>w0</c>/<c>x0</c>。
    /// </summary>
    private Dictionary<SsaValueId, List<SsaOperation>>? _consumers;

    /// <summary>
    /// 调用之后这枚返回寄存器被真正读过：存储、算术、比较、拷贝，或本方法按自己的返回寄存器把它交出去。
    /// 下一次调用与 ret 按 ABI 抄下的整排寄存器快照不算读。编译器不会去读调用之后未定义的寄存器，
    /// 返回类型未知时，被读的那一枚就是这次调用放结果的地方（虚 getter 返回 float 时在 v0）。
    /// </summary>
    /// <summary>读这颗值的操作（普通输入与 φ 入边）；没人读为 null。</summary>
    private List<SsaOperation>? ConsumersOf(SsaValueId id)
    {
        if (_consumers is null)
        {
            _consumers = [];
            foreach (var operation in _source.Blocks.Values.SelectMany(block => block.Operations))
            {
                foreach (var input in operation.Inputs.Concat(operation.PhiInputs.Select(phi => phi.Value)))
                {
                    if (!_consumers.TryGetValue(input, out var list))
                    {
                        _consumers[input] = list = [];
                    }

                    list.Add(operation);
                }
            }
        }

        return _consumers.GetValueOrDefault(id);
    }

    private bool ReadAfterCall(SsaOperation call, string register)
    {
        foreach (var output in call.Outputs)
        {
            if (_source.Values.TryGetValue(output, out var value)
                && value.Variable == register
                && ReadBeyondSnapshots(output, register, []))
            {
                return true;
            }
        }

        return false;
    }

    private bool ReadBeyondSnapshots(SsaValueId id, string register, HashSet<SsaValueId> seen)
    {
        if (!seen.Add(id))
        {
            return false;
        }

        if (ConsumersOf(id) is not { } consumers)
        {
            return false;
        }

        foreach (var consumer in consumers)
        {
            switch (consumer.Opcode)
            {
                // 下一次调用按 ABI 抄下整排实参寄存器；值若坐在别的寄存器的实参槽上（fmov s1, s0 被拷贝传播吃掉），
                // 那是编译器把它挪过去的，是真读。
                case MachineOpcode.Call or MachineOpcode.TailCall:
                    if (ArgumentSlotRegisters(consumer, IndirectTargetInputIndex(consumer)) is { } slots
                        && consumer.Inputs.Select((input, index) => (Input: input, Index: index))
                            .Any(pair => pair.Input == id && pair.Index < slots.Length && slots[pair.Index] != register))
                    {
                        return true;
                    }

                    continue;
                case MachineOpcode.IndirectBranch:
                    continue;
                case MachineOpcode.Return when ReturnRegister(_methodModel.ReturnType) != register:
                    continue;
                case MachineOpcode.Phi:
                    if (consumer.Outputs.Any(output => ReadBeyondSnapshots(output, register, seen)))
                    {
                        return true;
                    }

                    continue;
                default:
                    return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 值类型返回走哪里按这次调用的实例定：共享入口声明的 <c>UniTask&lt;T&gt;</c> 按 T 是引用算 24 字节走 sret，隐藏 MethodInfo 证出是
    /// <c>UniTask&lt;bool&gt;</c> 时只有 16 字节，结果在 x0、x1（AAPCS64 B.6）。按声明算就把结果当成没有，后面读它的帧写也跟着被当死写删掉。
    /// 声明的返回类型解不出（共享泛型方法的 T 在返回类型的实参里）时同样按实例：<c>Addressables.LoadAssetAsync&lt;GameObject&gt;</c> 的 24 字节句柄走 sret。
    /// </summary>
    private static TypeConstraint AbiReturnType(SemanticExpression.Call call) =>
        call.InstanceValueReturn is { } instance
            ? new TypeConstraint.ManagedValue(instance, call.Evidence)
            : call.Type;

    private string ReturnRegister(TypeConstraint type)
    {
        if (type is TypeConstraint.Float)
        {
            return "v0";
        }

        if (type is TypeConstraint.ManagedValue managed && !IsVoid(managed))
        {
            var classified = _resolvers.Abi?.TryClassifyValueTypeReturn(managed);
            if (classified is { IsHomogeneousFloatingAggregate: true })
            {
                return "v0";
            }

            if (ValueTypeAbiLayout.IsIndirectStructureReturn(classified))
            {
                return "x8";
            }

            return "x0";
        }

        return "x0";
    }

    private bool IsFrameAddress(SemanticExpression expression, int depth = 0)
    {
        if (depth > 8)
        {
            return false;
        }

        var current = expression;
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local && seen.Add(local.Id))
        {
            var id = new SsaValueId(local.Id);
            if (_knownValues.TryGetValue(id, out var known))
            {
                current = known;
                continue;
            }

            if (local.PreferredName is "sp" or "wsp")
            {
                return true;
            }

            // 一般局部（`x8 = sp + 136`）：已知值表里没有，回到 SSA 定义看它是不是帧地址算术。
            if (Definition(id) is { Opcode: MachineOpcode.Add or MachineOpcode.Subtract, Inputs.Length: 2 } arithmetic)
            {
                var operands = arithmetic.Inputs.Select(Value).ToArray();
                return operands.Any(operand => operand is SemanticExpression.Constant)
                    && operands.Any(operand => operand is not SemanticExpression.Constant && IsFrameAddress(operand, depth + 1));
            }

            return false;
        }

        // `x8 = sp#89 + 8`：地址算术的操作数是局部，得顺着已知值再看一层。
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+" or "-" or "|" } binary
                when binary.Right is SemanticExpression.Constant:
                return IsFrameAddress(binary.Left, depth + 1);
            case SemanticExpression.Binary { Operator: "+" or "|" } binary
                when binary.Left is SemanticExpression.Constant:
                return IsFrameAddress(binary.Right, depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments.Length: 2 } arithmetic:
                return IsFrameAddress(arithmetic.Arguments[0], depth + 1) || IsFrameAddress(arithmetic.Arguments[1], depth + 1);
        }

        return FramePointerAddressFolding.IsFrameAddress(current)
            || FramePointerAddressFolding.IsLostStackAllocation(current);
    }

    /// <summary>
    /// 大于 16 字节的聚合经 <c>x8</c> 写回。不能拿 <see cref="IAbiLayoutClassifier.Classify"/>
    /// 的 Pointer 兜底当 sret——那把 ≤8 字节的句柄也算进去了。
    /// ABI 分类量不出（mscorlib 的 <c>AsyncTaskMethodBuilder</c> 这类字段事实不全的结构体）时，
    /// 退回 metadata 的实例体积：AAPCS64 §6.9 下大于 16 字节的复合类型只有 HFA（至多 4 个同型浮点，
    /// 最大 32 字节）不走 x8；首字段不是浮点的复合类型不可能是 HFA。
    /// </summary>
    /// <summary>
    /// 调用时 x8 指着帧，只有返回类型可能其实是大值类型时才算间接结果缓冲（<see cref="IndirectResultAbi"/>）。
    /// 值类型照旧看帧地址：共享泛型擦掉实参之后，按签名量出来的体积可能比真实实例小。
    /// </summary>
    /// <summary>值类型量得出体积时不用猜：16 字节以内的不走 x8，这时 x8 里的帧地址只是临时值（g1 GA_MiniJSON：`add x8, sp, #0x18` 存的是别的槽的地址，枚举返回值曾被写进那一格，`parser` 成了 `nextToken`）。</summary>
    /// <summary>
    /// 本方法经 x8 交结果时，尾调用的被调方是不是往那块缓冲里写结果的那个（<c>return Other(…)</c>：x8 原样传下去）。
    /// 被调方入口不读 x8（按它的机器码），或者签名说明它的返回值不走 x8（void、标量、引用、放得进寄存器的值类型），就不是。
    /// </summary>
    private bool TailCalleeFillsTheIndirectResult(SsaOperation operation, SemanticExpression expression)
    {
        if (CalleeIgnoresIndirectResult(operation))
        {
            return false;
        }

        if (expression is SemanticExpression.Call managed)
        {
            if (IndirectResultAbi.Admit(AbiReturnType(managed), managed, _resolvers.Abi) is null)
            {
                return false;
            }

            // 尾调用返回的是另一种具体值类型（例如 Settings.defaultSettings 尾调用 CurvesSettings.defaultSettings
            // 往 x8 + offset(curves) 写子结构体），绝不能把子结构体调用误当成整颗外层结构体的返回值。
            if (_methodModel.ReturnType is TypeConstraint.ManagedValue { Type: var methodRet }
                && managed.Type is TypeConstraint.ManagedValue { Type: var calleeRet }
                && !IsOpenOrSharedPlaceholder(methodRet)
                && !IsOpenOrSharedPlaceholder(calleeRet)
                && !TypeKey.SameDefinition(methodRet, calleeRet))
            {
                return false;
            }
        }

        if (operation.Inputs.Length > Aapcs64CallArgumentMap.StructureReturnInputIndex)
        {
            var sretInput = operation.Inputs[Aapcs64CallArgumentMap.StructureReturnInputIndex];
            if (_resolvers.Fields?.TryDecomposeAddress(_source, sretInput, 0, out _, out var offset, out _) == true
                && offset != 0)
            {
                return false;
            }

            if (HasNonZeroAddressOffset(sretInput))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsOpenOrSharedPlaceholder(TypeKey type) =>
        (string.IsNullOrEmpty(type.Assembly) && string.IsNullOrEmpty(type.Namespace) && !type.IsConstructed)
        || type.Name is "__Il2CppFullySharedGenericType" or "__Il2CppFullySharedGenericStructType" or "Il2CppFullySharedGenericAny";

    private bool HasNonZeroAddressOffset(SsaValueId valueId)
    {
        if (Definition(valueId) is not { Opcode: MachineOpcode.Add or MachineOpcode.Subtract, Inputs.Length: 2 } op)
        {
            return false;
        }

        foreach (var input in op.Inputs)
        {
            if (Value(input) is SemanticExpression.Constant c
                && SemanticConstants.TryInt64(c, out var delta)
                && delta != 0)
            {
                return true;
            }
        }

        return false;
    }

    private bool TryResolveIndirectFieldTarget(
        SsaOperation operation,
        SemanticExpression.Call managed,
        out SemanticExpression.Field? fieldTarget)
    {
        fieldTarget = null;
        if (_resolvers.Fields is not IInstanceFieldLookup lookup
            || managed.Type is not TypeConstraint.ManagedValue { Type: var calleeValueType }
            || IsOpenOrSharedPlaceholder(calleeValueType)
            || operation.Inputs.Length <= Aapcs64CallArgumentMap.StructureReturnInputIndex)
        {
            return false;
        }

        var sretSsa = operation.Inputs[Aapcs64CallArgumentMap.StructureReturnInputIndex];
        var hostId = sretSsa;
        long totalOffset = 0;
        TypeKey? decomposedOwner = null;
        if (_resolvers.Fields.TryDecomposeAddress(_source, sretSsa, 0, out var decomposedHost, out var decomposedOffset, out decomposedOwner)
            && decomposedOffset >= 0)
        {
            hostId = decomposedHost;
            totalOffset = decomposedOffset;
        }
        else if (Definition(sretSsa) is { Opcode: MachineOpcode.Add, Inputs.Length: 2 } addOp)
        {
            var left = Value(addOp.Inputs[0]);
            var right = Value(addOp.Inputs[1]);
            if (SemanticConstants.TryInt64(right, out var rightDelta) && rightDelta > 0)
            {
                hostId = addOp.Inputs[0];
                totalOffset = rightDelta;
            }
            else if (SemanticConstants.TryInt64(left, out var leftDelta) && leftDelta > 0)
            {
                hostId = addOp.Inputs[1];
                totalOffset = leftDelta;
            }
        }

        var receiver = Value(hostId);
        if (IsFrameAddress(receiver) || ManagedArrayType.IsArray(receiver.Type))
        {
            return false;
        }

        var ownerKey = decomposedOwner ?? receiver.Type switch
        {
            TypeConstraint.ManagedValue { Type: var value } => value,
            TypeConstraint.ManagedReference { Type: var reference } => reference,
            _ => null
        };
        if (ownerKey is not { } resolvedOwnerKey
            || (totalOffset == 0 && TypeKey.SameDefinition(resolvedOwnerKey, calleeValueType)))
        {
            return false;
        }

        return TryResolveTypedSubStructField(
            receiver,
            resolvedOwnerKey,
            totalOffset,
            receiver.Type is TypeConstraint.ManagedValue,
            calleeValueType,
            lookup,
            operation.Evidence,
            depth: 0,
            out fieldTarget);
    }

    private bool TryResolveTypedSubStructField(
        SemanticExpression receiver,
        TypeKey owner,
        long remainingOffset,
        bool ownerIsUnboxedValue,
        TypeKey targetValueType,
        IInstanceFieldLookup lookup,
        EvidenceSet evidence,
        int depth,
        out SemanticExpression.Field? fieldTarget)
    {
        fieldTarget = null;
        if (depth >= 6 || remainingOffset < 0)
        {
            return false;
        }

        if (ownerIsUnboxedValue && lookup.CompleteUnboxedInstanceFields(owner) is { Count: > 0 } allFields)
        {
            foreach (var (off, binding) in allFields)
            {
                if (off == remainingOffset
                    && binding.Type is TypeConstraint.ManagedValue { Type: var fieldType }
                    && TypeKey.SameDefinition(fieldType, targetValueType))
                {
                    fieldTarget = new SemanticExpression.Field(binding.Key, receiver, false, binding.Type, evidence);
                    return true;
                }
            }

            foreach (var (off, binding) in allFields)
            {
                if (off > remainingOffset
                    || binding.Type is not TypeConstraint.ManagedValue { Type: var nestedType }
                    || TypeKey.SameDefinition(nestedType, owner))
                {
                    continue;
                }

                var nestedSize = lookup.UnboxedInstanceSize(nestedType, _source.Method.DeclaringType);
                if (nestedSize is not > 0 || remainingOffset >= off + nestedSize.Value)
                {
                    continue;
                }

                var nestedReceiver = new SemanticExpression.Field(binding.Key, receiver, false, binding.Type, evidence);
                if (TryResolveTypedSubStructField(
                    nestedReceiver,
                    nestedType,
                    remainingOffset - off,
                    ownerIsUnboxedValue: true,
                    targetValueType,
                    lookup,
                    evidence,
                    depth + 1,
                    out fieldTarget))
                {
                    return true;
                }
            }

            return false;
        }

        if (lookup.FindInstanceField(owner, remainingOffset, _source.Method.DeclaringType) is { } direct
            && direct.Type is TypeConstraint.ManagedValue { Type: var directType }
            && TypeKey.SameDefinition(directType, targetValueType))
        {
            fieldTarget = new SemanticExpression.Field(direct.Key, receiver, false, direct.Type, evidence);
            return true;
        }

        return false;
    }

    private bool MayHideIndirectReturn(TypeConstraint type) =>
        IndirectResultAbi.MayReturnIndirectly(type)
        && !(type is TypeConstraint.ManagedValue { Type: var value }
            && (_resolvers.Fields as IInstanceFieldLookup)?.UnboxedInstanceSize(value) is <= 16);

    private bool IsStructureReturn(TypeConstraint type)
    {
        if (type is not TypeConstraint.ManagedValue managed || IsVoid(managed))
        {
            return false;
        }

        var classified = _resolvers.Abi?.TryClassifyValueTypeReturn(managed);
        if (classified is { } layout)
        {
            return ValueTypeAbiLayout.IsIndirectStructureReturn(layout);
        }

        if (_resolvers.Fields is not IInstanceFieldLookup lookup
            || lookup.UnboxedInstanceSize(managed.Type) is not { } size
            || size <= 16)
        {
            return false;
        }

        if (size > 32)
        {
            return true;
        }

        return lookup.FindInstanceField(managed.Type, 0) is { Type: not TypeConstraint.Float } ;
    }

    private static TypeConstraint StringType(EvidenceSet evidence) =>
        new TypeConstraint.ManagedReference(
            new TypeKey("System.Private.CoreLib", "System", "String"),
            evidence);

    /// <summary>
    /// 描出的 16×float 乘法：用户实参是两颗矩阵（地址在 x0/x1），结果走 sret x8。
    /// 类型优先用 helper 绑定时记下的 T；没有就退回 Unity 的 <c>Matrix4x4</c>——它是
    /// 2020–6000 里唯一的 64 字节 16-float 聚合。
    /// </summary>
    private bool TryLowerOutlinedFloatMultiply(
        SsaOperation operation,
        HelperIdentity helper,
        EvidenceSet proof,
        out SemanticExpression.Call call)
    {
        call = default!;
        if (!TryInput(operation, 0, out var left)
            || !TryInput(operation, 1, out var right)
            || IsScalarResidue(left)
            || IsScalarResidue(right))
        {
            return false;
        }

        var type = helper.ManagedType
            ?? new TypeKey("UnityEngine.CoreModule.dll", "UnityEngine", "Matrix4x4");
        var evidence = operation.Evidence.Union(proof);
        var value = new TypeConstraint.ManagedValue(type, evidence);
        SemanticExpression? sret = TryInput(
            operation,
            Aapcs64CallArgumentMap.StructureReturnInputIndex,
            out var slot)
            ? slot
            : null;
        call = new SemanticExpression.Call(
            new MethodKey(type, "op_Multiply"),
            "op_Multiply",
            null,
            [left, right],
            CallDispatch.Direct,
            value,
            evidence,
            [value, value],
            sret);
        return true;
    }

    /// <summary>
    /// 目标未知时 lowering 会把还活着的 SIMD 残值列成实参。x0/x1 必须是聚合地址，
    /// 不能是刚才算 warp 留下的 float。
    /// </summary>
    private static bool IsScalarResidue(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Float
            or TypeConstraint.Integer { Width: <= 32 };

    private bool TryResolveHelper(
        SsaOperation operation,
        out HelperIdentity helper,
        out EvidenceSet evidence)
    {
        helper = default!;
        evidence = EvidenceSet.Empty;
        var address = _resolvers.Addresses?.ResolveAddress(_source, operation);
        if (address is { CanRewrite: true }
            && _helperBindings.TryGetFact(address.Value, out helper, out var bindingEvidence))
        {
            evidence = address.Evidence.Union(bindingEvidence);
            return true;
        }

        var got = _resolvers.Got?.ResolveGot(_source, operation);
        if (got is { CanRewrite: true, Value.TargetAddress: { } targetAddress }
            && _helperBindings.TryGetFact(targetAddress, out helper, out bindingEvidence))
        {
            evidence = got.Evidence.Union(bindingEvidence);
            return true;
        }

        return false;
    }

    private SemanticExpression LowerHelperExpression(
        SsaOperation operation,
        HelperIdentity helper,
        EvidenceSet proof)
    {
        var elided = 0;
        var identityMap = helper.ArgumentMap.IsDefaultOrEmpty
            || helper.ArgumentMap.Select((source, index) => source == index).All(same => same);
        // Object::New(Il2CppClass*) 只收 klass（libil2cpp 2020–6000 同一签名）：调用点上碰巧还活着的 x1 不是它的实参，
        // 带上就会被后面的「分配 + 构造」折叠当成构造实参。签名同样固定的几种（装箱 (klass, data)、懒初始化 (slot)、类初始化 (klass)、
        // 类型检查 (obj, klass)、写屏障 (target, value)、判空 (obj)）一样按规范元数取：它们的体深处会调到判不出的运行时函数，
        // 入口分析只能保守地把还没动过的寄存器全算读，调用前 v0 里留着的东西就成了装箱的第三个实参（g3 JSONParser.ParseValue 的
        // catch 里 `return 0` 剩成 `call.unknown(typeof(Int32), 0, default(object))`）。
        var count = helper.ArgumentCount
            ?? (helper.Operation is RuntimeOperation.ObjectNew or RuntimeOperation.Box or RuntimeOperation.MetadataInit
                    or RuntimeOperation.ClassInit or RuntimeOperation.TypeInit or RuntimeOperation.IsInst or RuntimeOperation.CastClass
                    or RuntimeOperation.WriteBarrier or RuntimeOperation.NullCheck or RuntimeOperation.ThreadStaticData
                ? HelperWrapperBinder.CanonicalArity(helper.Operation)
                : null);
        var arguments = !identityMap
            ? helper.MapArguments(operation.Inputs).Select(Value).ToImmutableArray()
            : count is { } known
                ? operation.Inputs.Take(Math.Max(0, known)).Select(Value).ToImmutableArray()
                : ArityUnknownArguments(operation, out elided);
        var evidence = WithElisionNote(operation.Evidence.Union(proof), elided);
        var returnType = helper.ReturnType
            ?? (helper.Operation == RuntimeOperation.ObjectNew ? AllocatedObjectType(operation) : null)
            ?? OutputType(operation);
        if (helper.Operation == RuntimeOperation.ObjectNew
            && helper.ManagedType is { } objectType)
        {
            return new SemanticExpression.NewObject(
                objectType,
                [],
                helper.ReturnType
                    ?? new TypeConstraint.ManagedReference(objectType, evidence),
                evidence);
        }

        if (helper.Operation == RuntimeOperation.ArrayNew
            && helper.ManagedType is { } elementType
            && arguments.Length >= 2)
        {
            return new SemanticExpression.NewArray(
                elementType,
                arguments[1],
                ManagedArrayType.Allocated(elementType, helper.ReturnType, evidence),
                evidence);
        }

        // 造异常对象的 helper（GetArgumentNullException(paramName) / GetInvalidCastException(...)）：就是 `new T(args)`。
        if (helper.Operation == RuntimeOperation.ExceptionNew && helper.ManagedType is { } exceptionType)
        {
            return new SemanticExpression.NewObject(
                exceptionType,
                arguments.Length > 0 ? arguments : ExceptionMessageArguments(helper, evidence),
                new TypeConstraint.ManagedReference(exceptionType, evidence),
                evidence);
        }

        // 这些操作的调用惯用形（`call.unknown(typeof(T))` 是 object_new、`call.unknown(&T_var)` 是懒初始化……）
        // 已有整套按形状认的趟；名字仍写 call.unknown 让它们照常工作，把操作挂在 Operation 上供最后精确兜底。
        // 接口派发慢路径（GetInterfaceInvokeDataFromVTable(obj, itf, slot)）也留 call.unknown：VirtualDispatchFolding 按这个形认。
        // _Unwind_Resume 也留 call.unknown：结构化层的 personality 残渣判断（IsResume）按这个名字认落地点收尾。
        if (helper.Operation is RuntimeOperation.ObjectNew or RuntimeOperation.ClassInit or RuntimeOperation.MetadataInit
            or RuntimeOperation.Box or RuntimeOperation.Unbox or RuntimeOperation.IsInst or RuntimeOperation.CastClass
            or RuntimeOperation.ArrayNew or RuntimeOperation.TypeInit or RuntimeOperation.IsAssignableFrom
            or RuntimeOperation.Terminate or RuntimeOperation.CompareExchange or RuntimeOperation.Exchange or RuntimeOperation.UnwindResume
            or RuntimeOperation.GetExecutingAssembly or RuntimeOperation.GenericVirtualMethodLookup or RuntimeOperation.ThreadStaticData
            || helper.Operation == RuntimeOperation.Interface && helper.ArgumentCount == 3)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "call.unknown",
                arguments,
                returnType,
                evidence,
                helper.Operation)
            {
                CallsResolvedMethod = helper.Name == HelperWrapperBinder.InterfaceInvokerName,
                AccessWidth = helper.AtomicWidth,
                MarksReference = helper.MarksReference
            };
        }

        return new SemanticExpression.RuntimeIntrinsic(
            helper.Operation.IntrinsicName(),
            arguments,
            returnType,
            evidence,
            helper.Operation);
    }

    /// <summary>
    /// 分配 helper 的结果类型：<c>Object::New(Il2CppClass* klass)</c>（libil2cpp 2020–6000 同一签名）返回 klass 的一个实例。
    /// helper 自带类型（专门化的包装）时取它；否则 klass 实参是 T 的 TypeInfo usage（槽里的值，不是槽地址）时就是 T。
    /// 数组只经 array_new 建，klass 是数组类型时不认。
    /// </summary>
    private TypeConstraint? AllocatedObjectType(SsaOperation operation)
    {
        if (operation.Opcode is not (MachineOpcode.Call or MachineOpcode.TailCall)
            || !TryResolveHelper(operation, out var helper, out _)
            || helper.Operation != RuntimeOperation.ObjectNew)
        {
            return null;
        }

        if (helper.ManagedType is { } known)
        {
            return new TypeConstraint.ManagedReference(known, operation.Evidence);
        }

        var arguments = helper.MapArguments(operation.Inputs);
        return arguments.Length > 0
            && TryTypeInfoUsage(arguments[0]) is { } type
            && !ManagedArrayType.IsArray(type)
                ? new TypeConstraint.ManagedReference(type, operation.Evidence)
                : null;
    }

    /// <summary>值经单输入的搬运链追到一次 TypeInfo usage 槽值的读：那个 klass 的类型。</summary>
    private TypeKey? TryTypeInfoUsage(SsaValueId id, int depth = 0)
    {
        id = PassThroughOrigin(id);
        if (depth > 8 || Definition(id) is not { } definition)
        {
            return null;
        }

        if (_resolvers.MetadataUsages?.ResolveUsage(_source, definition)
            is { CanRewrite: true, Value: { Kind: MetadataUsageKind.Type, Type: { } type, IsSlotAddress: false } })
        {
            return type;
        }

        return definition.Inputs.Length == 1 ? TryTypeInfoUsage(definition.Inputs[0], depth + 1) : null;
    }

    /// <summary>helper 里写死的非空异常消息 → 构造实参 <c>("…")</c>；空串或无消息在 libil2cpp FromNameMsg 中走无参默认构造。</summary>
    private static ImmutableArray<SemanticExpression> ExceptionMessageArguments(HelperIdentity helper, EvidenceSet evidence) =>
        helper.Message is { Length: > 0 } message
            ? [new SemanticExpression.Constant(message, StringType(evidence), evidence)]
            : [];

    private (string Name, EvidenceSet Evidence) CandidateCallName(
        SsaOperation operation,
        ProvenFact<CallTargetBinding>? target)
    {
        if (target is { Confidence: not EvidenceConfidence.Unknown }
            && !string.IsNullOrWhiteSpace(target.Value.DisplayName))
        {
            return (target.Value.DisplayName, target.Evidence);
        }

        var address = _resolvers.Addresses?.ResolveAddress(_source, operation);
        if (address is { Confidence: not EvidenceConfidence.Unknown }
            && _helperBindings.TryGetDisplayName(
                address.Value,
                out var helperName,
                out var bindingEvidence))
        {
            return (helperName, address.Evidence.Union(bindingEvidence));
        }

        var got = _resolvers.Got?.ResolveGot(_source, operation);
        if (got is { Confidence: not EvidenceConfidence.Unknown, Value.TargetAddress: { } targetAddress }
            && _helperBindings.TryGetDisplayName(
                targetAddress,
                out helperName,
                out bindingEvidence))
        {
            return (helperName, got.Evidence.Union(bindingEvidence));
        }

        // 最后看是不是走 PLT 的导入函数。走到这里说明既不是托管方法、也不在画像授权的
        // helper 名单里——C++ 运行时那一侧就是这样，它们的名字挂在重定位项上。
        // 发真名总好过一律叫 unknown：读的人至少能看出调用了谁。
        if (_resolvers.ImportedSymbols is { } imports)
        {
            foreach (var candidate in new[] { address?.Value, got?.Value.TargetAddress })
            {
                if (candidate is { } value && imports.TryGetName(value, out var imported))
                {
                    return (
                        imported,
                        new EvidenceSet(
                        [
                            new EvidenceRef(
                                EvidenceSourceKind.Derived,
                                EvidenceConfidence.Fact,
                                "call.plt",
                                $"0x{value:X} 是 PLT 桩，重定位项指向导入符号 {imported}")
                        ]));
                }
            }
        }

        return ("unknown", EvidenceSet.Empty);
    }

    /// <summary>
    /// HFA 形参只在 <see cref="CallTargetBinding.ArgumentInputIndices"/> 里记下第一个
    /// SIMD 寄存器。其余分量与首寄存器连续，按元素个数向后读，收成一次构造。
    /// 三个分量都是占位时不要发明 <c>new T(0,0,0)</c>：后面的 HFA 返回值接回还要把
    /// 这个槽当占位替换。
    /// </summary>
    /// <summary>栈传形参在出参区里的字节数：基元按宽度，引用 / 指针 8，值类型按按值传的分类（9–16 字节占两格）。</summary>
    private int StackArgumentSize(TypeConstraint? declared) => declared switch
    {
        TypeConstraint.Integer { Width: > 0 and var width } => Math.Max(1, (width + 7) / 8),
        TypeConstraint.Float { Width: > 0 and var width } => width / 8,
        TypeConstraint.Enum { Underlying.Width: > 0 and var width } => Math.Max(1, (width + 7) / 8),
        TypeConstraint.ManagedValue when _resolvers.Abi?.TryClassifyValueTypeReturn(declared) is { Size: > 0 } byValue
            && (byValue.Size <= 16 || byValue.IsHomogeneousAggregate) => byValue.Size,
        _ => 8
    };

    private bool TryArgument(
        SsaOperation operation,
        int inputIndex,
        TypeConstraint? declared,
        out SemanticExpression argument)
    {
        argument = default!;
        var abi = _resolvers.Abi;
        // 落在栈上的形参没有输入寄存器：放出参区占位，语义层按调用前写进 [sp + 偏移] 的值填上。
        // 尾调用（b）时本帧已拆，sp 回到入口：出参区是本方法自己的入参区。
        if (Disassembly.Aapcs64CallArgumentMap.IsAnyStackInput(inputIndex, out var stackOffset, out var indirectStack))
        {
            // AAPCS64 IndirectStack（>16B 聚合）：栈槽存放的是 8 字节指针而非按值结构体本体。
            var stackSize = indirectStack ? 8 : StackArgumentSize(declared);
            argument = StackArgumentBinding.Placeholder(
                stackOffset,
                stackSize,
                declared ?? new TypeConstraint.Unknown(operation.Evidence),
                operation.Evidence,
                tailCall: operation.Opcode == MachineOpcode.TailCall,
                // 被调方按它自己的机器码不读这一段入参：调用前那次写可能被链接时一起删了，找不到写时填零值。
                unread: _resolvers.EntryStackArguments is { } stackUses
                    && TryInstructionTarget(operation, out var callee)
                    && !stackUses.ReadsIncoming(callee, stackOffset, stackSize));
            return true;
        }

        var count = declared is null ? 1 : HfaValuePacking.HomogeneousCount(declared, abi);
        if (count <= 1 || declared is null)
        {
            if (declared is TypeConstraint.ManagedValue managed
                && TryPackTwoRegisterArgument(operation, inputIndex, managed, out argument))
            {
                return true;
            }

            return TryInput(operation, inputIndex, declared, out argument);
        }

        if (!TryInput(operation, inputIndex, null, out var first))
        {
            return false;
        }

        if (HfaValuePacking.IsPackedValue(first, declared))
        {
            var lanes = new SemanticExpression[count];
            lanes[0] = first;
            var laneElement = HfaValuePacking.ElementType(declared, abi, operation.Evidence);
            for (var offset = 1; offset < count; offset++)
            {
                if (TryInput(operation, inputIndex + offset, null, out var next))
                {
                    // 常量是寄存器里的位串（`mov w8, #0x446f0000; fmov s1, w8` 是 956f，SSA 跟着 w8 定成 i32）：
                    // 按 HFA 元素类型取，才是那个 float，不会被当成「不是 float 的残 lane」丢掉。
                    lanes[offset] = next is SemanticExpression.Constant
                        && TryInput(operation, inputIndex + offset, laneElement, out var typed)
                            ? typed
                            : next;
                }
            }

            argument = HfaValuePacking.TryInsertScalarLanes(
                    first,
                    lanes,
                    declared,
                    abi,
                    operation.Evidence)
                ?? first;
            return true;
        }

        var evidence = operation.Evidence;
        var element = HfaValuePacking.ElementType(declared, abi, evidence);
        var parts = new SemanticExpression[count];
        var hasPendingCallLane = false;
        // 第一格和后面几格一样按元素类型取：`movi d0, #0` 是调用前真写的 0，留成裸整数 0 会被当成寄存器残渣，换成前面某次返回的分量
        // （g1 FurnitureObject：`new Vector3(0f, euler.y + 90f, 0f)` 成了 `new Vector3(euler.x, euler.y + 90f, 0f)`）。
        var firstInput = first is SemanticExpression.Constant && TryInput(operation, inputIndex, element, out var typedFirst) ? typedFirst : first;
        if (IsPendingUnresolvedCallLane(operation.Inputs[inputIndex], firstInput))
        {
            parts[0] = firstInput with { Type = element };
            hasPendingCallLane = true;
        }
        else
        {
            parts[0] = HfaValuePacking.ReplacePlaceholder(firstInput, element, evidence);
        }

        var writtenZeros = first is SemanticExpression.Constant;
        for (var offset = 1; offset < count; offset++)
        {
            if (TryInput(operation, inputIndex + offset, element, out var next))
            {
                writtenZeros &= next is SemanticExpression.Constant;
                if (IsPendingUnresolvedCallLane(operation.Inputs[inputIndex + offset], next))
                {
                    // 前一条未解析调用（如外提的原生多浮点叶子函数或未定型的间接调用）的结果寄存器 v1..v3 不可在降层时抹成 0f：
                    // 保留占位让后续 NativeCalleeInlining / CallResultRegisterBinding 按调用身份精确接回真正分量。
                    parts[offset] = next with { Type = element };
                    hasPendingCallLane = true;
                }
                else
                {
                    parts[offset] = HfaValuePacking.ReplacePlaceholder(next, element, evidence);
                }
            }
            else
            {
                writtenZeros = false;
                parts[offset] = HfaValuePacking.Zero(element, evidence);
            }
        }

        if (!hasPendingCallLane && parts.All(HfaValuePacking.IsPlaceholderComponent))
        {
            // 每条 lane 都是写定的 0（`fmov s0, wzr; fmov s1, wzr; fmov s2, wzr`），不是没定义的寄存器：这颗实参就是 default(T)。
            // 退回首个输入会把它交成那个整数 0（g4 GameLevelMgr.Start 的 `localPosition = 0`）。都没定义时仍不凭空造值。
            if (writtenZeros)
            {
                argument = new SemanticExpression.RuntimeIntrinsic("Default", [], declared, evidence);
                return true;
            }

            return TryInput(operation, inputIndex, declared, out argument);
        }

        if (HfaValuePacking.Create(declared, parts, evidence) is not { } packed)
        {
            return TryInput(operation, inputIndex, declared, out argument);
        }

        argument = packed;
        return true;
    }

    /// <summary>
    /// 判断该浮点输入是否来自前一条尚未解析出返回类型的调用（如原生 HFA 叶子或虚/接口/委托间接调用）的结果寄存器。
    /// 已知返回标量/void 的托管调用或已知非浮点聚合运行时 helper 的被破坏寄存器不在此列。
    /// </summary>
    private bool IsPendingUnresolvedCallLane(SsaValueId inputId, SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Unknown unknown)
        {
            return false;
        }

        if (LateHfaReturnElementFolding.Producer(unknown.Reason) is not null)
        {
            return true;
        }

        SsaOperation? killer = null;
        if (Analysis.Origins.OriginScope.Current is { } facts
            && CallResultRegisterBinding.ResultRegister(facts, unknown) is var (originCall, _))
        {
            killer = originCall;
        }
        else if (KilledBy(inputId) is { Opcode: MachineOpcode.Call } killedCall)
        {
            killer = killedCall;
        }

        if (killer is null)
        {
            return false;
        }

        if (_resolvers.Calls?.ResolveCall(_source, killer) is { CanRewrite: true })
        {
            return false;
        }

        if (TryResolveHelper(killer, out var helper, out _)
            && helper.Operation != RuntimeOperation.FloatAggregateMultiply)
        {
            return false;
        }

        return true;
    }

    /// <summary>BCL 的 <c>System.Span&lt;T&gt;</c> / <c>System.ReadOnlySpan&lt;T&gt;</c>：（托管指针, 长度）两格，运行时定义的布局。</summary>
    internal static bool IsSpanLike(TypeKey type) =>
        type.Namespace == "System" && type.Name is "Span`1" or "ReadOnlySpan`1";

    /// <summary>IL2CPP_TRACE_TWOREG=1：两寄存器值类型实参在降层拼不成按字段构造（留成 lane 链）的调用点。</summary>
    private static readonly bool TraceTwoRegister = Environment.GetEnvironmentVariable("IL2CPP_TRACE_TWOREG") == "1";

    /// <summary>
    /// 9–16 字节的非 HFA 实参占连续两个通用寄存器。映射只记下第一个，
    /// 第二个里的字段（Vector3Int 的 z）会丢成 <c>FromPointer</c>。
    /// 两个寄存器都在，就按字段偏移拆成 <c>new T(...)</c>。2020–6000 都这样传。
    /// </summary>
    private bool TryPackTwoRegisterArgument(
        SsaOperation operation,
        int inputIndex,
        TypeConstraint.ManagedValue declared,
        out SemanticExpression argument)
    {
        argument = default!;
        if (_resolvers.Abi?.TryClassifyValueTypeReturn(declared) is not { } layout
            || !ValueTypeAbiLayout.IsTwoRegisterAggregate(layout)
            || _resolvers.Fields as IInstanceFieldLookup is not { } fields
            || !TryInput(operation, inputIndex, null, out var low)
            || !TryInput(operation, inputIndex + 1, null, out var high))
        {
            return false;
        }

        // 低格已经是一整颗 T（约定 x0 = V 记整颗 V），高格又正好是它的第 1 格：就是 V。高格改过时不是：
        // CurrencyConverter.RecalculateValues 的 `node = d[c]; node.Amount += n; d[c] = node` 只改了 x1 的低 32 位，
        // 以前照样交出整颗 V，写成 `d[c] = d[c]`（静默错码）。
        if (low.Type is TypeConstraint.ManagedValue { Type: { } already }
            && TypeKey.SameDefinition(already, declared.Type)
            && HoldsWholeTwoRegisterValue(operation.Inputs[inputIndex], low, layout.Size)
            && IsSecondLaneOf(low, high, operation.Inputs[inputIndex], operation.Inputs[inputIndex + 1], declared.Type, layout.Size, fields))
        {
            argument = low;
            return true;
        }

        // 高格的源头还是未绑定的 live-in（目标晚解出的调用之后读到的 x1）：值说不清，按字段拆它没有意义，
        // 拆进 `new T?(…)` 之后 LateSecondReturnLaneFolding 也认不回「那次调用返回值的第 1 格」。两格都留着，同下面拼不成的退路。
        // 两格是同一颗值的两个字（同一处内存相邻的两个字、同一条 `ldp` 的两路、汇合的每条来路上各自成对）时也留着：那颗值此刻还没定型，
        // 按字段拆就丢了「两格是同一颗」这件事，之后每个字段各自溯源，高格的字段经拆箱 / 帧格的另一种写法读回来，
        // 拼成 `new Guid(v._a, v._b, v._c, ((Guid)o)._d, …)`（访问不到的私有字段，认不回 v；Newtonsoft 十处拆箱的 Guid）。
        // 留成 lane 链，语义层定型之后整颗认回（RegisterValueConstructionFolding.WholeOfLanes），认不回再按位拆。
        // Nullable 本来就拆不成按字段的构造（`ldp x2, x3, [sp]` 读回帧上的 `long?`：VoodooTuneManager.HandleConfigResponseSuccess；
        // 一路成对读、另一路都清零的 `c ? default : o.price`：AdnTokenHelper.GetUserPurchases）。
        if (Value(SsaOrigin(operation.Inputs[inputIndex + 1])) is SemanticExpression.Unknown
            || AreWordsOfOneValue(operation.Inputs[inputIndex], operation.Inputs[inputIndex + 1], layout.Size, 0)
            || IntegerAggregateArgumentPacking.TryPack(
                declared,
                layout.Size,
                low,
                high,
                fields,
                operation.Evidence)
            is not { } packed)
        {
            if (TraceTwoRegister)
            {
                Console.Error.WriteLine(
                    $"[tworeg] {_source.Method.DeclaringType.FullName}::{_source.Method.Name}\t{declared.Type.FullName}\t"
                    + $"{low.GetType().Name}/{low.Type.GetType().Name}\t{high.GetType().Name}/{high.Type.GetType().Name}");
            }

            // 这里拼不成按字段构造（浮点字段的位在通用寄存器里、嵌套结构体、两格还没定型……）：两格都留着（同两寄存器返回值的写法），
            // 语义层末尾按位拆回字段（RegisterValueConstructionFolding），Span / ReadOnlySpan 在结构化之后认成 `new Span<T>(arr)`。
            // 以前只留首格：第二个寄存器里的字段静默丢掉（`new AreaWithDistance { area, distance }` 成了 `(AreaWithDistance)(object)area`）。
            argument = RegisterLanes.InsertLane(
                RegisterLanes.InsertLane(
                    new SemanticExpression.RuntimeIntrinsic("Default", [], declared, operation.Evidence),
                    0,
                    low,
                    operation.Evidence),
                1,
                high,
                operation.Evidence);
            return true;
        }

        argument = packed;
        return true;
    }

    /// <summary>
    /// 两格是从内存里同一颗值读出来的：同一次 16 字节成对读（<c>ldp</c>）的两路，或同基址上相邻的两次读。
    /// <paramref name="size"/> 是那颗值的体积：第二个字只有尾巴有意义，读满尾巴的窄读也算（见 <see cref="IsSecondWordInMemory"/>）。
    /// </summary>
    private bool IsOneMemoryValue(SsaValueId low, SsaValueId high, long size = 2 * RegisterLanes.LaneBytes)
    {
        var lowOrigin = SsaOrigin(low);
        var highOrigin = SsaOrigin(high);
        return Definition(lowOrigin) is { Opcode: MachineOpcode.Load, Outputs: [var first, var second] } pair
                && pair.Attributes?.GetValueOrDefault("pair") == "true"
                && TryAttributeInt(pair, "size", out var read) && read == 2 * RegisterLanes.LaneBytes
                && first.Equals(lowOrigin) && second.Equals(highOrigin)
            || IsSecondWordInMemory(lowOrigin, highOrigin, size);
    }

    /// <summary>
    /// 低格局部是否已经代表完整的两寄存器聚合值（形参、两寄存器调用返回，或已落地的整宽字段读）。
    /// 若低格本身只是 <c>ldp</c> 拆出的 <c>load.compound_part(..., 0)</c>、未落地的 <c>load.unknown</c>，
    /// 或窄于结构体总宽的标量内存读（如 <c>ldrb</c> 仅读 <c>Nullable.hasValue</c> 但被来源引擎标了结构体类型），
    /// 绝不可丢弃高格——否则高格变死代码被删，<c>SoleLaneLoadNarrowing</c> 会把 16B 成对读截断成 8B 首字。
    /// </summary>
    private bool HoldsWholeTwoRegisterValue(SsaValueId lowId, SemanticExpression low, int totalBytes)
    {
        if (low is SemanticExpression.Parameter)
        {
            return true;
        }

        var origin = SsaOrigin(lowId);
        if (Definition(origin) is { Opcode: MachineOpcode.Load } loadOp)
        {
            if (loadOp.Attributes?.GetValueOrDefault("pair") == "true")
            {
                return false;
            }

            if (TryAttributeInt(loadOp, "size", out var loadedBytes) && loadedBytes < totalBytes)
            {
                return false;
            }
        }

        var originValue = Value(origin);
        if (originValue is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part" or "load.unknown" or "load.compound" }
            || PartialReadEvidence.Read(originValue.Evidence) is { } partial && partial < totalBytes)
        {
            return false;
        }

        return originValue is SemanticExpression.Parameter or SemanticExpression.Call or SemanticExpression.Field or SemanticExpression.ArrayElement;
    }

    /// <summary>
    /// 高格正好是低格那颗两寄存器值 V 的第 1 格（低格按约定记整颗 V）：
    /// <list type="bullet">
    /// <item><c>load.register_lane(V, 1)</c>，V 可以是低格本身，也可以是低格在 SSA 上拷过来的源头（接调用结果的局部 vs 调用）；</item>
    /// <item>V 偏移 8 的字段，第二格里有意义的字节只有这一个字段（<c>ReadOnlySpan</c> 的 <c>_length</c>，后面是填充）；</item>
    /// <item>产生 V 的那次调用之后的 x1（见 <see cref="IsSecondReturnLaneOf"/>）；</item>
    /// <item>与读出 V 的那次读同基址、偏移多 8 的读，两次读之间没有写内存（见 <see cref="IsSecondWordInMemory"/>）。</item>
    /// </list>
    /// 高格是算出来的（<c>Amount += n</c> 改了 x1 的低 32 位）时不是。
    /// </summary>
    private bool IsSecondLaneOf(SemanticExpression low, SemanticExpression high, SsaValueId lowId, SsaValueId highId, TypeKey type, long size, IInstanceFieldLookup fields)
    {
        var lowSource = Value(SsaOrigin(lowId));
        bool SameValue(SemanticExpression candidate) =>
            SemanticDefinitions.StructurallyEqual(candidate, low) || SemanticDefinitions.StructurallyEqual(candidate, lowSource);

        if (RegisterLanes.TryLoadLane(high, out var highSource, out var highLane))
        {
            return highLane == 1 && SameValue(highSource);
        }

        if (high is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var key }
            && SameValue(receiver)
            && fields.ValueTypeInstanceFields(type) is { Length: > 0 } layout
            && layout.Where(field => field.Offset >= RegisterLanes.LaneBytes).ToArray() is [var only]
            && only.Offset == RegisterLanes.LaneBytes
            && string.Equals(only.Key.Name, key.Name, StringComparison.Ordinal))
        {
            return true;
        }

        return AreWordsOfOneValue(lowId, highId, size, 0);
    }

    /// <summary>
    /// 两格在 SSA 上是同一颗两寄存器值的第 0、1 个字：同一处内存相邻的两次读、同一条成对读的两路、同一次两寄存器返回的 x0 / x1。
    /// 两格都是同一块上的 φ 时，每条来路上各自成对即可（<c>switch</c> 的每个 case 各读一颗 ObscuredInt，汇合后一起交给 <c>op_Implicit</c>：
    /// g3 AnalyticManager.GetBalance，不认就成了 <c>insert(insert(default, 0, 汇合的低格), 1, 汇合的高格)</c>）。
    /// </summary>
    private bool AreWordsOfOneValue(SsaValueId lowId, SsaValueId highId, long size, int depth)
    {
        var (low, high) = (SsaOrigin(lowId), SsaOrigin(highId));
        // 高格可以隔着只留尾巴的拷贝（`ldr w8, [x19, #off + 8]; bfxil x2, x8, #0, #32`：读回字段的后 4 个字节再放进实参寄存器的低位）。
        var tail = TailOrigin(highId, size, out var keepsTail);
        if (IsOneMemoryValue(lowId, highId, size)
            || keepsTail && IsOneMemoryValue(low, tail, size)
            || IsSecondReturnLaneOf(lowId, highId, size))
        {
            return true;
        }

        // 汇合的一条来路上两格都清零：那条路交出的是 default（`c ? 读出来的那颗 : default` 的清零臂）。只在来路上认——
        // 调用点直接摆两个 0 的照旧按格拼。
        bool Cleared(SsaValueId word) => _source.Values.TryGetValue(word, out var described) && described.Constant == 0;
        if (depth > 0 && Cleared(low) && Cleared(high))
        {
            return true;
        }

        return depth < 4
            && Definition(low) is { Opcode: MachineOpcode.Phi, PhiInputs: { Length: >= 2 } lows } lowPhi
            && Definition(high) is { Opcode: MachineOpcode.Phi, PhiInputs: var highs } highPhi
            && lows.Length == highs.Length
            && _source.Blocks.Values.Any(block => block.Operations.Contains(lowPhi) && block.Operations.Contains(highPhi))
            && lows.All(input => highs.FirstOrDefault(other => other.Predecessor == input.Predecessor) is { } paired
                && AreWordsOfOneValue(input.Value, paired.Value, size, depth + 1));
    }

    /// <summary>
    /// 两格是从内存里同一处读出来的头两个 8 字节：同一基址上位移差 8 的两次 8 字节读
    /// （NativeAds.Hide 读 <c>this+0x54</c> / <c>this+0x5c</c> 两格传 <c>Guid</c>）。两次读要在同一块里、读的是同一个内存版本
    /// （中间没有写内存也没有调用），带下标寄存器和回写的读不算。<c>ldp</c> 的两路降层时按 lane 拆（首路不定成整颗），走不到这里。
    /// </summary>
    private bool IsSecondWordInMemory(SsaValueId low, SsaValueId high, long size = 2 * RegisterLanes.LaneBytes)
    {
        if (Definition(low) is not { Opcode: MachineOpcode.Load, MemoryInput: { } memory } lowLoad
            || Definition(high) is not { Opcode: MachineOpcode.Load } highLoad
            || highLoad.MemoryInput != memory)
        {
            return false;
        }

        // 第二个字里有意义的只有值的尾巴：12 字节的值（ObscuredBool）后一格用 `ldr w1` 只读 4 个字节，读满尾巴就够。
        bool PlainWord(SsaOperation load, long needed, out int displacement)
        {
            displacement = 0;
            return load.Outputs.Length == 1
                && load.Attributes?.ContainsKey("indexInput") != true
                && load.Attributes?.ContainsKey("writeback-offset") != true
                && TryAttributeInt(load, "size", out var bytes)
                && bytes <= RegisterLanes.LaneBytes
                && bytes >= needed
                && TryAttributeInt(load, "displacement", out displacement);
        }

        SsaValueId? Base(SsaOperation load) =>
            TryAttributeInt(load, "addressInput", out var index) && index >= 0 && index < load.Inputs.Length
                ? load.Inputs[index]
                : null;

        return PlainWord(lowLoad, RegisterLanes.LaneBytes, out var lowDisplacement)
            && PlainWord(highLoad, Math.Clamp(size - RegisterLanes.LaneBytes, 1, RegisterLanes.LaneBytes), out var highDisplacement)
            && highDisplacement == lowDisplacement + RegisterLanes.LaneBytes
            && Base(lowLoad) is { } lowBase
            && Base(highLoad) == lowBase
            && _source.Blocks.Values.Any(block =>
                block.Operations.Any(operation => ReferenceEquals(operation, lowLoad))
                && block.Operations.Any(operation => ReferenceEquals(operation, highLoad)));
    }

    /// <summary>沿 SSA 上的整颗拷贝（<c>Copy</c>）找到值的源头。</summary>
    private SsaValueId SsaOrigin(SsaValueId value)
    {
        for (var depth = 0; depth < 8 && Definition(value) is { Opcode: MachineOpcode.Copy, Inputs: [var copied] }; depth++)
        {
            value = copied;
        }

        return value;
    }

    /// <summary>
    /// 高格是不是低格那颗两寄存器值的第 1 格：低格是一次两寄存器返回调用的 x0（可以隔着拷贝），高格隔着拷贝正是那次调用之后的 x1。
    /// 拷贝里有只搬低 32 位的（<c>mov w24, w1</c>，高 32 位清零）时，这颗值偏移 8 之后有意义的字节不能超过 4（sanandreas AreaIndexes 12 字节，
    /// 第二格只有一个 4 字节字段）。
    /// </summary>
    private bool IsSecondReturnLaneOf(SsaValueId low, SsaValueId high, long size)
    {
        var lowOrigin = SsaOrigin(low);
        var highOrigin = TailOrigin(high, size, out var keepsMeaningful);
        return keepsMeaningful
            && !_definedValues.Contains(highOrigin)
            && _source.Values.TryGetValue(highOrigin, out var second)
            && second.Variable is "x1" or "w1"
            && KilledBy(highOrigin) is { } producer
            && ReturnsInTwoGeneralRegisters(producer)
            && producer.Outputs.Length > 0
            && producer.Outputs[0] == lowOrigin;
    }

    /// <summary>
    /// 沿「保住值尾巴」的拷贝找高格的源头：整颗拷贝、截宽 / 零扩展、掩码、把源的低位放进旧寄存器的 <c>bfxil</c> / <c>bfi</c>。
    /// 第二个字里有意义的只有值的尾巴（体积减 8 个字节）；链上哪一步丢了其中的位，<paramref name="keepsMeaningful"/> 就是 false。
    /// </summary>
    private SsaValueId TailOrigin(SsaValueId value, long size, out bool keepsMeaningful)
    {
        // 第二格里有意义的低位数；拷贝链上每一次截宽（W 寄存器、AND 掩码）都得把它们全留着。
        var meaningful = (int)Math.Min(64, Math.Max(0, (size - RegisterLanes.LaneBytes) * 8));
        keepsMeaningful = true;
        ulong? MaskOf(SsaValueId constant) =>
            _source.Values.TryGetValue(constant, out var described) ? described.Constant : null;

        for (var depth = 0; depth < 8; depth++)
        {
            if (_source.Values.TryGetValue(value, out var described) && described.Width is > 0 and < 64 && described.Width < meaningful)
            {
                keepsMeaningful = false;
            }

            switch (Definition(value))
            {
                case { Opcode: MachineOpcode.Copy, Inputs: [var copied] }:
                    value = copied;
                    continue;
                // 截宽 / 零扩展：输出的宽度在上面已经按有意义的位查过。
                case { Opcode: MachineOpcode.ZeroExtend or MachineOpcode.Truncate, Inputs: [var resized] }:
                    value = resized;
                    continue;
                // `mov w24, w1` 降成 `x24 = x1 & 0xFFFFFFFF`：掩码盖住全部有意义的位就只是一次截宽拷贝。
                case { Opcode: MachineOpcode.And, Inputs: [var left, var right] }
                    when (MaskOf(right) ?? MaskOf(left)) is { } mask:
                    if (meaningful < 64 && (mask & ((1UL << meaningful) - 1)) != (1UL << meaningful) - 1 || meaningful == 64 && mask != ulong.MaxValue)
                    {
                        keepsMeaningful = false;
                    }

                    value = MaskOf(right) is not null ? left : right;
                    continue;
                // `bfxil x20, x1, #0, #32`（`bfi` 同）：把源的低 width 位放进目的的低位，目的的高位留着寄存器里的旧值。
                // 有意义的位都在这 width 位里时，它就是源的一次截宽拷贝（12 字节的 ArtifactItem 第二格只有 count 那 4 个字节）。
                case { Opcode: MachineOpcode.Opaque, Inputs: [_, var inserted, var lsb, var width] } bitfield
                    when bitfield.Attributes?.GetValueOrDefault("mnemonic") is "bfxil" or "bfi"
                        && MaskOf(lsb) == 0
                        && MaskOf(width) is { } bits:
                    if (bits < (ulong)meaningful)
                    {
                        keepsMeaningful = false;
                    }

                    value = inserted;
                    continue;
                // `and x9, x21, #0xffffffff00000000; orr x21, x8, x9`：一边先掩掉了全部有意义的低位（只留寄存器旧值的高半），尾巴全来自另一边。
                case { Opcode: MachineOpcode.Or, Inputs: [var left, var right] } when ClearsTail(right) || ClearsTail(left):
                    value = ClearsTail(right) ? left : right;
                    continue;
            }

            break;
        }

        return value;

        bool ClearsTail(SsaValueId masked) =>
            meaningful is > 0 and < 64
            && Definition(masked) is { Opcode: MachineOpcode.And, Inputs: [var first, var second] }
            && (MaskOf(second) ?? MaskOf(first)) is { } mask
            && (mask & ((1UL << meaningful) - 1)) == 0;
    }

    private bool TryInput(
        SsaOperation operation,
        int index,
        out SemanticExpression expression) =>
        TryInput(operation, index, null, out expression);

    private bool TryInput(
        SsaOperation operation,
        int index,
        TypeConstraint? refined,
        out SemanticExpression expression)
    {
        expression = default!;
        if (index < 0 || index >= operation.Inputs.Length)
        {
            return false;
        }

        // 形参类型只用来给立即数定型。局部不能跟着改：同一个局部还会在别处按它自己的类型
        // 被解引用，被调用方的形参往往是个基类，改过去之后那些成员访问就都不成立了。
        expression = Value(operation.Inputs[index]);
        if (refined is not null
            && expression is SemanticExpression.Constant constant
            && Refine(constant, refined) is { } refinedConstant)
        {
            expression = refinedConstant;
        }

        return true;
    }
}
