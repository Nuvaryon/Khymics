using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class AccessPathFolding
{
    /// <summary>
    /// <c>ldr q, [A, #off]</c>（load.compound 单地址形式）读的是一整颗 ≤16 字节值类型：地址按线性形 + 布局解出
    /// 值类型槽（字段 / 数组元素，可嵌套）时，就是那个槽。槽体积超过 16、或解到的是标量，都不收（那是分段拷贝或相邻标量对）。
    /// </summary>
    private static SemanticExpression? TryAggregateLoad(
        SemanticExpression expression,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        TypeConstraint.ManagedValue? assignTargetType = null)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } load
            || load.Arguments.Length is < 1 or > 2)
        {
            return null;
        }

        long offset = 0;
        if (load.Arguments.Length == 2 && !AccessPathFacts.TryInteger(load.Arguments[1], out offset))
        {
            return null;
        }

        if (evaluator.Evaluate(load.Arguments[0], offset, out _) is not { } address)
        {
            return null;
        }

        // 位移 0、读的类型（或赋值目标局部的声明类型）就是接收者这颗值类型本身（如 sret 返回槽 `load.compound(slot)`
        // 或 HFA 局部读 `load_result:val Plane = load.compound(plane:val Plane, 0)`，下游已按 Plane 字段消费）：
        // ECMA-335 §II.10.7 保证值类型不可能包含自身类型字段，读的就是整颗槽本身，绝不向内钻进首成员（否则生成 normal.normal.x）。
        var assignedValueType = assignTargetType
            ?? (evaluator.Statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue targetValue },
                    Value: var assignedValue
                } && ReferenceEquals(assignedValue, load)
                ? targetValue
                : null);
        if (address.Terms.Length == 0
            && address.Offset == 0
            && address.Base is (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement)
            && address.Base is { Type: TypeConstraint.ManagedValue { Type: { } heldKey } } wholeBase
            && !Analysis.Origins.OriginScope.IsRegisterHeldValue(wholeBase)
            && ((load.Type is TypeConstraint.ManagedValue { Type: { } readKey }
                    && Model.TypeKey.SameDefinition(readKey, heldKey)
                    && (load.AccessWidth == 0 || resolver.ValueSize(heldKey) == load.AccessWidth))
                || (assignedValueType is { Type: var assignedKey }
                    && Model.TypeKey.SameDefinition(assignedKey, heldKey))))
        {
            return wholeBase;
        }

        resolver.Aggregate = true;
        try
        {
            if (resolver.Resolve(address, load.Type, load.Evidence, out _)
                is { Type: TypeConstraint.ManagedValue { Type: var key } } slot
                && !(load.Type is TypeConstraint.ManagedValue { Type: var wantKey }
                    && !Model.TypeKey.SameDefinition(wantKey, key))
                && !(assignedValueType is { Type: var wantTargetKey }
                    && !Model.TypeKey.SameDefinition(wantTargetKey, key))
                && !(evaluator.Statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && evaluator.ChunkCopied.Contains(target.Id)
                    && resolver.ValueSize(key) < load.AccessWidth))
            {
                // 宽读（如 ldp w23, w24，AccessWidth = 8）落在较窄的 4 字节枚举/小值类型字段上时，
                // 必须保留 WideAccessEvidence 供后续 lane 读解析紧邻的第二个字段，并防止 InlinedGetterFolding 丢失宽读信息。
                if (load.AccessWidth >= 8
                    && slot is SemanticExpression.Field { IsStatic: false } slotField
                    && WideAccessEvidence.Read(slotField.Evidence) is null
                    && resolver.SlotWidth(slotField.Type) is > 0 and var slotBytes
                    && slotBytes < load.AccessWidth)
                {
                    return slotField with { Evidence = WideAccessEvidence.Tag(slotField.Evidence, load.AccessWidth, WideFieldOffset(slotField, address.Offset, resolver)) };
                }

                return slot;
            }

            return null;
        }
        finally
        {
            resolver.Aggregate = false;
        }
    }

    /// <summary>
    /// 值类型放在寄存器里按 lane 取：<c>compound_part(v, i)</c> 是 4 字节浮点 lane（f64 时 8 字节），
    /// <c>register_lane(v, i)</c> 是 8 字节通用寄存器 lane（AAPCS64 两寄存器聚合）。v 的类型是值类型 T 时，
    /// lane i 就是 T 里偏移 i·宽 的字段（HFA 成员连续排布、两寄存器聚合按 8 字节切）。字段宽度要容得下这次访问。
    /// </summary>
    /// <param name="narrowed">用处只取这条 lane 的低几个字节（<c>(int)load.register_lane(v, 1)</c>）：访问就那么宽、那种类型；为空时整条 lane。</param>
    private static SemanticExpression? TryLaneRead(
        SemanticExpression expression,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        (int Bytes, TypeConstraint Type)? narrowed = null,
        TypeConstraint.ManagedValue? expectedTargetType = null)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part" or "load.register_lane",
                Arguments: [var value, var laneArgument]
            } lane
            || !AccessPathFacts.TryInteger(laneArgument, out var index)
            || index is < 0 or > 3)
        {
            return null;
        }

        var valueType = value.Type as TypeConstraint.ManagedValue
            ?? (value is SemanticExpression.Local laneLocal ? LaneValueType(laneLocal, evaluator) : null);

        if (valueType is null || IsPrimitiveValue(valueType.Type))
        {
            return null;
        }

        var receiver = value.Type is TypeConstraint.ManagedValue ? value : value with { Type = valueType };
        // ECMA-335 §II.10.7：值类型 T 不能包含类型为 T 自身的字段。
        // 若 `load.compound_part(v:val T, 0)` 本身或所赋目标已被定型为整颗 `val T`
        //（AAPCS64 两寄存器聚合 `ldp x24, x25` 的第 0 路作为整颗 T 传递，第 1 路已被折叠吸收），
        // 绝不能再按 8 字节 lane 下钻成首字段（否则把整颗 FontDefinition 误窄成 .m_Font，或把 Scale 留成 load.compound_part 残留）。
        if (index == 0
            && lane.Name == "load.compound_part"
            && ((lane.Type is TypeConstraint.ManagedValue laneValue && AccessPathFacts.SameType(laneValue.Type, valueType.Type))
                || (expectedTargetType is not null && AccessPathFacts.SameType(expectedTargetType.Type, valueType.Type))))
        {
            return receiver;
        }

        var width = lane.AccessWidth is 4 or 8 or 16
            ? lane.AccessWidth
            : lane.Name == "load.register_lane" ? 8 : LaneWidth(lane.Type);
        // Unknown 会让任意窄整数字段都算配上。8 字节 lane 不能收成 1 字节的 bool。
        var access = lane.Type is TypeConstraint.Unknown && width >= 8
            ? new TypeConstraint.Integer(width * 8, Signedness.Unknown, lane.Evidence)
            : lane.Type;
        // 读进来就定成 32 位以内整数的寄存器字（用它的是 w 寄存器：只读低 32 位，见 ISA）：同样只是低几个字节。
        if (narrowed is null
            && lane.Name == "load.register_lane"
            && lane.Type is TypeConstraint.Integer { Width: var narrowBits }
            && narrowBits is 8 or 16 or 32)
        {
            narrowed = (narrowBits / 8, lane.Type);
        }

        if (narrowed is { } part)
        {
            // 截下来的那几个字节：下标仍按整条 lane 的宽度数，访问只有截宽。
            return part.Bytes < width
                ? LaneField(resolver, receiver, valueType.Type, index * width, part.Type, lane.Evidence, part.Bytes)
                : null;
        }

        if (LaneField(resolver, receiver, valueType.Type, index * width, lane.Type, lane.Evidence, width) is { } direct)
        {
            return direct;
        }

        // clang 常经整数通用寄存器（w/x，如 `ldp w26, w25` 再 `fmov s, w`）搬运结构体中的 float/double 字段：
        // 若按未定符号同宽整数在偏移 `index * width` 上找不到整数字段，检查是否存在同宽浮点叶子字段。
        if (lane.Name == "load.compound_part"
            && width is 4 or 8
            && lane.Type is TypeConstraint.Integer { Width: var rawBits, Signedness: Signedness.Unknown }
            && rawBits == width * 8
            && LaneField(resolver, receiver, valueType.Type, index * width, new TypeConstraint.Float(rawBits, lane.Evidence), lane.Evidence, width) is { } floatLane)
        {
            return floatLane;
        }

        // 两寄存器聚合的 lane 是 8 字节寄存器字，可它的**字段**常常只有 4 字节
        // （`CodeStage…ObscuredInt`：hash@0 / hiddenValue@4 / currentCryptoKey@8 / fakeValue@12，
        // 源码侧的 `(int)load.register_lane(v, 1)` 就是把高位寄存器低半个当 int 用）。
        // 先按 8 字节 lane 找字段（`int` 装不进 `long` lane，必然落空），再按 32 位重试一次：
        // 偏移不变（`index×8`），只把"这次访问有多宽"收窄到 4 字节。判据仍然只是
        // "偏移上有宽度容得下的字段"，与类型名 / 脚本 / Unity 版本无关。
        // ldp 读出的两寄存器聚合，8 字节一份的 compound_part 同理（`ValueTuple<object, Int32Enum>` 的第 1 份低半是 Item2）；
        // 只在这一格的高半是填充时收——高半另有字段（`{ ref; int b; int c }`）那就是两个字段，收成 b 会把 c 丢掉。
        // 类型还没定的寄存器字（KeyValuePair<string, float> 的第 1 颗，低半是 Value，float 经 w 寄存器搬）同理。
        var registerWord = lane.Name == "load.register_lane"
            && (lane.Type is TypeConstraint.Integer { Width: > 32 }
                || lane.Type is TypeConstraint.Unknown && !resolver.HasValueFieldWithin(valueType.Type, index * width + 4, index * width + width));
        var pairWord = lane.Name == "load.compound_part"
            && width == 8
            && lane.Type is TypeConstraint.Unknown or TypeConstraint.Integer { Width: > 32 }
            && !resolver.HasValueFieldWithin(valueType.Type, index * width + 4, index * width + width);
        if (!registerWord && !pairWord)
        {
            return null;
        }

        // 成对写（`store.compound(v, register_lane(v, 1), addr, off)` = 整颗赋值）要的正是这条 lane 读：
        // 折成字段就把"两颗寄存器 = 一整颗值"这条证据毁了，后面 `array[i] = v` 也就折不动了
        // （实测 g3 `PackRewardsManager` 会因此 +31）。这一处保持原样。
        if (evaluator.Statement is SemanticStatement.StoreIntrinsic
            {
                Name: "store.compound",
                Arguments: [var lowPiece, var highPiece, ..]
            }
            && ReferenceEquals(highPiece, expression)
            && AccessPathFacts.SameValue(lowPiece, value))
        {
            return null;
        }

        return LaneField(
                resolver,
                receiver,
                valueType.Type,
                index * width,
                new TypeConstraint.Integer(32, Signedness.Unknown, lane.Evidence),
                lane.Evidence,
                width)
            ?? (!resolver.HasValueFieldWithin(valueType.Type, index * width + 4, index * width + width)
                ? LaneField(resolver, receiver, valueType.Type, index * width, new TypeConstraint.Float(32, lane.Evidence), lane.Evidence, width)
                : null);
    }

    /// <summary>
    /// lane 落在值类型 <paramref name="owner"/> 里偏移处的字段。lane 有多宽，访问就有多宽：8 字节的寄存器字落在 1 字节字段上、
    /// 后面七个字节又各是别的字段时（Guid 的第二个寄存器字），它不是那一个字段（见 <see cref="AccessPathResolver.AccessBytes"/>）。
    /// </summary>
    private static SemanticExpression? LaneField(
        AccessPathResolver resolver,
        SemanticExpression receiver,
        Model.TypeKey owner,
        long offset,
        TypeConstraint access,
        Evidence.EvidenceSet evidence,
        int width)
    {
        var (outerBytes, outerExact) = (resolver.AccessBytes, resolver.ExactWidth);
        resolver.AccessBytes = width;
        resolver.ExactWidth = true;
        try
        {
            return resolver.ResolveValueField(receiver, owner, offset, access, evidence);
        }
        finally
        {
            (resolver.AccessBytes, resolver.ExactWidth) = (outerBytes, outerExact);
        }
    }

    /// <summary>
    /// 一条 lane 的字节宽度。AAPCS64 下聚合按"寄存器颗粒"切：HFA（float/double 序列）是 4 或 8 字节，
    /// 引用 / 指针 / 整颗值类型是 8 字节。取 lane 的**结果**类型来定：结果窄（float / ≤32 位整数）就是 4，
    /// 其余（引用、指针、64 位整数、未定型）按 8。原来一律 4 会让"两寄存器聚合"的第二颗字段
    /// （`ValueTuple<string,string>` / 三引用结构体）落在偏移 4 上，字段表必然对不上。
    /// 判据只看宽度与 ABI，与脚本、类型名、Unity 版本无关。
    /// </summary>
    private static int LaneWidth(TypeConstraint lane) => lane switch
    {
        TypeConstraint.Float { Width: 32 } => 4,
        TypeConstraint.Integer { Width: <= 32 } => 4,
        _ => 8
    };

    /// <summary>
    /// lane 操作数局部的值类型：①值自己带类型就用；②写一次的局部看它的定义；
    /// ③**写多次的局部**看使用点上唯一的到达定义。
    ///
    /// 第三条是本文件补的：SSA 拷贝合并之后，同一颗聚合值在循环 / 分支里被重算多次，
    /// 它不再是"写一次的局部"，`SingleDefinition` 直接放弃（残留普查里
    /// <c>load.compound_part|lane|local:multi</c> 是最大的一族）。但在这个使用点上
    /// 往往只有**一处**定义能到达（<see cref="ReachingDefinitions.TryResolve"/> 还额外要求
    /// 定义到使用之间它引用的局部没被重写），那一处的类型就是这颗粒子在寄存器里的类型。
    /// 判据仍然只在"值类型 + 使用点到达定义"上，与脚本、类型名、Unity 版本无关。
    /// </summary>
    private static TypeConstraint.ManagedValue? LaneValueType(
        SemanticExpression.Local local,
        AddressEvaluator evaluator)
    {
        if (evaluator.Facts.SingleDefinition(local.Id) is { Type: TypeConstraint.ManagedValue single })
        {
            return single;
        }

        return evaluator.Use is { } use
            && evaluator.Facts.Reaching.TryResolve(local.Id, use, out var definition)
            && definition.Type is TypeConstraint.ManagedValue reached
                ? reached
                : null;
    }

    private static bool IsPrimitiveValue(Model.TypeKey key) =>
        key.Namespace == "System"
        && key.Name is "Single" or "Double" or "Int32" or "Int64" or "UInt32" or "UInt64" or "Int16" or "UInt16"
            or "Byte" or "SByte" or "Boolean" or "Char" or "IntPtr" or "UIntPtr";
}
