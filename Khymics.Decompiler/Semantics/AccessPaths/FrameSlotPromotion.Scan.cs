using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

internal static partial class FrameSlotPromotion
{
    /// <summary>
    /// 收集帧访问：<c>load/store.unknown</c> 落在帧基址 + 常量上的记成访问；别处出现的帧地址
    /// （传给调用、存进内存、留在 intrinsic 里）记成外泄，取最小外泄偏移。写一次的纯帧地址局部
    /// 本身不算外泄，它的每一处使用会再被单独分类。
    /// </summary>
    private sealed class Scanner(
        IReadOnlySet<int> bases,
        IReadOnlyDictionary<int, long> baseOffsets,
        AddressEvaluator evaluator,
        AccessPathFacts facts,
        List<Access> accesses,
        Dictionary<int, List<(long Start, long End)>> escapes,
        Dictionary<int, long> derivedCeiling,
        IInstanceFieldLookup? lookup,
        Model.TypeKey context,
        IReadOnlyDictionary<int, PairToken> tokens)
    {
        public void Statement(SemanticStatement statement)
        {
            switch (statement)
            {
                // ldp：令牌那一刻读了 [o + k·w, o + (k+1)·w)，每条被 compound_part 用到的 lane 是一次宽 w 的读。
                case SemanticStatement.Assign { Target: SemanticExpression.Local token }
                    when tokens.TryGetValue(token.Id, out var pair):
                    foreach (var (lane, type) in pair.Lanes)
                    {
                        accesses.Add(new Access(pair.Base, pair.Offset + lane * pair.LaneWidth, pair.LaneWidth, true, false, type, statement.Evidence));
                    }

                    return;
                // stp / str q：n 个值按指令宽度 W 均分，第 k 个写 [o + k·W/n, o + (k+1)·W/n)。分不匀就整段记成一次没定型的写，
                // 与它重叠的槽都不提升。
                case SemanticStatement.StoreIntrinsic { Name: "store.compound" } compound
                    when CompoundStore(compound, bases, baseOffsets, evaluator) is { } wide:
                    if (wide.LaneWidth == 0)
                    {
                        accesses.Add(new Access(wide.Base, wide.Offset, compound.AccessWidth > 0 ? compound.AccessWidth : null, false, false, new TypeConstraint.Unknown(compound.Evidence), compound.Evidence, CanRewrite: false));
                    }

                    for (var lane = 0; lane < wide.Values.Length; lane++)
                    {
                        var laneValue = wide.Values[lane];
                        if (wide.LaneWidth > 0)
                        {
                            var laneZero = AccessPathFacts.TryInteger(laneValue, out var laneConstant) && laneConstant == 0;
                            accesses.Add(new Access(wide.Base, wide.Offset + lane * wide.LaneWidth, wide.LaneWidth, false, laneZero, laneValue.Type, compound.Evidence));
                        }

                        Visit(laneValue);
                    }

                    return;
                case SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
                    when TryFrameRelative(
                        AccessPathFolding.StoreAddress(store, evaluator, out var value, out _),
                        bases,
                        out var slot,
                        baseOffsets):
                    var zero = AccessPathFacts.TryInteger(value, out var constant) && constant == 0;
                    accesses.Add(new Access(slot.Base, slot.Offset, StoreWidth(store, value), false, zero, value.Type, store.Evidence));
                    Visit(value);
                    return;
                case SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var assigned }
                    when facts.TryPureDefinition(local.Id, out _)
                        && TryFrameRelative(evaluator.Evaluate(assigned, out _), bases, out _, baseOffsets):
                    return;
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var assigned }:
                    Visit(assigned);
                    return;
                // 地址解不成「帧基址 + 常数」的写（位移是变量）：地址操作数上的帧地址是加减过变量的。
                case SemanticStatement.StoreIntrinsic indexed:
                    foreach (var operand in indexed.Arguments.Skip(1))
                    {
                        Derived(operand);
                    }

                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Visit(root);
                    }

                    return;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Visit(root);
                    }

                    return;
            }
        }

        private void Escape(int frame, long start, long end) =>
            (escapes.TryGetValue(frame, out var ranges) ? ranges : escapes[frame] = []).Add((start, end));

        /// <summary>
        /// <c>Unsafe.*</c> / <c>MemoryMarshal.*</c> / <c>Span</c> 构造或返回 ref/指针的调用可能跨出单值 <c>sizeof(T)</c> 边界
        /// （如 <c>MemoryMarshal.CreateSpan(ref elem0, n)</c>、<c>Unsafe.Add/Subtract</c>），绝不能按有界单值外泄处理。
        /// </summary>
        private bool IsUnboundedPointerOrSpanCall(SemanticExpression.Call call)
        {
            if (FrameByteIntervals.CallMayRetainFramePointer(call, lookup))
            {
                return true;
            }

            if (call.Type is TypeConstraint.ManagedValue { Type.Name: var returnName }
                && returnName.StartsWith("ByReference", StringComparison.Ordinal))
            {
                return true;
            }

            return call.Method?.DeclaringType is { Name: "Unsafe" or "MemoryMarshal" or "MemoryExtensions" };
        }

        /// <summary>
        /// 帧地址交给被调方当一颗值类型 T 的地址（byref 形参、sret、值类型 this）：托管代码只经它读写 T 的那些字节，
        /// 外泄范围就是 <c>[o, o + sizeof(T))</c>。体积量不出来或属于 Span/Unsafe/MemoryMarshal 越界造引用调用时不算有界。
        /// </summary>
        private bool Bounded(SemanticExpression.Call call, SemanticExpression address, TypeConstraint? pointee)
        {
            if (IsUnboundedPointerOrSpanCall(call)
                || pointee is not TypeConstraint.ManagedValue { Type: { } type }
                || lookup?.IsValueType(type, context) is not true
                || lookup.UnboxedInstanceSize(type, context) is not { } size
                || size <= 0
                || !TryFrameRelative(evaluator.Evaluate(address, out _), bases, out var start, baseOffsets))
            {
                return false;
            }

            Escape(start.Base, start.Offset, start.Offset + size);
            return true;
        }

        private void Visit(SemanticExpression expression)
        {
            // &slot 传给已解析调用的引用类型 ref / out 形参：就是 C# 的 ref local，算一次整槽访问，不是外泄。
            // 没有形参的方法（int.ToString()）形参类型表是空的，调用照样是解析过的：接收者按下面的规则看。
            if (expression is SemanticExpression.Call call
                && (!call.ParameterTypes.IsDefaultOrEmpty || call.Method is not null))
            {
                var unboundedEscape = IsUnboundedPointerOrSpanCall(call);
                // 基元值类型实例方法的 this 正好是一个标量槽（`int.ToString(&x)`）：C# 的 `x.ToString()` 就是按引用传 x，
                // 算一次整槽访问，提升之后写回接收者。别的值类型 this：被调方只碰这一颗值的字节。
                if (!unboundedEscape && ReceiverSlot(call, bases, baseOffsets, evaluator) is { } self)
                {
                    accesses.Add(new Access(self.Base, self.Offset, Width(self.Type), true, false, self.Type, call.Evidence));
                }
                else if (call.Receiver is { } receiver
                    && !Bounded(call, receiver, call.Method is { } method ? new TypeConstraint.ManagedValue(method.DeclaringType, call.Evidence) : null))
                {
                    if (unboundedEscape && TryFrameRelative(evaluator.Evaluate(receiver, out _), bases, out var receiverEscaped, baseOffsets))
                    {
                        Escape(receiverEscaped.Base, long.MinValue, long.MaxValue);
                    }
                    else
                    {
                        Visit(receiver);
                    }
                }

                // sret 缓冲（x8）：被调方往里写返回值，够得着的是返回类型那么多字节。
                if (call.StructureReturn is { } structureReturn && !Bounded(call, structureReturn, call.Type))
                {
                    Visit(structureReturn);
                }

                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    if (unboundedEscape
                        && TryFrameRelative(evaluator.Evaluate(call.Arguments[index], out _), bases, out var argEscaped, baseOffsets))
                    {
                        Escape(argEscaped.Base, long.MinValue, long.MaxValue);
                        continue;
                    }

                    if (call.ParameterTypes.IsDefaultOrEmpty)
                    {
                        Visit(call.Arguments[index]);
                        continue;
                    }

                    if (!unboundedEscape && ByRefSlot(call, index, bases, baseOffsets, evaluator, lookup, context) is { } byRef)
                    {
                        accesses.Add(new Access(byRef.Base, byRef.Offset, 8, true, false, byRef.Type, call.Evidence));
                        continue;
                    }

                    // `ref byte` 广泛用作无界缓冲区首元素指针（BinaryPrimitives、Utf8Parser 等），
                    // 除 System.Byte 自身方法外不能按 [o, o+1) 单字节外泄处理。
                    if (index < call.ParameterTypes.Length
                        && call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Type: { } referenced } byRefParameter
                        && !(referenced is { Namespace: "System", Name: "Byte" }
                            && call.Method?.DeclaringType is not { Namespace: "System", Name: "Byte" })
                        && Bounded(call, call.Arguments[index], new TypeConstraint.ManagedValue(referenced, byRefParameter.Evidence)))
                    {
                        continue;
                    }

                    Visit(call.Arguments[index]);
                }

                return;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                && TryFrameRelative(AccessPathFolding.LoadAddress(load, evaluator, out _), bases, out var slot, baseOffsets))
            {
                accesses.Add(new Access(slot.Base, slot.Offset, LoadWidth(load), true, false, load.Type, load.Evidence));
                return;
            }

            // 整颗用的宽读（ldr q、没拆 lane 的 ldp）：读了 [o, o+W)，不是帧地址外泄。
            // 单输出且宽度已知的 load.compound 可以像 load.unknown 一样随槽提升改写，否则标成不可改写以阻止只删写留读。
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } wide
                && TryFrameRelative(AccessPathFolding.LoadAddress(wide, evaluator, out _), bases, out var whole, baseOffsets))
            {
                var wideWidth = LoadWidth(wide);
                accesses.Add(new Access(whole.Base, whole.Offset, wideWidth, true, false, wide.Type, wide.Evidence, CanRewrite: wideWidth is > 0));
                return;
            }

            if (expression is SemanticExpression.Local or SemanticExpression.Binary or SemanticExpression.RuntimeIntrinsic
                && TryFrameRelative(evaluator.Evaluate(expression, out _), bases, out var escaped, baseOffsets))
            {
                Escape(escaped.Base, escaped.Offset, long.MaxValue);
                return;
            }

            // 帧地址再加减一个变量（`sp' = 基址 - 对齐(size)`，运行期大小的 alloca；位移是变量的读）：结果不在 [e, ∞) 这个模型里，
            // 可能落在基址以下。
            var addressing = expression is SemanticExpression.Binary { Operator: "+" or "-" }
                or SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "ptr.sub" or "arm64.add" or "arm64.sub"
                        or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback
                        or ['l', 'o', 'a', 'd', '.', ..]
                };
            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                if (addressing)
                {
                    Derived(child);
                }

                Visit(child);
            }
        }

        /// <summary>这颗帧地址被拿去和变量做了加减：它的基址记成「够得着该偏移以下」。</summary>
        private void Derived(SemanticExpression address)
        {
            if (address is SemanticExpression.Local or SemanticExpression.Binary or SemanticExpression.RuntimeIntrinsic
                && TryFrameRelative(evaluator.Evaluate(address, out _), bases, out var moved, baseOffsets))
            {
                derivedCeiling[moved.Base] = derivedCeiling.TryGetValue(moved.Base, out var existing)
                    ? Math.Max(existing, moved.Offset)
                    : moved.Offset;
            }
        }
    }

    /// <summary>帧上成对读的令牌：读点的帧偏移、每条 lane 的宽度（降层取自指令），以及被用到的 lane 与其类型。</summary>
    private sealed record PairToken(int Base, long Offset, int LaneWidth, IReadOnlyList<(long Lane, TypeConstraint Type)> Lanes);

    /// <summary>
    /// <c>t = load.compound([帧 + o])</c> 只赋值一次、每一处使用都是 <c>load.compound_part(t, k)</c>，且这些 lane 读都带着同一个
    /// 指令宽度 w（<c>ldp</c> 降层时按输出寄存器均分）：lane k 就是 <c>[帧 + o + k·w]</c> 上宽 w 的一次读。
    /// </summary>
    private static Dictionary<int, PairToken> PairTokens(
        SemanticMethod method,
        IReadOnlySet<int> bases,
        IReadOnlyDictionary<int, long> baseOffsets,
        AddressEvaluator evaluator,
        AccessPathFacts facts)
    {
        var reads = new Dictionary<int, (int Base, long Offset, int Width)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local token,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "load.compound", AccessWidth: > 0 } load
                }
                && facts.AssignCount(token.Id) == 1
                && TryFrameRelative(AccessPathFolding.LoadAddress(load, evaluator, out _), bases, out var slot, baseOffsets))
            {
                reads[token.Id] = (slot.Base, slot.Offset, load.AccessWidth);
            }
        }

        var uses = new Dictionary<int, int>();
        var parts = new Dictionary<int, List<(long Lane, int Width, TypeConstraint Type)>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var expressions = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(statement);
            foreach (var expression in expressions)
            {
                if (expression is SemanticExpression.Local local && reads.ContainsKey(local.Id))
                {
                    uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
                }

                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound_part",
                        Arguments: [SemanticExpression.Local part, var index],
                        AccessWidth: > 0 and var width
                    } lane
                    && reads.ContainsKey(part.Id)
                    && AccessPathFacts.TryInteger(index, out var k)
                    && k >= 0)
                {
                    (parts.TryGetValue(part.Id, out var list) ? list : parts[part.Id] = []).Add((k, width, lane.Type));
                }
            }
        }

        var tokens = new Dictionary<int, PairToken>();
        foreach (var (token, read) in reads)
        {
            if (!parts.TryGetValue(token, out var lanes)
                || lanes.Count != uses.GetValueOrDefault(token)
                || lanes.Select(lane => lane.Width).Distinct().Count() != 1
                || lanes.Any(lane => (lane.Lane + 1) * lane.Width > read.Width))
            {
                continue;
            }

            tokens[token] = new PairToken(
                read.Base,
                read.Offset,
                lanes[0].Width,
                [.. lanes.GroupBy(lane => lane.Lane).Select(group => (group.Key, group.First().Type))]);
        }

        return tokens;
    }

    /// <summary>帧上的宽写：值、起点，以及按指令宽度均分的 lane 宽（分不匀时为 0）。</summary>
    private sealed record WideStore(int Base, long Offset, ImmutableArray<SemanticExpression> Values, int LaneWidth);

    /// <summary>
    /// <c>store.compound(v₀ … vₙ₋₁, 基址[, 偏移])</c>：地址在最后（无位移）或倒数第二（带常量位移）。
    /// </summary>
    private static WideStore? CompoundStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlySet<int> bases,
        IReadOnlyDictionary<int, long> baseOffsets,
        AddressEvaluator evaluator)
    {
        var arguments = store.Arguments;
        if (arguments.Length >= 3
            && AccessPathFacts.TryInteger(arguments[^1], out var displacement)
            && TryFrameRelative(evaluator.Evaluate(arguments[^2], out _), bases, out var withOffset, baseOffsets))
        {
            return Wide(withOffset.Base, withOffset.Offset + displacement, arguments[..^2]);
        }

        if (arguments.Length >= 2
            && TryFrameRelative(evaluator.Evaluate(arguments[^1], out _), bases, out var bare, baseOffsets))
        {
            return Wide(bare.Base, bare.Offset, arguments[..^1]);
        }

        return null;

        WideStore Wide(int frame, long offset, ImmutableArray<SemanticExpression> values) =>
            new(frame, offset, values, store.AccessWidth > 0 && store.AccessWidth % values.Length == 0 ? store.AccessWidth / values.Length : 0);
    }

    /// <summary>接收者是帧基址 + 常量、方法声明在基元值类型上（int / float / bool / char……）：返回槽与那个基元的类型。</summary>
    private static (int Base, long Offset, TypeConstraint Type)? ReceiverSlot(
        SemanticExpression.Call call,
        IReadOnlySet<int> bases,
        IReadOnlyDictionary<int, long> baseOffsets,
        AddressEvaluator evaluator)
    {
        if (call.Receiver is not { } receiver
            || call.Method?.DeclaringType is not { Namespace: "System" } declaring
            || Primitive(declaring.Name, call.Evidence) is not { } type
            || !TryFrameRelative(evaluator.Evaluate(receiver, out _), bases, out var slot, baseOffsets))
        {
            return null;
        }

        return (slot.Base, slot.Offset, type);
    }

    private static TypeConstraint? Primitive(string name, Evidence.EvidenceSet evidence) => name switch
    {
        "Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
        "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
        "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
        "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
        "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
        "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
        "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
        "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
        "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
        "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
        "Single" => new TypeConstraint.Float(32, evidence),
        "Double" => new TypeConstraint.Float(64, evidence),
        _ => null
    };

    /// <summary>实参是帧基址 + 常量、形参是引用类型（非值类型）的 ref / out：返回槽与被引用的类型。</summary>
    private static (int Base, long Offset, TypeConstraint Type)? ByRefSlot(
        SemanticExpression.Call call,
        int index,
        IReadOnlySet<int> bases,
        IReadOnlyDictionary<int, long> baseOffsets,
        AddressEvaluator evaluator,
        IInstanceFieldLookup? lookup,
        Model.TypeKey context)
    {
        if (index >= call.ParameterTypes.Length
            || call.ParameterTypes[index] is not TypeConstraint.ManagedByRef { Type: { } referenced } byRef
            || !(ManagedArrayType.IsArray(referenced) || lookup?.IsValueType(referenced, context) is false)
            || !TryFrameRelative(evaluator.Evaluate(call.Arguments[index], out _), bases, out var slot, baseOffsets))
        {
            return null;
        }

        return (slot.Base, slot.Offset, new TypeConstraint.ManagedReference(referenced, byRef.Evidence));
    }

    /// <summary>读的宽度：指令给的为准，不知道时才按值类型猜。</summary>
    internal static int? LoadWidth(SemanticExpression.RuntimeIntrinsic load) =>
        load.AccessWidth > 0 ? load.AccessWidth : Width(load.Type);

    internal static int? StoreWidth(SemanticStatement.StoreIntrinsic store, SemanticExpression value) =>
        store.AccessWidth > 0 ? store.AccessWidth : Width(value.Type);

    private enum SlotKind
    {
        Integer,
        Float,
        Reference
    }

    private static SlotKind? KindOf(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer or TypeConstraint.Enum => SlotKind.Integer,
        TypeConstraint.Float => SlotKind.Float,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => SlotKind.Reference,
        _ => null
    };
}
