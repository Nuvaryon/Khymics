using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// 自然循环描述符（供 <see cref="UnifiedMemoryFacts.NaturalLoops"/> 与统一 SCEV / 常量池 / 栈帧生命周期求解共享）。
/// </summary>
public sealed record UnifiedNaturalLoop(int Header, HashSet<int> Body, ImmutableArray<int> Latches);

/// <summary>
/// 统一内存、布局、向量格式、Origin 帧桥接与位切片事实库（被动纯函数，零旧趟依赖）：
/// 集中承载 Domains 1 &amp; 2 与保留外围模块共享的元数据字节布局、填充区间证明、单字段同构判定、
/// 双寄存器通道构造、值切片拆解、栈偏移归一化以及 SIMD 向量格式证据标记。
/// </summary>
public static class UnifiedMemoryFacts
{
    public const string FrameVariableRule = "frame.variable";
    private const string LiveInPrefix = "未绑定的 SSA live-in ";

    public static bool IsFrameVariable(SemanticExpression.Local local) =>
        !local.Evidence.Items.IsDefaultOrEmpty
        && local.Evidence.Items.Any(item => item.RuleId == FrameVariableRule);

    public static EvidenceSet TagFrameVariable(EvidenceSet evidence) =>
        !evidence.Items.IsDefaultOrEmpty && evidence.Items.Any(item => item.RuleId == FrameVariableRule)
            ? evidence
            : evidence.Add(new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, FrameVariableRule, "栈格变量"));

    public static bool IsTypeParameter(TypeKey type) =>
        FactDbSemanticAdapters.IsBareTypeParameter(type)
        || SharedStorageFacts.Marker(type);

    public static int? StoreBaseIndex(SemanticStatement.StoreIntrinsic store) =>
        store.Arguments.Length < 2
            ? null
            : store.KnownAddressStart
                ?? store.Arguments.Length - (store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1);

    public static int? Width(TypeConstraint type, int pointerSize = 8) => type switch
    {
        TypeConstraint.Integer { Width: var bits } when bits > 0 => bits <= 8 ? 1 : (bits + 7) / 8,
        TypeConstraint.Float { Width: var bits } when bits > 0 => (bits + 7) / 8,
        TypeConstraint.Enum { Underlying.Width: var bits } when bits > 0 => bits <= 8 ? 1 : (bits + 7) / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef or TypeConstraint.FunctionPointer => pointerSize,
        _ => null
    };

    public static int? FieldByteWidth(
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey? context = null,
        int pointerSize = 8) => type switch
    {
        TypeConstraint.Integer { Width: > 0 and var bits } => bits <= 8 ? 1 : (bits + 7) / 8,
        TypeConstraint.Float { Width: > 0 and var bits } => (bits + 7) / 8,
        TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => bits <= 8 ? 1 : (bits + 7) / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef or TypeConstraint.FunctionPointer => pointerSize,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" or "Byte" or "SByte" } } => 1,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int16" or "UInt16" or "Char" } } => 2,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int32" or "UInt32" or "Single" } } => 4,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int64" or "UInt64" or "Double" } } => 8,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "IntPtr" or "UIntPtr" } } => pointerSize,
        TypeConstraint.ManagedValue { Type: var vt } => lookup?.UnboxedInstanceSize(vt, context),
        _ => null
    };

    /// <summary>
    /// 判定非基元、非枚举值类型 <paramref name="structType"/> 是否满足透明单字段同构定律（<c>offset == 0</c> 且 <c>sizeof(S) == sizeof(f)</c>）。
    /// </summary>
    public static bool TryUnwrapSingleFieldIso(
        TypeKey structType,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        int pointerSize,
        out ValueTypeField singleField)
    {
        singleField = default!;
        if (lookup is null
            || string.IsNullOrEmpty(structType.Name)
            || BitSliceAlgebra.IsPrimitiveSystemValueType(structType)
            || lookup.DirectBaseType(structType) is { Namespace: "System", Name: "Enum" })
        {
            return false;
        }

        ValueTypeField? onlyField = null;
        if (lookup.ValueTypeInstanceFields(structType, context) is { } explicitFields)
        {
            if (explicitFields is [{ } single])
            {
                onlyField = single;
            }
        }
        else if (lookup.UnboxedInstanceSize(structType, context) is > 0 and <= 16 and var probeSize)
        {
            for (var off = 0; off < probeSize; off++)
            {
                if (lookup.FindInstanceField(structType, off, context) is { } found)
                {
                    if (onlyField is not null)
                    {
                        onlyField = null;
                        break;
                    }

                    onlyField = new ValueTypeField(found.Key, off, found.Type);
                }
            }
        }

        if (onlyField is not { Offset: 0 } only
            || string.Equals(only.Key.Name, "value__", StringComparison.Ordinal))
        {
            return false;
        }

        var ownerSize = lookup.UnboxedInstanceSize(structType, context);
        var fieldSize = FieldByteWidth(only.Type, lookup, context, pointerSize);
        if (ownerSize is not > 0 || fieldSize is not > 0 || ownerSize.Value != fieldSize.Value)
        {
            return false;
        }

        singleField = only;
        return true;
    }

    public static bool TryAddress(
        SemanticExpression expression,
        out SemanticExpression owner,
        out long offset)
    {
        var current = expression;
        var total = 0L;
        var peeled = false;
        for (var depth = 0; depth < 8; depth++)
        {
            if (!TryPeelAddressStep(ref current, ref total))
            {
                break;
            }

            peeled = true;
        }

        owner = current;
        offset = total;
        return peeled;
    }

    private static bool TryPeelAddressStep(ref SemanticExpression current, ref long total)
    {
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when SemanticConstants.TryInt64(binary.Right, out var addedRight):
                total = unchecked(total + addedRight);
                current = binary.Left;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when SemanticConstants.TryInt64(binary.Left, out var addedLeft):
                total = unchecked(total + addedLeft);
                current = binary.Right;
                return true;
            case SemanticExpression.Binary { Operator: "-" or "sub" } binary
                when SemanticConstants.TryInt64(binary.Right, out var subtracted):
                total = unchecked(total - subtracted);
                current = binary.Left;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: WritebackFolding.StoreWriteback
                    or WritebackFolding.AddressWriteback
                    or "ptr.add"
                    or "arm64.add",
                Arguments.Length: >= 2
            } add when SemanticConstants.TryInt64(add.Arguments[1], out var intrinsicOffset):
                total = unchecked(total + intrinsicOffset);
                current = add.Arguments[0];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } addLeft when SemanticConstants.TryInt64(addLeft.Arguments[0], out var intrinsicLeftOffset):
                total = unchecked(total + intrinsicLeftOffset);
                current = addLeft.Arguments[1];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.subtract" or "arm64.sub",
                Arguments.Length: >= 2
            } sub when SemanticConstants.TryInt64(sub.Arguments[1], out var intrinsicSub):
                total = unchecked(total - intrinsicSub);
                current = sub.Arguments[0];
                return true;
            case SemanticExpression.Unary
            {
                Operator: "cast" or "to_pointer" or "from_pointer" or "bit_cast" or "int_convert" or "uint_convert",
                Operand: var inner
            }:
                current = inner;
                return true;
            default:
                return false;
        }
    }

    public static bool IsPaddingRange(
        TypeKey owner,
        long from,
        long to,
        IInstanceFieldLookup lookup,
        TypeKey? context = null,
        int pointerSize = 8)
    {
        if (from >= to)
        {
            return true;
        }

        if (lookup.UnboxedInstanceSize(owner, context) is not int size
            || from < 0
            || to > size
            || lookup.CompleteUnboxedInstanceFields(owner, context) is not { } fields)
        {
            return false;
        }

        var sawAnyField = false;
        foreach (var (fieldOffset, field) in fields)
        {
            sawAnyField = true;
            if (FieldByteWidth(field.Type, lookup, context, pointerSize) is not (> 0 and int fieldWidth))
            {
                return false;
            }

            if (from < fieldOffset + fieldWidth && fieldOffset < to)
            {
                return false;
            }
        }

        if (lookup.ValueTypeInstanceFields(owner, context) is { } vtFields)
        {
            foreach (var vf in vtFields)
            {
                sawAnyField = true;
                if (FieldByteWidth(vf.Type, lookup, context, pointerSize) is not (> 0 and int vfWidth)
                    || (from < vf.Offset + vfWidth && vf.Offset < to))
                {
                    return false;
                }
            }
        }

        var probeEnd = Math.Min(size, to);
        for (long probe = 0; probe < probeEnd; probe++)
        {
            if (lookup.FindInstanceField(owner, probe, context) is { } direct)
            {
                sawAnyField = true;
                if (FieldByteWidth(direct.Type, lookup, context, pointerSize) is not (> 0 and int dw)
                    || (from < probe + dw && probe < to))
                {
                    return false;
                }
            }

            foreach (var unionField in lookup.InstanceFieldsAt(owner, probe, context))
            {
                sawAnyField = true;
                if (FieldByteWidth(unionField.Type, lookup, context, pointerSize) is not (> 0 and int uw)
                    || (from < probe + uw && probe < to))
                {
                    return false;
                }
            }
        }

        return sawAnyField;
    }

    public static long? FrameOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth = 0,
        int pointerSize = 8)
    {
        if (depth > 24)
        {
            return null;
        }

        if (TryLostStackPointer(expression, out var lost))
        {
            return lost;
        }

        switch (expression)
        {
            case SemanticExpression.Unknown unknown when IsStackPointerLiveIn(unknown.Reason):
                return 0;
            case SemanticExpression.RuntimeIntrinsic { Name: "sp#0", Arguments.Length: 0 }:
                return 0;
            case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                return FrameOffset(defined, definitions, depth + 1, pointerSize);
            case SemanticExpression.Binary { Operator: "+" } binary when SemanticConstants.TryInt64(binary.Left, out var left):
                return FrameOffset(binary.Right, definitions, depth + 1, pointerSize) + left;
            case SemanticExpression.Binary { Operator: "+" or "-" } binary when SemanticConstants.TryInt64(binary.Right, out var right):
                return FrameOffset(binary.Left, definitions, depth + 1, pointerSize) + (binary.Operator == "-" ? -right : right);
            case SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback, Arguments: [var written, var delta, ..] }
                when SemanticConstants.TryInt64(delta, out var step):
                return FrameOffset(written, definitions, depth + 1, pointerSize) + step;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a, var b] }:
                return SemanticConstants.TryInt64(b, out var addB) ? FrameOffset(a, definitions, depth + 1, pointerSize) + addB
                    : SemanticConstants.TryInt64(a, out var addA) ? FrameOffset(b, definitions, depth + 1, pointerSize) + addA
                    : null;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments: [var a, var b] }
                when SemanticConstants.TryInt64(b, out var sub):
                return FrameOffset(a, definitions, depth + 1, pointerSize) - sub;
            case SemanticExpression.Unary
            {
                Operator: "cast" or "to_pointer" or "from_pointer" or "int_convert" or "uint_convert" or "bit_cast",
                Operand: var inner
            }:
                return FrameOffset(inner, definitions, depth + 1, pointerSize);
            default:
                _ = pointerSize;
                return null;
        }
    }

    public static bool TryLostStackPointer(SemanticExpression expression, out long offset)
    {
        if (FramePointerAddressFolding.TryLostStackPointer(expression, out offset))
        {
            return true;
        }

        // 兼容小写 `Name == "default"` / `Kind == DefaultValue` 根上的单步或多步 16B 对齐栈分配（如 `((default - 160) - 512)`）
        if (expression is SemanticExpression.Binary { Operator: "-", Left: var lhs, Right: var rhs }
            && SemanticConstants.TryInt64(rhs, out var bytes)
            && bytes >= 16 && (bytes & 15) == 0 && bytes <= (1 << 20))
        {
            if (lhs is SemanticExpression.RuntimeIntrinsic
                {
                    Kind: SemanticIntrinsicKind.DefaultValue
                }
                || (lhs is SemanticExpression.RuntimeIntrinsic { Name: var intrName, Arguments.IsDefaultOrEmpty: true }
                    && (string.Equals(intrName, "default", StringComparison.OrdinalIgnoreCase)
                        || string.Equals(intrName, "uninitialized", StringComparison.OrdinalIgnoreCase))))
            {
                offset = -bytes;
                return true;
            }

            if (TryLostStackPointer(lhs, out var innerOff))
            {
                offset = innerOff - bytes;
                return true;
            }
        }

        offset = 0;
        return false;
    }

    public static bool IsStackPointerLiveIn(string? reason)
    {
        if (string.IsNullOrEmpty(reason) || !reason.StartsWith(LiveInPrefix, StringComparison.Ordinal))
        {
            return false;
        }

        var rest = reason.AsSpan(LiveInPrefix.Length);
        var hash = rest.IndexOf('#');
        var name = hash >= 0 ? rest[..hash] : rest;
        return name.Equals("sp", StringComparison.OrdinalIgnoreCase)
            || name.Equals("wsp", StringComparison.OrdinalIgnoreCase)
            || name.Equals("rsp", StringComparison.OrdinalIgnoreCase)
            || name.Equals("esp", StringComparison.OrdinalIgnoreCase);
    }

    public static List<UnifiedNaturalLoop> NaturalLoops(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticDominators dominators)
    {
        var predecessors = new Dictionary<int, List<int>>();
        var latches = new Dictionary<int, List<int>>();
        foreach (var block in blocks.Values)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block.Id);
                if (dominators.Dominates(successor, block.Id))
                {
                    if (!latches.TryGetValue(successor, out var tails))
                    {
                        latches[successor] = tails = [];
                    }

                    tails.Add(block.Id);
                }
            }
        }

        var loops = new List<UnifiedNaturalLoop>(latches.Count);
        foreach (var (header, tails) in latches)
        {
            var body = new HashSet<int> { header };
            var pending = new Stack<int>(tails);
            while (pending.Count > 0)
            {
                var current = pending.Pop();
                if (!body.Add(current))
                {
                    continue;
                }

                if (predecessors.TryGetValue(current, out var preds))
                {
                    foreach (var pred in preds)
                    {
                        pending.Push(pred);
                    }
                }
            }

            loops.Add(new UnifiedNaturalLoop(header, body, [.. tails.Distinct()]));
        }

        return loops;
    }

    /// <summary>
    /// 将写入值类型 <paramref name="owner"/> 字节区间 <c>[offset, offset + width)</c> 的单条宽写值按元数据叶字段布局切分为逐字段赋值对。
    /// </summary>
    public static List<(SemanticExpression.Field Target, SemanticExpression Value)>? TrySliceValueToFields(
        TypeKey owner,
        SemanticExpression receiver,
        long offset,
        int width,
        SemanticExpression value,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey context,
        EvidenceSet evidence,
        int nextLocal = 0,
        Dictionary<int, List<SemanticStatement>>? snapshots = null,
        int pointerSize = 8)
    {
        if (width <= 0)
        {
            return null;
        }

        var leaves = new List<(ImmutableArray<InstanceFieldBinding> Path, long Offset, int Width)>();
        if (!CollectLeafFieldsInRange(owner, offset, offset + width, [], lookup, context, pointerSize, leaves)
            || leaves.Count == 0)
        {
            return null;
        }

        var results = new List<(SemanticExpression.Field Target, SemanticExpression Value)>(leaves.Count);
        foreach (var leaf in leaves)
        {
            var within = (int)(leaf.Offset - offset);
            if (within < 0 || within + leaf.Width > width)
            {
                return null;
            }

            var leafBinding = leaf.Path[^1];
            if (!BitSliceAlgebra.TryExtractExpressionSlice(
                    value,
                    within,
                    leaf.Width,
                    leafBinding.Type,
                    evidence,
                    definitions,
                    lookup,
                    context,
                    pointerSize,
                    out var slicedExpr)
                && !TryDecodeZeroOrDefaultLeafSlice(value, within, leaf.Width, leafBinding.Type, lookup, context, evidence, out slicedExpr))
            {
                return null;
            }

            SemanticExpression target = receiver;
            foreach (var step in leaf.Path)
            {
                target = new SemanticExpression.Field(step.Key, target, false, step.Type, evidence);
            }

            if (target is not SemanticExpression.Field fieldTarget)
            {
                return null;
            }

            results.Add((fieldTarget, slicedExpr));
        }

        _ = nextLocal;
        _ = snapshots;
        return results;
    }

    public static bool CollectLeafFieldsInRange(
        TypeKey owner,
        long rangeStart,
        long rangeEnd,
        ImmutableArray<InstanceFieldBinding> prefix,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize,
        List<(ImmutableArray<InstanceFieldBinding> Path, long Offset, int Width)> output,
        int depth = 0)
    {
        if (depth > 6 || rangeStart >= rangeEnd)
        {
            return false;
        }

        var members = BitSliceAlgebra.ResolveValueTypeFieldSpans(owner, lookup, context, pointerSize);
        if (members.IsDefaultOrEmpty)
        {
            return false;
        }

        foreach (var member in members.OrderBy(m => m.Offset))
        {
            if (member.ByteWidth <= 0)
            {
                continue;
            }

            var mStart = (long)member.Offset;
            var mEnd = mStart + member.ByteWidth;
            if (mEnd <= rangeStart || mStart >= rangeEnd)
            {
                continue;
            }

            var binding = new InstanceFieldBinding(member.Field, member.Type);
            var nextPath = prefix.IsDefault ? [binding] : prefix.Add(binding);

            if (member.Type is TypeConstraint.ManagedValue { Type: var nestedVt }
                && !BitSliceAlgebra.IsPrimitiveSystemValueType(nestedVt)
                && lookup.DirectBaseType(nestedVt) is not { Namespace: "System", Name: "Enum" })
            {
                var subStart = Math.Max(0L, rangeStart - mStart);
                var subEnd = Math.Min((long)member.ByteWidth, rangeEnd - mStart);
                var beforeCount = output.Count;
                if (CollectLeafFieldsInRange(nestedVt, subStart, subEnd, nextPath, lookup, context, pointerSize, output, depth + 1))
                {
                    for (var idx = beforeCount; idx < output.Count; idx++)
                    {
                        var item = output[idx];
                        output[idx] = (item.Path, item.Offset + mStart, item.Width);
                    }

                    continue;
                }
            }

            if (mStart < rangeStart || mEnd > rangeEnd)
            {
                return false;
            }

            output.Add((nextPath, mStart, member.ByteWidth));
        }

        return output.Count > 0;
    }

    public static bool TryDecodeZeroOrDefaultLeafSlice(
        SemanticExpression value,
        int byteOffset,
        int byteWidth,
        TypeConstraint targetType,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        EvidenceSet evidence,
        out SemanticExpression decoded)
    {
        decoded = default!;
        if (IsZeroOrDefaultExpression(value))
        {
            decoded = BuildZeroOrDefaultForType(targetType, lookup, context, evidence);
            return true;
        }

        return false;
    }

    public static bool IsZeroOrDefaultExpression(SemanticExpression expr) =>
        (SemanticConstants.TryInt64(expr, out var bits) && bits == 0)
        || expr is SemanticExpression.Constant { Value: 0f or 0.0 or false or null }
        || expr is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true };

    public static SemanticExpression BuildZeroOrDefaultForType(
        TypeConstraint type,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        switch (type)
        {
            case TypeConstraint.Integer { Width: 1 }:
                return new SemanticExpression.Constant(false, type, evidence);
            case TypeConstraint.Integer { Width: <= 32 }:
                return new SemanticExpression.Constant(0, type, evidence);
            case TypeConstraint.Integer:
                return new SemanticExpression.Constant(0L, type, evidence);
            case TypeConstraint.Float { Width: 32 }:
                return new SemanticExpression.Constant(0f, type, evidence);
            case TypeConstraint.Float { Width: 64 }:
                return new SemanticExpression.Constant(0.0, type, evidence);
            case TypeConstraint.Enum:
                return new SemanticExpression.Constant(0L, type, evidence);
            case TypeConstraint.ManagedReference:
                return new SemanticExpression.Constant(null, type, evidence);
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }:
                return new SemanticExpression.Constant(false, type, evidence);
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Byte" or "SByte" or "Int16" or "UInt16" or "Char" or "Int32" or "UInt32" } }:
                return new SemanticExpression.Constant(0, type, evidence);
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Int64" or "UInt64" } }:
                return new SemanticExpression.Constant(0L, type, evidence);
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } }:
                return new SemanticExpression.Constant(0f, type, evidence);
            case TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } }:
                return new SemanticExpression.Constant(0.0, type, evidence);
            case TypeConstraint.ManagedValue { Type: var vt }
                when lookup?.ValueTypeInstanceFields(vt, context) is { } layout && ValueImageDecoding.IsEnumLayout(layout):
                return new SemanticExpression.Constant(0L, type, evidence);
            default:
                return new SemanticExpression.RuntimeIntrinsic("Default", [], type, evidence);
        }
    }

    /// <summary>
    /// 按 AAPCS64 双寄存器通道布局将 <paramref name="low"/> / <paramref name="high"/> 拆解为对 <paramref name="target"/> 的按字段构造语句序列。
    /// </summary>
    public static ImmutableArray<SemanticStatement>? ConstructFromLanes(
        SemanticExpression low,
        SemanticExpression high,
        SemanticExpression.Local target,
        TypeConstraint.ManagedValue type,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IAbiLayoutClassifier abi,
        EvidenceSet evidence,
        int? laneBytes = null)
    {
        var cleared = new SemanticStatement.Assign(target, new SemanticExpression.RuntimeIntrinsic("Default", [], type, evidence), evidence);
        if (SemanticConstants.TryInt64(low, out var lowBits) && lowBits == 0
            && SemanticConstants.TryInt64(high, out var highBits) && highBits == 0)
        {
            return [cleared];
        }

        var resolvedLaneBytes = laneBytes
            ?? (abi.PointerSize > 0
                ? abi.PointerSize
                : lookup is IStaticFieldLookup { PointerSize: > 0 } staticLookup
                    ? checked((int)staticLookup.PointerSize)
                    : RegisterLanes.LaneBytes);

        if (!TryDecomposeLanesToFieldPieces([low, high], type.Type, context, definitions, lookup, resolvedLaneBytes, out var assignments))
        {
            return null;
        }

        return
        [
            cleared,
            .. assignments
                .OrderBy(item => item.Offset)
                .Select(item => (SemanticStatement)new SemanticStatement.Assign(
                    new SemanticExpression.Field(item.Field.Key, target, false, item.Field.Type, evidence),
                    item.Value,
                    evidence))
        ];
    }

    private readonly record struct LaneSubPiece(int Offset, int? Width, SemanticExpression Value);
    private readonly record struct AssignedFieldPiece(int Offset, InstanceFieldBinding Field, SemanticExpression Value);

    private static bool TryDecomposeLanesToFieldPieces(
        SemanticExpression?[] lanes,
        TypeKey owner,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        int laneBytes,
        out List<AssignedFieldPiece> assignments)
    {
        assignments = [];
        var pieces = new List<LaneSubPiece>(4);
        for (var lane = 0; lane < lanes.Length; lane++)
        {
            if (lanes[lane] is not { } value)
            {
                continue;
            }

            if (value is SemanticExpression.Unknown
                || !TryCollectLaneSubPieces(value, lane * laneBytes, 0, laneBytes, owner, context, definitions, lookup, laneBytes, pieces))
            {
                return false;
            }
        }

        if (pieces.Count == 0)
        {
            return false;
        }

        foreach (var piece in pieces)
        {
            if (lookup.FindInstanceField(owner, piece.Offset, context) is not { } binding)
            {
                if (SemanticConstants.TryInt64(piece.Value, out var zero) && zero == 0)
                {
                    continue;
                }

                return false;
            }

            if (FieldByteWidth(binding.Type, lookup, context, laneBytes) is not (> 0 and int fieldBytes))
            {
                return false;
            }

            var narrowed = piece.Width is { } width && width > fieldBytes;
            if (narrowed
                && !((piece.Value.Type is TypeConstraint.Integer { Width: var bits } && bits == laneBytes * 8
                        || piece.Value.Type is TypeConstraint.Unknown)
                    && binding.Type is TypeConstraint.Integer or TypeConstraint.Enum
                    && HasNoOverlappingFieldInSpan(owner, piece.Offset + fieldBytes, piece.Offset + piece.Width!.Value, lookup, context)))
            {
                return false;
            }

            assignments.Add(new AssignedFieldPiece(
                piece.Offset,
                binding,
                narrowed ? new SemanticExpression.Unary("cast", piece.Value, binding.Type, piece.Value.Evidence) : piece.Value));
        }

        return assignments.Count > 0
            && assignments.Select(a => a.Offset).Distinct().Count() == assignments.Count;
    }

    private static bool HasNoOverlappingFieldInSpan(
        TypeKey owner,
        int start,
        int end,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        for (var probe = start; probe < end; probe++)
        {
            if (lookup.FindInstanceField(owner, probe, context) is not null)
            {
                return false;
            }
        }

        return true;
    }

    private static bool TryCollectLaneSubPieces(
        SemanticExpression value,
        int laneOffset,
        int start,
        int length,
        TypeKey owner,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        int laneBytes,
        List<LaneSubPiece> pieces)
    {
        var current = value is SemanticExpression.Local
            ? SemanticDefinitions.Deref(value, definitions)
            : value;

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.bfi",
                Arguments: [var old, var source, var lsbExpr, var widthExpr]
            }
            && SemanticConstants.TryInt64(lsbExpr, out var lsb)
            && SemanticConstants.TryInt64(widthExpr, out var bitWidth)
            && lsb % 8 == 0
            && bitWidth % 8 == 0
            && bitWidth > 0
            && lsb + bitWidth <= laneBytes * 8)
        {
            var insertStart = (int)(lsb / 8);
            var insertLen = (int)(bitWidth / 8);
            if (insertStart < start || insertStart + insertLen != start + length)
            {
                return false;
            }

            pieces.Add(new LaneSubPiece(laneOffset + insertStart, insertLen, source));
            return insertStart == start
                || TryCollectLaneSubPieces(old, laneOffset, start, insertStart - start, owner, context, definitions, lookup, laneBytes, pieces);
        }

        if (start != 0)
        {
            return false;
        }

        if (current is SemanticExpression.Constant
            && TryExtractConstantBits64(current, out var packedBits)
            && TrySplitPackedConstantIntoFields(packedBits, length, laneOffset, owner, context, current.Evidence, lookup, laneBytes, pieces))
        {
            return true;
        }

        var currentBytes = FieldByteWidth(current.Type, lookup, context, laneBytes);
        if (currentBytes is > 0 and var whole
            && whole > length
            && current.Type is TypeConstraint.ManagedValue { Type: var valueType }
            && TypeKey.SameDefinition(valueType, owner))
        {
            var end = laneOffset + length;
            var found = new List<LaneSubPiece>();
            for (var cursor = laneOffset; cursor < end;)
            {
                if (lookup.FindInstanceField(owner, cursor, context) is not { } member)
                {
                    cursor++;
                    continue;
                }

                if (FieldByteWidth(member.Type, lookup, context, laneBytes) is not (> 0 and int size) || cursor + size > end)
                {
                    return false;
                }

                found.Add(new LaneSubPiece(cursor, size, new SemanticExpression.Field(member.Key, value, false, member.Type, value.Evidence)));
                cursor += size;
            }

            if (found.Count == 0)
            {
                return false;
            }

            pieces.AddRange(found);
            return true;
        }

        pieces.Add(new LaneSubPiece(laneOffset, currentBytes ?? length, value));
        return true;
    }

    private static bool TryExtractConstantBits64(SemanticExpression expr, out ulong bits)
    {
        if (SemanticConstants.TryInt64(expr, out var s64))
        {
            bits = unchecked((ulong)s64);
            return true;
        }

        switch (expr)
        {
            case SemanticExpression.Constant { Value: float f32 }:
                bits = (uint)BitConverter.SingleToInt32Bits(f32);
                return true;
            case SemanticExpression.Constant { Value: double f64 }:
                bits = unchecked((ulong)BitConverter.DoubleToInt64Bits(f64));
                return true;
            default:
                bits = 0;
                return false;
        }
    }

    private static bool TrySplitPackedConstantIntoFields(
        ulong packedBits,
        int length,
        int laneOffset,
        TypeKey owner,
        TypeKey context,
        EvidenceSet evidence,
        IInstanceFieldLookup lookup,
        int laneBytes,
        List<LaneSubPiece> pieces)
    {
        var temp = new List<LaneSubPiece>(4);
        var cursor = 0;
        while (cursor < length)
        {
            if (lookup.FindInstanceField(owner, laneOffset + cursor, context) is { } binding
                && FieldByteWidth(binding.Type, lookup, context, laneBytes) is > 0 and var fBytes
                && cursor + fBytes <= length)
            {
                var fieldBits = BitSliceAlgebra.MaskBits(packedBits >> (cursor * 8), fBytes);
                if (!BitSliceAlgebra.TryMaterializeConstantBits(fieldBits, fBytes, binding.Type, evidence, out var materialized))
                {
                    return false;
                }

                temp.Add(new LaneSubPiece(laneOffset + cursor, fBytes, materialized));
                cursor += fBytes;
                continue;
            }

            if (((packedBits >> (cursor * 8)) & 0xFFUL) != 0)
            {
                return false;
            }

            cursor++;
        }

        if (temp.Count == 0)
        {
            return false;
        }

        pieces.AddRange(temp);
        return true;
    }

    /// <summary>Origin 语义帧桥接辅助（供 <see cref="OriginScope"/> 及统一内存引擎查询）。</summary>
    public static class OriginSemanticFrame
    {
        public static Dictionary<SsaOperation, SemanticExpression.Call> Calls(OriginFacts facts, SemanticMethod method)
        {
            var calls = new Dictionary<SsaOperation, SemanticExpression.Call>(ReferenceEqualityComparer.Instance);
            foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                if (expression is SemanticExpression.Call call)
                {
                    foreach (var operation in facts.CallsIn(call.Evidence))
                    {
                        calls.TryAdd(operation, call);
                    }
                }
            }

            var byOriginal = new Dictionary<ulong, SemanticExpression.Call?>();
            foreach (var (operation, call) in calls)
            {
                if (OriginFacts.CallAddress(operation) is not { } address)
                {
                    continue;
                }

                var physical = TailUnmerging.OriginalAddress(address);
                if (!byOriginal.TryGetValue(physical, out var seen))
                {
                    byOriginal[physical] = call;
                }
                else if (seen is not null && seen.Method != call.Method)
                {
                    byOriginal[physical] = null;
                }
            }

            foreach (var block in facts.Method.Blocks.Values)
            {
                foreach (var operation in block.Operations)
                {
                    if (operation.Opcode is MachineOpcode.Call
                        && !calls.ContainsKey(operation)
                        && OriginFacts.CallAddress(operation) is { } address
                        && byOriginal.TryGetValue(TailUnmerging.OriginalAddress(address), out var agreed)
                        && agreed is not null)
                    {
                        calls[operation] = agreed;
                    }
                }
            }

            return calls;
        }

        public static FrameContents For(OriginFacts facts, OriginTypes types, SemanticMethod method)
        {
            var frames = OriginScope.FramesOf(facts);
            if (frames is not null && frames.TryGetValue(method, out var known))
            {
                return known;
            }

            var calls = Calls(facts, method);
            var frame = types.FrameWith(operation => calls.GetValueOrDefault(operation));
            frames?.AddOrUpdate(method, frame);
            return frame;
        }

        public static SsaOperation? StoreOperation(OriginFacts facts, SemanticStatement statement)
        {
            if (statement is not SemanticStatement.StoreIntrinsic store)
            {
                return null;
            }

            SsaOperation? found = null;
            foreach (var item in store.Evidence.Items)
            {
                if (item.SourceKind != EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
                {
                    continue;
                }

                foreach (var site in facts.SitesAt(address))
                {
                    if (!site.IsStore)
                    {
                        continue;
                    }

                    if (found is null)
                    {
                        found = site.Operation;
                    }
                    else if (!ReferenceEquals(found, site.Operation))
                    {
                        return null;
                    }
                }
            }

            return found;
        }
    }

    /// <summary>判定调用语句是否为携带隐藏内存结果缓冲（<c>sret</c> / <c>x8</c>）的值类型返回调用。</summary>
    public static bool IsResultBufferCall(
        SemanticExpression.Call call,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        out SemanticExpression bufferAddress,
        out TypeConstraint.ManagedValue valueReturnType,
        out int byteSize)
    {
        bufferAddress = default!;
        valueReturnType = default!;
        byteSize = 0;

        if (call.StructureReturn is not { } sret)
        {
            return false;
        }

        var retCandidate = call.InstanceValueReturn is { } instVt
            ? new TypeConstraint.ManagedValue(instVt, call.Evidence)
            : call.Type as TypeConstraint.ManagedValue;
        if (retCandidate is null)
        {
            return false;
        }

        if (lookup?.UnboxedInstanceSize(retCandidate.Type, context) is not (> 0 and int size))
        {
            return false;
        }

        bufferAddress = sret;
        valueReturnType = retCandidate;
        byteSize = size;
        return true;
    }

    /// <summary>SIMD 向量排布证据标记与解析（替代旧独立通道洗牌趟上的同名辅助类）。</summary>
    public static class VectorFormatEvidence
    {
        public const string Rule = "lowering.vector-format";

        public static bool IsPackedSqrt(SemanticExpression.RuntimeIntrinsic sqrt) =>
            sqrt.Type is TypeConstraint.Float { Width: > 64 }
            || (Read(sqrt.Evidence) is { Count: > 1, ElementBytes: var elemBytes }
                && (sqrt.Type is not TypeConstraint.Float { Width: var width } || width > elemBytes * 8));

        public static EvidenceSet Tag(EvidenceSet evidence, int elementBytes, int count) =>
            evidence.Union(new EvidenceSet(
            [
                new EvidenceRef(
                    EvidenceSourceKind.Derived,
                    EvidenceConfidence.Fact,
                    Rule,
                    string.Create(CultureInfo.InvariantCulture, $"{elementBytes}x{count}"))
            ]));

        public static (int ElementBytes, int Count)? Read(EvidenceSet evidence)
        {
            if (evidence.Items.IsDefaultOrEmpty)
            {
                return null;
            }

            foreach (var item in evidence.Items)
            {
                if (item.RuleId == Rule
                    && item.Note.IndexOf('x', StringComparison.Ordinal) is > 0 and var at
                    && int.TryParse(item.Note.AsSpan(0, at), NumberStyles.Integer, CultureInfo.InvariantCulture, out var element)
                    && int.TryParse(item.Note.AsSpan(at + 1), NumberStyles.Integer, CultureInfo.InvariantCulture, out var count))
                {
                    return (element, count);
                }
            }

            return null;
        }

        public static (int ElementBytes, int Count)? Parse(string? operandText)
        {
            if (operandText is null)
            {
                return null;
            }

            var dot = operandText.IndexOf('.', StringComparison.Ordinal);
            if (dot < 0)
            {
                return null;
            }

            var end = dot + 1;
            while (end < operandText.Length && char.IsAsciiDigit(operandText[end]))
            {
                end++;
            }

            if (end >= operandText.Length
                || !int.TryParse(operandText.AsSpan(dot + 1, end - dot - 1), NumberStyles.Integer, CultureInfo.InvariantCulture, out var count))
            {
                return null;
            }

            return operandText[end] switch
            {
                'b' => (1, count),
                'h' => (2, count),
                's' => (4, count),
                'd' => (8, count),
                _ => null
            };
        }
    }

    /// <summary>Origin 间接结果缓冲（sret / FGS retBuf）提升候选判定辅助（供 <see cref="OriginTypes"/> 与 Domain 2 统一帧引擎查询）。</summary>
    public static bool IsOriginResultBufferPromotionLocal(SemanticExpression.Local local) =>
        local.Type is TypeConstraint.ManagedValue
        && !local.Type.Evidence.Items.IsDefaultOrEmpty
        && local.Type.Evidence.Items.Any(item => item.RuleId == FrameVariableRule);
}
