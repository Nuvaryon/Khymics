using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public static partial class FrameVariableRecovery
{
    /// <summary>
    /// 帧上一次常数体积的清零（<c>memset(帧地址, 0, n)</c>）。il2cpp 给值类型局部做 <c>initobj</c>、clang 把对象初始化器里连着的几个零字段并成一次，
    /// 都是这个；落在一颗结构体槽里面时它就是那几个字段（或整颗）的 default。
    /// </summary>
    private static bool TryFrameZeroFill(
        SemanticStatement statement,
        FrameAddressResolver resolver,
        out long start,
        out long size,
        out EvidenceSet evidence)
    {
        start = 0;
        size = 0;
        evidence = statement.Evidence;
        var fill = statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic intrinsic } => intrinsic,
            SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic intrinsic } => intrinsic,
            _ => null
        };
        if (fill is not { Name: "call.memset" or "memset" }
            || MethodInfoCallFolding.WithoutCompilerHiddenMethodInfo(fill.Arguments) is not [var address, var value, var count, ..]
            || !SemanticConstants.TryInt64(value, out var zero)
            || zero != 0
            || !SemanticConstants.TryInt64(count, out size)
            || size <= 0
            || !resolver.TryOffset(address, out start))
        {
            return false;
        }

        evidence = fill.Evidence;
        return true;
    }

    /// <summary>
    /// 值类型 <paramref name="type"/> 里 [<paramref name="from"/>, <paramref name="to"/>)（相对值起点）这一段由哪些字段组成：整个落在里面的字段原样给出，
    /// 跨过边界的值类型字段往里拆；有标量字段被边界切开就不是一串完整字段（返回 null）。字段之间的填充不算。
    /// 位移都相对 <paramref name="type"/> 的起点。
    /// </summary>
    private static List<(long Offset, TypeConstraint Type, int Size)>? FieldsCovering(
        TypeKey type,
        long from,
        long to,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int depth = 0)
    {
        if (depth > 8 || lookup.CompleteUnboxedInstanceFields(type, context) is not { Count: > 0 } fields)
        {
            return null;
        }

        var sized = new List<(long Offset, long End, TypeConstraint Type, int Size)>(fields.Count);
        foreach (var (offset, field) in fields)
        {
            if (ZeroFillFieldBytes(field.Type, lookup, context) is not { } size)
            {
                return null;
            }

            sized.Add((offset, offset + size, field.Type, size));
        }

        // [StructLayout(LayoutKind.Explicit)] 联合体字段重叠：零填充会同时覆盖互相别名字段，不能逐字段拆写。
        for (var i = 0; i < sized.Count; i++)
        {
            var a = sized[i];
            if (a.End <= from || a.Offset >= to)
            {
                continue;
            }

            for (var j = 0; j < sized.Count; j++)
            {
                if (i == j)
                {
                    continue;
                }

                var b = sized[j];
                if (a.Offset < b.End && b.Offset < a.End)
                {
                    return null;
                }
            }
        }

        var result = new List<(long Offset, TypeConstraint Type, int Size)>();
        foreach (var (offset, end, fieldType, size) in sized)
        {
            if (end <= from || offset >= to)
            {
                continue;
            }

            if (offset >= from && end <= to)
            {
                result.Add((offset, fieldType, size));
                continue;
            }

            if (fieldType is TypeConstraint.ManagedValue { Type: var inner }
                && lookup.IsValueType(inner, context) == true
                && FieldsCovering(inner, Math.Max(from - offset, 0), Math.Min(to - offset, size), lookup, context, depth + 1) is { } nested)
            {
                result.AddRange(nested.Select(item => (item.Offset + offset, item.Type, item.Size)));
                continue;
            }

            return null;
        }

        return result.Count == 0 ? null : result;
    }

    private static int? ZeroFillFieldBytes(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) => type switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
        TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
        TypeConstraint.Enum enumeration => enumeration.Underlying.Width > 0 ? Math.Max(1, enumeration.Underlying.Width / 8) : null,
        TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key, context),
        _ => null
    };

    /// <summary>
    /// 这次清零是不是某一颗结构体槽内部按字段对齐的一段（或整颗）：是就是对那几个字段的赋值，不挡这颗槽提升（见 <see cref="BlockAccessedSlots"/>）。
    /// UIElements MeshGenerationContextUtils.RectangleParams.MakeSprite：对象初始化器 `new RectangleParams { … }` 先整颗清零（304 字节），
    /// 中段 [64, 304) 又清一次，以前整颗槽因「被整块访问」不提升，逐字段的写全留成帧访存。
    /// </summary>
    /// <summary>
    /// 清零的区间由若干颗整槽铺成：区间里有槽、每颗碰到区间的槽都整个落在里面，且区间里每一次帧读写都落在其中一颗槽里（剩下的只是填充，没人碰）。
    /// 这时清零就是这几颗槽各自 <c>= default</c>（UIElements Image.OnGenerateVisualContent：RectangleParams 的后 256 字节在帧上逐字段放、开头整段清零，
    /// 没有整颗结构体槽，字段各成一槽）。
    /// </summary>
    private static List<Slot>? SlotsTilingZeroFill(IEnumerable<Slot> slots, long start, long size, IReadOnlyList<(long Start, long End)> accesses)
    {
        var end = start + size;
        var touched = slots.Where(slot => slot.Start < end && start < slot.End).ToList();
        if (touched.Count == 0
            || touched.Exists(slot => slot.Versioned || slot.Start < start || slot.End > end)
            || accesses.Any(access => access.Start < end && start < access.End
                && !touched.Exists(slot => slot.Start <= access.Start && access.End <= slot.End)))
        {
            return null;
        }

        return touched;
    }

    /// <summary>方法里每一次能定位到帧上的读写（起点、终点）。</summary>
    private static List<(long Start, long End)> ZeroFillAccessRanges(SemanticMethod method, FrameAddressResolver resolver)
    {
        var ranges = new List<(long Start, long End)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store
                && TryStoreAccess(store, resolver, out var stored, out var values)
                && values.Length > 0)
            {
                ranges.Add((stored, stored + Math.Max(1, store.AccessWidth > 0 ? store.AccessWidth : values.Sum(value => StoredWidth(store, value)))));
            }

            foreach (var load in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.RuntimeIntrinsic>())
            {
                if (load.Name is "load.unknown" or "load.compound" && TryLoadAccess(load, resolver, out var loaded, out var width))
                {
                    ranges.Add((loaded, loaded + width));
                }
            }
        }

        return ranges;
    }

    private static bool IsFieldAlignedZeroFill(Slot slot, long start, long size, IInstanceFieldLookup? lookup, TypeKey context) =>
        !slot.IsScalar
        && !slot.Versioned
        && start >= slot.Start
        && (start + size <= slot.End || SizesAgree(start + size - slot.Start, slot.Size))
        && (start == slot.Start && SizesAgree(size, slot.Size)
            || lookup is not null && FieldsCovering(slot.Type, start - slot.Start, Math.Min(start + size - slot.Start, slot.Size), lookup, context) is not null);
}
