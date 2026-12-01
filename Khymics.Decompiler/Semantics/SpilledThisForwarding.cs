using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// il2cpp 2021+ 的 <c>FinallyHelper</c> 按引用捕获局部：try 里用到 <c>this</c> 时，clang 把 this 放进帧上一格（<c>stp x30, x0, [sp, #0x70]</c>），
/// 捕获对象里记这格的地址（<c>add x8, sp, #0x78; str x8, [sp, #0x68]</c>），try 里的语句每次都重读（<c>ldr x8, [sp, #0x78]</c>）。
/// 地址逃出去了，帧变量恢复不敢动这一格，<c>x8</c> 就一直不是 this：迭代器的 <c>1__state = 1; 2__current = v</c> 认不出是 yield，整个状态机折不回去（JSONObject.Children）。
/// 引用类型的 this 在 C# 里不能赋值，捕获它的 lambda 也只会读：这一格整个方法只写过这一次时，读到的（直接读，或经捕获对象里记的地址读）就是 this。
/// </summary>
public static class SpilledThisForwarding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (method.IsStatic)
        {
            return method;
        }

        var definitions = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.First().Value);

        // 帧上每一格的写：位移 → 写进去的值（写两次就是 null）。成对写按 8 字节一格算。
        SemanticExpression? self = null;
        var cells = new Dictionary<long, SemanticExpression?>();
        var ranges = new List<(long Start, long End, bool Plain)>();
        foreach (var store in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.StoreIntrinsic>())
        {
            foreach (var (value, at, width) in Cells(store, definitions))
            {
                cells[at] = cells.ContainsKey(at) ? null : value;
                ranges.Add((at, at + width, width == 8));
                if (value is SemanticExpression.Parameter { Index: -1, Type: TypeConstraint.ManagedReference } parameter)
                {
                    self = parameter;
                }
            }
        }

        if (self is null)
        {
            return method;
        }

        var slots = cells
            .Where(cell => cell.Value is SemanticExpression.Parameter { Index: -1 }
                && !ranges.Any(range => !range.Plain && range.Start < cell.Key + 8 && cell.Key < range.End
                    || range.Plain && range.Start != cell.Key && range.Start < cell.Key + 8 && cell.Key < range.End))
            .Select(cell => cell.Key)
            .ToHashSet();
        if (slots.Count == 0)
        {
            return method;
        }

        return SemanticExpressionMap.Map(method, expression =>
            expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: 8 or 0 } load
            && LoadedFrom(load, definitions, cells) is { } from
            && slots.Contains(from)
                ? self
                : expression);
    }

    /// <summary>一次读落在帧上哪一格：地址算得出；或者地址本身是从帧上一格读出来的，那格只写过一次、写的是帧地址（捕获对象里记的地址）。</summary>
    private static long? LoadedFrom(
        SemanticExpression.RuntimeIntrinsic load,
        Dictionary<int, SemanticExpression> definitions,
        Dictionary<long, SemanticExpression?> cells)
    {
        var displacement = 0L;
        if (load.Arguments.Length is not (1 or 2))
        {
            return null;
        }

        var basis = load.Arguments[0];
        if (load.Arguments.Length == 2 && !SemanticConstants.TryInt64(load.Arguments[1], out displacement))
        {
            return null;
        }

        if (FrameAddressSlotFolding.FrameOffset(basis, definitions, 0) is { } direct)
        {
            return direct + displacement;
        }

        var inner = SemanticDefinitions.Deref(basis, definitions);
        return inner is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } through
            && LoadedFrom(through, definitions, cells) is { } cell
            && cells.GetValueOrDefault(cell) is { } held
            && FrameAddressSlotFolding.FrameOffset(held, definitions, 0) is { } pointed
                ? pointed + displacement
                : null;
    }

    private static IEnumerable<(SemanticExpression Value, long At, int Width)> Cells(
        SemanticStatement.StoreIntrinsic store,
        Dictionary<int, SemanticExpression> definitions)
    {
        var offset = 0L;
        switch (store)
        {
            case { Name: "store.unknown", Arguments: [var value, var address, ..] rest }
                when (rest.Length == 2 || SemanticConstants.TryInt64(rest[2], out offset))
                    && FrameAddressSlotFolding.FrameOffset(address, definitions, 0) is { } at:
                yield return (value, at + offset, store.AccessWidth > 0 ? store.AccessWidth : 8);
                break;
            case { Name: "store.compound", Arguments: [var low, var high, var address, ..] rest }
                when (rest.Length == 3 || SemanticConstants.TryInt64(rest[3], out offset))
                    && FrameAddressSlotFolding.FrameOffset(address, definitions, 0) is { } at:
                var lane = store.AccessWidth > 0 ? store.AccessWidth / 2 : 8;
                yield return (low, at + offset, lane);
                yield return (high, at + offset + lane, lane);
                break;
            case { Name: "store.compound", Arguments: [var whole, var address, ..] rest }
                when (rest.Length == 2 || SemanticConstants.TryInt64(rest[2], out offset))
                    && FrameAddressSlotFolding.FrameOffset(address, definitions, 0) is { } at:
                yield return (whole, at + offset, store.AccessWidth > 0 ? store.AccessWidth : 16);
                break;
        }
    }
}
