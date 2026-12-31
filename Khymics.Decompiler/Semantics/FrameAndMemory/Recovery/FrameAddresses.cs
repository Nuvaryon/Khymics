using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 把一个栈地址表达式摊成「根 + 常数位移」。
///
/// 同一块栈槽在 IR 里有好几种写法：sret 的 <c>x8 = sp + 3152</c>、随后
/// <c>load.compound(sp, 3152)</c>、拷贝出去的 <c>x21 = 760 + sp</c>。要把它们认成
/// 同一块内存，两边必须沿局部定义链剥到同一个根，位移按同一个根算。
///
/// 根停在：帧分配局部（<c>sub sp, sp, #N</c> 丢失 live-in 后的 <c>占位 - N</c>、
/// <c>stp x29, x30, [sp, #-N]!</c> 的写回结果）、没有定义 / 多次赋值的局部、定义不是
/// 地址算术的局部（调用、load、未绑定 live-in）。只沿 <c>+ / -</c> 常数、
/// <c>ptr.add / ptr.subtract / arm64.add</c> 和局部拷贝往下剥；大帧序言先
/// <c>stp … [sp, #-96]!</c> 再 <c>sub sp, sp, #3248</c>，帧局部本身是一次减法，
/// 必须继续剥到写回那一枚，否则 <c>x8 = sp + 3152</c> 和 <c>load(sp, 3152)</c>
/// 一个停在减法前、一个停在减法后，位移就对不上。
/// </summary>
internal static class FrameAddresses
{
    public static bool TryFlatten(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefinitions,
        bool chaseLoads,
        out SemanticExpression root,
        out long offset)
    {
        ArgumentNullException.ThrowIfNull(expression);
        ArgumentNullException.ThrowIfNull(definitions);
        return TryFlatten(expression, definitions, blockDefinitions, chaseLoads, new HashSet<int>(), out root, out offset);
    }

    /// <summary>
    /// chaseLoads 时从帧上读回来的指针（spill 过又读回的 sret 缓冲地址）的根：「(根, 位移) 那一格里存的指针」。
    /// 同一格读回的是同一个指针；它不是那一格自己的地址。
    /// </summary>
    private const string ReloadedPointer = "frame.reloaded_pointer";

    private static bool TryFlatten(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefinitions,
        bool chaseLoads,
        HashSet<int> visited,
        out SemanticExpression root,
        out long offset)
    {
        offset = 0;
        var current = expression;
        while (true)
        {
            if (current is SemanticExpression.Local local)
            {
                if (!visited.Add(local.Id)
                    || !TryDefinition(local.Id, definitions, blockDefinitions, out var defined)
                    || FramePointerAddressFolding.IsLostStackAllocation(defined)
                    || !IsAddressArithmetic(defined, chaseLoads))
                {
                    root = local;
                    return true;
                }

                current = defined;
                continue;
            }

            switch (current)
            {
                case SemanticExpression.Binary { Operator: "+" or "add" } add
                    when SemanticConstants.TryConstantInt64(add.Right, out var right):
                    offset += right;
                    current = add.Left;
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add" } add
                    when SemanticConstants.TryConstantInt64(add.Left, out var left):
                    offset += left;
                    current = add.Right;
                    continue;
                case SemanticExpression.Binary { Operator: "-" or "sub" } sub
                    when SemanticConstants.TryConstantInt64(sub.Right, out var subtracted):
                    offset -= subtracted;
                    current = sub.Left;
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments.Length: 2
                } added when SemanticConstants.TryConstantInt64(added.Arguments[1], out var addedBy):
                    offset += addedBy;
                    current = added.Arguments[0];
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments.Length: 2
                } addedLeft when SemanticConstants.TryConstantInt64(addedLeft.Arguments[0], out var addedByLeft):
                    offset += addedByLeft;
                    current = addedLeft.Arguments[1];
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.subtract" or "ptr.sub" or "arm64.sub",
                    Arguments.Length: 2
                } subtractedPointer when SemanticConstants.TryConstantInt64(subtractedPointer.Arguments[1], out var subtractedBy):
                    offset -= subtractedBy;
                    current = subtractedPointer.Arguments[0];
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 1
                } loaded when chaseLoads:
                    // 读出来的是那一格里存的指针，后面的位移从指针算起。摊成那一格自己的地址的话，经读回的返回缓冲指针读
                    // `*(p + 8)` 和直接读帧上 `[槽 + 8]` 就成了同一块内存（UniTask 完全共享的 GetAwaiter 里 invoker 之后
                    // 重读的 memcpy 长度被当成返回值的字段）。
                    var displacement = 0L;
                    if (loaded.Arguments.Length >= 2 && !SemanticConstants.TryConstantInt64(loaded.Arguments[1], out displacement)
                        || !TryFlatten(loaded.Arguments[0], definitions, blockDefinitions, chaseLoads, visited, out var slotRoot, out var slotOffset))
                    {
                        root = current;
                        return true;
                    }

                    root = new SemanticExpression.RuntimeIntrinsic(
                        ReloadedPointer,
                        [slotRoot, new SemanticExpression.Constant(slotOffset + displacement, new TypeConstraint.Integer(64, Signedness.Signed, loaded.Evidence), loaded.Evidence)],
                        loaded.Type,
                        loaded.Evidence);
                    return true;
            }

            root = current;
            return true;
        }
    }

    /// <summary>两个根是不是同一块内存的起点。</summary>
    public static bool SameRoot(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Unknown a, SemanticExpression.Unknown b) => a.Reason == b.Reason,
            (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
                Equals(a.Value, b.Value)
                || (SemanticConstants.TryInt64(a, out var aVal)
                    && SemanticConstants.TryInt64(b, out var bVal)
                    && aVal == bVal),
            (SemanticExpression.RuntimeIntrinsic { Name: "Default" },
                SemanticExpression.RuntimeIntrinsic { Name: "Default" }) => true,
            (SemanticExpression.RuntimeIntrinsic { Name: ReloadedPointer, Arguments: [var leftSlot, var leftAt] },
                SemanticExpression.RuntimeIntrinsic { Name: ReloadedPointer, Arguments: [var rightSlot, var rightAt] }) =>
                SameRoot(leftSlot, rightSlot) && SameRoot(leftAt, rightAt),
            _ => ReferenceEquals(left, right)
        };

    private static bool TryDefinition(
        int id,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefinitions,
        out SemanticExpression defined)
    {
        if (blockDefinitions is not null && blockDefinitions.TryGetValue(id, out defined!))
        {
            return true;
        }

        return definitions.TryGetValue(id, out defined!);
    }

    private static bool IsAddressArithmetic(SemanticExpression expression, bool chaseLoads) =>
        expression switch
        {
            SemanticExpression.Local => true,
            SemanticExpression.Parameter => true,
            SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary =>
                SemanticConstants.TryConstantInt64(binary.Right, out _)
                || binary.Operator is "+" or "add" && SemanticConstants.TryConstantInt64(binary.Left, out _),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "ptr.sub" or "arm64.sub",
                Arguments.Length: 2
            } pointer =>
                SemanticConstants.TryConstantInt64(pointer.Arguments[1], out _)
                || pointer.Name is not ("ptr.subtract" or "ptr.sub" or "arm64.sub") && SemanticConstants.TryConstantInt64(pointer.Arguments[0], out _),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } => chaseLoads,
            _ => false
        };
}
