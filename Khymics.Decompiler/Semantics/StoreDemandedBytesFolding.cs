using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 一次写只写值的低 W 字节（W 是指令宽度：<c>str w</c> 4、<c>strh</c> 2）。clang 常把两段读拼进一个寄存器再拆开写：
/// <c>ldrh w9, [x19, #4]; ldr w10, [x19]; bfi x10, x9, #32, #32; lsr x9, x10, #32; str w10, [x0, #0x20]; strh w9, [x0, #0x24]</c>
/// （sa WorldSystem.AffectedRangesForAxis.Ranges 把 6 字节的 <c>(Range, bool, bool)</c> 整颗抄进数组元素）。
/// 沿块里只为拼字节的定义（bfi、移位、掩码、截断 / 零扩展）往回找，写下去的那几个字节如果整段来自某一个局部的低位，写的值就换成那个局部：
/// 两次写于是是「读进来原样写出去」，按整颗拷贝认得出（<see cref="FrameVariableRecovery.ApplyWideCopies"/>）。
/// 以前拼出来的 64 位值整颗收成 4 字节字段的赋值，结构化再按这次赋值把 <c>x10 &gt;&gt; 32</c> 换成「对 4 字节字段右移 32」= 0：
/// 元素 0 的两个 bool 恒写 0（静默错码）；2 字节的读又被解成 1 字节的首字段，第二个 bool 无论如何都丢。
/// 只换成局部 / 形参 / 常量（不搬动任何读），被选中的局部在用到它的拼字节定义之后、写之前不能再被赋值；绕过之后没人用的拼字节定义删掉。
/// </summary>
public static class StoreDemandedBytesFolding
{
    private const int MaximumDepth = 8;

    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var bypassed = new HashSet<int>();
        var blocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (Rewrite(block, bypassed) is { } rewritten)
            {
                blocks[block.Id] = rewritten;
            }
        }

        if (blocks.Count == 0)
        {
            return method;
        }

        return RemoveDeadPacking(SemanticReachability.KeepReachable(method, blocks), bypassed);
    }

    private static SemanticBlock? Rewrite(SemanticBlock block, HashSet<int> bypassed)
    {
        // 块里每个局部到这一句为止最后一次赋值的位置和值。
        var last = new Dictionary<int, (int Index, SemanticExpression Value)>();
        SemanticStatement[]? statements = null;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = block.Statements[index];
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: > 0 and var width, ValueCount: var values } store
                && values is 1 or 2
                && width % values == 0
                && width / values is var laneBytes
                && laneBytes is 1 or 2 or 4 or 8)
            {
                var arguments = store.Arguments;
                for (var lane = 0; lane < values; lane++)
                {
                    if (arguments[lane] is SemanticExpression.Local carried
                        && last.TryGetValue(carried.Id, out var definition)
                        && IsPacking(definition.Value)
                        && Pick(definition.Value, 0, laneBytes * 8, definition.Index, last, bypassed, 0) is { } picked
                        && !ReferenceEquals(picked, carried))
                    {
                        bypassed.Add(carried.Id);
                        arguments = arguments.SetItem(lane, picked);
                    }
                }

                if (arguments != store.Arguments)
                {
                    statements ??= [.. block.Statements];
                    statements[index] = store with { Arguments = arguments };
                }
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                last[target.Id] = (index, value);
            }
        }

        return statements is null ? null : new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors);
    }

    /// <summary>
    /// <paramref name="expression"/>（在第 <paramref name="at"/> 句求值）的第 <paramref name="offset"/> 位起 <paramref name="bits"/> 位
    /// 正好是某个局部 / 形参 / 常量的低位时给出它；说不清给 null。
    /// </summary>
    private static SemanticExpression? Pick(
        SemanticExpression expression,
        int offset,
        int bits,
        int at,
        Dictionary<int, (int Index, SemanticExpression Value)> last,
        HashSet<int> bypassed,
        int depth)
    {
        if (depth > MaximumDepth || offset < 0 || bits <= 0)
        {
            return null;
        }

        switch (expression)
        {
            case SemanticExpression.Local local:
                // 第 at 句读到的就是它在那之前最后一次赋的值：之后（到写之前）又赋过就不是同一个值了。
                if (last.TryGetValue(local.Id, out var definition) && definition.Index > at)
                {
                    return null;
                }

                if (definition.Value is { } value && IsPacking(value)
                    && Pick(value, offset, bits, definition.Index, last, bypassed, depth + 1) is { } inner)
                {
                    bypassed.Add(local.Id);
                    return inner;
                }

                // 选中的局部比要的位窄（定型成 16 位、要 32 位）时，写宽和值宽对不上，后面的趟会按它的类型扩展：不换。
                if (offset != 0)
                {
                    return null;
                }

                return Width(local.Type) is { } localWidth && localWidth < bits ? null : local;
            case SemanticExpression.Parameter or SemanticExpression.Constant:
                return offset == 0 ? expression : null;
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [var destination, var source, var lsbArgument, var widthArgument] }
                when SemanticConstants.TryInt64(lsbArgument, out var lsb) && SemanticConstants.TryInt64(widthArgument, out var field):
                // ARM ARM BFI：第 lsb 到 lsb+width-1 位来自源的低位，其余位原样是目的寄存器的。
                if (offset >= lsb && offset + bits <= lsb + field)
                {
                    return Pick(source, offset - (int)lsb, bits, at, last, bypassed, depth + 1);
                }

                return offset + bits <= lsb || offset >= lsb + field
                    ? Pick(destination, offset, bits, at, last, bypassed, depth + 1)
                    : null;
            case SemanticExpression.Binary { Operator: ">>u", Right: var shiftAmount } shifted
                when SemanticConstants.TryInt64(shiftAmount, out var right) && right is > 0 and < 64:
                return Width(shifted.Type) is { } shiftedWidth && offset + bits > shiftedWidth - right
                    ? null
                    : Pick(shifted.Left, offset + (int)right, bits, at, last, bypassed, depth + 1);
            case SemanticExpression.Binary { Operator: "<<", Right: var shiftAmount } shifted
                when SemanticConstants.TryInt64(shiftAmount, out var left) && left is > 0 and < 64 && offset >= left:
                return Pick(shifted.Left, offset - (int)left, bits, at, last, bypassed, depth + 1);
            case SemanticExpression.Binary { Operator: "&", Right: var maskArgument } masked
                when SemanticConstants.TryInt64(maskArgument, out var mask) && Covers(unchecked((ulong)mask), offset, bits):
                return Pick(masked.Left, offset, bits, at, last, bypassed, depth + 1);
            case SemanticExpression.Unary { Operator: "truncate" or "zero_extend", Type: var type } converted
                when Width(type) is { } convertedWidth && offset + bits <= convertedWidth
                    && (converted.Operator == "truncate" || Width(converted.Operand.Type) is { } operandWidth && offset + bits <= operandWidth):
                return Pick(converted.Operand, offset, bits, at, last, bypassed, depth + 1);
            default:
                return null;
        }
    }

    /// <summary>只为拼 / 拆字节的定义：没有读、没有调用，操作数是局部、形参、常量或同类运算。</summary>
    private static bool IsPacking(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.bfi", Arguments: [var destination, var source, SemanticExpression.Constant, SemanticExpression.Constant] } =>
                IsPackingOperand(destination) && IsPackingOperand(source),
            SemanticExpression.Binary { Operator: ">>u" or "<<" or "&", Right: SemanticExpression.Constant } binary => IsPackingOperand(binary.Left),
            SemanticExpression.Unary { Operator: "truncate" or "zero_extend" } unary => IsPackingOperand(unary.Operand),
            _ => false
        };

    private static bool IsPackingOperand(SemanticExpression expression) =>
        expression is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant || IsPacking(expression);

    private static bool Covers(ulong mask, int offset, int bits)
    {
        var wanted = bits >= 64 ? ulong.MaxValue : ((1UL << bits) - 1) << offset;
        return offset + bits <= 64 && (mask & wanted) == wanted;
    }

    private static int? Width(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 0 and var width } ? width : null;

    /// <summary>绕过之后没人再读的拼字节定义删掉（它们没有读、没有调用），被它们用到的局部的计数随之减掉，一直删到不动。</summary>
    private static SemanticMethod RemoveDeadPacking(SemanticMethod method, HashSet<int> bypassed)
    {
        var uses = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var local in Reads(statement))
            {
                uses[local] = uses.GetValueOrDefault(local) + 1;
            }
        }

        var dead = new HashSet<(int Block, int Index)>();
        bool removed;
        do
        {
            removed = false;
            foreach (var block in method.Blocks)
            {
                for (var index = 0; index < block.Statements.Length; index++)
                {
                    if (dead.Contains((block.Id, index))
                        || block.Statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                        || !bypassed.Contains(target.Id)
                        || uses.GetValueOrDefault(target.Id) != 0
                        || !IsPacking(value))
                    {
                        continue;
                    }

                    dead.Add((block.Id, index));
                    foreach (var local in Reads(assign))
                    {
                        uses[local] = uses.GetValueOrDefault(local) - 1;
                    }

                    removed = true;
                }
            }
        }
        while (removed);

        return dead.Count == 0
            ? method
            : SemanticReachability.KeepReachable(
                method,
                method.Blocks
                    .Where(block => dead.Any(item => item.Block == block.Id))
                    .ToDictionary(
                        block => block.Id,
                        block => new SemanticBlock(block.Id, [.. block.Statements.Where((_, index) => !dead.Contains((block.Id, index)))], block.ExceptionSuccessors)));
    }

    /// <summary>一句读到的局部（赋值目标本身不算读）。</summary>
    private static IEnumerable<int> Reads(SemanticStatement statement) =>
        (statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
            ? SemanticExpressionWalk.All(value)
            : SemanticExpressionWalk.All(statement))
        .OfType<SemanticExpression.Local>()
        .Select(local => local.Id);
}
