using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// il2cpp 类元数据上的事实，只按地址算术认，不按某一种指令序列认。继承槽 <c>klass-&gt;typeHierarchy[T-&gt;typeHierarchyDepth - 1]</c>
/// clang 有两种写法：<c>add x, table, depth, lsl #3; ldur y, [x, #-8]</c> 和 <c>sub d, depth, #1; ldr y, [table, d, lsl #3]</c>，
/// 地址都是 <c>table + 8 * depth - 8</c>。
/// </summary>
internal static class Il2CppClassFacts
{
    private const int MaximumDepth = 16;

    /// <summary>这次读是继承槽：<paramref name="tableRead"/> 读出继承表，<paramref name="depthRead"/> 读出被测类的深度。</summary>
    public static bool TryHierarchySlot(
        SemanticExpression entry,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression tableRead,
        out SemanticExpression depthRead,
        int pointerSize = 8)
    {
        var slotSize = pointerSize > 0 ? pointerSize : 8;
        tableRead = depthRead = entry;
        if (Peel(entry, definitions) is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var address, .. var offset] }
            || offset.Length > 1)
        {
            return false;
        }

        var atoms = new List<(SemanticExpression Atom, long Scale)>();
        long constant = 0;
        if (!Collect(address, 1, definitions, atoms, ref constant, 0)
            || offset.Length == 1 && !Collect(offset[0], 1, definitions, atoms, ref constant, 0)
            || constant != -slotSize
            || atoms.Count != 2)
        {
            return false;
        }

        var table = atoms.FindIndex(item => item.Scale == 1);
        var depth = atoms.FindIndex(item => item.Scale == slotSize);
        if (table < 0 || depth < 0)
        {
            return false;
        }

        tableRead = atoms[table].Atom;
        depthRead = atoms[depth].Atom;
        return true;
    }

    private static bool Collect(
        SemanticExpression expression,
        long scale,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        List<(SemanticExpression Atom, long Scale)> atoms,
        ref long constant,
        int depth)
    {
        if (depth > MaximumDepth)
        {
            return false;
        }

        var current = Peel(expression, definitions);
        if (SemanticConstants.TryInt64(current, out var value))
        {
            constant += scale * value;
            return true;
        }

        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }:
                return Collect(left, scale, definitions, atoms, ref constant, depth + 1)
                    && Collect(right, scale, definitions, atoms, ref constant, depth + 1);
            case SemanticExpression.Binary { Operator: "-", Left: var left, Right: var right }:
                return Collect(left, scale, definitions, atoms, ref constant, depth + 1)
                    && Collect(right, -scale, definitions, atoms, ref constant, depth + 1);
            case SemanticExpression.Binary { Operator: "<<", Left: var left, Right: var right }
                when SemanticConstants.TryInt64(Peel(right, definitions), out var shift) && shift is >= 0 and < 32:
                return Collect(left, scale << (int)shift, definitions, atoms, ref constant, depth + 1);
            case SemanticExpression.Binary { Operator: "*", Left: var left, Right: var right }
                when SemanticConstants.TryInt64(Peel(right, definitions), out var factor):
                return Collect(left, scale * factor, definitions, atoms, ref constant, depth + 1);
            default:
                atoms.Add((current, scale));
                return true;
        }
    }

    /// <summary>穿过单赋值局部和宽度/符号转换（<c>ldr w9, [T, #depth]</c> 读出的 32 位深度被扩成 64 位算地址，或无符号比较 <c>cmp; b.lo</c> 降层成的 <c>cast</c>）。</summary>
    internal static SemanticExpression Peel(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var step = 0; step < MaximumDepth; step++)
        {
            switch (expression)
            {
                case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                    expression = defined;
                    continue;
                case SemanticExpression.Unary
                {
                    Operator: "sign_extend" or "zero_extend" or "truncate" or "copy" or "int_convert" or "uint_convert" or "cast",
                    Operand: var operand
                }:
                    expression = operand;
                    continue;
                // ARM64/LLVM 常把 uint8_t/uint32_t 深度零扩展写成 `(depth & 0xFFFFFFFF)` / `(depth & 0xFF)` 再左移 3 位。
                case SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right }:
                    if (SemanticConstants.TryInt64(right, out var rMask) && rMask is 0xFFL or 0xFFFFL or 0xFFFFFFFFL)
                    {
                        expression = left;
                        continue;
                    }

                    if (SemanticConstants.TryInt64(left, out var lMask) && lMask is 0xFFL or 0xFFFFL or 0xFFFFFFFFL)
                    {
                        expression = right;
                        continue;
                    }

                    break;
            }

            break;
        }

        return expression;
    }
}
