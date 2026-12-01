using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ArraySubscriptNormalizationResult(SemanticMethod Method, int Folded);

/// <summary>
/// <c>ptr.add(A, I &lt;&lt; k)[c]</c> / <c>(A + I * s)[c]</c>：数组寻址折叠先把 <c>+32</c> 收成了 <c>[0]</c>，
/// 但下标那一段还挂在地址上（下标当时类型不对、或缩放写成了移位）。A 是 <c>T[]</c>，
/// 缩放量（<c>1 &lt;&lt; k</c> 或 <c>s</c>）等于 <c>T</c> 的元素大小时，这就是 <c>A[I + c]</c>。
/// 步长对不上就不动：共享泛型里的 <c>T[]</c> 元素大小未知，不能按指针宽猜。
///
/// 地址先存进只赋值一次的局部（<c>p = ptr.add(A, I &lt;&lt; k)</c>）再用时，p 里是定义那一刻的 A 与 I。语义 IR 不是 SSA：web 合并之后
/// I 常是循环变量，定义与使用之间被改写过（g3 MeshUtility.MakeDoublesidedHalf：<c>add x17, x12, x9, lsl #2; add x9, x15, #1; str w15, [x17, #0x20]</c>，
/// 地址按递增前的 j 算、写在递增之后），照搬定义式就差了一圈步长（成了 <c>array2[j + 3]</c>，错码）。
/// 定义式里有多次赋值的局部、且从定义到使用之间被改写过时：下标直接取自定义式的，在定义之后把它抄进一个新局部再用；
/// 下标还要再看穿别的局部才找得到的，不改。
/// </summary>
public static class ArraySubscriptNormalization
{
    public static ArraySubscriptNormalizationResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        var zeroLow32 = AccessPathFacts.CollectZeroLow32Locals(method);
        var assignments = new Dictionary<int, List<(int Block, int Index)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    if (!assignments.TryGetValue(target.Id, out var list))
                    {
                        assignments[target.Id] = list = [];
                    }

                    list.Add((block.Id, index));
                }
            }
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var nextLocal = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.Roots)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var captures = new Dictionary<int, SemanticExpression.Local>();
        var insertions = new Dictionary<int, List<(int After, SemanticStatement Statement)>>();
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var use = (block.Id, index);
                var next = SemanticExpressionMap.Map(statements[index], expression => Normalize(expression, use));
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (folded == 0)
        {
            return new ArraySubscriptNormalizationResult(method, 0);
        }

        foreach (var (blockId, inserted) in insertions)
        {
            var source = rewritten.GetValueOrDefault(blockId, blocks[blockId]);
            var statements = source.Statements.ToBuilder();
            foreach (var (after, statement) in inserted.OrderByDescending(entry => entry.After))
            {
                statements.Insert(after + 1, statement);
            }

            rewritten[blockId] = new SemanticBlock(blockId, statements.ToImmutable(), source.ExceptionSuccessors);
        }

        return new ArraySubscriptNormalizationResult(SemanticReachability.KeepReachable(method, rewritten), folded);

        SemanticExpression Normalize(SemanticExpression expression, (int Block, int Index) use, int depth = 0)
        {
            if (expression is not SemanticExpression.ArrayElement { Second: null } element
                || !TrySubscript(element.Array, lookup, context, definitions, out var array, out var index, out var elementType, out var holder, out var through, zeroLow32))
            {
                return expression;
            }

            if (holder is { } held
                && assignments.GetValueOrDefault(held.Id) is [var at]
                && Rewritten([definitions[held.Id], .. through], at, use))
            {
                if (through.Count > 0)
                {
                    return expression;
                }

                if (!captures.TryGetValue(held.Id, out var captured))
                {
                    captured = new SemanticExpression.Local(
                        nextLocal++,
                        null,
                        index.Type is TypeConstraint.Integer ? index.Type : new TypeConstraint.Integer(32, Signedness.Signed, index.Evidence),
                        index.Evidence);
                    captures[held.Id] = captured;
                    if (!insertions.TryGetValue(at.Block, out var list))
                    {
                        insertions[at.Block] = list = [];
                    }

                    list.Add((at.Index, new SemanticStatement.Assign(captured, index, index.Evidence)));
                }

                index = captured;
            }

            folded++;
            var subscript = Combine(index, element.Index);
            var normalized = new SemanticExpression.ArrayElement(
                array,
                subscript,
                element.Type is TypeConstraint.Unknown ? elementType : element.Type,
                element.Evidence);

            // 数组本身又是一层持有者（<c>A' = ptr.add(A, K &lt;&lt; k)</c>，循环外提的 <c>&amp;A[K]</c>）：再规整一次。
            return depth < 3 ? Normalize(normalized, use, depth + 1) : normalized;
        }

        // 定义式里多次赋值的局部，从定义那一句到使用那一句之间可能被改写过：同块、定义在前、中间没有给它赋值才算没改。
        bool Rewritten(IEnumerable<SemanticExpression> defined, (int Block, int Index) at, (int Block, int Index) use)
        {
            foreach (var local in defined.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id).Distinct())
            {
                if (definitions.ContainsKey(local) || !assignments.TryGetValue(local, out var writes))
                {
                    continue;
                }

                if (at.Block != use.Block
                    || at.Index >= use.Index
                    || writes.Any(write => write.Block == use.Block && write.Index > at.Index && write.Index < use.Index))
                {
                    return true;
                }
            }

            return false;
        }
    }

    /// <summary>
    /// 两段下标相加，常数部分先合并：<c>(i - 4) + 4</c> 就是 <c>i</c>，<c>2 + 3</c> 就是 <c>5</c>。
    /// </summary>
    private static SemanticExpression Combine(SemanticExpression left, SemanticExpression right)
    {
        if (SemanticConstants.TryInt64(left, out _) && !SemanticConstants.TryInt64(right, out _))
        {
            return Combine(right, left);
        }

        if (!SemanticConstants.TryInt64(right, out var added))
        {
            return SemanticConstants.TryInt64(left, out var leading) && leading == 0
                ? right
                : new SemanticExpression.Binary("+", left, right, left.Type, right.Evidence);
        }

        if (added == 0)
        {
            return left;
        }

        if (SemanticConstants.TryInt64(left, out var both))
        {
            return new SemanticExpression.Constant(both + added, IndexType(left), left.Evidence);
        }

        if (left is SemanticExpression.Binary { Operator: "+" or "-" } inner
            && SemanticConstants.TryInt64(inner.Right, out var innerConstant))
        {
            var net = (inner.Operator == "+" ? innerConstant : -innerConstant) + added;
            return net == 0
                ? inner.Left
                : new SemanticExpression.Binary(
                    net > 0 ? "+" : "-",
                    inner.Left,
                    new SemanticExpression.Constant(Math.Abs(net), IndexType(inner.Right), inner.Evidence),
                    inner.Type,
                    inner.Evidence);
        }

        return new SemanticExpression.Binary("+", left, right, left.Type, right.Evidence);
    }

    private static TypeConstraint IndexType(SemanticExpression constant) =>
        constant.Type is TypeConstraint.Integer ? constant.Type : new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence);

    internal static bool TrySubscript(
        SemanticExpression address,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out SemanticExpression index,
        out TypeConstraint elementType,
        out SemanticExpression.Local? holder,
        out List<SemanticExpression> through,
        IReadOnlySet<int>? zeroLow32 = null)
    {
        array = address;
        index = address;
        elementType = address.Type;
        holder = null;
        through = [];
        SemanticExpression left;
        SemanticExpression right;
        // 元素地址先存进了只赋值一次的局部：p = ptr.add(A, I << k); … p[c]。
        if (address is SemanticExpression.Local held
            && definitions.TryGetValue(held.Id, out var definition)
            && definition is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" } or SemanticExpression.Binary { Operator: "+" or "add" })
        {
            holder = held;
            address = definition;
        }

        switch (address)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var first, var second] }:
                left = first;
                right = second;
                break;
            case SemanticExpression.Binary { Operator: "+" or "add" } sum:
                left = sum.Left;
                right = sum.Right;
                break;
            default:
                return false;
        }

        foreach (var (candidate, scaled) in new[] { (left, right), (right, left) })
        {
            // `ref int[] triangles` 形参在 C# 视角下是那个变量本身，降层定成 `val Int32[]`：它装的就是那个数组。
            var arrayType = candidate.Type is TypeConstraint.ManagedValue { Type: { } viewed } view && ManagedArrayType.RankOf(viewed.Name) >= 1
                ? new TypeConstraint.ManagedReference(viewed, view.Evidence)
                : candidate.Type;
            if (!ManagedArrayType.TryElement(arrayType, out var element))
            {
                continue;
            }

            var refined = ArrayAddressing.RefineValueElement(element, lookup, context);
            var lookedThrough = new List<SemanticExpression>();
            if (!ArrayAddressing.TryElementStride(refined, lookup, context, out var stride)
                || stride <= 0
                || Unscaled(scaled, stride, definitions, 0, lookedThrough, zeroLow32) is not { } unscaled)
            {
                continue;
            }

            through = lookedThrough;

            array = candidate;
            index = unscaled;
            elementType = refined;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 缩放量恰好等于步长时给出未缩放的下标；步长为 1 时下标就是它自己。
    /// 常数字节位移是步长的整数倍时给出常数下标。缩放结果先存进了只赋值一次的局部时，顺着它的定义看
    /// （SSA 值不会变，定义里的操作数在使用点同样可用）。
    /// </summary>
    private static SemanticExpression? Unscaled(
        SemanticExpression scaled,
        int stride,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth,
        List<SemanticExpression> through,
        IReadOnlySet<int>? zeroLow32 = null)
    {
        if (SemanticConstants.TryInt64(scaled, out var bytes))
        {
            return bytes >= 0 && bytes % stride == 0
                ? new SemanticExpression.Constant(
                    bytes / stride,
                    new TypeConstraint.Integer(32, Signedness.Signed, scaled.Evidence),
                    scaled.Evidence)
                : null;
        }

        if (depth < 2
            && scaled is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined)
            && defined is SemanticExpression.Binary { Operator: "<<" or "*" or ">>" or ">>u" }
            && Unscaled(defined, stride, definitions, depth + 1, through, zeroLow32) is { } throughDefinition)
        {
            through.Add(defined);
            return throughDefinition;
        }

        switch (scaled)
        {
            case SemanticExpression.Binary { Operator: "<<", Right: var shift } shifted
                when SemanticConstants.TryInt64(shift, out var bits) && bits is >= 0 and < 31 && 1L << (int)bits == stride:
                return IsIndex(shifted.Left) ? shifted.Left : null;
            case SemanticExpression.Binary { Operator: ">>" or ">>u", Right: var shift } shiftedIv
                when zeroLow32 is not null
                    && SemanticConstants.TryInt64(shift, out var downBits)
                    && downBits is >= 16 and <= 31
                    && 1L << (int)(32 - downBits) == stride
                    && AccessPathFacts.ExprHasZeroLow32(shiftedIv.Left, zeroLow32):
                return new SemanticExpression.Binary(
                    shiftedIv.Operator,
                    shiftedIv.Left,
                    new SemanticExpression.Constant(32, new TypeConstraint.Integer(32, Signedness.Signed, shiftedIv.Evidence), shiftedIv.Evidence),
                    new TypeConstraint.Integer(32, shiftedIv.Operator == ">>u" ? Signedness.Unsigned : Signedness.Signed, shiftedIv.Evidence),
                    shiftedIv.Evidence);
            case SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Right, out var factor) && factor == stride:
                return IsIndex(product.Left) ? product.Left : null;
            case SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Left, out var factor) && factor == stride:
                return IsIndex(product.Right) ? product.Right : null;
            default:
                if (stride == 1 && IsIndex(scaled))
                {
                    return scaled;
                }

                // 复用 ArrayAddressing 的线性缩放代数求值器，统一处理非 2 次幂结构体步长（如 Vector3=12B 的 `((i << 1) + i) << 2`）。
                if (stride > 1
                    && ArrayAddressing.TryLinearScale(scaled, definitions, 0, out var linearVar, out var linearFactor)
                    && linearFactor == stride
                    && IsIndex(linearVar))
                {
                    if (scaled is SemanticExpression.Local scaledLocal
                        && definitions.TryGetValue(scaledLocal.Id, out var scaledDef))
                    {
                        through.Add(scaledDef);
                    }

                    return linearVar;
                }

                return null;
        }
    }

    /// <summary>下标得是整数值：浮点、引用、常数都不是。</summary>
    private static bool IsIndex(SemanticExpression expression) =>
        expression is not SemanticExpression.Constant
        && expression.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum;
}
