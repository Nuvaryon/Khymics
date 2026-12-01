using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class ImplicitCheckFolding
{
    /// <summary>
    /// 按语义认显式的越界 / 空引用检查：失败边抛 <c>IndexOutOfRangeException</c>（或 <c>NullReferenceException</c>），
    /// 保留边上第一个可能抛出或有副作用的求值，正是这次检查所保护的那次访问——对同一数组、同一维同一下标的
    /// 元素访问（或对同一引用的成员访问）。C# 的访问本身就在同一时刻抛同一种异常，显式的检查与抛出等价于不写。
    ///
    /// 这条不看失败块是怎么构造异常的（il2cpp 2022 的 <c>IL2CPP_ARRAY_BOUNDS_CHECK</c> 先取异常对象再抛，6000 是单个
    /// 助手调用，用户也可能自己写 <c>throw new IndexOutOfRangeException()</c>）：只要访问紧跟在检查之后、中间没有可观察的
    /// 效果，三者都等价于直接访问。多维数组按维比：<c>GetLength(k)</c> 只保护第 k 维下标；一维数组的 <c>Length</c>
    /// 只保护一维访问的下标（多维数组的 <c>Length</c> 是元素总数，不是哪一维的长度）。
    /// </summary>
    private static int? GuardedAccess(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, List<SemanticExpression>> definitions)
    {
        var condition = Unwrap(Resolve(branch.Condition, assignments), out var negated);
        if (condition is not SemanticExpression.Binary binary)
        {
            return null;
        }

        var (whenTrue, whenFalse) = negated
            ? (branch.FalseBlock, branch.TrueBlock)
            : (branch.TrueBlock, branch.FalseBlock);

        if (BoundsCompare(binary, assignments, definitions) is { } bounds)
        {
            var (kept, failing) = bounds.InRangeWhenTrue ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
            return ThrowsRuntimeException(failing, "IndexOutOfRangeException", blocks)
                && FirstEffect(kept, blocks, new Guarded(bounds.Array, assignments)) is SemanticExpression.ArrayElement element
                && Guards(bounds, element, assignments)
                    ? kept
                    : null;
        }

        if (binary.Operator is "==" or "!=")
        {
            var (value, other) = IsNull(binary.Right) ? (binary.Left, binary.Right) : (binary.Right, binary.Left);
            if (!IsNull(other) || IsNull(value))
            {
                return null;
            }

            var (failing, kept) = binary.Operator == "==" ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
            return ThrowsRuntimeException(failing, "NullReferenceException", blocks)
                && FirstEffect(kept, blocks) is { } first
                && DereferencedBy(first) is { } dereferenced
                && GuardsNullOf(value, dereferenced, assignments, definitions)
                    ? kept
                    : null;
        }

        return null;
    }

    /// <summary>
    /// 检查的值与随后的解引用目标是否一致：或是同一值，或是 Clang 冗余空检查消除合并出的守卫局部
    /// （已判空路径写非零常量 <c>1</c>，未判空路径直接放进目标引用，汇合后再 <c>cbz</c> 跳去抛 <c>NullReferenceException</c>）。
    /// 只要每一条定义不是同一解引用目标就是非零常量，删掉显式检查后在未判空路径上随后的解引用仍在同一位置抛 <c>NullReferenceException</c>。
    /// </summary>
    private static bool GuardsNullOf(
        SemanticExpression checkedValue,
        SemanticExpression dereferenced,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, List<SemanticExpression>> definitions)
    {
        if (SameValue(dereferenced, checkedValue, assignments))
        {
            return true;
        }

        if (PeelWidth(checkedValue, assignments) is not SemanticExpression.Local local
            || !definitions.TryGetValue(local.Id, out var defined)
            || defined.Count < 2)
        {
            return false;
        }

        var sawTarget = false;
        foreach (var definition in defined)
        {
            if (SameValue(dereferenced, definition, assignments))
            {
                sawTarget = true;
                continue;
            }

            var peeled = PeelWidth(definition, assignments);
            if (SameValue(dereferenced, peeled, assignments))
            {
                sawTarget = true;
                continue;
            }

            if (SemanticConstants.TryInt64(peeled, out var constant) && constant != 0)
            {
                continue;
            }

            return false;
        }

        return sawTarget;
    }

    /// <param name="Array">被量长度的数组。</param>
    /// <param name="Dimension">按哪一维量：-1 是一维数组的 Length，k ≥ 0 是 <c>GetLength(k)</c>。</param>
    /// <param name="Index">与长度比较的下标。</param>
    /// <param name="InRangeWhenTrue">条件为真时下标在界内。</param>
    private sealed record Bounds(SemanticExpression Array, int Dimension, SemanticExpression Index, bool InRangeWhenTrue);

    /// <summary>
    /// <c>i &lt; len</c> / <c>i &gt;= len</c> / <c>len &lt;= i</c> / <c>len &gt; i</c>（两侧可带宽度转换）。常数下标 c 时 LLVM 把
    /// <c>c &gt;= len</c> 规范成 <c>len &lt; c + 1</c>（<c>(uint)materials.Length &lt; 2U</c> 管的是 <c>materials[1]</c>），取反后是
    /// <c>len &gt;= c + 1</c>，两侧对调同理。
    ///
    /// il2cpp 的检查是 <c>(uint32_t)index &gt;= (uint32_t)max_length</c>；编译器知道下标非负时会换成有符号比较。有符号的检查
    /// 放过负下标，但失败边抛的是 IndexOutOfRangeException、访问又紧跟在后：负下标走到访问，访问自己抛同一种异常，
    /// 检查只在下标越界时才抛，所以有无符号都等价于直接访问。
    /// </summary>
    private static Bounds? BoundsCompare(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, List<SemanticExpression>> definitions)
    {
        if (binary.Operator is not ("<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u"))
        {
            return null;
        }

        var lengthOnLeft = LengthOf(binary.Left, assignments, definitions);
        var lengthOnRight = LengthOf(binary.Right, assignments, definitions);
        var op = binary.Operator.TrimEnd('u');
        if (lengthOnRight is { } right && lengthOnLeft is null)
        {
            return op switch
            {
                "<" or ">=" => new Bounds(right.Array, right.Dimension, binary.Left, op == "<"),
                ">" or "<=" when PrecedingIndex(binary.Left) is { } index => new Bounds(right.Array, right.Dimension, index, op == "<="),
                _ => null
            };
        }

        if (lengthOnLeft is { } left && lengthOnRight is null)
        {
            return op switch
            {
                ">" or "<=" => new Bounds(left.Array, left.Dimension, binary.Right, op == ">"),
                "<" or ">=" when PrecedingIndex(binary.Right) is { } index => new Bounds(left.Array, left.Dimension, index, op == ">="),
                _ => null
            };
        }

        return null;
    }

    /// <summary>与长度比的常数 c + 1（c ≥ 0）所对应的下标 c。</summary>
    private static SemanticExpression? PrecedingIndex(SemanticExpression bound) =>
        SemanticConstants.TryInt64(bound, out var value) && value >= 1
            ? new SemanticExpression.Constant(value - 1, bound.Type, bound.Evidence)
            : null;

    /// <summary>
    /// 表达式是不是某个数组某一维的长度。局部沿拷贝链（<c>n = (int)m</c>、<c>m = n</c>，φ 拆出来的就是这样）求闭包，
    /// 闭包里每一次不是拷贝的赋值都必须是同一个稳定数组（只赋值一次的局部或从不被写的形参）的同一维长度——
    /// 循环里在回边处重读 <c>len = arr.Length</c> 的局部也算。
    /// </summary>
    private static (SemanticExpression Array, int Dimension)? LengthOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        IReadOnlyDictionary<int, List<SemanticExpression>> definitions)
    {
        var value = PeelWidth(expression, assignments);
        if (value is not SemanticExpression.Local local)
        {
            return DirectLength(value, assignments);
        }

        (SemanticExpression Array, int Dimension)? common = null;
        var visited = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(local.Id);
        while (pending.TryPop(out var id))
        {
            if (!visited.Add(id))
            {
                continue;
            }

            if (visited.Count > 16 || !definitions.TryGetValue(id, out var defined) || defined.Count == 0)
            {
                return null;
            }

            foreach (var definition in defined)
            {
                var peeled = PeelWidth(definition, assignments);
                if (peeled is SemanticExpression.Local copied)
                {
                    pending.Push(copied.Id);
                    continue;
                }

                if (DirectLength(peeled, assignments) is not { } candidate
                    || !IsStableArray(candidate.Array, definitions)
                    || common is { } seen && (seen.Dimension != candidate.Dimension || !SameValue(seen.Array, candidate.Array, assignments)))
                {
                    return null;
                }

                common = candidate;
            }
        }

        return common;
    }

    private static (SemanticExpression Array, int Dimension)? DirectLength(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        switch (value)
        {
            case SemanticExpression.Field { Key.Name: "Length", IsStatic: false, Receiver: { } receiver }
                when IsArrayValue(receiver, assignments) && !IsMultiDimensionalArray(receiver, assignments):
                return (receiver, -1);
            case SemanticExpression.Call { DisplayName: "get_Length", Receiver: { } receiver, Arguments.Length: 0 }
                when IsArrayValue(receiver, assignments) && !IsMultiDimensionalArray(receiver, assignments):
                return (receiver, -1);
            case SemanticExpression.Call { DisplayName: "GetLength", Receiver: { } receiver, Arguments: [var dimension] }
                when IsArrayValue(receiver, assignments) && SemanticConstants.TryInt64(dimension, out var k) && k is >= 0 and <= 1:
                return (receiver, (int)k);
            case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var receiver, var offset] }
                when SemanticConstants.TryInt64(offset, out var displacement)
                    && displacement == ManagedArrayType.LengthOffset
                    && IsArrayValue(receiver, assignments)
                    && !IsMultiDimensionalArray(receiver, assignments):
                return (receiver, -1);
            default:
                return null;
        }
    }

    /// <summary>数组值在两次读之间不会换：只赋值一次的局部、从不被写的形参，或它们的组合（单赋值局部的定义式）。</summary>
    private static bool IsStableArray(
        SemanticExpression array,
        IReadOnlyDictionary<int, List<SemanticExpression>> definitions) =>
        array switch
        {
            SemanticExpression.Local local => definitions.TryGetValue(local.Id, out var defined) && defined.Count == 1,
            SemanticExpression.Parameter => true,
            _ => false
        };

    private static bool Guards(
        Bounds bounds,
        SemanticExpression.ArrayElement element,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (!SameValue(element.Array, bounds.Array, assignments))
        {
            return false;
        }

        return bounds.Dimension switch
        {
            -1 => element.Second is null && SameIndex(element.Index, bounds.Index, assignments),
            0 => element.Second is not null && SameIndex(element.Index, bounds.Index, assignments),
            1 => element.Second is { } second && SameIndex(second, bounds.Index, assignments),
            _ => false
        };
    }

    private static bool SameIndex(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        SameValue(PeelWidth(left, assignments), PeelWidth(right, assignments), assignments);

    /// <summary>
    /// 两处求值得到同一个值：同一局部 / 形参 / 常量，或接收者相同的同一字段读。字段读在两次之间没有效果
    /// （调用方保证访问是检查之后的第一个效果），所以同一个字段读到的是同一个值。
    /// </summary>
    private static bool SameValue(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        if (left is SemanticExpression.Local leftLocal && right is SemanticExpression.Local rightLocal && leftLocal.Id == rightLocal.Id)
        {
            return true;
        }

        left = Resolve(left, assignments);
        right = Resolve(right, assignments);
        return (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Constant a, SemanticExpression.Constant b) =>
                SemanticConstants.TryInt64(a, out var x) && SemanticConstants.TryInt64(b, out var y) && x == y,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key == b.Key && a.IsStatic == b.IsStatic
                && (a.Receiver is null && b.Receiver is null
                    || a.Receiver is { } ra && b.Receiver is { } rb && SameValue(ra, rb, assignments)),
            (SemanticExpression.Unary a, SemanticExpression.Unary b) =>
                a.Operator == b.Operator && SameValue(a.Operand, b.Operand, assignments),
            (SemanticExpression.Binary a, SemanticExpression.Binary b) =>
                a.Operator == b.Operator && SameValue(a.Left, b.Left, assignments) && SameValue(a.Right, b.Right, assignments),
            _ => false
        };
    }

    /// <summary>成员访问在哪个值上解引用（实例字段读、实例调用的接收者、数组元素 / 长度的数组）。</summary>
    private static SemanticExpression? DereferencedBy(SemanticExpression access) =>
        access switch
        {
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => receiver,
            SemanticExpression.Call { Receiver: { } receiver } => receiver,
            SemanticExpression.ArrayElement element => element.Array,
            _ => null
        };

    /// <summary>越界检查所保护的数组（找的是它的元素访问）。</summary>
    private sealed record Guarded(SemanticExpression Array, IReadOnlyDictionary<int, SemanticExpression> Assignments);

    /// <summary>
    /// 从 <paramref name="start"/> 起按求值顺序找第一个可能抛出或有副作用的求值。纯语句（写局部的纯表达式）跳过，
    /// 单后继的跳转跟过去；碰到条件分支只看条件本身。找不到可认的就返回一个不是访问的哨兵（调用方据此不折）。
    ///
    /// 给了 <paramref name="guarded"/>（越界检查）时找的是那颗数组的元素访问：字段读、别的数组的元素读没有副作用，codegen 与
    /// LLVM 常把它们挪到检查之后（<c>a[i] = item.color</c> 在二进制里先检查、后读 color；数组路径 <c>p.table</c> 检查里也已经读过），
    /// 这些都不算效果；调用、写、除法照旧是。
    /// </summary>
    private static SemanticExpression? FirstEffect(int start, IReadOnlyDictionary<int, SemanticBlock> blocks, Guarded? guarded = null)
    {
        var current = start;
        for (var hop = 0; hop < 4 && blocks.TryGetValue(current, out var block); hop++)
        {
            var next = (int?)null;
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Branch jump:
                        next = jump.TargetBlock;
                        break;
                    case SemanticStatement.ConditionalBranch conditional:
                        return FirstEffectIn(conditional.Condition, guarded);
                    case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }:
                        if (FirstEffectIn(value, guarded) is { } inValue)
                        {
                            return inValue;
                        }

                        continue;
                    case SemanticStatement.Assign { Target: SemanticExpression.ArrayElement element, Value: var stored }:
                        // `a[i] = v`：先求 a、i、v，存的时候才做越界检查。
                        return FirstEffectIn(element.Array, guarded) ?? FirstEffectIn(element.Index, guarded)
                            ?? (element.Second is { } second ? FirstEffectIn(second, guarded) : null)
                            ?? FirstEffectIn(stored, guarded) ?? element;
                    case SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field, Value: var stored }:
                        return FirstEffectIn(receiver, guarded) ?? FirstEffectIn(stored, guarded) ?? field;
                    case SemanticStatement.Expression { Value: var value }:
                        if (FirstEffectIn(value, guarded) is { } inExpression)
                        {
                            return inExpression;
                        }

                        continue;
                    case SemanticStatement.Return { Value: { } value }:
                        return FirstEffectIn(value, guarded);
                    default:
                        return null;
                }

                break;
            }

            if (next is not { } target)
            {
                return null;
            }

            current = target;
        }

        return null;
    }

    private static SemanticExpression? FirstEffectIn(SemanticExpression? expression, Guarded? guarded) =>
        guarded is null
            ? FirstEffectIn(expression)
            : expression switch
            {
                null or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => null,
                SemanticExpression.Unary unary => FirstEffectIn(unary.Operand, guarded),
                SemanticExpression.Binary binary => FirstEffectIn(binary.Left, guarded) ?? FirstEffectIn(binary.Right, guarded)
                    ?? (binary.Operator is "/" or "%" ? binary : null),
                SemanticExpression.Field field => FirstEffectIn(field.Receiver, guarded),
                SemanticExpression.ArrayElement element => FirstEffectIn(element.Array, guarded) ?? FirstEffectIn(element.Index, guarded)
                    ?? (element.Second is { } second ? FirstEffectIn(second, guarded) : null)
                    ?? (SameValue(element.Array, guarded.Array, guarded.Assignments) ? element : null),
                SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Receiver: var receiver } =>
                    FirstEffectIn(receiver, guarded),
                SemanticExpression.Call call => FirstEffectIn(call.Receiver, guarded)
                    ?? call.Arguments.Select(item => FirstEffectIn(item, guarded)).FirstOrDefault(item => item is not null)
                    ?? call,
                _ => expression
            };

    /// <summary>表达式里按 C# 求值顺序第一个可能抛出或有副作用的子表达式；整棵都纯时返回 null。</summary>
    private static SemanticExpression? FirstEffectIn(SemanticExpression? expression) =>
        expression switch
        {
            null or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => null,
            SemanticExpression.Unary unary => FirstEffectIn(unary.Operand),
            SemanticExpression.Binary binary => FirstEffectIn(binary.Left) ?? FirstEffectIn(binary.Right)
                ?? (binary.Operator is "/" or "%" ? binary : null),
            SemanticExpression.Field { IsStatic: true } => null,
            // this 不会是 null；别的接收者上的字段读可能抛 NullReferenceException，本身就是一个效果。
            SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: -1 } } => null,
            SemanticExpression.Field field => FirstEffectIn(field.Receiver) ?? field,
            SemanticExpression.ArrayElement element => FirstEffectIn(element.Array) ?? FirstEffectIn(element.Index)
                ?? (element.Second is { } second ? FirstEffectIn(second) : null) ?? element,
            SemanticExpression.Call call => FirstEffectIn(call.Receiver)
                ?? call.Arguments.Select(FirstEffectIn).FirstOrDefault(item => item is not null)
                ?? call,
            _ => expression
        };

    private static Dictionary<int, List<SemanticExpression>> LocalDefinitions(SemanticMethod method)
    {
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                if (!definitions.TryGetValue(local.Id, out var list))
                {
                    definitions[local.Id] = list = [];
                }

                list.Add(value);
            }
        }

        return definitions;
    }
}
