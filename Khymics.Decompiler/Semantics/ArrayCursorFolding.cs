using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ArrayCursorFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把指针递增的数组遍历折回下标访问。
///
/// 源码里的 <c>for (i = 0; i &lt; a.Length; i++) use(a[i].f)</c>，clang 不会每轮重算地址，而是
/// 把 <c>&amp;a[0].f</c> 提到循环外、每轮加一个元素宽：
///
/// <code>
///   p = ptr.add(36, a)                  // 32 是数组头，4 是 f 在元素里的偏移
///   …  load.compound(p, -4) …
///   i = 1 + i ; p = 8 + p               // 下标与游标同步递增
/// </code>
///
/// 这个 <c>p</c> 到了 C# 里没法写：它是个裸地址，而 <c>a</c> 自己是数组，发射出来就是
/// <c>a + 36</c> 这种编译不过的加法。按「元素内偏移 = (基址常量 - 数组头) + 访存位移」把每处
/// 访存换成 <c>a[i].字段</c>，游标的初始化和步进就都不必留了。
///
/// 判据全部来自布局事实：数组头是 64 位 ABI 定死的
/// <see cref="ManagedArrayType.VectorOffset"/>，元素宽来自
/// <see cref="IInstanceFieldLookup.UnboxedInstanceSize"/>，字段名来自偏移查表。游标步进必须
/// 正好等于元素宽——对不上就不是逐元素走。下标取「与游标同块、步长为 1 的那个递增局部」，
/// 数组下标只会一格一格走；有多个就宁可不折。
///
/// 宽访存（<c>ldr q</c> 一条读 16 字节）一次覆盖元素里连着的几个字段，取哪一个由
/// <c>load.compound_part</c> 的序号决定；那是相对打头字段再偏几个<em>字段</em>，不是几个字节，
/// 与 <see cref="IInstanceFieldLookup.FindAdjacentInstanceField"/> 的定义一致。
/// </summary>
public static class ArrayCursorFolding
{
    public static ArrayCursorFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (fields is null)
        {
            return new ArrayCursorFoldingResult(method, 0);
        }

        var folded = 0;
        var current = FoldElementAddressSelect(method, fields);
        current = FoldElementPointerPhi(current, fields, ref folded);
        foreach (var candidate in Candidates(current, fields))
        {
            if (Fold(current, candidate, fields) is { } next)
            {
                current = next;
                folded++;
            }
            else if (FoldPackedRegister(current, candidate, fields) is { } packed)
            {
                current = packed;
                folded++;
            }
        }

        return new ArrayCursorFoldingResult(current, folded);
    }

    /// <summary>
    /// <c>csel</c> 两条元素地址：<c>p = cond ? arr + 32 : arr + 40</c>，再
    /// <c>ldr</c> 那个地址。引用元素的槽里就是引用本身，所以这是
    /// <c>cond ? arr[0] : arr[1]</c>。头长和步长来自 64 位数组布局，不写死脚本。
    /// </summary>
    private static SemanticMethod FoldElementAddressSelect(
        SemanticMethod method,
        IInstanceFieldLookup fields)
    {
        var definitions = new Dictionary<int, List<(int Block, SemanticExpression Value)>>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign)
                {
                    continue;
                }

                if (!definitions.TryGetValue(local.Id, out var values))
                {
                    values = [];
                    definitions[local.Id] = values;
                }

                values.Add((block.Id, assign.Value));
            }
        }

        var plans = new List<AddressSelect>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        foreach (var (id, values) in definitions)
        {
            if (values.Count != 2
                || !TryElementAddress(values[0].Value, fields, out var leftArray, out var leftIndex, out var element)
                || !TryElementAddress(values[1].Value, fields, out var rightArray, out var rightIndex, out _)
                || !SameArray(leftArray, rightArray)
                || leftIndex == rightIndex
                || !element.TypeIsReference())
            {
                continue;
            }

            if (MatchingBranch(method, blocks, values[0].Block, values[1].Block) is not { } branch)
            {
                continue;
            }

            plans.Add(new AddressSelect(
                id,
                leftArray,
                branch.Condition,
                branch.TrueBlock == values[0].Block ? leftIndex : rightIndex,
                branch.TrueBlock == values[0].Block ? rightIndex : leftIndex,
                element,
                branch.BlockId,
                values[0].Block,
                values[1].Block,
                branch.Join));
        }

        if (plans.Count == 0)
        {
            return method;
        }

        var selected = plans.ToDictionary(plan => plan.Local);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign
                    && selected.ContainsKey(local.Id)
                    && (block.Id == selected[local.Id].TrueDef || block.Id == selected[local.Id].FalseDef))
                {
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch branch
                    && TryPlanForBranch(selected, block.Id, out var plan)
                    && plan.Join is { } join)
                {
                    statements.Add(new SemanticStatement.Branch(join, branch.Evidence));
                    changed = true;
                    continue;
                }

                var next = RewriteAddressLoad(statement, selected);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 汇合局部 <c>p: ref T[]</c> 在各前驱臂上分别收到数组基址（<c>arr</c>）或按元素步长移位的元素地址
    /// （<c>arr + idx * stride</c>），且所有读取都形如 <c>p[k]</c>（例如 clang 把 <c>points[0].M()</c> 与
    /// <c>points[i].M()</c> 尾合并成先选元素指针再调 <c>p[0].M()</c>）。
    /// 将元素偏移拆到独立的整数下标局部 <c>index</c>：<c>p</c> 保持纯粹的数组引用（<c>p = arr; index = 0 / idx</c>），
    /// 每处 <c>p[k]</c> 还原为 <c>p[index]</c> / <c>p[index + k]</c>，彻底消除 <c>(long)ToPointer(arr) + idx * stride</c>。
    /// </summary>
    private static SemanticMethod FoldElementPointerPhi(
        SemanticMethod method,
        IInstanceFieldLookup fields,
        ref int folded)
    {
        var definitions = new Dictionary<int, List<(SemanticStatement.Assign Assign, SemanticExpression.Local Target)>>();
        var maxLocalId = 0;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                if (local.Id > maxLocalId)
                {
                    maxLocalId = local.Id;
                }
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                if (!definitions.TryGetValue(target.Id, out var list))
                {
                    list = [];
                    definitions[target.Id] = list;
                }

                list.Add((assign, target));
            }
        }

        var plans = new Dictionary<int, (SemanticExpression.Local IndexLocal, Dictionary<SemanticStatement.Assign, (SemanticExpression Array, SemanticExpression Index)> Splits)>();
        foreach (var (id, defs) in definitions)
        {
            if (defs.Count < 2)
            {
                continue;
            }

            var targetType = defs[0].Target.Type;
            if (ManagedArrayType.RankOf(targetType) != 1
                || !ManagedArrayType.TryElement(targetType, out var elementType)
                || ElementStride(elementType, fields) is not { } stride
                || stride <= 0)
            {
                continue;
            }

            var splits = new Dictionary<SemanticStatement.Assign, (SemanticExpression Array, SemanticExpression Index)>(ReferenceEqualityComparer.Instance);
            var hasScaled = false;
            var valid = true;
            foreach (var (assign, _) in defs)
            {
                // 不处理自递增循环游标（p = p + stride 交给 Fold 处理）。
                if (SemanticExpressionWalk.All(assign.Value).Any(expr => expr is SemanticExpression.Local local && local.Id == id))
                {
                    valid = false;
                    break;
                }

                if (UnwrapScaledArrayBase(assign.Value, stride) is var (scaledArray, scaledIndex)
                    && ManagedArrayType.RankOf(scaledArray.Type) == 1
                    && ManagedArrayType.TryElement(scaledArray.Type, out var scaledElem)
                    && ElementStride(scaledElem, fields) == stride)
                {
                    splits[assign] = (scaledArray, scaledIndex);
                    hasScaled = true;
                }
                else if (ManagedArrayType.RankOf(assign.Value.Type) == 1
                    && ManagedArrayType.TryElement(assign.Value.Type, out var plainElem)
                    && ElementStride(plainElem, fields) == stride)
                {
                    splits[assign] = (assign.Value, IntConstant(0, assign.Evidence));
                }
                else
                {
                    valid = false;
                    break;
                }
            }

            if (!valid || !hasScaled || !OnlyUsedAsOneDimArrayBase(method, id))
            {
                continue;
            }

            var indexLocal = new SemanticExpression.Local(
                ++maxLocalId,
                "index",
                Int32(defs[0].Target.Evidence),
                defs[0].Target.Evidence);
            plans[id] = (indexLocal, splits);
        }

        if (plans.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && plans.TryGetValue(target.Id, out var plan)
                    && plan.Splits.TryGetValue(assign, out var split))
                {
                    var mappedArray = RewritePointerPhiReads(split.Array, plans);
                    var mappedIndex = RewritePointerPhiReads(split.Index, plans);
                    statements.Add(assign with { Value = mappedArray });
                    statements.Add(new SemanticStatement.Assign(plan.IndexLocal, mappedIndex, assign.Evidence));
                    changed = true;
                    continue;
                }

                var next = SemanticExpressionMap.Map(statement, expr => RewritePointerPhiNode(expr, plans));
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (rewritten.Count == 0)
        {
            return method;
        }

        folded += plans.Count;
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool OnlyUsedAsOneDimArrayBase(SemanticMethod method, int localId)
    {
        var seenRead = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic store && Mentions(store, localId))
            {
                return false;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && ReferenceEquals(root, target)
                    && target.Id == localId)
                {
                    continue;
                }

                if (!CheckPointerPhiUses(root, localId, ref seenRead))
                {
                    return false;
                }
            }
        }

        return seenRead;
    }

    private static bool CheckPointerPhiUses(SemanticExpression expression, int localId, ref bool seenRead)
    {
        if (expression is SemanticExpression.Local local && local.Id == localId)
        {
            return false;
        }

        if (expression is SemanticExpression.ArrayElement { Array: SemanticExpression.Local baseLocal, Second: null } element
            && baseLocal.Id == localId)
        {
            seenRead = true;
            return CheckPointerPhiUses(element.Index, localId, ref seenRead);
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            if (!CheckPointerPhiUses(child, localId, ref seenRead))
            {
                return false;
            }
        }

        return true;
    }

    private static SemanticExpression RewritePointerPhiReads(
        SemanticExpression expression,
        Dictionary<int, (SemanticExpression.Local IndexLocal, Dictionary<SemanticStatement.Assign, (SemanticExpression Array, SemanticExpression Index)> Splits)> plans) =>
        SemanticExpressionMap.Map(expression, node => RewritePointerPhiNode(node, plans));

    private static SemanticExpression RewritePointerPhiNode(
        SemanticExpression expression,
        Dictionary<int, (SemanticExpression.Local IndexLocal, Dictionary<SemanticStatement.Assign, (SemanticExpression Array, SemanticExpression Index)> Splits)> plans)
    {
        if (expression is SemanticExpression.ArrayElement { Array: SemanticExpression.Local baseLocal, Second: null } element
            && plans.TryGetValue(baseLocal.Id, out var plan))
        {
            var shifted = SemanticConstants.TryInt64(element.Index, out var constant) && constant == 0
                ? (SemanticExpression)plan.IndexLocal
                : new SemanticExpression.Binary(
                    "+",
                    plan.IndexLocal,
                    element.Index,
                    element.Index.Type,
                    element.Evidence);
            return element with { Index = shifted };
        }

        return expression;
    }

    private readonly record struct AddressSelect(
        int Local,
        SemanticExpression Array,
        SemanticExpression Condition,
        int TrueIndex,
        int FalseIndex,
        TypeConstraint Element,
        int BranchBlock,
        int TrueDef,
        int FalseDef,
        int? Join);

    private static bool TryPlanForBranch(
        IReadOnlyDictionary<int, AddressSelect> selected,
        int blockId,
        out AddressSelect plan)
    {
        foreach (var item in selected.Values)
        {
            if (item.BranchBlock == blockId)
            {
                plan = item;
                return true;
            }
        }

        plan = default;
        return false;
    }

    private static SemanticStatement RewriteAddressLoad(
        SemanticStatement statement,
        IReadOnlyDictionary<int, AddressSelect> selected) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteAddressLoad(assign.Value, selected)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteAddressLoad(expression.Value, selected)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = RewriteAddressLoad(value, selected) },
            _ => statement
        };

    private static SemanticExpression RewriteAddressLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, AddressSelect> selected)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [SemanticExpression.Local local, ..] arguments
            } load
            && (arguments.Length == 1
                || arguments.Length == 2 && arguments[1] is SemanticExpression.Constant { Value: 0 or 0L })
            && selected.TryGetValue(local.Id, out var plan))
        {
            return new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [
                    plan.Condition,
                    ElementAt(plan.Array, plan.TrueIndex, plan.Element, load.Evidence),
                    ElementAt(plan.Array, plan.FalseIndex, plan.Element, load.Evidence)
                ],
                plan.Element,
                load.Evidence);
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteAddressLoad(receiver, selected)
                    : null,
                Arguments = RewriteMany(call.Arguments, selected)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteMany(intrinsic.Arguments, selected)
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteAddressLoad(binary.Left, selected),
                Right = RewriteAddressLoad(binary.Right, selected)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteAddressLoad(unary.Operand, selected)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticExpression> RewriteMany(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, AddressSelect> selected)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteAddressLoad(builder[index], selected);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression ElementAt(
        SemanticExpression array,
        int index,
        TypeConstraint element,
        EvidenceSet evidence) =>
        new SemanticExpression.ArrayElement(
            array,
            new SemanticExpression.Constant(
                (long)index,
                new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                evidence),
            element,
            evidence);

    private static bool TryElementAddress(
        SemanticExpression value,
        IInstanceFieldLookup fields,
        out SemanticExpression array,
        out int index,
        out TypeConstraint element)
    {
        array = null!;
        index = 0;
        element = new TypeConstraint.Unknown(value.Evidence);
        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments: [var left, var right]
            })
        {
            return false;
        }

        SemanticExpression? basis = null;
        long offset = 0;
        if (ManagedArrayType.RankOf(right.Type) == 1
            && SemanticConstants.TryInt64(left, out offset))
        {
            basis = right;
        }
        else if (ManagedArrayType.RankOf(left.Type) == 1
            && SemanticConstants.TryInt64(right, out offset))
        {
            basis = left;
        }

        if (basis is null
            || !ManagedArrayType.TryElement(basis.Type, out element)
            || !ArrayAddressing.TryElementStride(element, fields, null, out var stride)
            || stride <= 0
            || offset < ManagedArrayType.VectorOffset)
        {
            return false;
        }

        var delta = offset - ManagedArrayType.VectorOffset;
        if (delta % stride != 0)
        {
            return false;
        }

        var resolved = delta / stride;
        if (resolved is < 0 or > 64)
        {
            return false;
        }

        array = basis;
        index = (int)resolved;
        return true;
    }

    private static bool TypeIsReference(this TypeConstraint type) =>
        type is TypeConstraint.ManagedReference;

    private static bool SameArray(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) => first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            _ => false
        };

    private readonly record struct BranchChoice(
        int BlockId,
        SemanticExpression Condition,
        int TrueBlock,
        int FalseBlock,
        int? Join);

    private static BranchChoice? MatchingBranch(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int leftDef,
        int rightDef)
    {
        BranchChoice? found = null;
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            var trueHit = Hits(blocks, branch.TrueBlock, leftDef, rightDef);
            var falseHit = Hits(blocks, branch.FalseBlock, leftDef, rightDef);
            if (trueHit is null || falseHit is null || trueHit == falseHit)
            {
                continue;
            }

            var join = JoinOf(blocks, leftDef, rightDef);
            if (found is not null)
            {
                return null;
            }

            found = new BranchChoice(block.Id, branch.Condition, trueHit.Value, falseHit.Value, join);
        }

        return found;
    }

    private static int? Hits(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int start,
        int leftDef,
        int rightDef)
    {
        var current = start;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current == leftDef || current == rightDef)
            {
                return current;
            }

            if (!blocks.TryGetValue(current, out var block)
                || block.Statements.Length != 1
                || block.Statements[0] is not SemanticStatement.Branch branch)
            {
                return null;
            }

            current = branch.TargetBlock;
        }

        return null;
    }

    private static int? JoinOf(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int leftDef,
        int rightDef)
    {
        int? left = OnlyGoto(blocks, leftDef);
        int? right = OnlyGoto(blocks, rightDef);
        return left is { } target && target == right ? target : null;
    }

    private static int? OnlyGoto(IReadOnlyDictionary<int, SemanticBlock> blocks, int id)
    {
        if (!blocks.TryGetValue(id, out var block))
        {
            return null;
        }

        SemanticStatement.Branch? branch = null;
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign)
            {
                continue;
            }

            if (statement is SemanticStatement.Branch next && branch is null)
            {
                branch = next;
                continue;
            }

            return null;
        }

        return branch?.TargetBlock;
    }

    /// <summary>
    /// 游标：<c>p = ptr.add(常量, 数组)</c>，常量落在元素区之内。落在头里说明读的是
    /// <c>max_length</c> 那一档，那不是遍历。
    /// </summary>
    private static IEnumerable<Cursor> Candidates(
        SemanticMethod method,
        IInstanceFieldLookup fields)
    {
        var definitions = SemanticDefinitions.Collect(method);
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    } assign
                    || CursorOperands(assign.Value) is not var (first, second))
                {
                    continue;
                }

                if (Base(first, second) is not var (array, offset)
                    || !ManagedArrayType.TryElement(array.Type, out var elementType)
                    || ElementStride(elementType, fields) is not { } stride
                    || stride <= 0
                    || offset < ManagedArrayType.VectorOffset - stride)
                {
                    continue;
                }

                if (ManagedArrayType.KeyOf(elementType) is not { } element)
                {
                    continue;
                }

                // 游标基址本身可能是提前按起始下标移位后的数组指针：`x11 = ptr.add(arr, start << k); p = ptr.add(44, x11)`
                // （clang 给 `for (int i = start; i < arr.Length; i++) arr[i] = ...` 外提的起始元素指针）。
                // 只要移位步长严格等于元素体积，就解开回真正的数组并记下起始下标 `start`。
                SemanticExpression? startIndex = null;
                if (array is SemanticExpression.Local baseLocal
                    && definitions.TryGetValue(baseLocal.Id, out var baseDef)
                    && UnwrapScaledArrayBase(baseDef, stride) is var (realArray, scaledStart)
                    && ManagedArrayType.RankOf(realArray.Type) == 1
                    && ManagedArrayType.TryElement(realArray.Type, out var realElementType)
                    && ElementStride(realElementType, fields) == stride)
                {
                    array = realArray;
                    startIndex = scaledStart;
                }

                // TryElement 只看名字，值类型元素也给成引用；按 metadata 修正，
                // 后面「整颗元素写」才能对上 val 类型的局部。
                if (elementType is TypeConstraint.ManagedReference reference
                    && fields.IsValueType(element) == true)
                {
                    elementType = new TypeConstraint.ManagedValue(element, reference.Evidence);
                }

                yield return new Cursor(
                    target.Id,
                    array,
                    element,
                    elementType,
                    offset,
                    stride)
                {
                    StartIndex = startIndex
                };
            }
        }
    }

    private static (SemanticExpression Array, SemanticExpression StartIndex)? UnwrapScaledArrayBase(
        SemanticExpression definition,
        int stride)
    {
        if (CursorOperands(definition) is not var (first, second))
        {
            return null;
        }

        var (array, offset) = ManagedArrayType.RankOf(first.Type) == 1
            ? (first, second)
            : ManagedArrayType.RankOf(second.Type) == 1
                ? (second, first)
                : (null, null);
        if (array is null || offset is null)
        {
            return null;
        }

        SemanticExpression? index = offset switch
        {
            SemanticExpression.Binary { Operator: "<<" } shift
                when SemanticConstants.TryInt64(shift.Right, out var bits)
                    && bits is >= 0 and < 32
                    && (1L << (int)bits) == stride => shift.Left,
            SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Right, out var factor) && factor == stride => product.Left,
            SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Left, out var factor) && factor == stride => product.Right,
            _ when stride == 1 && offset.Type is TypeConstraint.Integer => offset,
            _ => null
        };
        return index is not null ? (array, index) : null;
    }

    /// <summary>
    /// 游标初始化的两个操作数：<c>ptr.add(a, b)</c>，或数组类型晚于 lowering 才定下来时
    /// 留下的裸 <c>a + b</c>。
    /// </summary>
    private static (SemanticExpression First, SemanticExpression Second)? CursorOperands(
        SemanticExpression value) =>
        value switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments: [var first, var second]
            } => (first, second),
            SemanticExpression.Binary { Operator: "+" } add => (add.Left, add.Right),
            _ => null
        };

    /// <summary>
    /// 元素宽：值类型按实例布局；引用元素是一枚指针，与 Unity 版本无关。
    /// 基元值类型没有字段表，按位宽算。<see cref="ManagedArrayType.TryElement"/> 只看名字，
    /// 非基元元素一律给 ManagedReference，是不是值类型要问 metadata。
    /// </summary>
    private static int? ElementStride(TypeConstraint elementType, IInstanceFieldLookup fields)
    {
        switch (elementType)
        {
            case TypeConstraint.Integer integer:
                return Math.Max(1, integer.Width / 8);
            case TypeConstraint.Float real:
                return Math.Max(1, real.Width / 8);
            // 引用数组的元素是一枚指针。metadata 没标成值类型时也按 8 字节走
            // （64 位 il2cpp，2020–6000）。已经确认是值类型的仍按未装箱体积。
            case TypeConstraint.ManagedReference reference
                when ManagedArrayType.KeyOf(reference) is { } referenceKey
                    && fields.IsValueType(referenceKey) == true:
                return fields.UnboxedInstanceSize(referenceKey);
            case TypeConstraint.ManagedReference:
                return 8;
        }

        if (ManagedArrayType.KeyOf(elementType) is not { } element)
        {
            return null;
        }

        return fields.IsValueType(element) switch
        {
            false => 8,
            true => fields.UnboxedInstanceSize(element),
            null => fields.UnboxedInstanceSize(element)
        };
    }

    /// <summary>
    /// <c>ptr.add</c> 的两格不分先后，数组在哪一格都行；另一格必须是常量。
    /// </summary>
    private static (SemanticExpression Array, long Offset)? Base(
        SemanticExpression first,
        SemanticExpression second)
    {
        if (ManagedArrayType.RankOf(second.Type) == 1
            && first is SemanticExpression.Constant { Value: { } left }
            && TryLong(left, out var fromLeft))
        {
            return (second, fromLeft);
        }

        return ManagedArrayType.RankOf(first.Type) == 1
            && second is SemanticExpression.Constant { Value: { } right }
            && TryLong(right, out var fromRight)
                ? (first, fromRight)
                : null;
    }

    private sealed record Cursor(
        int Id,
        SemanticExpression Array,
        TypeKey Element,
        TypeConstraint ElementType,
        long BaseOffset,
        int Stride)
    {
        /// <summary>由游标加减常数派生出来、只赋值一次的地址局部 → 相对游标的位移（见 <see cref="Aliases"/>）。</summary>
        public ImmutableDictionary<int, long> Aliases { get; init; } = ImmutableDictionary<int, long>.Empty;

        /// <summary>折叠时游标所在元素的下标（含起点）；嵌在式子里的读按它换成元素字段。</summary>
        public SemanticExpression? Index { get; init; }

        /// <summary>游标基址按 <c>arr + start * stride</c> 起步时的动态起始下标 <c>start</c>。</summary>
        public SemanticExpression? StartIndex { get; init; }
    }

    /// <summary>
    /// 一次宽访存读到的那一段元素，以及它打头的字段。
    /// </summary>
    private sealed record WideRead(InstanceFieldBinding Head, SemanticExpression Index, long Offset = -1, int Width = 0);

    private static SemanticMethod? Fold(
        SemanticMethod method,
        Cursor cursor,
        IInstanceFieldLookup fields)
    {
        // 访存早被别的趟换成了下标访问时，游标只剩自己的初始化和步进，是死代码。
        if (DropUnreadCursor(method, cursor) is { } unread)
        {
            return unread;
        }

        // 游标可以不从元素 0 起步：`p = arr + 40` 是 a[1]。下标和游标一起起步，游标在起点元素时下标是它的初值，
        // 读到的是 下标 + (起点 − 初值) 号元素。进循环时下标被赋成一个不是常量的值，就算不出这个差：trench LeanAudioStream.OnAudioRead 的
        // `p = &data[0]` 每轮 +4，同块里唯一 +1 的是从 `this.position` 起步的 position，按 0 算就把 data[count] 写成了 data[position]。
        if (Index(method, cursor) is not { } rawIndex
            || EntersWithUnknownValue(method, rawIndex, cursor))
        {
            return null;
        }

        var index = WithOrigin(rawIndex, cursor, InitialValue(method, rawIndex), StartsAtCursorStart(method, rawIndex, cursor));
        cursor = cursor with { Aliases = Aliases(method, cursor), Index = index };
        var stepTemps = DedicatedStepTemps(method, cursor);

        // 先认宽访存：它们的结果要在别处换成具体字段，得先收齐。
        var reads = new Dictionary<int, WideRead>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound" or "load.unknown"
                    } load
                }
                && Within(load.Arguments, cursor) is { } at
                && fields.FindInstanceField(cursor.Element, at.Field) is { } head)
            {
                reads[target.Id] = new WideRead(head, Shifted(index, at.Shift), at.Field, load.AccessWidth);
            }
        }

        var hasStores = method.Blocks
            .SelectMany(block => block.Statements)
            .Any(statement => TryElementStore(statement, cursor, index, fields) is not null);
        if (reads.Count == 0 && !hasStores)
        {
            return null;
        }

        var ordered = method.Blocks.ToDictionary(block => block.Id, block => SinkIndexStep(block.Statements, cursor, index, reads));
        if (!ReadsKeepTheirIndex(ordered, rawIndex, reads))
        {
            return null;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var failed = false;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in ordered[block.Id])
            {
                // 游标的初始化、步进，以及宽访存本身都不必留：使用点全换成字段访问了。
                if (IsCursorDefinition(statement, cursor)
                    || IsWideRead(statement, reads)
                    || IsDedicatedStepTemp(statement, stepTemps))
                {
                    changed = true;
                    continue;
                }

                if (TryElementStore(statement, cursor, index, fields) is { } elementStore)
                {
                    changed = true;
                    statements.Add(Substitute(elementStore, cursor, reads, fields, ref failed));
                    continue;
                }

                var next = Substitute(statement, cursor, reads, fields, ref failed);
                if (failed)
                {
                    return null;
                }

                if (!ReferenceEquals(next, statement))
                {
                    changed = true;
                }

                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        // 换完之后游标和宽读都不该再有人提；提了就说明有认不出的用法，删掉定义会让它们变成
        // 未定义的局部，比留着原样更糟。
        var live = rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        return Mentions(live, cursor.Id)
            || cursor.Aliases.Keys.Any(id => Mentions(live, id))
            || reads.Keys.Any(id => Mentions(live, id))
            ? null
            : live;
    }

    /// <summary>
    /// 下标：和游标步进挨着的、步长为 1 的那个递增局部。数组下标只会一格一格走，
    /// 游标一次跨一个元素宽。长度重载有时被拆到下一块直通边，所以也看推进块的
    /// 无条件后继。出现两个不同的 +1 就认不准，整段不折。
    /// </summary>
    private static SemanticExpression? Index(SemanticMethod method, Cursor cursor)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var byId = method.Blocks.ToDictionary(block => block.Id);
        SemanticExpression? found = null;
        var seen = new HashSet<int>();
        var pending = new Queue<int>();
        foreach (var block in method.Blocks)
        {
            if (BlockAdvancesCursor(block, cursor, definitions))
            {
                pending.Enqueue(block.Id);
            }
        }

        while (pending.Count > 0 && seen.Count < 8)
        {
            var id = pending.Dequeue();
            if (!seen.Add(id) || !byId.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target
                    }
                    || target.Id == cursor.Id
                    || (IsStep(statement, target.Id, 1, definitions) ? target : CarriedStep(method, statement)) is not { } stepped)
                {
                    continue;
                }

                if (found is not null && found is SemanticExpression.Local previous && previous.Id != stepped.Id)
                {
                    return null;
                }

                found = stepped;
            }

            if (UnconditionalTarget(block) is { } next)
            {
                pending.Enqueue(next);
            }
        }

        return found ?? CopiedBackIndex(method, cursor, definitions);
    }

    /// <summary>
    /// 推进游标的那一块以条件回跳收尾时（TrackTerrainLine.UpdateMesh：循环头先算 `t = 1 + q`，游标步进在循环尾），下标的推进
    /// 落在回边的 φ 边块里：代换之后是 `q = 1 + q`（或 `q = t`）。φ 边块只有局部的纯赋值和一条跳转，下标在这里和游标一起推进。
    /// 只认唯一的一个。
    /// </summary>
    private static SemanticExpression? CopiedBackIndex(
        SemanticMethod method,
        Cursor cursor,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var byId = method.Blocks.ToDictionary(block => block.Id);
        SemanticExpression.Local? found = null;
        foreach (var advancing in method.Blocks.Where(block => BlockAdvancesCursor(block, cursor, definitions)))
        {
            foreach (var id in SemanticReachability.StatementSuccessors(advancing).Distinct())
            {
                if (!byId.TryGetValue(id, out var edge) || !IsPhiEdge(edge))
                {
                    continue;
                }

                foreach (var statement in edge.Statements)
                {
                    if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target }
                        || target.Id == cursor.Id
                        || (IsStep(statement, target.Id, 1, definitions) ? target : CarriedStep(method, statement)) is not { } stepped)
                    {
                        continue;
                    }

                    if (found is not null && found.Id != stepped.Id)
                    {
                        return null;
                    }

                    found = stepped;
                }
            }
        }

        return found;
    }

    /// <summary>φ 边块：只有给局部的纯赋值（没有调用、构造、访存），最后一条是跳转。</summary>
    private static bool IsPhiEdge(SemanticBlock block) =>
        block.Statements.Length > 0
        && block.Statements[^1] is SemanticStatement.Branch
        && block.Statements.SkipLast(1).All(statement =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
            && !SemanticExpressionWalk.All(assign.Value).Any(expression => expression is SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.RuntimeIntrinsic));

    /// <summary>
    /// 下标的新旧值同时活着时（<c>for (p = n - 1, q = 0; q &lt; n; p = q++)</c>：旧值还要抄给 p），步进不是自增，
    /// 而是 <c>t = 1 + q</c>、回边上再 <c>q = t</c>（SSA 出来的 φ 抄写）。这一圈里的访存看到的下标是 q，不是 t。
    /// q 只许有常量初值和这句抄回，t 只有这一次定义；否则不算。
    /// </summary>
    private static SemanticExpression.Local? CarriedStep(SemanticMethod method, SemanticStatement statement)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local next,
                Value: SemanticExpression.Binary { Operator: "+" } add
            }
            || (add.Left, add.Right) switch
            {
                (SemanticExpression.Local left, var right) when SemanticConstants.TryInt64(right, out var one) && one == 1 => left,
                (var left, SemanticExpression.Local right) when SemanticConstants.TryInt64(left, out var one) && one == 1 => right,
                _ => null
            } is not { } current
            || current.Id == next.Id)
        {
            return null;
        }

        var copiedBack = false;
        foreach (var assign in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.Assign>())
        {
            if (assign.Target is not SemanticExpression.Local written)
            {
                continue;
            }

            if (written.Id == next.Id && !ReferenceEquals(assign, statement))
            {
                return null;
            }

            if (written.Id != current.Id)
            {
                continue;
            }

            if (assign.Value is SemanticExpression.Local source && source.Id == next.Id)
            {
                copiedBack = true;
            }
            else if (!SemanticConstants.TryInt64(assign.Value, out _))
            {
                return null;
            }
        }

        return copiedBack ? current : null;
    }

    private static int? UnconditionalTarget(SemanticBlock block)
    {
        int? target = null;
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Branch branch:
                    target = branch.TargetBlock;
                    break;
                case SemanticStatement.ConditionalBranch:
                case SemanticStatement.IndirectBranch:
                    return null;
            }
        }

        return target;
    }

    /// <summary>
    /// 回写和抄回游标可能被分支拆到相邻块：<c>t = store_writeback(p, 8)</c> 和下标
    /// <c>i++</c> 还在同一块，<c>p = t</c> 在回边上。这块仍然在推进游标。
    /// </summary>
    private static bool BlockAdvancesCursor(
        SemanticBlock block,
        Cursor cursor,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        foreach (var statement in block.Statements)
        {
            if (IsStep(statement, cursor.Id, cursor.Stride, definitions))
            {
                return true;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: { } value
                }
                && target.Id != cursor.Id
                && IsStepValue(value, cursor.Id, cursor.Stride))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 递增：<c>x = 常量 + x</c>（两个操作数顺序都算），或 post-index 访存回写
    /// <c>x = store_writeback(x, 常量)</c> / <c>ptr.add</c>——都是 ARM64 后端推进游标的写法。
    /// 回写结果先落到临时局部再抄回游标（<c>t = store_writeback(p, 8); p = t</c>）也算同一步。
    /// </summary>
    private static bool IsStep(
        SemanticStatement statement,
        int local,
        long step,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
            || target.Id != local)
        {
            return false;
        }

        if (IsStepValue(assign.Value, local, step))
        {
            return true;
        }

        return assign.Value is SemanticExpression.Local copied
            && definitions is not null
            && definitions.TryGetValue(copied.Id, out var defined)
            && IsStepValue(defined, local, step);
    }

    private static bool IsStepValue(SemanticExpression value, int local, long step) =>
        value switch
        {
            SemanticExpression.Unary { Operator: "truncate" or "cast" or "int_convert" or "uint_convert" } unary =>
                IsStepValue(unary.Operand, local, step),
            SemanticExpression.Binary { Operator: "+" } add =>
                Matches(add.Left, add.Right, local, step) || Matches(add.Right, add.Left, local, step),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add"
                    or WritebackFolding.StoreWriteback
                    or WritebackFolding.AddressWriteback,
                Arguments: [var first, var second]
            } => Matches(first, second, local, step) || Matches(second, first, local, step),
            _ => false
        };

    /// <summary>
    /// <c>t = store_writeback(p, stride)</c> 且 t 只被抄回 p。折完元素访问后这条临时不能留，
    /// 否则 p 还出现在表达式里，整段折叠会放弃。
    /// </summary>
    private static HashSet<int> DedicatedStepTemps(SemanticMethod method, Cursor cursor)
    {
        var temps = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: { } value
                }
                || target.Id == cursor.Id
                || !IsStepValue(value, cursor.Id, cursor.Stride)
                || !OnlyCopiedOnto(method, target.Id, cursor.Id))
            {
                continue;
            }

            temps.Add(target.Id);
        }

        return temps;
    }

    private static bool OnlyCopiedOnto(SemanticMethod method, int temp, int cursor)
    {
        var seen = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (!Mentions(statement, temp))
            {
                continue;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.Local source
                }
                && target.Id == cursor
                && source.Id == temp)
            {
                seen = true;
                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local defined }
                && defined.Id == temp)
            {
                continue;
            }

            return false;
        }

        return seen;
    }

    /// <summary>
    /// 游标（连同只抄回游标的回写临时）除了给自己赋值之外没人读：删掉这些赋值。
    /// </summary>
    private static SemanticMethod? DropUnreadCursor(SemanticMethod method, Cursor cursor)
    {
        var temps = DedicatedStepTemps(method, cursor);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = ImmutableArray.CreateBuilder<SemanticStatement>();
            foreach (var statement in block.Statements)
            {
                var mentions = Mentions(statement, cursor.Id) || temps.Any(temp => Mentions(statement, temp));
                if (!mentions)
                {
                    kept.Add(statement);
                    continue;
                }

                // 只删纯地址运算：带调用的赋值删了会丢副作用。
                if (!IsCursorDefinition(statement, cursor) && !IsDedicatedStepTemp(statement, temps)
                    || SemanticExpressionWalk.All(statement).Any(expression => expression is SemanticExpression.Call
                        or SemanticExpression.NewObject
                        or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] }))
                {
                    return null;
                }
            }

            if (kept.Count != block.Statements.Length)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, kept.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? null : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool IsDedicatedStepTemp(SemanticStatement statement, HashSet<int> temps) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
        && temps.Contains(target.Id);

    /// <summary>
    /// <c>store.unknown(v, p, disp)</c> 落在元素区里：位移正好是元素起点且值就是整颗元素
    /// （值类型局部 / 引用）时是 <c>a[i] = v</c>；否则按偏移查字段，是 <c>a[i].f = v</c>。
    /// </summary>
    private static SemanticStatement? TryElementStore(
        SemanticStatement statement,
        Cursor cursor,
        SemanticExpression index,
        IInstanceFieldLookup fields)
    {
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: { Length: 2 or 3 } arguments
            } store
            || (store.AccessWidth > 0 && store.AccessWidth > cursor.Stride)
            || arguments[1] is not SemanticExpression.Local { Id: var id }
            || id != cursor.Id)
        {
            return null;
        }

        var displacement = 0L;
        if (arguments.Length == 3
            && (arguments[2] is not SemanticExpression.Constant { Value: { } raw }
                || !TryLong(raw, out displacement)))
        {
            return null;
        }

        if (FieldOffset(cursor, displacement) is not { } within)
        {
            return null;
        }

        var value = arguments[0];
        var element = new SemanticExpression.ArrayElement(
            cursor.Array,
            index,
            cursor.ElementType,
            statement.Evidence);
        if (within == 0 && IsWholeElement(value, cursor))
        {
            return new SemanticStatement.Assign(element, value, statement.Evidence);
        }

        if (fields.FindInstanceField(cursor.Element, within) is { } field)
        {
            return new SemanticStatement.Assign(
                new SemanticExpression.Field(field.Key, element, false, field.Type, statement.Evidence),
                value,
                statement.Evidence);
        }

        return null;
    }

    private static bool IsWholeElement(SemanticExpression value, Cursor cursor) =>
        cursor.ElementType switch
        {
            TypeConstraint.ManagedReference => cursor.Stride == 8,
            TypeConstraint.Integer or TypeConstraint.Float => true,
            _ => value.Type is TypeConstraint.ManagedValue { Type: { } key }
                && TypeKey.SameDefinition(key, cursor.Element)
        };

    /// <summary>
    /// clang 常把下标递增提到元素访问之前（<c>add x21, x21, #1</c> 在 <c>stur</c> 前面）。
    /// 那时访存处的下标已经多 1；把递增沉到本块里最后一次游标使用之后，使用点直接写
    /// <c>a[i]</c>。中间的语句都不读写下标才能挪。宽读的结果也算游标使用：宽读删掉后读挪到用处
    /// （g3 ObjectBreak.CalculateMeshCenter 的 z 先读、<c>i += 1</c> 之后才加进和里）。
    /// </summary>
    private static ImmutableArray<SemanticStatement> SinkIndexStep(
        ImmutableArray<SemanticStatement> statements,
        Cursor cursor,
        SemanticExpression index,
        IReadOnlyDictionary<int, WideRead> reads)
    {
        if (index is not SemanticExpression.Local { Id: var indexId })
        {
            return statements;
        }

        var stepAt = -1;
        var lastUse = -1;
        for (var position = 0; position < statements.Length; position++)
        {
            if (stepAt < 0 && IsStep(statements[position], indexId, 1))
            {
                stepAt = position;
                continue;
            }

            if (stepAt >= 0
                && (UsesCursor(statements[position], cursor.Id)
                    || reads.Keys.Any(read => Mentions(statements[position], read))))
            {
                lastUse = position;
            }
        }

        if (stepAt < 0 || lastUse <= stepAt)
        {
            return statements;
        }

        for (var position = stepAt + 1; position <= lastUse; position++)
        {
            if (Mentions(statements[position], indexId))
            {
                return statements;
            }
        }

        var reordered = statements.ToBuilder();
        var step = reordered[stepAt];
        reordered.RemoveAt(stepAt);
        reordered.Insert(lastUse, step);
        return reordered.ToImmutable();
    }

    /// <summary>
    /// 宽读删掉、用处就地换成元素字段，用处看到的下标得是宽读时那一个：同一块里用处排在宽读后面、中间不改下标；
    /// 别的块里的用处要求宽读之后本块不再改下标、用处之前那一块也没改。步进沉不过去时（中间有语句读下标）就不折，
    /// 否则用处写出来的是下一个元素。
    /// </summary>
    private static bool ReadsKeepTheirIndex(
        IReadOnlyDictionary<int, ImmutableArray<SemanticStatement>> blocks,
        SemanticExpression index,
        IReadOnlyDictionary<int, WideRead> reads)
    {
        if (index is not SemanticExpression.Local { Id: var indexId } || reads.Count == 0)
        {
            return true;
        }

        bool AssignsIndex(SemanticStatement statement) =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } && target == indexId;

        var definedAt = new Dictionary<int, (int Block, int Position)>();
        foreach (var (id, statements) in blocks)
        {
            for (var position = 0; position < statements.Length; position++)
            {
                if (statements[position] is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                    && reads.ContainsKey(target.Id))
                {
                    definedAt[target.Id] = (id, position);
                }
            }
        }

        foreach (var (id, statements) in blocks)
        {
            for (var position = 0; position < statements.Length; position++)
            {
                foreach (var (read, (block, at)) in definedAt)
                {
                    if (block == id && position == at || !Mentions(statements[position], read))
                    {
                        continue;
                    }

                    var stepped = block == id
                        ? position < at || statements.Skip(at + 1).Take(position - at - 1).Any(AssignsIndex)
                        : blocks[block].Skip(at + 1).Any(AssignsIndex) || statements.Take(position).Any(AssignsIndex);
                    if (stepped)
                    {
                        return false;
                    }
                }
            }
        }

        return true;
    }

    private static bool UsesCursor(SemanticStatement statement, int cursorId) =>
        statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target }
            || target.Id != cursorId
            ? Mentions(statement, cursorId)
            : false;

    private static bool Mentions(SemanticStatement statement, int local) =>
        SemanticExpressionWalk.All(statement).Any(expression =>
            expression is SemanticExpression.Local candidate && candidate.Id == local);

    private static bool Matches(
        SemanticExpression constant,
        SemanticExpression source,
        int local,
        long step) =>
        source is SemanticExpression.Local { Id: var id }
        && id == local
        && constant is SemanticExpression.Constant { Value: { } raw }
        && TryLong(raw, out var value)
        && value == step;

    private static bool IsCursorDefinition(SemanticStatement statement, Cursor cursor) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
        && (target.Id == cursor.Id || cursor.Aliases.ContainsKey(target.Id));

    /// <summary>
    /// 由游标加减常数派生、只赋值一次的地址局部（TrackTerrainLine.UpdateMesh：游标停在 a[i].xOffset 上，`x9 = p - 12` 指 a[i].normal、
    /// `x8 = p + 20` 指 a[i + 1].normal，后面按它们读）→ 相对游标的位移。用到它的那几块里不能有游标步进
    /// （步进之后它指的还是上一颗），定义它的那块里步进不能在它前面。
    /// </summary>
    private static ImmutableDictionary<int, long> Aliases(SemanticMethod method, Cursor cursor)
    {
        var counts = new Dictionary<int, int>();
        var candidates = new Dictionary<int, (long Delta, int Block, int Index)>();
        var steps = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    continue;
                }

                counts[target.Id] = counts.GetValueOrDefault(target.Id) + 1;
                if (target.Id == cursor.Id)
                {
                    steps.TryAdd(block.Id, index);
                }
                else if (AliasDelta(assign.Value, cursor.Id) is { } delta)
                {
                    candidates[target.Id] = (delta, block.Id, index);
                }
            }
        }

        var aliases = ImmutableDictionary.CreateBuilder<int, long>();
        foreach (var (id, (delta, defined, at)) in candidates)
        {
            if (counts.GetValueOrDefault(id) != 1
                || steps.TryGetValue(defined, out var step) && step < at
                || method.Blocks.Any(block => block.Id != defined
                    && steps.ContainsKey(block.Id)
                    && block.Statements.Any(statement => Mentions(statement, id))))
            {
                continue;
            }

            aliases[id] = delta;
        }

        return aliases.ToImmutable();
    }

    private static long? AliasDelta(SemanticExpression value, int cursor) =>
        value switch
        {
            SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local { Id: var left }, Right: SemanticExpression.Constant { Value: var raw } }
                when left == cursor && TryLong(raw, out var plus) => plus,
            SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Constant { Value: var raw }, Right: SemanticExpression.Local { Id: var right } }
                when right == cursor && TryLong(raw, out var plus) => plus,
            SemanticExpression.Binary { Operator: "-", Left: SemanticExpression.Local { Id: var left }, Right: SemanticExpression.Constant { Value: var raw } }
                when left == cursor && TryLong(raw, out var minus) => -minus,
            _ => null
        };

    private static SemanticExpression Shifted(SemanticExpression index, long shift) =>
        shift == 0
            ? index
            : new SemanticExpression.Binary(
                shift > 0 ? "+" : "-",
                index,
                new SemanticExpression.Constant(Math.Abs(shift), index.Type, index.Evidence),
                index.Type,
                index.Evidence);

    private static bool IsWideRead(
        SemanticStatement statement,
        IReadOnlyDictionary<int, WideRead> reads) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
        && reads.ContainsKey(target.Id);

    /// <summary>
    /// 访存位移换算成元素内偏移。位移是无符号写法，负数要按补码折回来。
    /// </summary>
    private static (long Shift, long Field)? Within(ImmutableArray<SemanticExpression> addressing, Cursor cursor)
    {
        if (addressing.Length is < 1 or > 2
            || addressing[0] is not SemanticExpression.Local { Id: var id })
        {
            return null;
        }

        var delta = 0L;
        if (id != cursor.Id && !cursor.Aliases.TryGetValue(id, out delta))
        {
            return null;
        }

        var displacement = 0L;
        if (addressing.Length == 2
            && (addressing[1] is not SemanticExpression.Constant { Value: { } raw }
                || !TryLong(raw, out displacement)))
        {
            return null;
        }

        return ElementOffset(cursor, delta + displacement);
    }

    /// <summary>
    /// 相对游标起点所在元素的（元素位移，字段偏移）。支持预增游标（<c>p = arr + 32 - stride</c>）与负位移邻元素访问（<c>arr[i - 1]</c>），
    /// 使用欧几里得下取整除法保证字段偏移始终落在 <c>[0, stride)</c>。
    /// </summary>
    private static (long Shift, long Field)? ElementOffset(Cursor cursor, long displacement)
    {
        if (cursor.Stride <= 0)
        {
            return null;
        }

        var into = cursor.BaseOffset - ManagedArrayType.VectorOffset + displacement;
        if (into < 0)
        {
            return null;
        }

        var origin = FloorDiv(cursor.BaseOffset - ManagedArrayType.VectorOffset, cursor.Stride);
        var targetElement = FloorDiv(into, cursor.Stride);
        var fieldOffset = into - targetElement * cursor.Stride;
        return (targetElement - origin, fieldOffset);
    }

    /// <summary>
    /// 相对游标起点所在元素的字段偏移。起点可以是第 k 个元素（<c>arr + 32 + k*stride</c>）或预增游标（<c>arr + 32 - stride</c>），
    /// 访问不能跨到另一个元素，且最终落点必须位于数组元素区内（<c>into &gt;= 0</c>）。
    /// </summary>
    private static long? FieldOffset(Cursor cursor, long displacement)
    {
        if (cursor.Stride <= 0)
        {
            return null;
        }

        var into = cursor.BaseOffset - ManagedArrayType.VectorOffset + displacement;
        if (into < 0)
        {
            return null;
        }
        var origin = FloorDiv(cursor.BaseOffset - ManagedArrayType.VectorOffset, cursor.Stride);
        var targetElement = FloorDiv(into, cursor.Stride);
        if (targetElement != origin)
        {
            return null;
        }

        return into - targetElement * cursor.Stride;
    }

    /// <summary>欧几里得下取整除法（负被除数向下取整，使余数始终落在 <c>[0, divisor)</c>）。</summary>
    private static long FloorDiv(long numerator, long divisor)
    {
        var q = numerator / divisor;
        var r = numerator % divisor;
        return r < 0 ? q - 1 : q;
    }

    /// <summary>
    /// g3 ObjectBreak.CalculateMeshCenter 的 <c>for (int i = 1; i &lt; verts.Length; i++)</c>：0 号元素在循环外先读，游标 <c>p = verts + 52</c>
    /// 停在 1 号元素，下标 <c>i = 1</c> 也从 1 起。不看初值就成了 <c>verts[i + 1]</c>（<b>错码</b>）。初值认不出时按 0 算。
    /// 若游标从 <c>arr + start * stride</c> 起步且循环下标的初值正是 <c>start</c>（<c>for (int i = start; i &lt; arr.Length; i++)</c>），
    /// 两者相消，下标直接就是 <c>i</c>；若循环下标从常数 <c>c</c> 起步，则偏移回 <c>start + (i + origin - c)</c>。
    /// </summary>
    private static SemanticExpression WithOrigin(SemanticExpression index, Cursor cursor, long? initial, bool startsAtCursorStart = false)
    {
        var origin = FloorDiv(cursor.BaseOffset - ManagedArrayType.VectorOffset, cursor.Stride);
        if (startsAtCursorStart)
        {
            return Shifted(index, origin);
        }

        var shifted = Shifted(index, origin - (initial ?? 0));
        return cursor.StartIndex is { } start
            ? new SemanticExpression.Binary("+", start, shifted, shifted.Type, shifted.Evidence)
            : shifted;
    }

    private static SemanticExpression PeelIntegerCasts(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "truncate" or "cast" or "int_convert" or "uint_convert" } unary)
            {
                current = unary.Operand;
                continue;
            }

            break;
        }

        return current;
    }

    /// <summary>游标带动态起点 <c>start</c> 时，循环下标的唯一非步进初值（剥去整型扩缩之后）是否正是该 <c>start</c>。</summary>
    private static bool StartsAtCursorStart(SemanticMethod method, SemanticExpression index, Cursor cursor)
    {
        if (cursor.StartIndex is null || index is not SemanticExpression.Local { Id: var id })
        {
            return false;
        }

        var targetStart = PeelIntegerCasts(cursor.StartIndex);
        var definitions = SemanticDefinitions.Collect(method);
        var sawInit = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                || target.Id != id
                || IsStep(statement, id, 1, definitions))
            {
                continue;
            }

            var value = assign.Value is SemanticExpression.Local copied && definitions.TryGetValue(copied.Id, out var defined)
                ? defined
                : assign.Value;
            if (!SemanticDefinitions.StructurallyEqual(PeelIntegerCasts(value), targetStart))
            {
                return false;
            }

            sawInit = true;
        }

        return sawInit;
    }

    /// <summary>除了步进以外对下标的赋值里有不是常量的（`position = this.position`）：进循环时的值不知道。</summary>
    private static bool EntersWithUnknownValue(SemanticMethod method, SemanticExpression index, Cursor cursor)
    {
        if (index is not SemanticExpression.Local { Id: var id })
        {
            return false;
        }

        if (StartsAtCursorStart(method, index, cursor))
        {
            return false;
        }

        var definitions = SemanticDefinitions.Collect(method);
        return method.Blocks.SelectMany(block => block.Statements).Any(statement =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
            && target.Id == id
            && !IsStep(statement, id, 1, definitions)
            && !SemanticConstants.TryInt64(
                assign.Value is SemanticExpression.Local copied && definitions.TryGetValue(copied.Id, out var defined) ? defined : assign.Value,
                out _));
    }

    /// <summary>
    /// 下标进循环时的值：除了步进（<c>i = 1 + i</c>，或回边上抄回的 <c>i = t</c>）以外对它的赋值都是同一个常量时就是它，否则为 null。
    /// </summary>
    private static long? InitialValue(SemanticMethod method, SemanticExpression index)
    {
        if (index is not SemanticExpression.Local { Id: var id })
        {
            return null;
        }

        var definitions = SemanticDefinitions.Collect(method);
        long? initial = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                || target.Id != id
                || IsStep(statement, id, 1, definitions))
            {
                continue;
            }

            var value = assign.Value is SemanticExpression.Local copied && definitions.TryGetValue(copied.Id, out var defined)
                ? defined
                : assign.Value;
            if (!SemanticConstants.TryInt64(value, out var constant) || initial is { } other && other != constant)
            {
                return null;
            }

            initial = constant;
        }

        return initial;
    }

    private static SemanticStatement Substitute(
        SemanticStatement statement,
        Cursor cursor,
        IReadOnlyDictionary<int, WideRead> reads,
        IInstanceFieldLookup fields,
        ref bool failed) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Substitute(assign.Target, cursor, reads, fields, ref failed),
                Value = Substitute(assign.Value, cursor, reads, fields, ref failed)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Substitute(expression.Value, cursor, reads, fields, ref failed)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = Substitute(value, cursor, reads, fields, ref failed)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Substitute(thrown.Value, cursor, reads, fields, ref failed)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Substitute(store.Arguments, cursor, reads, fields, ref failed)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Substitute(branch.Condition, cursor, reads, fields, ref failed)
            },
            _ => statement
        };

    private static SemanticExpression Substitute(
        SemanticExpression expression,
        Cursor cursor,
        IReadOnlyDictionary<int, WideRead> reads,
        IInstanceFieldLookup fields,
        ref bool failed)
    {
        // 宽读结果的第 n 个相邻字段。
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [SemanticExpression.Local part, SemanticExpression.Constant slot]
            }
            && reads.TryGetValue(part.Id, out var wide))
        {
            // 取 lane 的宽度已知时按字节算：第 k 条 lane 是读起点往后 k 个 lane 宽的那几个字节，落在打头字段里面就是它的分量
            // （TrackTerrainLine.UpdateMesh：`ldr q` 从 a[i].point 起读，4 字节的第 1 条 lane 是 point.y，不是下一个字段 normal）。
            if (TryLong(slot.Value, out var lane)
                && lane >= 0
                && wide.Offset >= 0
                && (expression is SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and var accessed } ? accessed : ScalarWidth(expression.Type) ?? 0) is > 0 and var laneWidth
                && InstanceOffsetFields.Resolve(
                    cursor.Element,
                    wide.Offset + lane * laneWidth,
                    new SemanticExpression.ArrayElement(cursor.Array, wide.Index, cursor.ElementType, expression.Evidence),
                    fields,
                    null,
                    expression.Evidence) is { } leaf
                && ScalarWidth(leaf.Type) == laneWidth)
            {
                return leaf;
            }

            // 第 0 片就是打头字段本身（FindAdjacentInstanceField 的「相邻」不含自己，问 0 只会落空）。
            if (!TryLong(slot.Value, out var delta)
                || (delta == 0
                    ? wide.Head
                    : fields.FindAdjacentInstanceField(cursor.Element, wide.Head.Key.Name, checked((int)delta))) is not { } adjacent)
            {
                failed = true;
                return expression;
            }

            return Element(cursor, wide.Index, adjacent, expression.Evidence);
        }

        // 裸用宽读结果取的就是打头那个字段。读得比它宽时把读宽与起点记进证据（<see cref="WideAccessEvidence"/>，和降层同一口径）：
        // `ldr x1, [cursor]` 读 8 字节的 DesignReward { int count; BombType type; }，传给 DesignReward 形参的是整颗、
        // 同宽写进别处时抄的是两个字段；只剩首字段 count 的话后一个字段悄悄丢了。
        if (expression is SemanticExpression.Local local
            && reads.TryGetValue(local.Id, out var head))
        {
            // 读从元素起点开始、读宽覆盖整颗元素、且局部本身已定型为整颗元素值类型（如 DesignReward）：
            // 直接写成整颗数组元素 `array[i]`，绝不退化成只取首字段 `array[i].count` 丢弃其余字段。
            if (head.Offset == 0
                && (head.Width == 0 || head.Width >= cursor.Stride)
                && local.Type is TypeConstraint.ManagedValue { Type: var localValue }
                && TypeKey.SameDefinition(localValue, cursor.Element))
            {
                return new SemanticExpression.ArrayElement(cursor.Array, head.Index, cursor.ElementType, expression.Evidence);
            }

            var read = Element(cursor, head.Index, head.Head, expression.Evidence);
            return head.Offset >= 0 && head.Width > (FieldWidth(head.Head.Type) ?? int.MaxValue)
                ? read with { Evidence = WideAccessEvidence.Tag(read.Evidence, head.Width, head.Offset) }
                : read;
        }

        // 嵌在式子里、宽度正好是一个（可嵌套的）字段的读（`t.normal.z = ldr s, [x9, #8]`）：直接换成那个元素字段。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", AccessWidth: > 0 and var width } load
            && cursor.Index is { } current
            && Within(load.Arguments, cursor) is { } at
            && InstanceOffsetFields.Resolve(
                cursor.Element,
                at.Field,
                new SemanticExpression.ArrayElement(cursor.Array, Shifted(current, at.Shift), cursor.ElementType, expression.Evidence),
                fields,
                null,
                expression.Evidence) is { } resolved
            && ScalarWidth(resolved.Type) == width)
        {
            return resolved;
        }

        switch (expression)
        {
            case SemanticExpression.Field field:
                return field with
                {
                    Receiver = field.Receiver is null
                        ? null
                        : Substitute(field.Receiver, cursor, reads, fields, ref failed)
                };
            case SemanticExpression.Binary binary:
                return binary with
                {
                    Left = Substitute(binary.Left, cursor, reads, fields, ref failed),
                    Right = Substitute(binary.Right, cursor, reads, fields, ref failed)
                };
            case SemanticExpression.Unary unary:
                return unary with
                {
                    Operand = Substitute(unary.Operand, cursor, reads, fields, ref failed)
                };
            case SemanticExpression.Call call:
                return call with
                {
                    Receiver = call.Receiver is null
                        ? null
                        : Substitute(call.Receiver, cursor, reads, fields, ref failed),
                    Arguments = Substitute(call.Arguments, cursor, reads, fields, ref failed)
                };
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                return intrinsic with
                {
                    Arguments = Substitute(intrinsic.Arguments, cursor, reads, fields, ref failed)
                };
            case SemanticExpression.NewObject created:
                return created with
                {
                    Arguments = Substitute(created.Arguments, cursor, reads, fields, ref failed)
                };
            case SemanticExpression.NewArray created:
                return created with
                {
                    Length = Substitute(created.Length, cursor, reads, fields, ref failed),
                    ExtraLengths = Substitute(created.ExtraLengths, cursor, reads, fields, ref failed),
                    Elements = Substitute(created.Elements, cursor, reads, fields, ref failed)
                };
            case SemanticExpression.ArrayElement element:
                return element with
                {
                    Array = Substitute(element.Array, cursor, reads, fields, ref failed),
                    Index = Substitute(element.Index, cursor, reads, fields, ref failed),
                    Second = element.Second is { } trailing ? Substitute(trailing, cursor, reads, fields, ref failed) : null
                };
            case SemanticExpression.Await awaited:
                return awaited with
                {
                    Expression = Substitute(awaited.Expression, cursor, reads, fields, ref failed)
                };
            case SemanticExpression.Lambda lambda
                when lambda.BodyStatements
                    .SelectMany(SemanticExpressionWalk.All)
                    .Any(inner => inner is SemanticExpression.Local captured
                        && (captured.Id == cursor.Id || reads.ContainsKey(captured.Id))):
                // lambda 体是语句，这里不往里改；提到了就整段不折。
                failed = true;
                return expression;
            default:
                return expression;
        }
    }

    private static ImmutableArray<SemanticExpression> Substitute(
        ImmutableArray<SemanticExpression> expressions,
        Cursor cursor,
        IReadOnlyDictionary<int, WideRead> reads,
        IInstanceFieldLookup fields,
        ref bool failed)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Substitute(builder[index], cursor, reads, fields, ref failed);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 一颗通用寄存器装得下的值类型元素：<c>p = arr + 32; v = ldr x, [p], #stride</c>。
    /// 没有旁边的 <c>i++</c> 时，游标自己就是下标（起点 0，每轮 +1）。
    /// <c>v &gt;&gt; 32</c> 是偏移 4 的字段，<c>cmp w</c> 比的是偏移 0 的字段。
    /// 步长不是元素宽、或者高半对不上字段，就整段不动。
    /// </summary>
    private static SemanticMethod? FoldPackedRegister(
        SemanticMethod method,
        Cursor cursor,
        IInstanceFieldLookup fields)
    {
        if (cursor.Stride is not (4 or 8)
            || cursor.BaseOffset != ManagedArrayType.VectorOffset
            || fields.IsValueType(cursor.Element) != true
            || Index(method, cursor) is not null
            || !CursorIsOnlyInitStepAndLoads(method, cursor, SemanticDefinitions.Collect(method)))
        {
            return null;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var loads = PackedLoads(method, cursor, definitions);
        if (loads.Count == 0
            || loads.Keys.Any(id => !HasInteriorFieldShift(method, id, cursor, fields)))
        {
            return null;
        }

        var failed = false;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                SemanticStatement next;
                if (IsCursorInit(statement, cursor))
                {
                    next = new SemanticStatement.Assign(
                        IndexLocal(cursor, statement.Evidence),
                        IntConstant(0, statement.Evidence),
                        statement.Evidence);
                    changed = true;
                }
                else if (IsStep(statement, cursor.Id, cursor.Stride))
                {
                    var evidence = statement.Evidence;
                    next = new SemanticStatement.Assign(
                        IndexLocal(cursor, evidence),
                        new SemanticExpression.Binary(
                            "+",
                            IndexLocal(cursor, evidence),
                            IntConstant(1, evidence),
                            Int32(evidence),
                            evidence),
                        evidence);
                    changed = true;
                }
                else if (statement is SemanticStatement.Assign
                         {
                             Target: SemanticExpression.Local target
                         } assign
                         && loads.ContainsKey(target.Id)
                         && IsWholeElementLoad(assign.Value, cursor, definitions))
                {
                    next = assign with
                    {
                        Target = target with { Type = cursor.ElementType },
                        Value = new SemanticExpression.ArrayElement(
                            cursor.Array,
                            IndexLocal(cursor, assign.Evidence),
                            cursor.ElementType,
                            assign.Evidence)
                    };
                    changed = true;
                }
                else
                {
                    next = RewritePacked(statement, cursor, loads, fields, ref failed);
                    if (failed)
                    {
                        return null;
                    }

                    if (!ReferenceEquals(next, statement))
                    {
                        changed = true;
                    }
                }

                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        if (rewritten.Count == 0)
        {
            return null;
        }

        var live = SemanticReachability.KeepReachable(method, rewritten);
        live = SplitMismatchedFieldLocals(live);
        return PromoteFloatZeros(live);
    }

    /// <summary>
    /// 同一局部在一条臂上是 <c>item.StatValue</c>，在另一条臂上是倒计时。
    /// 把字段那次定义拆成新局部，避免浮点类型盖住整颗局部，把递减和返回一起挤掉。
    /// </summary>
    private static SemanticMethod SplitMismatchedFieldLocals(SemanticMethod method)
    {
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!definitions.TryGetValue(local.Id, out var values))
            {
                values = [];
                definitions[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var nextId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var changed = false;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var splits = new List<(int Origin, int Old, SemanticExpression.Local Fresh)>();
        foreach (var block in method.Blocks)
        {
            var redirect = new Dictionary<int, SemanticExpression.Local>();
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var blockChanged = false;
            foreach (var statement in block.Statements)
            {
                var current = SubstituteLocals(statement, redirect);
                if (current is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Field field
                    } assign
                    && definitions.TryGetValue(target.Id, out var values)
                    && values.Any(value => value is not SemanticExpression.Field same
                        || !TypeMatches(same.Type, field.Type)))
                {
                    // 不沿用 x8 这个寄存器名：帧恢复会把名叫 x8 的局部当成 sret。
                    var fresh = new SemanticExpression.Local(
                        nextId++,
                        null,
                        field.Type,
                        assign.Evidence);
                    redirect[target.Id] = fresh;
                    splits.Add((block.Id, target.Id, fresh));
                    current = assign with { Target = fresh };
                    blockChanged = true;
                }
                else if (current is SemanticStatement.Assign { Target: SemanticExpression.Local written })
                {
                    redirect.Remove(written.Id);
                }

                if (!ReferenceEquals(current, statement))
                {
                    blockChanged = true;
                }

                statements.Add(current);
            }

            if (blockChanged)
            {
                changed = true;
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        if (splits.Count > 0)
        {
            PropagateSplitUses(method, rewritten, splits);
            changed = true;
        }

        return changed
            ? SemanticReachability.KeepReachable(method, rewritten)
            : method;
    }

    /// <summary>
    /// 定义在这一块，读取在只有这一条前驱的后继里（直线块被拆开时）。
    /// 后继若还有别的入口，或者自己又给旧局部赋值，就停。
    /// </summary>
    private static void PropagateSplitUses(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> rewritten,
        List<(int Origin, int Old, SemanticExpression.Local Fresh)> splits)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        foreach (var (id, block) in rewritten)
        {
            blocks[id] = block;
        }

        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in blocks.Values)
        {
            foreach (var successor in Successors(block))
            {
                if (!predecessors.TryGetValue(successor, out var incoming))
                {
                    incoming = [];
                    predecessors[successor] = incoming;
                }

                incoming.Add(block.Id);
            }
        }

        foreach (var (origin, old, fresh) in splits)
        {
            var dominated = new HashSet<int> { origin };
            var queue = new Queue<int>(Successors(blocks[origin]));
            while (queue.Count > 0)
            {
                var id = queue.Dequeue();
                if (!dominated.Add(id) || !blocks.TryGetValue(id, out var block))
                {
                    continue;
                }

                if (predecessors.TryGetValue(id, out var incoming)
                    && incoming.Any(predecessor => !dominated.Contains(predecessor)))
                {
                    dominated.Remove(id);
                    continue;
                }

                var redirect = new Dictionary<int, SemanticExpression.Local> { [old] = fresh };
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
                var stop = false;
                var changed = false;
                foreach (var statement in block.Statements)
                {
                    if (stop)
                    {
                        statements.Add(statement);
                        continue;
                    }

                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                        && target.Id == old)
                    {
                        stop = true;
                        statements.Add(statement);
                        continue;
                    }

                    var next = SubstituteLocals(statement, redirect);
                    if (!ReferenceEquals(next, statement))
                    {
                        changed = true;
                    }

                    statements.Add(next);
                }

                if (changed)
                {
                    var updated = new SemanticBlock(
                        block.Id,
                        statements.ToImmutable(),
                        block.ExceptionSuccessors);
                    rewritten[block.Id] = updated;
                    blocks[block.Id] = updated;
                }

                if (!stop)
                {
                    foreach (var successor in Successors(blocks[id]))
                    {
                        queue.Enqueue(successor);
                    }
                }
            }
        }
    }

    private static IEnumerable<int> Successors(SemanticBlock block)
    {
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Branch branch:
                    yield return branch.TargetBlock;
                    break;
                case SemanticStatement.ConditionalBranch conditional:
                    yield return conditional.TrueBlock;
                    yield return conditional.FalseBlock;
                    break;
            }
        }

        if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
        {
            foreach (var successor in block.ExceptionSuccessors)
            {
                yield return successor;
            }
        }
    }

    /// <summary>
    /// 返回寄存器上的 <c>movi d0, #0</c> 和浮点字段汇进同一局部。
    /// 其余定义都是整数 0 时，那些 0 就是 <c>0f</c> / <c>0d</c>，不是长整数。
    /// </summary>
    private static SemanticMethod PromoteFloatZeros(SemanticMethod method)
    {
        var groups = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!groups.TryGetValue(local.Id, out var values))
            {
                values = [];
                groups[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var floatType = new Dictionary<int, TypeConstraint.Float>();
        foreach (var (id, values) in groups)
        {
            TypeConstraint.Float? found = null;
            var ok = true;
            foreach (var value in values)
            {
                if (value.Type is TypeConstraint.Float real)
                {
                    found = found is null || found.Width == real.Width ? real : null;
                    if (found is null && value.Type is TypeConstraint.Float)
                    {
                        ok = false;
                        break;
                    }
                }
                else if (!IsIntegerZero(value))
                {
                    ok = false;
                    break;
                }
            }

            if (ok && found is { } chosen)
            {
                floatType[id] = chosen;
            }
        }

        if (floatType.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = PromoteFloatZero(statement, floatType);
                if (!ReferenceEquals(next, statement))
                {
                    changed = true;
                }

                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement PromoteFloatZero(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeConstraint.Float> floatType)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target
            } assign
            || !floatType.TryGetValue(target.Id, out var real))
        {
            return statement;
        }

        var value = IsIntegerZero(assign.Value)
            ? new SemanticExpression.Constant(
                real.Width <= 32 ? 0f : 0d,
                real,
                assign.Value.Evidence)
            : assign.Value;
        return assign with
        {
            Target = target with { Type = real },
            Value = value
        };
    }

    private static bool IsIntegerZero(SemanticExpression value) =>
        SemanticConstants.TryInt64(value, out var number) && number == 0;

    private static bool TypeMatches(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Float first
        && right is TypeConstraint.Float second
        && first.Width == second.Width
        || left is TypeConstraint.Integer a
        && right is TypeConstraint.Integer b
        && a.Width == b.Width
        || left is TypeConstraint.ManagedValue leftValue
        && right is TypeConstraint.ManagedValue rightValue
        && TypeKey.SameDefinition(leftValue.Type, rightValue.Type);

    private static SemanticStatement SubstituteLocals(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression.Local> redirect)
    {
        if (redirect.Count == 0)
        {
            return statement;
        }

        return statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = SubstituteLocals(assign.Value, redirect)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = SubstituteLocals(expression.Value, redirect)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = SubstituteLocals(value, redirect)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = SubstituteLocals(branch.Condition, redirect)
            },
            _ => statement
        };
    }

    private static SemanticExpression SubstituteLocals(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression.Local> redirect)
    {
        if (expression is SemanticExpression.Local local
            && redirect.TryGetValue(local.Id, out var fresh))
        {
            return fresh;
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = SubstituteLocals(binary.Left, redirect),
                Right = SubstituteLocals(binary.Right, redirect)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = SubstituteLocals(unary.Operand, redirect)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null
                    ? null
                    : SubstituteLocals(field.Receiver, redirect)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is null
                    ? null
                    : SubstituteLocals(call.Receiver, redirect),
                Arguments = SubstituteLocals(call.Arguments, redirect)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = SubstituteLocals(element.Array, redirect),
                Index = SubstituteLocals(element.Index, redirect),
                Second = element.Second is { } trailing ? SubstituteLocals(trailing, redirect) : null
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticExpression> SubstituteLocals(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression.Local> redirect)
    {
        if (expressions.IsDefaultOrEmpty || redirect.Count == 0)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = SubstituteLocals(builder[index], redirect);
        }

        return builder.ToImmutable();
    }

    private sealed record PackedLoad(int Id, string? Name);

    private static Dictionary<int, PackedLoad> PackedLoads(
        SemanticMethod method,
        Cursor cursor,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var loads = new Dictionary<int, PackedLoad>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: { } value
                }
                && target.Id != cursor.Id
                && IsWholeElementLoad(value, cursor, definitions))
            {
                loads[target.Id] = new PackedLoad(target.Id, target.PreferredName);
            }
        }

        return loads;
    }

    private static bool IsWholeElementLoad(
        SemanticExpression value,
        Cursor cursor,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (value is SemanticExpression.ArrayElement { Second: null } element
            && SameCursorArray(element.Array, cursor.Array, definitions)
            && IsCursorElementIndex(element.Index, cursor))
        {
            return true;
        }

        if (value is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound"
            } load)
        {
            return false;
        }

        if (load.Arguments.Length == 1)
        {
            return load.Arguments[0] is SemanticExpression.Local { Id: var id } && id == cursor.Id;
        }

        return Within(load.Arguments, cursor) is { Shift: 0, Field: 0 };
    }

    /// <summary>
    /// <c>arr[(p - 头) / stride]</c>。头为 0 时没有减法。
    /// </summary>
    private static bool IsCursorElementIndex(SemanticExpression index, Cursor cursor)
    {
        while (index is SemanticExpression.Unary
        {
            Operator: "truncate" or "cast" or "int_convert" or "uint_convert"
        } unary)
        {
            index = unary.Operand;
        }

        if (index is not SemanticExpression.Binary { Operator: "/", Left: var dividend, Right: var divisor }
            || !IsExactConstant(divisor, cursor.Stride))
        {
            return false;
        }

        if (cursor.BaseOffset == 0)
        {
            return dividend is SemanticExpression.Local { Id: var plain } && plain == cursor.Id;
        }

        return dividend is SemanticExpression.Binary
        {
            Operator: "-",
            Left: SemanticExpression.Local { Id: var shifted },
            Right: var origin
        }
            && shifted == cursor.Id
            && IsExactConstant(origin, cursor.BaseOffset);
    }

    private static bool IsExactConstant(SemanticExpression expression, long expected) =>
        expression is SemanticExpression.Constant constant
        && TryLong(constant.Value, out var value)
        && value == expected;

    private static bool SameCursorArray(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = DereferenceCopy(left, definitions);
        right = DereferenceCopy(right, definitions);
        return (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) => first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && SameArrayReceiver(first.Receiver, second.Receiver),
            _ => false
        };
    }

    /// <summary>局部只是 <c>arr = this.items</c> 时，和字段上的那颗数组是同一份。</summary>
    private static SemanticExpression DereferenceCopy(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression is SemanticExpression.Local local
        && definitions.TryGetValue(local.Id, out var defined)
            ? defined
            : expression;

    private static bool SameArrayReceiver(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (SemanticExpression.Local first, SemanticExpression.Local second) => first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            _ => false
        };

    private static bool CursorIsOnlyInitStepAndLoads(
        SemanticMethod method,
        Cursor cursor,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var init = false;
        var step = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (IsCursorInit(statement, cursor))
            {
                init = true;
                continue;
            }

            if (IsStep(statement, cursor.Id, cursor.Stride))
            {
                step = true;
                continue;
            }

            if (Mentions(statement, cursor.Id)
                && statement is SemanticStatement.Assign { Value: { } value }
                && IsWholeElementLoad(value, cursor, definitions))
            {
                continue;
            }

            if (Mentions(statement, cursor.Id))
            {
                return false;
            }
        }

        return init && step;
    }

    private static bool IsCursorInit(SemanticStatement statement, Cursor cursor)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local { Id: var id },
                Value: { } value
            }
            || id != cursor.Id
            || CursorOperands(value) is not var (first, second)
            || Base(first, second) is not var (array, offset)
            || offset != cursor.BaseOffset)
        {
            return false;
        }

        return array is SemanticExpression.Local { Id: var arrayId }
            && cursor.Array is SemanticExpression.Local { Id: var cursorArray }
            && arrayId == cursorArray
            || array is SemanticExpression.Parameter { Index: var parameter }
            && cursor.Array is SemanticExpression.Parameter { Index: var cursorParameter }
            && parameter == cursorParameter
            || array is SemanticExpression.Field field
            && cursor.Array is SemanticExpression.Field cursorField
            && field.Key.Name == cursorField.Key.Name
            && field.IsStatic == cursorField.IsStatic;
    }

    private static bool HasInteriorFieldShift(
        SemanticMethod method,
        int loaded,
        Cursor cursor,
        IInstanceFieldLookup fields)
    {
        foreach (var expression in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (ShiftedField(expression, loaded, cursor, fields) is not null)
            {
                return true;
            }
        }

        return false;
    }

    private static InstanceFieldBinding? ShiftedField(
        SemanticExpression expression,
        int loaded,
        Cursor cursor,
        IInstanceFieldLookup fields)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: ">>u" or ">>" or "lsr" or "ushr" or "logical_shift_right",
                Left: SemanticExpression.Local { Id: var id },
                Right: var amount
            }
            || id != loaded
            || !SemanticConstants.TryInt64(amount, out var bits)
            || bits <= 0
            || bits % 8 != 0
            || bits >= cursor.Stride * 8L)
        {
            return null;
        }

        return fields.FindInstanceField(cursor.Element, bits / 8);
    }

    private static SemanticStatement RewritePacked(
        SemanticStatement statement,
        Cursor cursor,
        IReadOnlyDictionary<int, PackedLoad> loads,
        IInstanceFieldLookup fields,
        ref bool failed) =>
        statement switch
        {
            SemanticStatement.Assign assign => RewritePackedAssign(
                assign,
                cursor,
                loads,
                fields,
                ref failed),
            SemanticStatement.Expression expression => expression with
            {
                Value = RewritePacked(expression.Value, cursor, loads, fields, ref failed)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = RewritePacked(value, cursor, loads, fields, ref failed)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewritePacked(thrown.Value, cursor, loads, fields, ref failed)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewritePacked(branch.Condition, cursor, loads, fields, ref failed)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewritePacked(store.Arguments, cursor, loads, fields, ref failed)
            },
            _ => statement
        };

    private static SemanticExpression RewritePacked(
        SemanticExpression expression,
        Cursor cursor,
        IReadOnlyDictionary<int, PackedLoad> loads,
        IInstanceFieldLookup fields,
        ref bool failed)
    {
        if (expression is SemanticExpression.Local local && loads.ContainsKey(local.Id))
        {
            failed = true;
            return expression;
        }

        if (expression is SemanticExpression.Binary binary)
        {
            if (binary.Left is SemanticExpression.Local { Id: var shifted }
                && loads.TryGetValue(shifted, out var load)
                && ShiftedField(binary, shifted, cursor, fields) is { } shiftedField)
            {
                return PackedField(load, cursor, shiftedField, binary.Evidence);
            }

            if (binary.Operator is "==" or "!=" or "<" or "<=" or ">" or ">=" or "compare"
                && PackedSide(binary.Left, binary.Right, loads) is var (packed, other, onLeft)
                && packed is not null
                && fields.FindInstanceField(cursor.Element, 0) is { } head
                && IsLowHalf(other, head, fields))
            {
                var field = PackedField(packed, cursor, head, binary.Evidence);
                var rewritten = RewritePacked(other, cursor, loads, fields, ref failed);
                return onLeft
                    ? binary with { Left = field, Right = rewritten }
                    : binary with { Left = rewritten, Right = field };
            }

            return binary with
            {
                Left = RewritePacked(binary.Left, cursor, loads, fields, ref failed),
                Right = RewritePacked(binary.Right, cursor, loads, fields, ref failed)
            };
        }

        if (expression is SemanticExpression.Unary unary
            && unary.Operator == "truncate"
            && unary.Operand is SemanticExpression.Local { Id: var truncated }
            && loads.TryGetValue(truncated, out var truncatedLoad)
            && unary.Type is TypeConstraint.Integer { Width: var width }
            && fields.FindInstanceField(cursor.Element, 0) is { } low
            && TruncateMatches(low, width, fields))
        {
            return PackedField(truncatedLoad, cursor, low, unary.Evidence);
        }

        return expression switch
        {
            SemanticExpression.Unary inner => inner with
            {
                Operand = RewritePacked(inner.Operand, cursor, loads, fields, ref failed)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null
                    ? null
                    : RewritePacked(field.Receiver, cursor, loads, fields, ref failed)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is null
                    ? null
                    : RewritePacked(call.Receiver, cursor, loads, fields, ref failed),
                Arguments = RewritePacked(call.Arguments, cursor, loads, fields, ref failed)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewritePacked(intrinsic.Arguments, cursor, loads, fields, ref failed)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewritePacked(element.Array, cursor, loads, fields, ref failed),
                Index = RewritePacked(element.Index, cursor, loads, fields, ref failed),
                Second = element.Second is { } trailing ? RewritePacked(trailing, cursor, loads, fields, ref failed) : null
            },
            _ => MentioningPacked(expression, loads, ref failed)
        };
    }

    private static SemanticStatement RewritePackedAssign(
        SemanticStatement.Assign assign,
        Cursor cursor,
        IReadOnlyDictionary<int, PackedLoad> loads,
        IInstanceFieldLookup fields,
        ref bool failed)
    {
        var value = RewritePacked(assign.Value, cursor, loads, fields, ref failed);
        var target = RewritePacked(assign.Target, cursor, loads, fields, ref failed);
        if (!ReferenceEquals(value, assign.Value)
            && target is SemanticExpression.Local local
            && value is SemanticExpression.Field field)
        {
            target = local with { Type = field.Type };
        }

        return assign with { Target = target, Value = value };
    }

    /// <summary>没往下走的节点里若还点名打包值，就不能把游标删成下标。</summary>
    private static SemanticExpression MentioningPacked(
        SemanticExpression expression,
        IReadOnlyDictionary<int, PackedLoad> loads,
        ref bool failed)
    {
        if (SemanticExpressionWalk.All(expression).Any(inner =>
                inner is SemanticExpression.Local local && loads.ContainsKey(local.Id)))
        {
            failed = true;
        }

        return expression;
    }

    private static ImmutableArray<SemanticExpression> RewritePacked(
        ImmutableArray<SemanticExpression> expressions,
        Cursor cursor,
        IReadOnlyDictionary<int, PackedLoad> loads,
        IInstanceFieldLookup fields,
        ref bool failed)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewritePacked(builder[index], cursor, loads, fields, ref failed);
        }

        return builder.ToImmutable();
    }

    private static (PackedLoad? Packed, SemanticExpression Other, bool OnLeft) PackedSide(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, PackedLoad> loads)
    {
        if (left is SemanticExpression.Local { Id: var leftId } && loads.TryGetValue(leftId, out var leftLoad))
        {
            return (leftLoad, right, true);
        }

        if (right is SemanticExpression.Local { Id: var rightId } && loads.TryGetValue(rightId, out var rightLoad))
        {
            return (rightLoad, left, false);
        }

        return (null, left, false);
    }

    private static bool IsLowHalf(
        SemanticExpression other,
        InstanceFieldBinding head,
        IInstanceFieldLookup fields)
    {
        var headBits = FieldBits(head.Type);
        if (head.Type is TypeConstraint.ManagedValue { Type: var headKey })
        {
            if (fields.UnboxedInstanceSize(headKey) is not int size || size is < 1 or > 4)
            {
                return false;
            }

            headBits = size * 8;
        }

        if (headBits is not (8 or 16 or 32))
        {
            return false;
        }

        if (other.Type is TypeConstraint.Integer { Width: > 0 and var bits })
        {
            return bits <= headBits;
        }

        if (other.Type is TypeConstraint.Enum)
        {
            return true;
        }

        if (other.Type is TypeConstraint.ManagedValue { Type: var key }
            && head.Type is TypeConstraint.ManagedValue { Type: var headType }
            && TypeKey.SameDefinition(key, headType))
        {
            return true;
        }

        return SemanticConstants.TryInt64(other, out var constant)
            && constant >= -(1L << (headBits - 1))
            && constant < 1L << (headBits - 1);
    }

    /// <summary>
    /// <c>cmp w</c> 降成 <c>truncate</c>。低字段是枚举时类型是值类型而不是
    /// <c>Integer</c>，宽度要按未装箱大小算，算不出就按截断宽度本身（4 字节枚举）。
    /// </summary>
    private static bool TruncateMatches(
        InstanceFieldBinding field,
        int width,
        IInstanceFieldLookup fields)
    {
        if (FieldBits(field.Type) == width)
        {
            return true;
        }

        if (field.Type is not TypeConstraint.ManagedValue { Type: var key })
        {
            return false;
        }

        if (fields.UnboxedInstanceSize(key) is int bytes)
        {
            return bytes * 8 == width;
        }

        return width is 8 or 16 or 32;
    }

    private static int FieldBits(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 0 and var width } => width,
        TypeConstraint.Float { Width: > 0 and var width } => width,
        TypeConstraint.Enum { Underlying: { Width: > 0 and var width } } => width,
        _ => 0
    };

    private static SemanticExpression PackedField(
        PackedLoad load,
        Cursor cursor,
        InstanceFieldBinding binding,
        Evidence.EvidenceSet evidence) =>
        new SemanticExpression.Field(
            binding.Key,
            new SemanticExpression.Local(load.Id, load.Name, cursor.ElementType, evidence),
            false,
            binding.Type,
            evidence);

    private static SemanticExpression.Local IndexLocal(Cursor cursor, Evidence.EvidenceSet evidence) =>
        new(cursor.Id, "i", Int32(evidence), evidence);

    private static TypeConstraint.Integer Int32(Evidence.EvidenceSet evidence) =>
        new(32, Signedness.Signed, evidence);

    private static SemanticExpression IntConstant(int value, Evidence.EvidenceSet evidence) =>
        new SemanticExpression.Constant(value, Int32(evidence), evidence);

    private static SemanticExpression.Field Element(
        Cursor cursor,
        SemanticExpression index,
        InstanceFieldBinding binding,
        Evidence.EvidenceSet evidence) =>
        new SemanticExpression.Field(
            binding.Key,
            new SemanticExpression.ArrayElement(
                cursor.Array,
                index,
                cursor.ElementType,
                evidence),
            false,
            binding.Type,
            evidence);

    private static int? FieldWidth(TypeConstraint type) =>
        type is TypeConstraint.Enum { Underlying: var underlying } ? ScalarWidth(underlying) : ScalarWidth(type);

    private static int? ScalarWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: > 0 and var bits } => bits / 8,
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer { Width: > 0 and var bits } when bits % 8 == 0 => bits / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        _ => null
    };

    private static bool Mentions(SemanticMethod method, int local) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .Any(expression =>
                expression is SemanticExpression.Local candidate && candidate.Id == local);

    private static bool TryLong(object? value, out long result)
    {
        switch (value)
        {
            case int number:
                result = number;
                return true;
            case long number:
                result = number;
                return true;
            case uint number:
                result = number;
                return true;
            case ulong number:
                // 位移是无符号写的，负数按补码折回来。
                result = unchecked((long)number);
                return true;
            default:
                result = 0;
                return false;
        }
    }
}
