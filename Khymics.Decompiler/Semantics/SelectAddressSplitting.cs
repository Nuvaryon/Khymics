using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record SelectAddressSplittingResult(SemanticMethod Method, int Split);

/// <summary>
/// 撤销 LLVM <c>SimplifyCFG</c> / <c>InstCombine</c> 的条件地址选择（<c>csel</c> / 对齐 <c>orr</c> 选偏移）：
/// 源码里的 <c>if (axis == Axis.X) v.x += d; else if (axis == Axis.Y) v.y += d; else v.z += d;</c> 或
/// 展开后的 <c>v[i] = val</c> 会被编成单块里的：
/// <list type="bullet">
/// <item><c>p = ssa.select(c, addrA, addrB); load.unknown(p[, d])</c> —— 读按同一条件分配到两侧：<c>ssa.select(c, load(addrA, d), load(addrB, d))</c>；</item>
/// <item><c>p = ssa.select(c, addrA, addrB); [v = load(p); w = f(v);] store.unknown(w, p[, d])</c> —— 块按条件拆成
/// <c>if (c) { … addrA … } else { … addrB … }</c>，迭代剥开嵌套 <c>ssa.select</c>；</item>
/// <item><c>base + ssa.select(c, o1, o2)</c> / 对齐基址上的 <c>base | ssa.select(c, o1, o2)</c>（LLVM 已知低位为零时用
/// <c>orr</c> 替代 <c>add</c>）等价于 <c>ssa.select(c, base + o1, base + o2)</c>。</item>
/// </list>
/// 拆开之后每条臂上都是确定的静态字段 / 栈槽 / 数组地址，后续帧变量恢复与字段访问折叠自然落位。
/// </summary>
public static class SelectAddressSplitting
{
    public static SelectAddressSplittingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = method;
        var total = 0;

        // 先把纯读上的条件地址分配进 ssa.select（不改 CFG），随后迭代拆条件地址写 / 读改写。
        var loads = DistributeSelectedLoads(current);
        current = loads.Method;
        total += loads.Split;

        for (var round = 0; round < 8; round++)
        {
            var stores = SplitSelectedStoresOnce(current);
            if (stores.Split == 0)
            {
                break;
            }

            current = stores.Method;
            total += stores.Split;
        }

        return total == 0
            ? new SelectAddressSplittingResult(method, 0)
            : new SelectAddressSplittingResult(current, total);
    }

    private readonly record struct SelectedAddress(
        SemanticExpression Condition,
        SemanticExpression TrueAddress,
        long TrueOffsetDelta,
        SemanticExpression FalseAddress,
        long FalseOffsetDelta,
        int? SourceLocalId);

    private static SelectAddressSplittingResult DistributeSelectedLoads(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var split = 0;
        var rewritten = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    AccessWidth: > 0 and <= 8,
                    Arguments.Length: 1 or 2
                } load)
            {
                return expression;
            }

            var disp = 0L;
            if (load.Arguments.Length == 2 && !SemanticConstants.TryInt64(load.Arguments[1], out disp))
            {
                return expression;
            }

            var distributed = DistributeLoad(load, load.Arguments[0], disp, definitions, depth: 0);
            if (ReferenceEquals(distributed, load))
            {
                return expression;
            }

            split++;
            return distributed;
        });

        return split == 0
            ? new SelectAddressSplittingResult(method, 0)
            : new SelectAddressSplittingResult(rewritten, split);
    }

    private static SemanticExpression DistributeLoad(
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression address,
        long displacement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 4
            || TryUnpackSelectedAddress(address, definitions, out var selected) is false
            || !IsAddressLeafOrSelect(selected.TrueAddress, definitions, depth + 1)
            || !IsAddressLeafOrSelect(selected.FalseAddress, definitions, depth + 1))
        {
            return load;
        }

        var trueLoad = DistributeLoad(
            WithAddressAndDisplacement(load, selected.TrueAddress, displacement + selected.TrueOffsetDelta),
            selected.TrueAddress,
            displacement + selected.TrueOffsetDelta,
            definitions,
            depth + 1);
        var falseLoad = DistributeLoad(
            WithAddressAndDisplacement(load, selected.FalseAddress, displacement + selected.FalseOffsetDelta),
            selected.FalseAddress,
            displacement + selected.FalseOffsetDelta,
            definitions,
            depth + 1);
        return new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [selected.Condition, trueLoad, falseLoad],
            load.Type,
            load.Evidence);
    }

    private static SelectAddressSplittingResult SplitSelectedStoresOnce(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var nextBlockId = method.Blocks.Select(block => block.Id).DefaultIfEmpty(0).Max() + 1;
        var nextLocalId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;

        var newBlocks = new List<SemanticBlock>(method.Blocks.Count);
        var split = 0;

        foreach (var block in method.Blocks)
        {
            // 避免改动含间接分支（跳转表）的块尾终结符。
            if (block.Statements.IsDefaultOrEmpty
                || block.Statements[^1] is SemanticStatement.IndirectBranch
                || !TryFindSelectedStore(block, definitions, out var storeIndex, out var selected, out var addrArgIndex))
            {
                newBlocks.Add(block);
                continue;
            }

            // 收集紧贴写之前、仅服务于本次读-改-写（`*p = *p + value`）的纯局部定义。
            var startIndex = FindReadModifySliceStart(method, block, storeIndex, selected.SourceLocalId);

            // 核查条件式在切片起点之前未被改写（若条件依赖切片内部才定义的局部则无法提到分支前）。
            if (ConditionDependsOnSlice(selected.Condition, block.Statements, startIndex, storeIndex))
            {
                newBlocks.Add(block);
                continue;
            }

            var trueId = nextBlockId++;
            var falseId = nextBlockId++;
            var contId = nextBlockId++;

            var slice = block.Statements.AsSpan(startIndex, storeIndex - startIndex + 1);
            var storeEvidence = block.Statements[storeIndex].Evidence;

            var prefix = ImmutableArray.CreateBuilder<SemanticStatement>(startIndex + 1);
            for (var i = 0; i < startIndex; i++)
            {
                prefix.Add(block.Statements[i]);
            }

            prefix.Add(new SemanticStatement.ConditionalBranch(selected.Condition, trueId, falseId, storeEvidence));

            var trueStmts = BuildArmStatements(
                slice,
                addrArgIndex,
                selected.SourceLocalId,
                selected.Condition,
                armConditionValue: true,
                selected.TrueAddress,
                selected.TrueOffsetDelta,
                definitions,
                contId,
                storeEvidence,
                renameLocals: false,
                ref nextLocalId);

            var falseStmts = BuildArmStatements(
                slice,
                addrArgIndex,
                selected.SourceLocalId,
                selected.Condition,
                armConditionValue: false,
                selected.FalseAddress,
                selected.FalseOffsetDelta,
                definitions,
                contId,
                storeEvidence,
                renameLocals: true,
                ref nextLocalId);

            var contStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length - storeIndex - 1);
            for (var i = storeIndex + 1; i < block.Statements.Length; i++)
            {
                contStmts.Add(block.Statements[i]);
            }

            newBlocks.Add(new SemanticBlock(block.Id, prefix.ToImmutable(), block.ExceptionSuccessors));
            newBlocks.Add(new SemanticBlock(trueId, trueStmts, block.ExceptionSuccessors));
            newBlocks.Add(new SemanticBlock(falseId, falseStmts, block.ExceptionSuccessors));
            newBlocks.Add(new SemanticBlock(contId, contStmts.ToImmutable(), block.ExceptionSuccessors));
            split++;
        }

        if (split == 0)
        {
            return new SelectAddressSplittingResult(method, 0);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in newBlocks)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return new SelectAddressSplittingResult(result, split);
    }

    private static bool TryFindSelectedStore(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int storeIndex,
        out SelectedAddress selected,
        out int addrArgIndex)
    {
        storeIndex = -1;
        selected = default;
        addrArgIndex = 1;
        for (var i = 0; i < block.Statements.Length; i++)
        {
            if (block.Statements[i] is not SemanticStatement.StoreIntrinsic
                {
                    Name: "store.unknown" or "store.compound"
                } store)
            {
                continue;
            }

            var index = store.Name == "store.compound" ? 2 : 1;
            if (store.Arguments.Length <= index || store.Arguments.Length > index + 2)
            {
                continue;
            }

            if (store.Arguments.Length == index + 2 && !SemanticConstants.TryInt64(store.Arguments[index + 1], out _))
            {
                // 条件位移写：`store.unknown(val, base, cselect/ssa.select(cond, offTrue, offFalse))`
                // 等价于 `if (cond) store(val, base, offTrue) else store(val, base, offFalse)`。
                if (TrySelectOfConstants(store.Arguments[index + 1], definitions, out var dispCond, out var dispTrue, out var dispFalse)
                    && IsAddressLeafOrSelect(store.Arguments[index], definitions, depth: 0))
                {
                    var dispLocalId = store.Arguments[index + 1] is SemanticExpression.Local dispLocal ? dispLocal.Id : (int?)null;
                    storeIndex = i;
                    selected = new SelectedAddress(dispCond, store.Arguments[index], dispTrue, store.Arguments[index], dispFalse, dispLocalId);
                    addrArgIndex = index;
                    return true;
                }

                continue;
            }

            if (TryUnpackSelectedAddress(store.Arguments[index], definitions, out var candidate)
                && IsAddressLeafOrSelect(candidate.TrueAddress, definitions, depth: 0)
                && IsAddressLeafOrSelect(candidate.FalseAddress, definitions, depth: 0))
            {
                storeIndex = i;
                selected = candidate;
                addrArgIndex = index;
                return true;
            }
        }

        return false;
    }

    private static int FindReadModifySliceStart(
        SemanticMethod method,
        SemanticBlock block,
        int storeIndex,
        int? sourceLocalId)
    {
        if (sourceLocalId is not { } addrId)
        {
            return storeIndex;
        }

        // 记录整个方法里每个局部的所有使用次数，仅把在本块切片内自生自灭的局部并入分支。
        var totalUses = new Dictionary<int, int>();
        foreach (var candidateBlock in method.Blocks)
        {
            foreach (var stmt in candidateBlock.Statements)
            {
                var target = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } ? assigned : null;
                foreach (var node in SemanticExpressionWalk.All(stmt))
                {
                    if (node is SemanticExpression.Local local && !ReferenceEquals(node, target))
                    {
                        totalUses[local.Id] = totalUses.GetValueOrDefault(local.Id) + 1;
                    }
                }
            }
        }

        var sliceUses = new Dictionary<int, int>();
        void AddStatementUses(SemanticStatement stmt)
        {
            var target = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local assigned } ? assigned : null;
            foreach (var node in SemanticExpressionWalk.All(stmt))
            {
                if (node is SemanticExpression.Local local && !ReferenceEquals(node, target))
                {
                    sliceUses[local.Id] = sliceUses.GetValueOrDefault(local.Id) + 1;
                }
            }
        }

        AddStatementUses(block.Statements[storeIndex]);
        var start = storeIndex;
        while (start > 0 && storeIndex - start < 4)
        {
            var prev = block.Statements[start - 1];
            if (prev is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs }
                || target.Id == addrId
                || sliceUses.GetValueOrDefault(target.Id) == 0
                || sliceUses.GetValueOrDefault(target.Id) != totalUses.GetValueOrDefault(target.Id)
                || HasSideEffect(rhs))
            {
                break;
            }

            // 若这一句不直接读 addrId 且不经任何已入切片的局部，也没必要搬；这里 sliceUses[target.Id] > 0 已经证明它为切片供数，
            // 只要它依赖 addrId（如 load.unknown(addrId)）、中间算式（v0 = v1 + value），或是条件选择（cselect/ssa.select），一并迁入两臂。
            var mentionsAddr = SemanticExpressionWalk.All(rhs).Any(n => n is SemanticExpression.Local { Id: var id } && id == addrId);
            var isSelectDef = rhs is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" };
            if (!mentionsAddr && !isSelectDef && !MentionsLoadOf(block.Statements, start - 1, addrId))
            {
                break;
            }

            AddStatementUses(prev);
            start--;
        }

        return start;

        static bool MentionsLoadOf(ImmutableArray<SemanticStatement> stmts, int index, int id)
        {
            // 允许向前最多再看两步，判断 rhs 消费的局部是否来自 load(addrId)（例如 v1 = load(p); v0 = v1 + val; store(v0, p)）。
            var needed = SemanticExpressionWalk.All(stmts[index])
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            for (var j = index - 1; j >= Math.Max(0, index - 3); j--)
            {
                if (stmts[j] is SemanticStatement.Assign { Target: SemanticExpression.Local def, Value: var value }
                    && needed.Contains(def.Id))
                {
                    if (SemanticExpressionWalk.All(value).Any(n => n is SemanticExpression.Local { Id: var used } && used == id))
                    {
                        return true;
                    }

                    foreach (var local in SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>())
                    {
                        needed.Add(local.Id);
                    }
                }
            }

            return false;
        }
    }

    private static bool HasSideEffect(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node =>
            node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Lambda
            || node is SemanticExpression.RuntimeIntrinsic { Name: var name }
                && (name.StartsWith("call.", StringComparison.Ordinal)
                    || name.StartsWith("store.", StringComparison.Ordinal)
                    || name.StartsWith("il2cpp.", StringComparison.Ordinal)));

    private static bool ConditionDependsOnSlice(
        SemanticExpression condition,
        ImmutableArray<SemanticStatement> statements,
        int startIndex,
        int storeIndex)
    {
        var defined = new HashSet<int>();
        for (var i = startIndex; i <= storeIndex; i++)
        {
            if (statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local local })
            {
                defined.Add(local.Id);
            }
        }

        return defined.Count > 0
            && SemanticExpressionWalk.All(condition).Any(node => node is SemanticExpression.Local local && defined.Contains(local.Id));
    }

    private static ImmutableArray<SemanticStatement> BuildArmStatements(
        ReadOnlySpan<SemanticStatement> slice,
        int storeAddrArgIndex,
        int? sourceLocalId,
        SemanticExpression branchCondition,
        bool armConditionValue,
        SemanticExpression armAddress,
        long offsetDelta,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int contId,
        EvidenceSet branchEvidence,
        bool renameLocals,
        ref int nextLocalId)
    {
        var renames = new Dictionary<int, int>();
        if (renameLocals)
        {
            for (var i = 0; i < slice.Length - 1; i++)
            {
                if (slice[i] is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                {
                    renames[local.Id] = nextLocalId++;
                }
            }
        }

        var builder = ImmutableArray.CreateBuilder<SemanticStatement>(slice.Length + 1);
        for (var i = 0; i < slice.Length; i++)
        {
            var stmt = slice[i];
            var isStore = i == slice.Length - 1;
            var rewritten = RewriteArmStatement(stmt, isStore, storeAddrArgIndex, sourceLocalId, branchCondition, armConditionValue, armAddress, offsetDelta, definitions, renames);
            builder.Add(rewritten);
        }

        builder.Add(new SemanticStatement.Branch(contId, branchEvidence));
        return builder.ToImmutable();
    }

    private static SemanticStatement RewriteArmStatement(
        SemanticStatement statement,
        bool isTargetStore,
        int storeAddrArgIndex,
        int? sourceLocalId,
        SemanticExpression branchCondition,
        bool armConditionValue,
        SemanticExpression armAddress,
        long offsetDelta,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, int> renames)
    {
        var current = statement;
        if (isTargetStore && current is SemanticStatement.StoreIntrinsic store)
        {
            var existingDisp = store.Arguments.Length == storeAddrArgIndex + 2
                && SemanticConstants.TryInt64(store.Arguments[storeAddrArgIndex + 1], out var d)
                    ? d
                    : 0L;
            var totalDisp = existingDisp + offsetDelta;
            var (baseAddr, combinedDisp) = PeelConstantAdd(armAddress, totalDisp, definitions);
            current = WithStoreAddressAndDisplacement(store, storeAddrArgIndex, baseAddr, combinedDisp);
        }

        return SemanticExpressionMap.Map(current, expression =>
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var selectCond, var whenTrue, var whenFalse]
                }
                && TryMatchConditionPolarity(selectCond, branchCondition, out var samePolarity))
            {
                return (samePolarity ? armConditionValue : !armConditionValue) ? whenTrue : whenFalse;
            }

            if (expression is SemanticExpression.Local local && renames.TryGetValue(local.Id, out var renamed))
            {
                return local with { Id = renamed };
            }

            if (sourceLocalId is { } addrId
                && expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments.Length: 1 or 2
                } load
                && load.Arguments[0] is SemanticExpression.Local { Id: var used }
                && used == addrId)
            {
                var existingDisp = load.Arguments.Length == 2
                    && SemanticConstants.TryInt64(load.Arguments[1], out var d)
                        ? d
                        : 0L;
                var (baseAddr, combinedDisp) = PeelConstantAdd(armAddress, existingDisp + offsetDelta, definitions);
                return WithAddressAndDisplacement(load, baseAddr, combinedDisp);
            }

            return expression;
        });
    }

    private static bool TryMatchConditionPolarity(
        SemanticExpression selectCondition,
        SemanticExpression branchCondition,
        out bool samePolarity)
    {
        if (SemanticDefinitions.StructurallyEqual(selectCondition, branchCondition))
        {
            samePolarity = true;
            return true;
        }

        if (selectCondition is SemanticExpression.Unary { Operator: "!", Operand: var negSel }
            && SemanticDefinitions.StructurallyEqual(negSel, branchCondition))
        {
            samePolarity = false;
            return true;
        }

        if (branchCondition is SemanticExpression.Unary { Operator: "!", Operand: var negBranch }
            && SemanticDefinitions.StructurallyEqual(selectCondition, negBranch))
        {
            samePolarity = false;
            return true;
        }

        samePolarity = false;
        return false;
    }

    private static bool TryUnpackSelectedAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SelectedAddress selected)
    {
        selected = default;
        int? sourceLocalId = null;
        var current = expression;
        for (var depth = 0; depth < 4 && current is SemanticExpression.Local local; depth++)
        {
            if (!definitions.TryGetValue(local.Id, out var def))
            {
                break;
            }

            sourceLocalId ??= local.Id;
            current = def;
        }

        // 1. 直接 ssa.select / cselect(cond, trueAddr, falseAddr)
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var cond, var whenTrue, var whenFalse]
            })
        {
            selected = new SelectedAddress(cond, whenTrue, 0, whenFalse, 0, sourceLocalId);
            return true;
        }

        // 2. base + ssa.select(cond, o1, o2) / ptr.add(base, ssa.select(cond, o1, o2))
        if (TryBaseAndSelectedOffset(current, definitions, isBitwiseOr: false, out var addBase, out var addCond, out var addT, out var addF))
        {
            selected = new SelectedAddress(addCond, addBase, addT, addBase, addF, sourceLocalId);
            return true;
        }

        // 3. 对齐基址上的 base | ssa.select(cond, o1, o2)（如 SlicedFilledImage 的 `(long)vector2 | (flag3 ? 0L : 4L)`）
        if (TryBaseAndSelectedOffset(current, definitions, isBitwiseOr: true, out var orBase, out var orCond, out var orT, out var orF)
            && orT >= 0
            && orF >= 0
            && ((orT | orF) & ~15L) == 0
            && IsAlignedForOr(orBase, orT | orF, definitions))
        {
            selected = new SelectedAddress(orCond, orBase, orT, orBase, orF, sourceLocalId);
            return true;
        }

        return false;
    }

    private static bool TryBaseAndSelectedOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool isBitwiseOr,
        out SemanticExpression baseAddress,
        out SemanticExpression condition,
        out long trueOffset,
        out long falseOffset)
    {
        baseAddress = null!;
        condition = null!;
        trueOffset = 0;
        falseOffset = 0;

        SemanticExpression left;
        SemanticExpression right;
        if (isBitwiseOr)
        {
            if (expression is not SemanticExpression.Binary { Operator: "|" } orBinary)
            {
                return false;
            }

            left = orBinary.Left;
            right = orBinary.Right;
        }
        else if (expression is SemanticExpression.Binary { Operator: "+" } addBinary)
        {
            left = addBinary.Left;
            right = addBinary.Right;
        }
        else if (expression is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var a, var b] })
        {
            left = a;
            right = b;
        }
        else
        {
            return false;
        }

        if (TrySelectOfConstants(right, definitions, out condition, out trueOffset, out falseOffset))
        {
            baseAddress = PeelCastToPointer(left);
            return true;
        }

        if (TrySelectOfConstants(left, definitions, out condition, out trueOffset, out falseOffset))
        {
            baseAddress = PeelCastToPointer(right);
            return true;
        }

        return false;
    }

    private static SemanticExpression PeelCastToPointer(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend", Operand: var inner }
        && inner.Type is TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef or TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            ? inner
            : expression;

    private static bool TrySelectOfConstants(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression condition,
        out long trueValue,
        out long falseValue)
    {
        condition = null!;
        trueValue = 0;
        falseValue = 0;

        var current = expression;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend", Operand: var inner })
            {
                current = inner;
                continue;
            }

            if (current is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var def))
            {
                current = def;
                continue;
            }

            break;
        }

        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var cond, var whenTrue, var whenFalse]
            }
            || !SemanticConstants.TryInt64(whenTrue, out trueValue)
            || !SemanticConstants.TryInt64(whenFalse, out falseValue)
            || trueValue == falseValue)
        {
            return false;
        }

        condition = cond;
        return true;
    }

    private static bool IsAlignedForOr(
        SemanticExpression baseAddress,
        long mask,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (mask == 0)
        {
            return true;
        }

        var (root, offset) = PeelConstantAdd(baseAddress, 0, definitions);
        if (root is SemanticExpression.Local { PreferredName: "sp" })
        {
            return (offset & mask) == 0;
        }

        if (root.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue)
        {
            return mask < 8 && (offset & mask) == 0;
        }

        return false;
    }

    private static bool IsAddressLeafOrSelect(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 5)
        {
            return false;
        }

        if (expression is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined))
        {
            return IsAddressLeafOrSelect(defined, definitions, depth + 1);
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [_, var whenTrue, var whenFalse]
            })
        {
            return IsAddressLeafOrSelect(whenTrue, definitions, depth + 1)
                && IsAddressLeafOrSelect(whenFalse, definitions, depth + 1);
        }

        var (root, _) = PeelConstantAdd(expression, 0, definitions);
        return root switch
        {
            SemanticExpression.Parameter param =>
                param.Type is TypeConstraint.ManagedByRef or TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.NativePointer
                || ByRefParameterAccessFolding.IsByRef(param),
            SemanticExpression.Field => true,
            SemanticExpression.ArrayElement => true,
            SemanticExpression.Local { PreferredName: "sp" or "x29" } => true,
            SemanticExpression.Local { Type: TypeConstraint.ManagedByRef or TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.NativePointer } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "frame.slot" or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback } => true,
            _ => false
        };
    }

    private static (SemanticExpression Base, long Offset) PeelConstantAdd(
        SemanticExpression expression,
        long initialOffset,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        var current = expression;
        var offset = initialOffset;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Binary { Operator: "+" } add)
            {
                if (SemanticConstants.TryInt64(add.Right, out var rightConst))
                {
                    offset += rightConst;
                    current = add.Left;
                    continue;
                }

                if (SemanticConstants.TryInt64(add.Left, out var leftConst))
                {
                    offset += leftConst;
                    current = add.Right;
                    continue;
                }
            }
            else if (current is SemanticExpression.Binary { Operator: "-" } sub
                && SemanticConstants.TryInt64(sub.Right, out var subConst))
            {
                offset -= subConst;
                current = sub.Left;
                continue;
            }
            else if (current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] })
            {
                if (SemanticConstants.TryInt64(second, out var secondConst))
                {
                    offset += secondConst;
                    current = first;
                    continue;
                }

                if (SemanticConstants.TryInt64(first, out var firstConst))
                {
                    offset += firstConst;
                    current = second;
                    continue;
                }
            }
            else if (definitions is not null
                && current is SemanticExpression.Local { PreferredName: not ("sp" or "x29") } local
                && definitions.TryGetValue(local.Id, out var defined)
                && defined is SemanticExpression.Binary { Operator: "+" or "-" } or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" })
            {
                current = defined;
                continue;
            }

            break;
        }

        return (current, offset);
    }

    private static SemanticExpression.RuntimeIntrinsic WithAddressAndDisplacement(
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression address,
        long displacement)
    {
        if (displacement == 0)
        {
            return load with { Arguments = [address] };
        }

        var dispExpr = new SemanticExpression.Constant(
            (ulong)displacement,
            new TypeConstraint.Integer(64, Signedness.Unknown, load.Evidence),
            load.Evidence);
        return load with { Arguments = [address, dispExpr] };
    }

    private static SemanticStatement.StoreIntrinsic WithStoreAddressAndDisplacement(
        SemanticStatement.StoreIntrinsic store,
        int addrArgIndex,
        SemanticExpression address,
        long displacement)
    {
        var args = ImmutableArray.CreateBuilder<SemanticExpression>(addrArgIndex + (displacement == 0 ? 1 : 2));
        for (var i = 0; i < addrArgIndex; i++)
        {
            args.Add(store.Arguments[i]);
        }

        args.Add(address);
        if (displacement != 0)
        {
            args.Add(new SemanticExpression.Constant(
                (ulong)displacement,
                new TypeConstraint.Integer(64, Signedness.Unknown, store.Evidence),
                store.Evidence));
        }

        return store with { Arguments = args.ToImmutable() };
    }
}
