using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// <c>cmp x20, #0; csel x9, xzr, x21, eq; cbz x20, L</c>：选择和分支测的是同一个条件，分支之后走哪条臂已经定了。
/// 单赋值的 <c>x = select(c, a, b)</c> 用在 <c>if (c)</c> 的真臂支配的块里就是 a，假臂支配的块里就是 b。
/// 后面按帧地址恢复变量时才看得出这次写落在哪（<c>x = c ? 0 : sp + 32; if (!c) *x = v</c>，<c>MaxMediationAdapter.BuildAdInfo</c>）。
/// 条件里的局部都只赋值一次，选择那一刻和分支那一刻读到的是同一个值。
/// </summary>
public static class GuardedSelectFolding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        return DropDeadArms(FoldGuarded(method, definitions), definitions);
    }

    private static SemanticMethod FoldGuarded(SemanticMethod method, Dictionary<int, SemanticExpression> definitions)
    {
        var selects = definitions
            .Where(pair => IsSelect(pair.Value) is { Arguments: [var test, _, _] }
                && Stable(test, definitions))
            .ToDictionary(pair => pair.Key, pair => IsSelect(pair.Value)!);

        var predecessors = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                predecessors[successor] = predecessors.GetValueOrDefault(successor) + 1;
            }
        }

        var guards = new List<(SemanticExpression Test, int Block, int BranchBlock)>();
        var branchSelects = new Dictionary<(int BranchBlock, int LocalId), SemanticExpression.RuntimeIntrinsic>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch { TrueBlock: var whenTrue, FalseBlock: var whenFalse } branch && whenTrue != whenFalse)
            {
                // 只有这条边进来的块，才是这个条件定了的地方。
                if (predecessors.GetValueOrDefault(whenTrue) == 1)
                {
                    guards.Add((branch.Condition, whenTrue, block.Id));
                }

                if (predecessors.GetValueOrDefault(whenFalse) == 1)
                {
                    guards.Add((Negated(branch.Condition), whenFalse, block.Id));
                }

                // 即使局部在方法其它地方也有定义（例如循环体内每轮赋值），只要在分支所在块内定义了 `x = select(c, a, b)`
                // 且到块尾分支之间未重定义 x / c / a / b，该局部对这条分支两侧的支配子树仍确定是 a 或 b。
                CollectSameBlockSelects(block, definitions, branchSelects);
            }
        }

        if (guards.Count == 0)
        {
            return method;
        }

        var dominators = SemanticDominators.Compute(method);
        var localWriteBlocks = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    if (!localWriteBlocks.TryGetValue(target.Id, out var set))
                    {
                        set = [];
                        localWriteBlocks[target.Id] = set;
                    }

                    set.Add(block.Id);
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var known = guards.Where(guard => dominators.Dominates(guard.Block, block.Id)).ToList();
            if (known.Count == 0)
            {
                continue;
            }

            var changed = false;
            var statements = block.Statements.ToBuilder();
            var overwrittenInBlock = new HashSet<int>();
            for (var index = 0; index < statements.Count; index++)
            {
                var currentStmt = statements[index];
                var next = SemanticExpressionRewrite.StatementReads(currentStmt, expression =>
                {
                    if (expression is SemanticExpression.Local local)
                    {
                        if (selects.TryGetValue(local.Id, out var singleSelect))
                        {
                            foreach (var guard in known)
                            {
                                var match = MatchGuard(guard.Test, singleSelect.Arguments[0], definitions);
                                if (match > 0)
                                {
                                    return singleSelect.Arguments[1];
                                }

                                if (match < 0)
                                {
                                    return singleSelect.Arguments[2];
                                }
                            }
                        }
                        else if (!overwrittenInBlock.Contains(local.Id))
                        {
                            foreach (var guard in known)
                            {
                                if (branchSelects.TryGetValue((guard.BranchBlock, local.Id), out var localSelect)
                                    && IsUnmodifiedOnGuardedSubtree(local.Id, localSelect, guard.Block, block.Id, dominators, localWriteBlocks))
                                {
                                    var match = MatchGuard(guard.Test, localSelect.Arguments[0], definitions);
                                    if (match > 0)
                                    {
                                        return localSelect.Arguments[1];
                                    }

                                    if (match < 0)
                                    {
                                        return localSelect.Arguments[2];
                                    }
                                }
                            }
                        }
                    }
                    else if (IsSelect(expression) is { Arguments: [var inlineCond, var inlineTrue, var inlineFalse] }
                        && Stable(inlineCond, definitions))
                    {
                        foreach (var guard in known)
                        {
                            var match = MatchGuard(guard.Test, inlineCond, definitions);
                            if (match > 0)
                            {
                                return inlineTrue;
                            }

                            if (match < 0)
                            {
                                return inlineFalse;
                            }
                        }
                    }

                    return expression;
                });
                changed |= !ReferenceEquals(next, currentStmt);
                statements[index] = next;

                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local assigned })
                {
                    overwrittenInBlock.Add(assigned.Id);
                }
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// IL 求值栈上的值跨分支时，il2cpp 把它溢出到初值为 NULL / 0 的 <c>G_B</c> 变量，<c>this.n += a?.b ?? 0</c> 就成了
    /// <c>csel x23, xzr, x19, eq; csel w10, wzr, w10, eq; cbz x21, L</c>，<c>L</c> 那条路一进去就把这两个局部重新赋值。
    /// 选中常量的那条路上这个值没人读，这个局部只是另一条臂的值。局部有两处定义（φ 拷贝在 <c>L</c> 上），所以单定义的那条规则够不着。
    /// </summary>
    private static SemanticMethod DropDeadArms(SemanticMethod method, Dictionary<int, SemanticExpression> definitions)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var successors = SemanticReachability.LivenessSuccessors(method.Blocks);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch { TrueBlock: var whenTrue, FalseBlock: var whenFalse } branch || whenTrue == whenFalse)
            {
                continue;
            }

            var statements = block.Statements;
            for (var index = statements.Length - 2; index >= 0; index--)
            {
                if (statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var rawSelect
                    } assign
                    || IsSelect(rawSelect) is not { Arguments: [var test, var first, var second] }
                    || !Stable(test, definitions)
                    || statements.Skip(index + 1).Any(statement => Reads(statement, target.Id)))
                {
                    continue;
                }

                var match = MatchGuard(branch.Condition, test, definitions);
                var kept = match > 0
                    ? LiveAt(whenTrue, target.Id, blocks, successors) ? LiveAt(whenFalse, target.Id, blocks, successors) ? null : first : second
                    : match < 0
                        ? LiveAt(whenFalse, target.Id, blocks, successors) ? LiveAt(whenTrue, target.Id, blocks, successors) ? null : first : second
                        : null;
                if (kept is not null)
                {
                    statements = statements.SetItem(index, assign with { Value = kept });
                }
            }

            if (statements != block.Statements)
            {
                rewritten[block.Id] = block with { Statements = statements };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool Reads(SemanticStatement statement, int local)
    {
        var uses = new Dictionary<int, int>();
        SemanticSubstitution.CountUses(statement, uses);
        return uses.ContainsKey(local);
    }

    /// <summary>从这个块开始往下走，这个局部的当前值会不会在被整句覆盖之前读到。</summary>
    private static bool LiveAt(
        int start,
        int local,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int[]> successors)
    {
        var visited = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(start);
        while (pending.TryPop(out var id))
        {
            if (!visited.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            var killed = false;
            foreach (var statement in block.Statements)
            {
                if (Reads(statement, local))
                {
                    return true;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local written } && written.Id == local)
                {
                    killed = true;
                    break;
                }
            }

            // 块里随时可能抛异常进落地点，整句覆盖也挡不住落地点读到旧值。
            if (killed && block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                continue;
            }

            foreach (var successor in successors.GetValueOrDefault(id, []))
            {
                pending.Push(successor);
            }
        }

        return false;
    }

    /// <summary>
    /// 写回留下的地址再加减常数（<c>str x0, [x20, #0x30]!; sub x20, x20, #8</c> 接着把前一个字段的地址当 this 交出去）：
    /// 这个局部也是地址，写成基址加总位移，后面按字段认接收者的趟才看得出它是哪个字段（不然写回那一半被认成字段的值，减 8 成了算术）。
    /// </summary>
    public static SemanticMethod FlattenWritebackOffsets(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.Binary { Operator: "+" or "-", Left: SemanticExpression.Local address, Right: var step } binary
                    } assign
                    && SemanticConstants.TryInt64(step, out var delta)
                    && definitions.TryGetValue(address.Id, out var defined)
                    && defined is SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback, Arguments: [var root, var first] }
                    && root is SemanticExpression.Parameter or SemanticExpression.Local
                    && (root is SemanticExpression.Parameter || definitions.ContainsKey(((SemanticExpression.Local)root).Id))
                    && SemanticConstants.TryInt64(first, out var written))
                {
                    var total = written + (binary.Operator == "+" ? delta : -delta);
                    statements = statements.SetItem(index, assign with
                    {
                        Value = new SemanticExpression.RuntimeIntrinsic(
                            "ptr.add",
                            [root, new SemanticExpression.Constant(total, first.Type, binary.Evidence)],
                            binary.Type,
                            binary.Evidence)
                    });
                    rewritten[block.Id] = block with { Statements = statements };
                }
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression.RuntimeIntrinsic? IsSelect(SemanticExpression expression) =>
        PeelCast(expression) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments.Length: 3 } select
            ? select
            : null;

    private static SemanticExpression PeelCast(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" or "int_convert" or "zero_extend" or "sign_extend" or "to_pointer" } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static void CollectSameBlockSelects(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<(int BranchBlock, int LocalId), SemanticExpression.RuntimeIntrinsic> result)
    {
        var statements = block.Statements;
        for (var i = 0; i < statements.Length - 1; i++)
        {
            if (statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                || definitions.ContainsKey(target.Id)
                || IsSelect(value) is not { Arguments: [var test, var trueArm, var falseArm] } select)
            {
                continue;
            }

            var referenced = new HashSet<int> { target.Id };
            foreach (var node in SemanticExpressionWalk.All(test)
                .Concat(SemanticExpressionWalk.All(trueArm))
                .Concat(SemanticExpressionWalk.All(falseArm)))
            {
                if (node is SemanticExpression.Local loc)
                {
                    referenced.Add(loc.Id);
                }
            }

            var clobbered = false;
            for (var j = i + 1; j < statements.Length - 1; j++)
            {
                if (statements[j] is SemanticStatement.Assign { Target: SemanticExpression.Local written }
                    && referenced.Contains(written.Id))
                {
                    clobbered = true;
                    break;
                }
            }

            if (!clobbered)
            {
                result[(block.Id, target.Id)] = select;
            }
        }
    }

    private static bool IsUnmodifiedOnGuardedSubtree(
        int targetLocalId,
        SemanticExpression.RuntimeIntrinsic select,
        int guardBlockId,
        int useBlockId,
        SemanticDominators dominators,
        IReadOnlyDictionary<int, HashSet<int>> localWriteBlocks)
    {
        var locals = new HashSet<int> { targetLocalId };
        foreach (var node in SemanticExpressionWalk.All(select))
        {
            if (node is SemanticExpression.Local loc)
            {
                locals.Add(loc.Id);
            }
        }

        foreach (var id in locals)
        {
            if (!localWriteBlocks.TryGetValue(id, out var writeBlocks))
            {
                continue;
            }

            foreach (var writeBlock in writeBlocks)
            {
                if (writeBlock != useBlockId && dominators.Dominates(guardBlockId, writeBlock))
                {
                    return false;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 判断分支守卫条件 <paramref name="guardTest"/> 与选择条件 <paramref name="selectCond"/> 是否表达同一个真值或相反真值：
    /// 穿透单赋值局部拷贝（如 <c>x8 = (1 &amp; x0); if (x8 == 0)</c> 对 <c>select(x0, a, b)</c>），规约常见布尔/零值比较形态。
    /// 返回 +1 表示同真、-1 表示互逆、0 表示无关。
    /// </summary>
    private static int MatchGuard(
        SemanticExpression guardTest,
        SemanticExpression selectCond,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var left = CanonicalTruth(guardTest, definitions);
        var right = CanonicalTruth(selectCond, definitions);
        if (!SemanticDefinitions.StructurallyEqual(left.Atom, right.Atom))
        {
            return 0;
        }

        return left.Negated == right.Negated ? 1 : -1;
    }

    private static (SemanticExpression Atom, bool Negated) CanonicalTruth(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var negated = false;
        var current = expression;
        var visited = new HashSet<int>();
        for (var step = 0; step < 12; step++)
        {
            current = PeelCast(current);
            if (current is SemanticExpression.Local { Id: var id }
                && visited.Add(id)
                && definitions.TryGetValue(id, out var defined)
                && IsPureTruthDefinition(defined))
            {
                current = defined;
                continue;
            }

            if (current is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
            {
                negated = !negated;
                current = inner;
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "&", Left: var andLeft, Right: var andRight })
            {
                if (SemanticConstants.TryInt64(andLeft, out var m1) && m1 == 1 && IsBooleanLike(andRight, definitions))
                {
                    current = andRight;
                    continue;
                }

                if (SemanticConstants.TryInt64(andRight, out var m2) && m2 == 1 && IsBooleanLike(andLeft, definitions))
                {
                    current = andLeft;
                    continue;
                }
            }

            if (current is SemanticExpression.Binary { Operator: "==" or "!=" } eq)
            {
                var isNotEqual = eq.Operator == "!=";
                if (TryExtractBoolOrZeroConstant(eq.Right, out var rightZero, out var rightOne))
                {
                    if (rightZero)
                    {
                        negated = isNotEqual ? negated : !negated;
                        current = eq.Left;
                        continue;
                    }

                    if (rightOne && IsBooleanLike(eq.Left, definitions))
                    {
                        negated = isNotEqual ? !negated : negated;
                        current = eq.Left;
                        continue;
                    }
                }
                else if (TryExtractBoolOrZeroConstant(eq.Left, out var leftZero, out var leftOne))
                {
                    if (leftZero)
                    {
                        negated = isNotEqual ? negated : !negated;
                        current = eq.Right;
                        continue;
                    }

                    if (leftOne && IsBooleanLike(eq.Right, definitions))
                    {
                        negated = isNotEqual ? !negated : negated;
                        current = eq.Right;
                        continue;
                    }
                }

                if (isNotEqual)
                {
                    negated = !negated;
                    current = eq with { Operator = "==" };
                }

                break;
            }

            if (current is SemanticExpression.Binary { Operator: ">=" or ">" } rel
                && rel.Left.Type is not TypeConstraint.Float
                && rel.Right.Type is not TypeConstraint.Float)
            {
                negated = !negated;
                current = rel with { Operator = rel.Operator == ">=" ? "<" : "<=" };
                break;
            }

            break;
        }

        return (current, negated);
    }

    private static bool IsPureTruthDefinition(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Unary { Operator: "!" or "not" or "cast" or "int_convert" or "zero_extend" or "sign_extend" } => true,
            SemanticExpression.Binary { Operator: "&" or "==" or "!=" or "<" or "<=" or ">" or ">=" } => true,
            _ => false
        };

    private static bool IsBooleanLike(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var peeled = PeelCast(expr);
        if (peeled.Type is TypeConstraint.Integer { Width: 1 } or TypeConstraint.ManagedValue { Type.Name: "Boolean" })
        {
            return true;
        }

        if (peeled is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "&&" or "||" }
            or SemanticExpression.Unary { Operator: "!" or "not" })
        {
            return true;
        }

        return peeled is SemanticExpression.Local { Id: var id }
            && definitions.TryGetValue(id, out var defined)
            && defined is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" };
    }

    private static bool TryExtractBoolOrZeroConstant(SemanticExpression expr, out bool isZero, out bool isOne)
    {
        isZero = false;
        isOne = false;
        var peeled = PeelCast(expr);
        if (peeled is SemanticExpression.Constant { Value: bool b })
        {
            isZero = !b;
            isOne = b;
            return true;
        }

        if (peeled is SemanticExpression.Constant { Value: null })
        {
            isZero = true;
            return true;
        }

        if (SemanticConstants.TryInt64(peeled, out var n))
        {
            if (n == 0)
            {
                isZero = true;
                return true;
            }

            if (n == 1)
            {
                isOne = true;
                return true;
            }
        }

        return false;
    }

    private static bool Stable(SemanticExpression test, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticExpressionWalk.All(test).All(node => node switch
        {
            SemanticExpression.Local local => definitions.ContainsKey(local.Id),
            SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Binary or SemanticExpression.Unary => true,
            _ => false
        });

    private static SemanticExpression Negated(SemanticExpression test) =>
        test is SemanticExpression.Binary { Operator: "==" or "!=" } compare
            ? compare with { Operator = compare.Operator == "==" ? "!=" : "==" }
            : new SemanticExpression.Unary("!", test, test.Type, test.Evidence);
}
