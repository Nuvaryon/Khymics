using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 结果被丢掉、而同一条 <c>bl</c> 紧接着又在后面被求值的那份调用拷贝。
///
/// 一条机器指令在一段直线代码里只执行一次（ISA 事实）。HFA 返回被 lifting 拆成两次、
/// 前向代入把定义式抄进使用点之后，语义 IR 里会出现 <c>s.StateColor(); x.color = s.StateColor();</c>：
/// 两份同一指令地址的调用，前一份结果没人要。删掉前一份，求值次数才回到一次。
///
/// 地址相同只在同一份拷贝里成立：结构化会整段复制区域（尾部复制、goto 清理），复制品共享证据。
/// 所以只看<b>路径局部</b>：后一份必须在同一直线区域（同块，或经无条件跳转进入、只有这一个前驱的后继块），
/// 在每条路径上都会被求值（不在 lambda、短路运算、条件选择的分支里），是那条语句里最先求值的副作用，
/// 两份之间没有任何别的副作用——这样删掉前一份只是把那一次求值挪到后一份的位置，不可观察。
/// void 调用不收：正常路径与 finally 落地点各一次的同形 Dispose 不是拷贝。
/// </summary>
public static class DiscardedCallCopies
{
    private const int MaxLookahead = 12;

    /// <returns>可以删掉的 <c>(块号, 语句下标)</c>。</returns>
    public static HashSet<(int Block, int Index)> Find(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var found = new HashSet<(int Block, int Index)>();
        if (!HasRepeatedCallSite(method))
        {
            return found;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessorCounts = PredecessorCounts(method);
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Expression { Value: SemanticExpression.Call discarded }
                    && IsCandidate(discarded)
                    && IsFollowedByTheSameEvaluation(discarded, block, index, blocks, predecessorCounts))
                {
                    found.Add((block.Id, index));
                }
            }
        }

        return found;
    }

    private static bool IsCandidate(SemanticExpression.Call call) =>
        !InlinedAccessorPurity.IsPureLoad(call)
        && call.Type is not TypeConstraint.ManagedValue { Type.Name: "Void" }
        && CallSite(call) is { Count: > 0 };

    private static bool IsFollowedByTheSameEvaluation(
        SemanticExpression.Call discarded,
        SemanticBlock block,
        int index,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, int> predecessorCounts)
    {
        var site = CallSite(discarded)!;
        var operands = OperandSlots(discarded);
        var current = block;
        var position = index + 1;
        var seenBlocks = new HashSet<int> { block.Id };
        for (var steps = 0; steps < MaxLookahead; steps++)
        {
            if (position >= current.Statements.Length)
            {
                return false;
            }

            var statement = current.Statements[position];
            if (statement is SemanticStatement.Branch jump)
            {
                // 直线区域：无条件跳进只有这一个前驱的块，并且不跨异常区域。
                if (!blocks.TryGetValue(jump.TargetBlock, out var next)
                    || predecessorCounts.GetValueOrDefault(next.Id) != 1
                    || !seenBlocks.Add(next.Id)
                    || !SameExceptionSuccessors(current, next))
                {
                    return false;
                }

                current = next;
                position = 0;
                continue;
            }

            if (SemanticAbi.IsPlaceholderStatement(statement))
            {
                position++;
                continue;
            }

            if (FirstEvaluatedEffect(statement) is SemanticExpression.Call first
                && SameCall(first, discarded)
                && CallSite(first) is { } other
                && other.SetEquals(site))
            {
                return true;
            }

            // 中间夹了别的副作用：挪动求值位置就可能被看见。
            // 中间改写了实参用到的局部：两份看到的不是同一组操作数，不能当成同一次求值。
            if (HasEffect(statement) || Redefines(statement, operands))
            {
                return false;
            }

            position++;
        }

        return false;
    }

    /// <summary>
    /// 按求值顺序（接收者、实参从左到右，再到调用本身）这条语句里第一个有副作用的节点；
    /// 第一个副作用落在条件求值的位置上时返回 null。
    /// </summary>
    private static SemanticExpression? FirstEvaluatedEffect(SemanticStatement statement)
    {
        IEnumerable<SemanticExpression> roots = statement switch
        {
            SemanticStatement.Assign assign => [.. TargetOperands(assign.Target), assign.Value],
            SemanticStatement.Expression expression => [expression.Value],
            SemanticStatement.Return { Value: { } value } => [value],
            SemanticStatement.ConditionalBranch branch => [branch.Condition],
            _ => []
        };
        foreach (var root in roots)
        {
            if (FirstEffect(root, out var conditional) is { } effect)
            {
                return conditional ? null : effect;
            }

            if (conditional)
            {
                return null;
            }
        }

        return null;
    }

    private static IEnumerable<SemanticExpression> TargetOperands(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Field { Receiver: { } receiver } => [receiver],
            SemanticExpression.ArrayElement element => element.Second is { } trailing ? [element.Array, element.Index, trailing] : [element.Array, element.Index],
            _ => []
        };

    /// <summary>后序（子先于父）找第一个副作用节点；碰到条件求值的子树就停，并报告 conditional。</summary>
    private static SemanticExpression? FirstEffect(SemanticExpression expression, out bool conditional)
    {
        conditional = false;
        switch (expression)
        {
            case SemanticExpression.Lambda:
                return null;
            case SemanticExpression.Binary { Operator: "&&" or "||" or "??" } shortCircuit:
            {
                var left = FirstEffect(shortCircuit.Left, out conditional);
                if (left is not null || conditional)
                {
                    return conditional ? null : left;
                }

                conditional = HasEffect(shortCircuit.Right);
                return null;
            }
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" or "select", Arguments: [var test, ..] } select:
            {
                var tested = FirstEffect(test, out conditional);
                if (tested is not null || conditional)
                {
                    return conditional ? null : tested;
                }

                conditional = select.Arguments.Skip(1).Any(HasEffect);
                return null;
            }
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            if (FirstEffect(child, out conditional) is { } inner)
            {
                return inner;
            }

            if (conditional)
            {
                return null;
            }
        }

        return IsEffect(expression) ? expression : null;
    }

    /// <summary>调用的接收者和实参里读到的局部 / 形参。</summary>
    private static HashSet<(bool Parameter, int Slot)> OperandSlots(SemanticExpression.Call call)
    {
        var slots = new HashSet<(bool Parameter, int Slot)>();
        foreach (var node in SemanticExpressionWalk.All(call))
        {
            switch (node)
            {
                case SemanticExpression.Local local:
                    slots.Add((false, local.Id));
                    break;
                case SemanticExpression.Parameter parameter:
                    slots.Add((true, parameter.Index));
                    break;
            }
        }

        return slots;
    }

    private static bool Redefines(SemanticStatement statement, HashSet<(bool Parameter, int Slot)> operands) =>
        statement is SemanticStatement.Assign assign
        && assign.Target switch
        {
            SemanticExpression.Local local => operands.Contains((false, local.Id)),
            SemanticExpression.Parameter parameter => operands.Contains((true, parameter.Index)),
            _ => false
        };

    private static bool HasEffect(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                assign.Target is not SemanticExpression.Local
                || HasEffect(assign.Value),
            SemanticStatement.Expression expression => HasEffect(expression.Value),
            SemanticStatement.ConditionalBranch branch => HasEffect(branch.Condition),
            _ => true
        };

    private static bool HasEffect(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(IsEffect);

    private static bool IsEffect(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Call call =>
                !(InlinedAccessorPurity.IsPureLoad(call) || InlinedAccessorPurity.IsPureStaticLoad(call)),
            SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await => true,
            SemanticExpression.Dereference => true,
            SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] } => true,
            SemanticExpression.RuntimeIntrinsic { Name: ['s', 't', 'o', 'r', 'e', ..] } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "memset" or "memcpy" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: var n } intrinsic
                when n.StartsWith("atomic.", StringComparison.Ordinal)
                    || FrameByteIntervals.IsVolatileOrAcquireLoad(intrinsic) => true,
            _ => false
        };

    /// <summary>同一个方法、同样的接收者和实参（类型与证据不比）。</summary>
    private static bool SameCall(SemanticExpression.Call left, SemanticExpression.Call right) =>
        string.Equals(left.Method?.Name ?? left.DisplayName, right.Method?.Name ?? right.DisplayName, StringComparison.Ordinal)
        && Equals(left.Method?.DeclaringType, right.Method?.DeclaringType)
        && left.Dispatch == right.Dispatch
        && left.Arguments.Length == right.Arguments.Length
        && SameOperand(left.Receiver, right.Receiver)
        && left.Arguments.Zip(right.Arguments).All(pair => SameOperand(pair.First, pair.Second));

    private static bool SameOperand(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (null, _) or (_, null) => false,
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Constant a, SemanticExpression.Constant b) => Equals(a.Value, b.Value),
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                Model.FieldKey.TokenCompatibleEquals(a.Key, b.Key) && a.IsStatic == b.IsStatic && SameOperand(a.Receiver, b.Receiver),
            (SemanticExpression.Call a, SemanticExpression.Call b) =>
                SameCall(a, b) && CallSite(a) is { } x && CallSite(b) is { } y && x.SetEquals(y),
            (SemanticExpression.Binary a, SemanticExpression.Binary b) =>
                a.Operator == b.Operator && SameOperand(a.Left, b.Left) && SameOperand(a.Right, b.Right),
            (SemanticExpression.Unary a, SemanticExpression.Unary b) =>
                a.Operator == b.Operator && SameOperand(a.Operand, b.Operand),
            _ => ReferenceEquals(left, right)
        };

    /// <summary>调用证据里的全部指令地址；没有指令证据时返回 null（不能当作同一次求值）。</summary>
    private static HashSet<ulong>? CallSite(SemanticExpression.Call call)
    {
        HashSet<ulong>? addresses = null;
        foreach (var item in call.Evidence.Items)
        {
            if (item.SourceKind == EvidenceSourceKind.Instruction && item.AddressStart is { } address)
            {
                (addresses ??= []).Add(address);
            }
        }

        return addresses;
    }

    private static bool HasRepeatedCallSite(SemanticMethod method)
    {
        var seen = new HashSet<ulong>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Call call
                    && CallSite(call) is { } site
                    && site.Any(address => !seen.Add(address)))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static Dictionary<int, int> PredecessorCounts(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                counts[successor] = counts.GetValueOrDefault(successor) + 1;
            }
        }

        return counts;
    }

    private static bool SameExceptionSuccessors(SemanticBlock left, SemanticBlock right) =>
        left.ExceptionSuccessors.IsDefaultOrEmpty && right.ExceptionSuccessors.IsDefaultOrEmpty
        || !left.ExceptionSuccessors.IsDefaultOrEmpty
            && !right.ExceptionSuccessors.IsDefaultOrEmpty
            && left.ExceptionSuccessors.SequenceEqual(right.ExceptionSuccessors);
}
