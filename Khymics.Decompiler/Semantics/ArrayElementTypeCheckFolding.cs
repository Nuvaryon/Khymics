using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record ArrayElementTypeCheckFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 删掉引用数组写入前的 <c>ArrayElementTypeCheck</c>。
///
/// il2cpp 源码 <c>il2cpp-codegen.h</c>：
/// <c>if (value != NULL &amp;&amp; IsInst(value, array-&gt;klass-&gt;element_class) == NULL)
///     raise_array_type_mismatch();</c>
/// C# 的 <c>arr[i] = v</c> 自己会做这件事。编译器把「值为 null 就跳过检查」
/// 和「IsInst 失败就抛」拆成两段；helper 地址对不上时，失败边还不是 noreturn，
/// 于是每个元素写入都留下一整段 goto。第二种形状是已经算完 IsInst，
/// 再 <c>if (inst == null) raise</c>——源码里同样没有。判据要窄：IsInst 的
/// 类型操作数必须是「数组对象头再读一个 klass 字段」，不能是
/// <c>typeof(T)</c>——那是用户写的 <c>as</c> / 转型。
/// </summary>
public static class ArrayElementTypeCheckFolding
{
    public static ArrayElementTypeCheckFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var assignments = SingleAssignments(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var stripped = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault()
                    is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            if (TrySkipTypeCheck(branch, blocks, assignments, out var kept))
            {
                folded++;
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    [
                        .. block.Statements[..^1],
                        new SemanticStatement.Branch(kept, branch.Evidence)
                    ],
                    block.ExceptionSuccessors);
                continue;
            }

            if (!TrySkipIsInstFailure(
                    method,
                    block,
                    branch,
                    blocks,
                    assignments,
                    out var remaining,
                    out kept,
                    out var instId))
            {
                continue;
            }

            folded++;
            stripped.Add(instId);
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                [
                    .. remaining,
                    new SemanticStatement.Branch(kept, branch.Evidence)
                ],
                block.ExceptionSuccessors);
        }

        if (stripped.Count > 0)
        {
            foreach (var block in method.Blocks)
            {
                var source = rewritten.TryGetValue(block.Id, out var updated)
                    ? updated
                    : block;
                var kept = source.Statements
                    .Where(statement => !IsStrippedIsInst(statement, stripped, assignments))
                    .ToImmutableArray();
                if (kept.Length == source.Statements.Length)
                {
                    continue;
                }

                rewritten[block.Id] = new SemanticBlock(
                    source.Id,
                    kept,
                    source.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new ArrayElementTypeCheckFoldingResult(method, 0)
            : new ArrayElementTypeCheckFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static bool TrySkipTypeCheck(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out int kept)
    {
        kept = 0;
        var condition = Unwrap(Resolve(branch.Condition, assignments), out var negated);
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } binary
            || !IsNullComparison(binary, out var value))
        {
            return false;
        }

        var nullIsTrue = binary.Operator == "==";
        if (negated)
        {
            nullIsTrue = !nullIsTrue;
        }

        var whenNull = nullIsTrue ? branch.TrueBlock : branch.FalseBlock;
        var whenNonNull = nullIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (whenNull == whenNonNull
            || !IsInstTypeCheck(whenNonNull, whenNull, value, blocks, assignments))
        {
            return false;
        }

        kept = whenNull;
        return true;
    }

    /// <summary>
    /// 空值跳过已经折掉之后，剩下 <c>inst = IsInst(v, arr.klass.element_class);
    /// if (inst == null) raise</c>。源码里的 <c>arr[i] = v</c> 没有这两句。
    /// IsInst 是 <c>call.unknown</c>，DCE 不敢删，必须在这里一起拿掉。
    /// 赋值和 <c>if</c> 经常被 SSA 拆到相邻块：这里按局部把方法里的
    /// IsInst 赋值找齐，不要求跟分支同块。
    /// </summary>
    private static bool TrySkipIsInstFailure(
        SemanticMethod method,
        SemanticBlock block,
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out ImmutableArray<SemanticStatement> remaining,
        out int kept,
        out int instId)
    {
        remaining = default;
        kept = 0;
        instId = 0;
        var condition = Unwrap(Resolve(branch.Condition, assignments), out var negated);
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } binary
            || !IsNullComparison(binary, out var inst))
        {
            return false;
        }

        var failureIsTrue = binary.Operator == "==";
        if (negated)
        {
            failureIsTrue = !failureIsTrue;
        }

        var failure = failureIsTrue ? branch.TrueBlock : branch.FalseBlock;
        kept = failureIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (failure == kept || !IsRaiseFailurePath(failure, blocks))
        {
            return false;
        }

        // helper 已绑成 IsInst 之后调用是纯的，单次使用会被直接代进条件：`if (IsInst(v, arr.klass.element_class) == null)`。
        if (inst is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments: [_, var inlineElementClass] }
            && !StartsWithMetadata(inlineElementClass)
            && IsElementClassLoad(inlineElementClass, assignments))
        {
            instId = -1;
            remaining = block.Statements[..^1];
            return true;
        }

        if (inst is not SemanticExpression.Local named
            || !IsElementClassIsInstLocal(method, named.Id, assignments))
        {
            return false;
        }

        instId = named.Id;
        remaining = block.Statements[..^1]
            .Where(statement => !IsInstAssignment(statement, inst, assignments, out _))
            .ToImmutableArray();
        return true;
    }

    /// <summary>
    /// 这个局部的每一次赋值都是 <c>IsInst(v, arr.klass.element_class)</c>。
    /// 用户 <c>as T</c> 会走 TypeInfo，进不了这里。
    /// </summary>
    private static bool IsElementClassIsInstLocal(
        SemanticMethod method,
        int localId,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var found = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign
                || target.Id != localId)
            {
                continue;
            }

            if (!TryIsInst(assign, out _, out var elementClass)
                || !IsElementClassLoad(elementClass, assignments))
            {
                return false;
            }

            found = true;
        }

        return found;
    }

    private static bool IsStrippedIsInst(
        SemanticStatement statement,
        HashSet<int> locals,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local target
        }
        && locals.Contains(target.Id)
        && TryIsInst(statement, out _, out var elementClass)
        && IsElementClassLoad(elementClass, assignments);

    private static bool IsInstAssignment(
        SemanticStatement statement,
        SemanticExpression inst,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        out SemanticExpression elementClass)
    {
        elementClass = null!;
        return statement is SemanticStatement.Assign assign
            && SameValue(assign.Target, inst, assignments)
            && TryIsInst(statement, out _, out elementClass);
    }

    /// <summary>
    /// 非空边上是 <c>IsInst(value, array.klass.element_class)</c>，失败再抛，成功边必须直接汇回 <paramref name="whenNull"/>
    /// 且沿途不能包含任何用户副作用语句（调用/堆写/字段写/数组写），绝不能误删用户 <c>if (v != null)</c> 分支。
    /// </summary>
    private static bool IsInstTypeCheck(
        int blockId,
        int whenNull,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = blockId;
        var sawIsInst = false;
        int? instLocalId = null;
        for (var hop = 0; hop < 6; hop++)
        {
            if (!blocks.TryGetValue(current, out var block)
                || block.Statements.IsDefaultOrEmpty)
            {
                return false;
            }

            for (var i = 0; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                if (i == block.Statements.Length - 1
                    && statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
                {
                    break;
                }

                if (TryIsInst(statement, out var instValue, out var elementClass)
                    && SameValue(instValue, value, assignments)
                    && IsElementClassLoad(elementClass, assignments))
                {
                    sawIsInst = true;
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local loc })
                    {
                        instLocalId = loc.Id;
                    }

                    continue;
                }

                // 仅允许加载 array->klass / element_class 的纯局部赋值，发现任何其他调用或堆写立即拒绝。
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs }
                    || ContainsImpureCallOrWrite(rhs))
                {
                    return false;
                }
            }

            switch (block.Statements[^1])
            {
                case SemanticStatement.Branch branch:
                    if (branch.TargetBlock == whenNull)
                    {
                        return sawIsInst;
                    }

                    current = branch.TargetBlock;
                    continue;
                case SemanticStatement.ConditionalBranch cond when sawIsInst:
                {
                    var unwrapped = Unwrap(Resolve(cond.Condition, assignments), out var negated);
                    if (unwrapped is not SemanticExpression.Binary { Operator: "==" or "!=" } bin
                        || !IsNullComparison(bin, out var tested))
                    {
                        return false;
                    }

                    if (instLocalId is { } id
                        && tested is SemanticExpression.Local testedLoc
                        && testedLoc.Id != id)
                    {
                        return false;
                    }

                    var failureIsTrue = bin.Operator == "==";
                    if (negated)
                    {
                        failureIsTrue = !failureIsTrue;
                    }

                    var failureBlock = failureIsTrue ? cond.TrueBlock : cond.FalseBlock;
                    var successBlock = failureIsTrue ? cond.FalseBlock : cond.TrueBlock;
                    return (successBlock == whenNull || JumpsDirectlyTo(successBlock, whenNull, blocks))
                        && IsRaiseFailurePath(failureBlock, blocks);
                }
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool JumpsDirectlyTo(int blockId, int target, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        blocks.TryGetValue(blockId, out var block)
        && block.Statements is [SemanticStatement.Branch { TargetBlock: var next }]
        && next == target;

    private static bool ContainsImpureCallOrWrite(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node =>
            node is SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" or "call.indirect" });

    /// <summary>
    /// 失败臂必须确实终结于异常抛出（<c>Throw</c> 或不返回的 <c>ArrayTypeMismatchException</c> 抛出 helper），
    /// 绝不可以是返回、分支汇合或普通用户代码。
    /// </summary>
    private static bool IsRaiseFailurePath(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = blockId;
        var seen = new HashSet<int>();
        for (var hop = 0; hop < 4; hop++)
        {
            if (!seen.Add(current) || !blocks.TryGetValue(current, out var block) || block.Statements.IsDefaultOrEmpty)
            {
                return false;
            }

            var last = block.Statements[^1];
            switch (last)
            {
                case SemanticStatement.Throw:
                    return true;
                case SemanticStatement.Branch jump:
                    current = jump.TargetBlock;
                    continue;
                case SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Throw }
                }:
                    return true;
                case SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call { Method.Name: var name }
                } when name.Contains("ArrayTypeMismatch", StringComparison.Ordinal) || name.Contains("Throw", StringComparison.Ordinal):
                    return true;
                case SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments.Length: <= 1 }
                }:
                    // 仅允许块尾不返回的零参/单参异常抛出 helper（无后继、无 Return、块内无其他字段/数组写）。
                    return block.Statements[..^1].All(s =>
                        s is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var v } && !ContainsImpureCallOrWrite(v));
                default:
                    return false;
            }
        }

        return false;
    }

    private static bool TryIsInst(
        SemanticStatement statement,
        out SemanticExpression value,
        out SemanticExpression elementClass)
    {
        value = null!;
        elementClass = null!;
        SemanticExpression? first = null;
        SemanticExpression? second = null;
        switch (statement)
        {
            case SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Arguments.Length: 2
                } intrinsic
            }:
                first = intrinsic.Arguments[0];
                second = intrinsic.Arguments[1];
                break;
            case SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Arguments.Length: 2
                } intrinsic
            }:
                first = intrinsic.Arguments[0];
                second = intrinsic.Arguments[1];
                break;
            case SemanticStatement.Assign
            {
                Value: SemanticExpression.Call
                {
                    Arguments.Length: 2,
                    Method: null,
                    Receiver: null
                } call
            }:
                first = call.Arguments[0];
                second = call.Arguments[1];
                break;
            default:
                return false;
        }

        if (first is null
            || second is null
            || StartsWithMetadata(first)
            || StartsWithMetadata(second))
        {
            return false;
        }

        value = first;
        elementClass = second;
        return true;
    }

    private static bool TryIsInst(
        SemanticExpression expression,
        out SemanticExpression value,
        out SemanticExpression elementClass)
    {
        value = null!;
        elementClass = null!;
        SemanticExpression? first = null;
        SemanticExpression? second = null;
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect",
                Arguments.Length: 2
            } intrinsic:
                first = intrinsic.Arguments[0];
                second = intrinsic.Arguments[1];
                break;
            case SemanticExpression.Call
            {
                Arguments.Length: 2,
                Method: null,
                Receiver: null
            } call:
                first = call.Arguments[0];
                second = call.Arguments[1];
                break;
        }

        if (first is null
            || second is null
            || StartsWithMetadata(first)
            || StartsWithMetadata(second))
        {
            return false;
        }

        value = first;
        elementClass = second;
        return true;
    }

    private static bool StartsWithMetadata(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: { } name }
        && name.StartsWith("metadata.", StringComparison.Ordinal);

    /// <summary>
    /// <c>array-&gt;klass-&gt;element_class</c>：先读对象头（位移 0 / 缺省），再读 klass
    /// 上一个非 0、也不是 <c>max_length</c> 的字段。用户转型走 TypeInfo / <c>typeof</c>。
    ///
    /// 数组寻址常把 <c>load(arr, element_class)</c> 收成 <c>arr[i]</c>：ARM64 上
    /// 数据区从 <see cref="ManagedArrayType.VectorOffset"/> 起、指针宽 8，
    /// 2020–6000 的 <c>element_class</c> 都是 64，正好是 <c>arr[4]</c>。
    /// 源码不会把数组元素传给 IsInst 当 klass。
    /// </summary>
    private static bool IsElementClassLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var current = Resolve(expression, assignments);
        // 严禁把任意用户数组元素 `arr[i]`（ArrayElement）误认为 `array->klass->element_class`！
        if (!TryLoad(current, out var inner, out var offset) || offset is 0 or 24)
        {
            return false;
        }

        inner = Resolve(inner, assignments);
        if (TryLoad(inner, out var array, out var header) && header == 0)
        {
            array = Resolve(array, assignments);
            return ManagedArrayType.IsArray(array.Type)
                || array.Type is TypeConstraint.Unknown;
        }

        return ManagedArrayType.IsArray(inner.Type);
    }

    private static bool TryLoad(
        SemanticExpression expression,
        out SemanticExpression receiver,
        out long offset)
    {
        receiver = expression;
        offset = 0;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound"
            } load
            || load.Arguments.Length < 1)
        {
            return false;
        }

        receiver = load.Arguments[0];
        if (load.Arguments.Length < 2)
        {
            return true;
        }

        return SemanticConstants.TryInt64(load.Arguments[1], out offset);
    }

    private static bool IsNullComparison(
        SemanticExpression.Binary binary,
        out SemanticExpression value)
    {
        value = null!;
        var (left, right) = (binary.Left, binary.Right);
        if (IsNull(right))
        {
            value = left;
            return !IsNull(left);
        }

        if (IsNull(left))
        {
            value = right;
            return !IsNull(right);
        }

        return false;
    }

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: 0L or 0UL or 0 or null };

    private static bool SameValue(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> assignments) =>
        Equals(Resolve(left, assignments), Resolve(right, assignments))
        || left is SemanticExpression.Local first
            && right is SemanticExpression.Local second
            && first.Id == second.Id;

    private static SemanticExpression Unwrap(
        SemanticExpression condition,
        out bool negated)
    {
        negated = false;
        while (condition is SemanticExpression.Unary { Operator: "!" or "not" } unary)
        {
            negated = !negated;
            condition = unary.Operand;
        }

        return condition;
    }

    private static SemanticExpression Resolve(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            if (expression is not SemanticExpression.Local local
                || !assignments.TryGetValue(local.Id, out var value))
            {
                break;
            }

            expression = value;
        }

        return expression;
    }

    private static Dictionary<int, SemanticExpression> SingleAssignments(SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
            values[local.Id] = assign.Value;
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }
}
