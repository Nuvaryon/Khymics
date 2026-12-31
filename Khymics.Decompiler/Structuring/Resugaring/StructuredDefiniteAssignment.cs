using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// C# 明确赋值（ECMA-334 §9.4）在结构化树上的保守近似：给定的局部里，哪些在某次读的时候 C# 证不出每条路径都写过。
/// <c>x = Uninitialized()</c>（φ 的占位，发射成不带初值的声明）不算写。循环按 C# 的规则：循环体的写不带到循环之后
/// （<c>while (true)</c> 只认各个 break 处），<c>try</c> 体的写不带进 catch。遇到 goto / 标签 / dispatcher 就整份不判（返回空）。
/// 「证不出」只会让调用方多写一个 <c>= default</c>，不会改语义。
/// 局部函数按 C# 的规则：声明处不算读；每个调用点上它读到的外层局部（<see cref="LocalFunctionPlacement.Captures"/>）算读。
/// </summary>
internal static class StructuredDefiniteAssignment
{
    // 同一表达式内部也有读写顺序，例如 TryGet(out x) ? x : other。
    // 用与语句级明确赋值相同的规则，保留在 out 调用前或绕开调用的路径上发生的读。
    internal static void RefineReads(
        HashSet<int> reads, HashSet<int> defined, HashSet<int> written,
        SemanticExpression? expression = null, SemanticStatement? statement = null)
    {
        Walker? walker = null;
        foreach (var id in defined)
        {
            if (!reads.Contains(id) || written.Contains(id))
            {
                continue;
            }

            if (walker is null)
            {
                walker = new Walker(reads, null);
                if (expression is not null)
                {
                    walker.Evaluate(expression, []);
                }
                else
                {
                    walker.Semantic(statement!, []);
                }
            }

            if (!walker.Unsupported && !walker.Violations.Contains(id))
            {
                reads.Remove(id);
            }
        }
    }

    public static HashSet<int> Unproven(StructuredStatement.Block body, IReadOnlySet<int> candidates) =>
        Unproven(body, candidates, out _);

    /// <summary>
    /// 从空定义集进入区域。检查所有读以及每条能到达后继语句的路径。
    /// 外层 break / continue 只在保留其原目标、且不提前发布写入时允许。
    /// </summary>
    public static bool DefinesOnExit(
        StructuredStatement region,
        IReadOnlySet<int> candidates,
        bool allowOuterTransfers)
    {
        var walker = new Walker(candidates, null);
        var end = walker.Region(region, allowOuterTransfers);
        return !walker.Unsupported && walker.Violations.Count == 0
            && end is not null && end.IsSupersetOf(candidates);
    }

    /// <summary>
    /// 同上；<paramref name="supported"/> 为假表示遇到了不判的结构（返回空不等于都证得）。
    /// <paramref name="localFunctions"/>：判的是方法体的一段时，传整个体里的局部函数（默认从 <paramref name="body"/> 里收）。
    /// </summary>
    public static HashSet<int> Unproven(
        StructuredStatement.Block body,
        IReadOnlySet<int> candidates,
        out bool supported,
        IReadOnlyDictionary<string, LocalFunctionCaptures>? localFunctions = null)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(candidates);
        var walker = new Walker(candidates, localFunctions ?? LocalFunctionPlacement.Captures(body));
        walker.Block(body, new HashSet<int>());
        supported = !walker.Unsupported;
        return walker.Unsupported ? [] : walker.Violations;
    }

    /// <summary>可达时是已赋值的局部集合；不可达（return / throw / break 之后）为 null。</summary>
    private sealed class Walker(IReadOnlySet<int> candidates, IReadOnlyDictionary<string, LocalFunctionCaptures>? localFunctions)
    {
        private readonly Stack<(List<HashSet<int>?> Breaks, List<HashSet<int>?> Continues, bool IsLoop)> _targets = new();

        public HashSet<int> Violations { get; } = [];

        public bool Unsupported { get; private set; }

        public HashSet<int>? Region(StructuredStatement region, bool allowOuterTransfers)
        {
            if (allowOuterTransfers)
            {
                _targets.Push(([], [], true));
            }

            return Statement(region, []);
        }

        public HashSet<int>? Block(StructuredStatement.Block block, HashSet<int>? state)
        {
            foreach (var statement in block.Statements)
            {
                state = Statement(statement, state);
            }

            return state;
        }

        private HashSet<int>? Statement(StructuredStatement statement, HashSet<int>? state)
        {
            switch (statement)
            {
                // 发射时不写出来的语句（ABI 占位 `v0 = unknown(调用破坏了 caller-saved 寄存器)`、合成的 noreturn 终结符）：
                // C# 里看不到这次写，不能算赋过值。
                case StructuredStatement.Semantic when StructuredContinuation.IsInvisible(statement):
                    return state;
                case StructuredStatement.Semantic { Statement: var semantic }:
                    return Semantic(semantic, state);
                case StructuredStatement.Block nested:
                    return Block(nested, state);
                case StructuredStatement.If conditional:
                {
                    var (whenTrue, whenFalse) = Condition(conditional.Condition, state);
                    var then = Block(conditional.Then, whenTrue);
                    var otherwise = conditional.Else is { } other ? Block(other, whenFalse) : whenFalse;
                    return Merge(then, otherwise);
                }
                case StructuredStatement.While loop:
                {
                    var (whenTrue, whenFalse) = Condition(loop.Condition, state);
                    var breaks = Loop(loop.Body, whenTrue, out _, out _);
                    return IsTrue(loop.Condition) ? MergeAll(breaks) : MergeAll([whenFalse, .. breaks]);
                }
                case StructuredStatement.DoWhile loop:
                {
                    var breaks = Loop(loop.Body, Copy(state), out var end, out var latches);
                    var (_, whenFalse) = Condition(loop.Condition, MergeAll([end, .. latches]));
                    return IsTrue(loop.Condition) ? MergeAll(breaks) : MergeAll([whenFalse, .. breaks]);
                }
                case StructuredStatement.For loop:
                {
                    state = Semantic(loop.Initializer, state);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extraInit in loop.ExtraInitializers)
                        {
                            state = Semantic(extraInit, state);
                        }
                    }

                    var (whenTrue, whenFalse) = Condition(loop.Condition, state);
                    var breaks = Loop(loop.Body, whenTrue, out var end, out var latches);
                    var iterState = Semantic(loop.Iterator, MergeAll([end, .. latches]));
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extraIter in loop.ExtraIterators)
                        {
                            iterState = Semantic(extraIter, iterState);
                        }
                    }

                    return IsTrue(loop.Condition) ? MergeAll(breaks) : MergeAll([whenFalse, .. breaks]);
                }
                case StructuredStatement.ForEach loop:
                {
                    state = Evaluate(loop.Collection, state);
                    var inside = Copy(state);
                    if (loop.Item is { } item)
                    {
                        inside?.Add(item.Id);
                    }

                    Loop(loop.Body, inside, out _, out _);
                    return state;
                }
                case StructuredStatement.Using scope:
                {
                    state = Evaluate(scope.Initializer, state);
                    var inside = Copy(state);
                    inside?.Add(scope.Resource.Id);
                    return Block(scope.Body, inside);
                }
                case StructuredStatement.Switch selection:
                {
                    state = Evaluate(selection.Selector, state);
                    _targets.Push(([], [], false));
                    var ends = new List<HashSet<int>?>();
                    foreach (var item in selection.Cases)
                    {
                        ends.Add(Block(item.Body, Copy(state)));
                    }

                    if (!selection.Default.Statements.IsEmpty || !selection.Cases.Any(item => item.IncludesDefault))
                    {
                        ends.Add(Block(selection.Default, Copy(state)));
                    }
                    var (breaks, _, _) = _targets.Pop();
                    return MergeAll([.. ends, .. breaks]);
                }
                case StructuredStatement.Try guarded:
                {
                    var body = Block(guarded.Body, Copy(state));
                    var exits = new List<HashSet<int>?> { body };
                    foreach (var clause in guarded.AllCatches())
                    {
                        var entry = Copy(state);
                        if (clause.Exception is { } caught)
                        {
                            entry?.Add(caught.Id);
                        }

                        if (clause.Filter is { } filter)
                        {
                            entry = Evaluate(filter, entry);
                        }

                        exits.Add(Block(clause.Body, entry));
                    }

                    var afterTryCatch = MergeAll(exits);
                    if (guarded.EffectiveFinally is { } finallyBlock)
                    {
                        var fin = Block(finallyBlock, Copy(state));
                        if (fin is null || afterTryCatch is null)
                        {
                            return null;
                        }

                        var combined = Copy(afterTryCatch)!;
                        combined.UnionWith(fin);
                        return combined;
                    }

                    return afterTryCatch;
                }
                case StructuredStatement.GotoCase:
                    Unsupported = true;
                    return null;
                case StructuredStatement.Break:
                    if (_targets.Count == 0)
                    {
                        Unsupported = true;
                    }
                    else
                    {
                        _targets.Peek().Breaks.Add(Copy(state));
                    }

                    return null;
                case StructuredStatement.Continue:
                    if (_targets.FirstOrDefault(target => target.IsLoop) is { Continues: { } continues })
                    {
                        continues.Add(Copy(state));
                    }
                    else
                    {
                        Unsupported = true;
                    }

                    return null;
                case StructuredStatement.Goto or StructuredStatement.Label:
                    Unsupported = true;
                    return state;
                default:
                    return state;
            }
        }

        private List<HashSet<int>?> Loop(
            StructuredStatement.Block body,
            HashSet<int>? entry,
            out HashSet<int>? end,
            out List<HashSet<int>?> continues)
        {
            _targets.Push(([], [], true));
            end = Block(body, entry);
            var (breaks, collected, _) = _targets.Pop();
            continues = collected;
            return breaks;
        }

        public HashSet<int>? Semantic(SemanticStatement statement, HashSet<int>? state)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }:
                    state = Evaluate(value, state);
                    if (value is not SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" })
                    {
                        state?.Add(target.Id);
                    }

                    return state;
                case SemanticStatement.Return or SemanticStatement.Throw:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        state = Evaluate(root, state);
                    }

                    return null;
                case SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch:
                    Unsupported = true;
                    return state;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        state = Evaluate(root, state);
                    }

                    return state;
            }
        }

        /// <summary>
        /// 按 C# 的求值次序走一个表达式，返回走完后的已赋值集（ECMA-334 §9.4.4）：<c>out</c> 实参在调用返回后算赋值、
        /// 实参位上不算读；<c>?:</c>（<c>cselect</c> / <c>ssa.select</c>）两臂各走各的再取交；lambda 体里的读按创建点的
        /// 已赋值集判、里面的写不带出来；<c>&amp;&amp;</c> / <c>||</c> / <c>!</c> 按为真 / 为假两套集合（见 <see cref="Condition"/>）。
        /// </summary>
        public HashSet<int>? Evaluate(SemanticExpression expression, HashSet<int>? state)
        {
            switch (expression)
            {
                case SemanticExpression.Local:
                    Read(expression, state);
                    return state;
                case SemanticExpression.Lambda:
                    Read(expression, state);
                    return state;
                case SemanticExpression.RuntimeIntrinsic { Name: var intrinsic }
                    when intrinsic.StartsWith(Emit.CSharpStatementEmitter.LocalFunctionPrefix, StringComparison.Ordinal):
                    return state;
                case SemanticExpression.Call call:
                {
                    if (call.Receiver is { } receiver)
                    {
                        state = Evaluate(receiver, state);
                    }

                    List<int>? assigned = null;
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (call.Arguments[index] is SemanticExpression.Local output && IsOut(call, index))
                        {
                            (assigned ??= []).Add(output.Id);
                            continue;
                        }

                        state = Evaluate(call.Arguments[index], state);
                    }

                    if (call.StructureReturn is { } structure)
                    {
                        state = Evaluate(structure, state);
                    }

                    if (call.Dispatch == CallDispatch.LocalFunction
                        && state is not null
                        && localFunctions is not null
                        && localFunctions.TryGetValue(call.DisplayName, out var captures))
                    {
                        foreach (var id in captures.Reads.Keys)
                        {
                            if (candidates.Contains(id) && !state.Contains(id))
                            {
                                Violations.Add(id);
                            }
                        }
                    }

                    if (assigned is not null)
                    {
                        state?.UnionWith(assigned);
                    }
                    return state;
                }

                case SemanticExpression.Binary { Operator: "&&" or "||" }:
                case SemanticExpression.Unary { Operator: "!" }:
                {
                    var (whenTrue, whenFalse) = Condition(expression, state);
                    return Merge(whenTrue, whenFalse);
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [var test, var left, var right] }:
                {
                    var (whenTrue, whenFalse) = Condition(test, state);
                    return Merge(Evaluate(left, whenTrue), Evaluate(right, whenFalse));
                }

                default:
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        state = Evaluate(child, state);
                    }

                    return state;
            }
        }

        /// <summary>条件求值后「为真时 / 为假时」的已赋值集；不可达的那一侧（常量条件）为 null。</summary>
        private (HashSet<int>? True, HashSet<int>? False) Condition(SemanticExpression condition, HashSet<int>? state)
        {
            switch (condition)
            {
                case SemanticExpression.Unary { Operator: "!" } negation:
                {
                    var (whenTrue, whenFalse) = Condition(negation.Operand, state);
                    return (whenFalse, whenTrue);
                }

                case SemanticExpression.Binary { Operator: "&&" } both:
                {
                    var (leftTrue, leftFalse) = Condition(both.Left, state);
                    var (rightTrue, rightFalse) = Condition(both.Right, Copy(leftTrue));
                    return (rightTrue, Merge(leftFalse, rightFalse));
                }

                case SemanticExpression.Binary { Operator: "||" } either:
                {
                    var (leftTrue, leftFalse) = Condition(either.Left, state);
                    var (rightTrue, rightFalse) = Condition(either.Right, Copy(leftFalse));
                    return (Merge(leftTrue, rightTrue), rightFalse);
                }

                case SemanticExpression.Constant { Value: true }:
                    return (state, null);
                case SemanticExpression.Constant { Value: false }:
                    return (null, state);
                default:
                {
                    var after = Evaluate(condition, state);
                    return (after, Copy(after));
                }
            }
        }

        private static bool IsOut(SemanticExpression.Call call, int index) =>
            !call.ParameterTypes.IsDefaultOrEmpty
            && index < call.ParameterTypes.Length
            && call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out };

        private void Read(SemanticExpression expression, HashSet<int>? state)
        {
            if (state is null)
            {
                return;
            }

            foreach (var item in SemanticExpressionWalk.All(expression))
            {
                if (item is SemanticExpression.Local local && candidates.Contains(local.Id) && !state.Contains(local.Id))
                {
                    Violations.Add(local.Id);
                }
            }
        }

        private static bool IsTrue(SemanticExpression condition) =>
            condition is SemanticExpression.Constant { Value: true };

        private static HashSet<int>? Copy(HashSet<int>? state) => state is null ? null : [.. state];

        private static HashSet<int>? Merge(HashSet<int>? left, HashSet<int>? right)
        {
            if (left is null)
            {
                return right;
            }

            if (right is null)
            {
                return left;
            }

            var result = new HashSet<int>(left);
            result.IntersectWith(right);
            return result;
        }

        private static HashSet<int>? MergeAll(IEnumerable<HashSet<int>?> states) =>
            states.Aggregate((HashSet<int>?)null, (merged, next) => merged is null ? Copy(next) : Merge(merged, next));
    }
}
