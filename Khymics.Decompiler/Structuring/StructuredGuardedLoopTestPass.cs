using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 守卫下的 LFTR 写回：<c>for (long i = 0L; segments != i; i++)</c>（RopeVisual，前面有 <c>if (segments &lt; 1) return;</c>）是 LLVM 把
/// <c>i &lt; n</c> 换成了 <c>i != n</c>——只有在它证明了循环入口处 n ≥ 初值之后才这么换。i 从常数 S 起一步一步加 1、体里不写 i、
/// 循环里不写 n、支配这个循环的条件给出 n ≥ S 时，两种写法每次求值都一样，写回 <c>i &lt; n</c>；计数器带常数偏移（<c>i - 1 != n</c>）按仿射式同理。
///
/// 下界事实沿结构树收集：外层 if 的条件（含 &amp;&amp; 的各项）在 then 臂成立，取反后在 else 臂成立；
/// <c>if (n &lt; k) { … 离开 }</c>（then 臂不会落出、没有 else）之后的同块语句里 n ≥ k。被写（赋值、ref / out 实参）即失效；
/// 进循环时，循环里会写的变量的事实全部失效。n 只认局部与形参，比较只认有符号整数。
/// 赋值本身也给下界（值按赋值之前的事实算）：<c>n = Math.Max(1, …)</c> 之后 n ≥ 1（TrackSection 的 <c>for (int i = 0; num != i; i++)</c>），
/// <c>n = arr.Length</c> 之后 n ≥ 0（ECMA-335 数组长度非负）。值读的变量之后才由退出得到下界时
/// （<c>num = Math.Min(8, count); if (count &lt; 1) return;</c>，Car / VoxelRideVisuals 的接触点循环），按新事实重算同块里还有效的赋值。
/// </summary>
public sealed class StructuredGuardedLoopTestPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body, ImmutableDictionary<Key, long>.Empty);
    }

    /// <summary>局部按编号、形参按下标。</summary>
    private readonly record struct Key(bool Parameter, int Id);

    private static Key? KeyOf(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local local => new Key(false, local.Id),
            SemanticExpression.Parameter { Index: >= 0 } parameter => new Key(true, parameter.Index),
            // 截到不比自己窄的宽度是空操作，就是那个值（g2 TerrainGLBExporter 的 `i != (int)num8`：读 w8 时插的截断留在了已定成 i32 的局部上）。
            // 真正收窄的截断不算：64 位值的下界推不出截断之后的下界。
            SemanticExpression.Unary { Operator: "truncate", Type: TypeConstraint.Integer { Width: var width }, Operand: var operand }
                when operand.Type is TypeConstraint.Integer { Width: var own } && own <= width => KeyOf(operand),
            _ => null
        };

    private static StructuredStatement.Block Block(StructuredStatement.Block block, ImmutableDictionary<Key, long> facts)
    {
        var statements = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        // 同块里还有效的赋值：变量 → 值（它和值读的变量此后都没再被写）。
        var assigned = new Dictionary<Key, SemanticExpression>();
        foreach (var statement in block.Statements)
        {
            // 标签处别处可能 goto 进来，前面的守卫不再支配后面。
            if (statement is StructuredStatement.Label)
            {
                facts = ImmutableDictionary<Key, long>.Empty;
                assigned.Clear();
            }

            statements.Add(Statement(statement, facts, assigned));
            var before = facts;
            var written = Written(statement);
            facts = Kill(facts, written);
            foreach (var (key, stale) in assigned.ToList())
            {
                if (written.Contains(key) || Reads(stale).Overlaps(written))
                {
                    assigned.Remove(key);
                }
            }

            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target, Value: var value } }
                && KeyOf(target) is { } defined)
            {
                if (LowerBound(value, before) is { } lower)
                {
                    facts = facts.SetItem(defined, lower);
                }

                if (!Reads(value).Contains(defined))
                {
                    assigned[defined] = value;
                }
            }

            // if (n < k) { 离开 }：之后 n ≥ k。
            if (statement is StructuredStatement.If { Else: null } guard && !FallsThrough(guard.Then))
            {
                facts = Refresh(Add(facts, Facts(guard.Condition, negated: true)), assigned);
            }
        }

        return block with { Statements = statements.ToImmutable() };
    }

    /// <summary>新事实之后，同块里还有效的赋值按它重算一次下界（进 if 的两臂、过了退出之后都要）。</summary>
    private static ImmutableDictionary<Key, long> Refresh(
        ImmutableDictionary<Key, long> facts,
        IReadOnlyDictionary<Key, SemanticExpression>? assigned) =>
        assigned is null
            ? facts
            : Add(facts, assigned
                .Select(pair => (pair.Key, Lower: LowerBound(pair.Value, facts)))
                .Where(pair => pair.Lower is not null)
                .Select(pair => (pair.Key, pair.Lower!.Value)));

    private static StructuredStatement Statement(
        StructuredStatement statement,
        ImmutableDictionary<Key, long> facts,
        IReadOnlyDictionary<Key, SemanticExpression>? assigned = null)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                return Block(block, facts);
            case StructuredStatement.If conditional:
                return conditional with
                {
                    Then = Block(conditional.Then, Refresh(Add(facts, Facts(conditional.Condition, negated: false)), assigned)),
                    Else = conditional.Else is { } otherwise
                        ? Block(otherwise, Refresh(Add(facts, Facts(conditional.Condition, negated: true)), assigned))
                        : null
                };
            case StructuredStatement.For loop:
            {
                var inside = Kill(facts, Written(loop));
                var rewritten = loop with { Body = Block(loop.Body, inside) };
                return Test(rewritten, facts, Written(loop)) ?? rewritten;
            }
            case StructuredStatement.While loop:
                return loop with { Body = Block(loop.Body, Kill(facts, Written(loop))) };
            case StructuredStatement.DoWhile loop:
                return loop with { Body = Block(loop.Body, Kill(facts, Written(loop))) };
            case StructuredStatement.ForEach loop:
                return loop with { Body = Block(loop.Body, Kill(facts, Written(loop))) };
            case StructuredStatement.Using scope:
                return scope with { Body = Block(scope.Body, facts) };
            case StructuredStatement.Switch selection:
                return selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body, facts) })],
                    Default = Block(selection.Default, facts)
                };
            case StructuredStatement.Try guarded:
                return guarded with
                {
                    Body = Block(guarded.Body, facts),
                    Handler = Block(guarded.Handler, Kill(facts, Written(guarded.Body))),
                    Catches = guarded.Catches.IsDefaultOrEmpty
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(c => c with { Body = Block(c.Body, Kill(facts, Written(guarded.Body))) })],
                    Finally = guarded.Finally is { } fin ? Block(fin, Kill(facts, Written(guarded.Body))) : null
                };
            default:
                return statement;
        }
    }

    /// <summary><c>for (i = S; n != i; i = i + 1)</c>、体里不写 i、循环里不写 n、n ≥ S：写回 <c>i &lt; n</c>。</summary>
    private static StructuredStatement.For? Test(StructuredStatement.For loop, ImmutableDictionary<Key, long> facts, IReadOnlySet<Key> written)
    {
        if (loop.Initializer is not { Target: SemanticExpression.Local variable, Value: SemanticExpression.Constant initial }
            || !SemanticConstants.TryInt64(initial, out var start)
            || !IsUnitStep(loop.Iterator, variable.Id)
            || loop.Condition is not SemanticExpression.Binary { Operator: "!=" } compare
            || IsUnsupportedCompareType(compare.Left) || IsUnsupportedCompareType(compare.Right))
        {
            return null;
        }

        var (counter, offset, bound) = CounterOffset(compare.Left, variable.Id) is { } left ? (left.Counter, left.Offset, compare.Right)
            : CounterOffset(compare.Right, variable.Id) is { } right ? (right.Counter, right.Offset, compare.Left)
            : (null, 0L, null);
        if (bound is null
            || KeyOf(bound) is not { } key
            || written.Contains(key)
            || WritesInBody(loop.Body, variable.Id)
            || !facts.TryGetValue(key, out var lower)
            || lower < start + offset)
        {
            return null;
        }

        // i + c 从 S + c 起每圈加 1、n ≥ S + c：i + c != n 每次求值都等于 i + c < n，即 i < n - c（常数挪到上界一侧）。
        var limit = offset == 0
            ? bound
            : new SemanticExpression.Binary(
                offset < 0 ? "+" : "-",
                bound,
                new SemanticExpression.Constant(Math.Abs(offset), bound.Type, compare.Evidence),
                bound.Type,
                compare.Evidence);
        return loop with { Condition = compare with { Operator = "<", Left = counter!, Right = limit } };
    }

    /// <summary>
    /// 计数器加一个常数偏移：<c>i</c>、<c>i + c</c>、<c>i - c</c>（TrackTerrain.UpdateTrackMeshes 的 <c>i - 1 != num</c>，源码 <c>i &lt; num + 1</c>）。
    /// 计数器的写法见 <see cref="IsCounter"/>。
    /// </summary>
    private static (SemanticExpression Counter, long Offset)? CounterOffset(SemanticExpression expression, int id) =>
        expression switch
        {
            _ when IsCounter(expression, id) => (expression, 0),
            SemanticExpression.Binary { Operator: "+" or "-", Left: var counter, Right: SemanticExpression.Constant constant }
                when IsCounter(counter, id) && SemanticConstants.TryInt64(constant, out var amount) && amount is > -1024 and < 1024 =>
                (counter, expression is SemanticExpression.Binary { Operator: "+" } ? amount : -amount),
            _ => null
        };

    /// <summary>
    /// 计数器本身，或它截成的更窄整数：加宽到 64 位的计数器与 int 上界比（Car.FixedUpdate 的 <c>length != (int)i</c>），
    /// 收回 int 在这之后（StructuredWidenedCounterPass）。从 S ≤ n 起一步一步加到 n 就停，截断前后是同一个值。
    /// </summary>
    private static bool IsCounter(SemanticExpression expression, int id) =>
        expression switch
        {
            SemanticExpression.Local local => local.Id == id,
            SemanticExpression.Unary { Operator: "truncate", Operand: SemanticExpression.Local local } => local.Id == id,
            _ => false
        };

    /// <summary>
    /// 值的下界：常量；整数 <c>Math.Max</c>（语义层由 smax 合成）不低于任一已知下界的那一臂；数组长度 ≥ 0；已有事实的局部 / 形参。
    /// </summary>
    private static long? LowerBound(SemanticExpression value, ImmutableDictionary<Key, long> facts) =>
        value switch
        {
            SemanticExpression.Constant constant
                when constant.Type is not TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                    && SemanticConstants.TryInt64(constant, out var number) => number,
            SemanticExpression.Call
            {
                Receiver: null,
                Method.DeclaringType: { Namespace: "System", Name: "Math" },
                DisplayName: "Max",
                Arguments: [var first, var second]
            } => (LowerBound(first, facts), LowerBound(second, facts)) switch
            {
                ({ } a, { } b) => Math.Max(a, b),
                ({ } a, null) => a,
                (null, { } b) => b,
                _ => null
            },
            // Math.Min 不低于两臂下界里较小的那个（两臂都得知道）。
            SemanticExpression.Call
            {
                Receiver: null,
                Method.DeclaringType: { Namespace: "System", Name: "Math" },
                DisplayName: "Min",
                Arguments: [var left, var right]
            } => LowerBound(left, facts) is { } a && LowerBound(right, facts) is { } b ? Math.Min(a, b) : null,
            SemanticExpression.Field { Key.Name: "Length" } length when ManagedArrayType.RankOf(length.Key.DeclaringType.Name) >= 1 => 0,
            _ when KeyOf(value) is { } key && facts.TryGetValue(key, out var known) => known,
            _ => null
        };

    /// <summary>值读到的局部 / 形参。</summary>
    private static HashSet<Key> Reads(SemanticExpression value) =>
        [.. SemanticExpressionWalk.All(value).Select(KeyOf).OfType<Key>()];

    private static bool IsUnsupportedCompareType(SemanticExpression expression) =>
        expression.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            or TypeConstraint.Float
            or TypeConstraint.ManagedValue
            or TypeConstraint.ManagedReference
            or TypeConstraint.Conflict;

    private static bool IsUnitStep(SemanticStatement.Assign iterator, int id) =>
        iterator is { Target: SemanticExpression.Local target, Value: SemanticExpression.Binary { Operator: "+" } add }
        && target.Id == id
        && (add.Left is SemanticExpression.Local { } left && left.Id == id && IsOne(add.Right)
            || add.Right is SemanticExpression.Local { } right && right.Id == id && IsOne(add.Left));

    private static bool IsOne(SemanticExpression expression) =>
        expression is SemanticExpression.Constant && SemanticConstants.TryInt64(expression, out var value) && value == 1;

    private static bool WritesInBody(StructuredStatement.Block body, int id) =>
        Written(body).Contains(new Key(false, id));

    /// <summary>条件（或取反后）成立时给出的下界：<c>n &gt;= k</c> → n ≥ k，<c>n &gt; k</c> → n ≥ k + 1，&amp;&amp; 取并。</summary>
    private static IEnumerable<(Key Key, long Lower)> Facts(SemanticExpression condition, bool negated)
    {
        switch (condition)
        {
            case SemanticExpression.Unary { Operator: "!" } not:
                foreach (var fact in Facts(not.Operand, !negated))
                {
                    yield return fact;
                }

                yield break;
            case SemanticExpression.Binary { Operator: "&&" } when !negated:
            case SemanticExpression.Binary { Operator: "||" } when negated:
            {
                var logical = (SemanticExpression.Binary)condition;
                foreach (var fact in Facts(logical.Left, negated).Concat(Facts(logical.Right, negated)))
                {
                    yield return fact;
                }

                yield break;
            }

            case SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } compare
                when !IsUnsupportedCompareType(compare.Left) && !IsUnsupportedCompareType(compare.Right):
            {
                // 统一成 x OP k。
                var (x, k, op) = compare.Right is SemanticExpression.Constant
                    ? (compare.Left, compare.Right, compare.Operator)
                    : (compare.Right, compare.Left, compare.Operator switch { "<" => ">", "<=" => ">=", ">" => "<", _ => "<=" });
                if (KeyOf(x) is not { } key
                    || k is not SemanticExpression.Constant
                    || !SemanticConstants.TryInt64(k, out var value))
                {
                    yield break;
                }

                if (negated)
                {
                    op = op switch { "<" => ">=", "<=" => ">", ">" => "<=", _ => "<" };
                }

                if (op == ">=")
                {
                    yield return (key, value);
                }
                else if (op == ">" && value < long.MaxValue)
                {
                    yield return (key, value + 1);
                }

                yield break;
            }
        }
    }

    private static ImmutableDictionary<Key, long> Add(ImmutableDictionary<Key, long> facts, IEnumerable<(Key Key, long Lower)> found)
    {
        foreach (var (key, lower) in found)
        {
            facts = facts.TryGetValue(key, out var known) && known >= lower ? facts : facts.SetItem(key, lower);
        }

        return facts;
    }

    private static ImmutableDictionary<Key, long> Kill(ImmutableDictionary<Key, long> facts, IReadOnlySet<Key> written) =>
        written.Count == 0 ? facts : facts.RemoveRange(written.Where(facts.ContainsKey));

    /// <summary>语句里写到的局部 / 形参：赋值目标，ref / out 实参（也算写），以及 for / foreach / using / catch 声明的变量。</summary>
    private static HashSet<Key> Written(StructuredStatement statement)
    {
        var written = new HashSet<Key>();
        foreach (var expression in StructuredExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Call call && !call.ParameterTypes.IsDefaultOrEmpty)
            {
                for (var index = 0; index < call.Arguments.Length && index < call.ParameterTypes.Length; index++)
                {
                    if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }
                        && KeyOf(call.Arguments[index]) is { } key)
                    {
                        written.Add(key);
                    }
                }
            }
        }

        Collect(statement, written);
        return written;
    }

    private static void Collect(StructuredStatement statement, HashSet<Key> written)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }:
                if (KeyOf(assign.Target) is { } target)
                {
                    written.Add(target);
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    Collect(child, written);
                }

                break;
            case StructuredStatement.If conditional:
                Collect(conditional.Then, written);
                if (conditional.Else is { } otherwise)
                {
                    Collect(otherwise, written);
                }

                break;
            case StructuredStatement.While loop:
                Collect(loop.Body, written);
                break;
            case StructuredStatement.DoWhile loop:
                Collect(loop.Body, written);
                break;
            case StructuredStatement.For loop:
                Collect(new StructuredStatement.Semantic(loop.Initializer, loop.Evidence), written);
                Collect(new StructuredStatement.Semantic(loop.Iterator, loop.Evidence), written);
                Collect(loop.Body, written);
                break;
            case StructuredStatement.ForEach loop:
                if (loop.Item is { } variable)
                {
                    written.Add(new Key(false, variable.Id));
                }

                Collect(loop.Body, written);
                break;
            case StructuredStatement.Using scope:
                written.Add(new Key(false, scope.Resource.Id));
                Collect(scope.Body, written);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    Collect(item.Body, written);
                }

                Collect(selection.Default, written);
                break;
            case StructuredStatement.Try guarded:
                Collect(guarded.Body, written);
                Collect(guarded.Handler, written);
                if (guarded.Exception is { } exception)
                {
                    written.Add(new Key(false, exception.Id));
                }

                break;
        }
    }

    /// <summary>块能不能正常落出：末句是 return / throw / break / continue / goto 就不能（只看末句，保守）。</summary>
    private static bool FallsThrough(StructuredStatement.Block block) =>
        block.Statements.Length == 0
        || block.Statements[^1] switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw } => false,
            StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto => false,
            StructuredStatement.Block inner => FallsThrough(inner),
            _ => true
        };
}
