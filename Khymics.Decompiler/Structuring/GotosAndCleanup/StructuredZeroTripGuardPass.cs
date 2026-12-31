using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// for 前面多余的零次守卫去掉：<c>if (n &lt; 1) { return 0; } int num = 0; for (int i = 0; i &lt; n; i++) { … } return num;</c>
/// （BombManager.BombsNonUsedCount；源码 <c>int count = 0; for (…) …; return count;</c>）。LLVM 把 for 旋转成 do-while 时首轮测试提成了守卫，
/// 守卫成立时一圈都不跑、直接落到循环后的 return——那个 return 被复制进了守卫，返回的是循环前的初值。四个游戏五十多处同形
/// （<c>if (array.Length &lt; 1) return ""; … for (i &lt; array.Length)</c>、<c>if (segments &lt; 1) return; for …</c>）。
///
/// 判据：块里 <c>if (c) { return R; }</c>（无 else），之后到 for 之间只有给局部赋常量 / 零值占位 / 局部 / 形参 / 守卫读过的上界算出来的值
/// （守卫一去，c 成立时它们也要执行，不能多出异常或副作用），for 的初值也是；for 之后紧接最后一句 <c>return E</c>，或 for 是块的末句、
/// 落出这个块之后接着就是 <c>return E</c> / 方法结束（if 的臂接着执行的是这条 if 之后那段：SplineComputer 的
/// <c>if (…) { n = nodes.Length; if (n &lt; 1) return null; for (…) … } return null;</c>；循环体、switch、try 说不准）。
/// 把那几句赋值与循环变量的初值代进 for 的首轮测试，它与 ¬c 按「同一个上界 ≥ 常数」说的是同一个上界（两次比较同为有符号、同宽），
/// 且 c 成立时首轮必不成立；E 代进同样的值后与 R 相同（结构相同，或都是零值：作用域提升给局部补的 <c>x = default</c> 与守卫的
/// <c>return false</c>）。去掉守卫：c 成立时先做那几句赋值、首轮不过、落到同一个 return；
/// 上界照旧只求值一次（原来守卫那次，就是现在首轮测试那次）。不绑类型名、方法名或 Unity 版本。
///
/// 守卫的另一种形状是 if / else：<c>if (n &gt;= 1) { acc = 0; for (…) …; num = (float)acc; } else { num = 0f; }</c>
/// （GameManager.GetInitializationProgress；源码 <c>int count = 0; foreach (…) …;</c>）。else 臂是 LLVM 在零次路径上把循环后那段做了
/// 常量传播的特化副本。循环臂是「赋值 P；for；后段 Q」，¬c 推出首轮不成立（判据同上）；从 if 之前同块的常量前缀出发，分别在零次路径上
/// 符号执行 P;Q（跳过循环）与 else 臂——只放行无副作用、抛不出异常的局部赋值，后段里条件折成常量的 if 只走取到的那臂——每个活出局部
/// 的终值都相同（只活在某一臂里的临时量不比），就用循环臂换掉整条 if：c 不成立时 P、Q 照样只是这些赋值，结果与 else 臂一致。
/// </summary>
public sealed class StructuredZeroTripGuardPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return Block(body, Fallthrough.End, Census.Of(body));
    }

    /// <summary>落出一个块之后紧接着执行的：方法结束（等于空 return）、一句 <c>return E</c>，或说不准。</summary>
    private readonly record struct Fallthrough(bool Known, SemanticExpression? Value)
    {
        public static Fallthrough Unknown => new(false, null);

        public static Fallthrough End => new(true, null);
    }

    /// <summary>块里第 <paramref name="at"/> 句执行完、落到后面时接着执行什么：后面没有了就是块自己的去向；只剩空 return、或只剩一句 return E。</summary>
    private static Fallthrough After(System.Collections.Immutable.ImmutableArray<StructuredStatement> statements, int at, Fallthrough outer)
    {
        if (at + 1 == statements.Length)
        {
            return outer;
        }

        if (statements.Skip(at + 1).All(statement =>
                StructuredContinuation.IsInvisible(statement)
                || statement is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }))
        {
            return Fallthrough.End;
        }

        var next = StructuredContinuation.NextVisible(statements, at);
        return next < statements.Length
            && StructuredContinuation.NextVisible(statements, next) == statements.Length
            && statements[next] is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } value } }
                ? new Fallthrough(true, value)
                : Fallthrough.Unknown;
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block, Fallthrough fallthrough, Census census)
    {
        var statements = block.Statements.Select((statement, at) => Nested(statement, census, After(block.Statements, at, fallthrough))).ToList();
        var changed = statements.Where((statement, at) => !ReferenceEquals(statement, block.Statements[at])).Any();
        for (var index = statements.Count - 1; index >= 0; index--)
        {
            if (IsRedundantGuard(statements, index, fallthrough))
            {
                statements.RemoveAt(index);
                changed = true;
            }
            else if (SpecializedElse(statements, index, census) is { } loopArm)
            {
                statements.RemoveAt(index);
                statements.InsertRange(index, loopArm.Statements);
                changed = true;
            }
        }

        return changed ? StructuredStatementFactory.Block(statements) : block;
    }

    /// <summary>整个体里各局部出现的次数，与取过地址的局部（经指针写的值追不到）。</summary>
    private sealed class Census
    {
        private Census(Dictionary<int, int> counts, HashSet<int> escaped)
        {
            Counts = counts;
            Escaped = escaped;
        }

        public Dictionary<int, int> Counts { get; }

        public HashSet<int> Escaped { get; }

        public static Census Of(StructuredStatement.Block body)
        {
            var escaped = new HashSet<int>();
            var dummyParams = new HashSet<int>();
            SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, escaped, dummyParams);
            return new Census(LocalCounts(body), escaped);
        }

        public static Dictionary<int, int> LocalCounts(StructuredStatement statement)
        {
            var counts = new Dictionary<int, int>();
            foreach (var node in StructuredExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local local)
                {
                    counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
                }
            }

            return counts;
        }
    }

    /// <summary>
    /// if / else 形的零次守卫（见类型注释）：循环在 then 臂时条件 c 就是「会进循环」，在 else 臂时取反。成立时返回替换整条 if 的循环臂。
    /// </summary>
    private static StructuredStatement.Block? SpecializedElse(List<StructuredStatement> statements, int index, Census census)
    {
        if (statements[index] is not StructuredStatement.If { Else: { } otherwise } branch
            || !ForLoopResugaringPass.IsPureBound(branch.Condition) && !IsPureComparison(branch.Condition))
        {
            return null;
        }

        var prefix = ConstantPrefix(statements, index, census);
        return LoopArmCovers(branch.Then, otherwise, branch.Condition, prefix, census) ? branch.Then
            : LoopArmCovers(otherwise, branch.Then, StructuredStatementFactory.Negate(branch.Condition), prefix, census) ? otherwise
            : null;
    }

    private static bool LoopArmCovers(
        StructuredStatement.Block loopArm,
        StructuredStatement.Block other,
        SemanticExpression runs,
        IReadOnlyDictionary<int, SemanticExpression> prefix,
        Census census)
    {
        // 循环臂：P（局部赋值）、for、Q。
        var cursor = 0;
        while (cursor < loopArm.Statements.Length
            && loopArm.Statements[cursor] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local } })
        {
            cursor++;
        }

        if (cursor >= loopArm.Statements.Length
            || loopArm.Statements[cursor] is not StructuredStatement.For
            {
                Initializer: { Target: SemanticExpression.Local iterator, Value: var initial }
            } loop
            || !loop.ExtraInitializers.IsDefaultOrEmpty
            || StructuredLabels.ContainsLabel(other)
            || !IsInertValue(initial)
            || SignedComparisonWidth(runs) is not { } width
            || !ForLoopResugaringPass.TryAsBoundAtLeast(runs, out var tested, out var testedAtLeast))
        {
            return false;
        }

        var before = loopArm.Statements.Take(cursor).ToList();
        var after = loopArm.Statements.Skip(cursor + 1).ToList();
        var taken = new Dictionary<int, SemanticExpression>(prefix);
        if (Simulate(before, taken) is null)
        {
            return false;
        }

        // ¬c 推出首轮不成立：c 是 B ≥ m'、首轮是 B ≥ m，首轮成立就有 c（m ≥ m'）。
        var entry = new Dictionary<int, SemanticExpression>(taken) { [iterator.Id] = Fold(ForLoopResugaringPass.Substitute(initial, taken)) };
        var first = ForLoopResugaringPass.Substitute(loop.Condition, entry);
        if (SignedComparisonWidth(first) != width
            || !ForLoopResugaringPass.TryAsBoundAtLeast(first, out var bound, out var atLeast)
            || !ForLoopResugaringPass.SameBound(bound, tested)
            || testedAtLeast > atLeast)
        {
            return false;
        }

        var skipped = new Dictionary<int, SemanticExpression>(entry);
        var elsewhere = new Dictionary<int, SemanticExpression>(prefix);
        if (Simulate(after, skipped) is null || Simulate(other.Statements, elsewhere) is null)
        {
            return false;
        }

        // 两臂里出现过的每个局部，零次路径上两边的终值都得相同（只读的两边都没写，自然相同）；
        // 只活在某一臂里的临时量（循环变量也在其中）if 之后没人读，不比。
        var loopCounts = Census.LocalCounts(loopArm);
        var otherCounts = Census.LocalCounts(other);
        foreach (var id in loopCounts.Keys.Union(otherCounts.Keys))
        {
            var total = census.Counts.GetValueOrDefault(id);
            if (loopCounts.GetValueOrDefault(id) != total
                && otherCounts.GetValueOrDefault(id) != total
                && !SameFinal(id, skipped, elsewhere, prefix))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>语句（含嵌套）里被写/按引用传出的局部。</summary>
    private static IEnumerable<int> Written(StructuredStatement statement)
    {
        var written = new HashSet<int>();
        foreach (var node in StructuredExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.Local local && StructuredLocalWrites.Writes(statement, local.Id))
            {
                written.Add(local.Id);
            }
        }

        return written;
    }

    /// <summary>
    /// if 之前同块里一路赋成常量、之后没再被写的局部（被嵌套语句写过、取过地址、遇标签绕过的不算）：零次路径上它们的值是已知的。
    /// </summary>
    private static Dictionary<int, SemanticExpression> ConstantPrefix(List<StructuredStatement> statements, int index, Census census)
    {
        var known = new Dictionary<int, SemanticExpression>();
        for (var cursor = 0; cursor < index; cursor++)
        {
            if (StructuredLabels.ContainsLabel(statements[cursor]))
            {
                known.Clear();
                continue;
            }

            if (statements[cursor] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                })
            {
                foreach (var otherId in known.Keys.ToList())
                {
                    if (otherId != target.Id && StructuredLocalWrites.Writes(statements[cursor], otherId))
                    {
                        known.Remove(otherId);
                    }
                }

                if (value is SemanticExpression.Constant && !census.Escaped.Contains(target.Id))
                {
                    known[target.Id] = value;
                }
                else
                {
                    known.Remove(target.Id);
                }

                continue;
            }

            foreach (var id in Written(statements[cursor]))
            {
                known.Remove(id);
            }
        }

        return known;
    }

    /// <summary>
    /// 零次路径上顺序执行这些语句：只有无副作用、抛不出异常的局部赋值，和条件折成常量的 if（只走取到的那臂）。执行不了返回 null。
    /// </summary>
    private static Dictionary<int, SemanticExpression>? Simulate(IEnumerable<StructuredStatement> statements, Dictionary<int, SemanticExpression> state)
    {
        foreach (var statement in statements)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                    when IsInertValue(value):
                    state[target.Id] = Fold(ForLoopResugaringPass.Substitute(value, state));
                    break;
                case StructuredStatement.If conditional
                    when IsInertValue(conditional.Condition)
                        && Truth(Fold(ForLoopResugaringPass.Substitute(conditional.Condition, state))) is { } truth:
                    if ((truth ? conditional.Then : conditional.Else) is { } arm && Simulate(arm.Statements, state) is null)
                    {
                        return null;
                    }

                    break;
                case var invisible when StructuredContinuation.IsInvisible(invisible):
                    break;
                default:
                    return null;
            }
        }

        return state;
    }

    /// <summary>两条路走完之后局部 <paramref name="id"/> 的值相同：都没写就都是进 if 之前那颗。</summary>
    private static bool SameFinal(
        int id,
        IReadOnlyDictionary<int, SemanticExpression> left,
        IReadOnlyDictionary<int, SemanticExpression> right,
        IReadOnlyDictionary<int, SemanticExpression> prefix)
    {
        var hasLeft = left.TryGetValue(id, out var a);
        var hasRight = right.TryGetValue(id, out var b);
        if (!hasLeft && !hasRight)
        {
            return true;
        }

        a ??= prefix.GetValueOrDefault(id) ?? Unchanged(id, b!);
        b ??= prefix.GetValueOrDefault(id) ?? Unchanged(id, a);
        return SameValue(a, b);
    }

    /// <summary>没写过的局部就是它自己：拿对面那颗值里同号的局部节点来比（对面就是 <c>x = x</c> 才相同）。</summary>
    private static SemanticExpression Unchanged(int id, SemanticExpression other) =>
        other is SemanticExpression.Local { Id: var same } && same == id
            ? other
            : new SemanticExpression.Unknown("unchanged", null, other.Type, other.Evidence);

    private static bool SameValue(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Constant a && right is SemanticExpression.Constant b
            ? SameConstant(a, b)
            : left is not SemanticExpression.Unknown && StructuralEquality.Equal(left, right);

    /// <summary>
    /// 零次路径上会执行、却不能多出副作用或异常的值：常量、局部、形参、零值占位、this 上的字段与值类型里的字段（内联在值里，
    /// 读它抛不出；静态字段可能触发类初始化，不收），以及它们之间的转换和不含整数除法 / 取余的运算。
    /// </summary>
    private static bool IsInertValue(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true } => true,
            SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: -1 } } => true,
            SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue } receiver } => IsInertValue(receiver),
            SemanticExpression.Unary
            {
                Operator: "-" or "~" or "!" or "sign_extend" or "zero_extend" or "truncate" or "float_convert" or "float_extend" or "float_truncate"
            } unary => IsInertValue(unary.Operand),
            SemanticExpression.Unary { Operator: "cast" } castUnary
                when castUnary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                    && castUnary.Operand.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum =>
                IsInertValue(castUnary.Operand),
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un") } binary =>
                IsInertValue(binary.Left) && IsInertValue(binary.Right),
            _ => false
        };

    private static bool? Truth(SemanticExpression condition) =>
        condition switch
        {
            SemanticExpression.Constant { Value: bool flag } => flag,
            SemanticExpression.Constant constant when TryInteger(constant, out var value) => value != 0,
            _ => null
        };

    /// <summary>常量上的转换、比较与加减乘（整数按类型位宽回绕，浮点按 IEEE），自底向上折。</summary>
    private static SemanticExpression Fold(SemanticExpression expression) =>
        SemanticExpressionRewrite.Expression(expression, node => node switch
        {
            SemanticExpression.Unary { Operand: SemanticExpression.Constant operand } unary => Convert(operand, unary) ?? node,
            SemanticExpression.Binary { Left: SemanticExpression.Constant left, Right: SemanticExpression.Constant right } binary =>
                Combine(left, right, binary) ?? node,
            _ => node
        });

    private static SemanticExpression? Convert(SemanticExpression.Constant operand, SemanticExpression.Unary unary)
    {
        if (unary.Operator is not ("-" or "cast" or "sign_extend" or "zero_extend" or "truncate" or "float_convert" or "float_extend" or "float_truncate"))
        {
            return null;
        }

        var negate = unary.Operator == "-";
        if (unary.Type is TypeConstraint.Float { Width: var floatWidth })
        {
            double? number = TryFloat(operand, out var real) ? real
                : TryInteger(operand, out var whole) && !negate ? whole
                : null;
            if (number is not { } value)
            {
                return null;
            }

            value = negate ? -value : value;
            return new SemanticExpression.Constant(floatWidth == 32 ? (object)(float)value : value, unary.Type, unary.Evidence);
        }

        if (unary.Type is TypeConstraint.Integer { Width: var width } target && TryInteger(operand, out var integer) && unary.Operator != "float_convert")
        {
            var signed = target.Signedness != Signedness.Unsigned;
            var bits = SemanticConstants.LowBits(negate ? unchecked(-integer) : integer, width, signExtend: signed && unary.Operator != "zero_extend");
            return new SemanticExpression.Constant(bits, unary.Type, unary.Evidence);
        }

        return null;
    }

    private static SemanticExpression? Combine(SemanticExpression.Constant left, SemanticExpression.Constant right, SemanticExpression.Binary binary)
    {
        if (TryFloat(left, out var a) && TryFloat(right, out var b))
        {
            bool? compared = binary.Operator switch
            {
                "==" => a == b,
                "!=" => a != b,
                "<" => a < b,
                "<=" => a <= b,
                ">" => a > b,
                ">=" => a >= b,
                _ => null
            };
            if (compared is { } truth)
            {
                return new SemanticExpression.Constant(truth, binary.Type, binary.Evidence);
            }

            double? computed = binary.Operator switch
            {
                "+f" or "+" => a + b,
                "-f" or "-" => a - b,
                "*f" or "*" => a * b,
                "/f" => a / b,
                _ => null
            };
            return computed is { } value && binary.Type is TypeConstraint.Float { Width: var width }
                ? new SemanticExpression.Constant(width == 32 ? (object)(float)value : value, binary.Type, binary.Evidence)
                : null;
        }

        if (TryInteger(left, out var x) && TryInteger(right, out var y)
            && Unsigned(left.Type) == Unsigned(right.Type))
        {
            var unsigned = Unsigned(left.Type);
            bool? compared = binary.Operator switch
            {
                "==" => x == y,
                "!=" => x != y,
                "<" => unsigned ? (ulong)x < (ulong)y : x < y,
                "<=" => unsigned ? (ulong)x <= (ulong)y : x <= y,
                ">" => unsigned ? (ulong)x > (ulong)y : x > y,
                ">=" => unsigned ? (ulong)x >= (ulong)y : x >= y,
                _ => null
            };
            if (compared is { } truth)
            {
                return new SemanticExpression.Constant(truth, binary.Type, binary.Evidence);
            }

            long? computed = binary.Operator switch
            {
                "+" => unchecked(x + y),
                "-" => unchecked(x - y),
                "*" => unchecked(x * y),
                _ => null
            };
            return computed is { } value && binary.Type is TypeConstraint.Integer { Width: var width } target
                ? new SemanticExpression.Constant(SemanticConstants.LowBits(value, width, signExtend: target.Signedness != Signedness.Unsigned), binary.Type, binary.Evidence)
                : null;
        }

        return null;
    }

    private static bool Unsigned(TypeConstraint type) =>
        type is TypeConstraint.Integer { Signedness: Signedness.Unsigned } or TypeConstraint.Enum { Underlying.Signedness: Signedness.Unsigned };

    /// <summary>浮点常量的值：float / double，或按类型位宽读的位模式。</summary>
    private static bool TryFloat(SemanticExpression.Constant constant, out double value)
    {
        value = 0;
        if (constant.Type is not TypeConstraint.Float { Width: var width })
        {
            return false;
        }

        switch (constant.Value)
        {
            case float single:
                value = single;
                return true;
            case double wide:
                value = wide;
                return true;
            case { } raw when SemanticConstants.TryInt64(raw, out var bits):
                value = width == 32 ? BitConverter.Int32BitsToSingle(unchecked((int)bits)) : BitConverter.Int64BitsToDouble(bits);
                return true;
            default:
                return false;
        }
    }

    /// <summary>整数（或枚举、bool）常量的值，按类型的位宽与符号读。</summary>
    private static bool TryInteger(SemanticExpression.Constant constant, out long value)
    {
        value = 0;
        if (constant.Value is bool flag)
        {
            value = flag ? 1 : 0;
            return true;
        }

        var (width, signed) = constant.Type switch
        {
            TypeConstraint.Integer integer => (integer.Width, integer.Signedness != Signedness.Unsigned),
            TypeConstraint.Enum enumeration => (enumeration.Underlying.Width, enumeration.Underlying.Signedness != Signedness.Unsigned),
            _ => (0, false)
        };
        if (width == 0 || constant.Value is float or double or string || !SemanticConstants.TryInt64(constant, out var raw))
        {
            return false;
        }

        value = SemanticConstants.LowBits(raw, width, signExtend: signed);
        return true;
    }

    private static bool SameConstant(SemanticExpression.Constant left, SemanticExpression.Constant right)
    {
        if (TryFloat(left, out var a) && TryFloat(right, out var b))
        {
            return a.Equals(b);
        }

        if (TryInteger(left, out var x) && TryInteger(right, out var y))
        {
            return x == y && left.Type.GetType() == right.Type.GetType();
        }

        return Equals(left.Value, right.Value) && left.Type.GetType() == right.Type.GetType();
    }

    private static bool IsRedundantGuard(List<StructuredStatement> statements, int index, Fallthrough fallthrough)
    {
        if (statements[index] is not StructuredStatement.If
            {
                Else: null,
                Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Return early }]
            } guard
            || !ForLoopResugaringPass.IsPureBound(guard.Condition) && !IsPureComparison(guard.Condition)
            // ¬c 归一成「上界 B ≥ m'」。归一化会剥掉抬宽 / 截断，两次比较须同为有符号、同宽（无符号的 0 < n 与有符号的 n < 1 对负数说的不是一回事）。
            || SignedComparisonWidth(guard.Condition) is not { } width
            || !ForLoopResugaringPass.TryAsBoundAtLeast(StructuredStatementFactory.Negate(guard.Condition), out var tested, out var testedAtLeast))
        {
            return false;
        }

        // 守卫一去，这几句在 c 成立时也要执行：只放行既无副作用、也不会多抛异常的值（读字段、取元素、除法都可能抛；守卫读过的 B 再读一次不算）。
        var map = new Dictionary<int, SemanticExpression>();
        var cursor = index + 1;
        while (cursor < statements.Count
            && statements[cursor] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
            }
            && ForLoopResugaringPass.Substitute(value, map) is var substituted
            && IsInert(substituted, tested))
        {
            map[target.Id] = substituted;
            cursor++;
        }

        if (cursor >= statements.Count
            || statements[cursor] is not StructuredStatement.For
            {
                Initializer: { Target: SemanticExpression.Local iterator, Value: var initial }
            } loop
            || !loop.ExtraInitializers.IsDefaultOrEmpty)
        {
            return false;
        }

        var start = ForLoopResugaringPass.Substitute(initial, map);
        if (!IsInert(start, tested))
        {
            return false;
        }

        map[iterator.Id] = start;
        SemanticExpression? returned;
        var nextAfterLoop = StructuredContinuation.NextVisible(statements, cursor);
        if (nextAfterLoop < statements.Count
            && StructuredContinuation.NextVisible(statements, nextAfterLoop) == statements.Count
            && statements[nextAfterLoop] is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: var last } })
        {
            returned = last is null ? null : ForLoopResugaringPass.Substitute(last, map);
        }
        else if (nextAfterLoop == statements.Count && fallthrough.Known)
        {
            returned = fallthrough.Value is { } after ? ForLoopResugaringPass.Substitute(after, map) : null;
        }
        else
        {
            return false;
        }

        if (early.Value is null != returned is null
            || early.Value is { } value2 && !SameReturned(value2, returned!))
        {
            return false;
        }

        // c 成立时首轮不成立：¬c 是 B ≥ m'、首轮是 B ≥ m（同一个上界 B），m' ≤ m 时 B < m' 推出 B < m。
        var first = ForLoopResugaringPass.Substitute(loop.Condition, map);
        return SignedComparisonWidth(first) == width
            && ForLoopResugaringPass.TryAsBoundAtLeast(first, out var bound, out var atLeast)
            && ForLoopResugaringPass.SameBound(bound, tested)
            && testedAtLeast <= atLeast;
    }

    /// <summary>
    /// 两次 return 的值相同：结构相同，或都是零值（零值占位 <c>Default()</c>、0 / false / null / +0.0 常量）；两边同包着
    /// <c>abi.return_cast</c> 时比里面那颗。
    /// </summary>
    private static bool SameReturned(SemanticExpression left, SemanticExpression right)
    {
        if (left is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var leftInner] }
            && right is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var rightInner] })
        {
            return SameReturned(leftInner, rightInner);
        }

        return StructuralEquality.Equal(left, right) || IsZeroValue(left) && IsZeroValue(right);
    }

    private static bool IsZeroValue(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true } => true,
            SemanticExpression.Constant { Value: null or false } => true,
            SemanticExpression.Constant constant when TryFloat(constant, out var real) => real == 0 && !double.IsNegative(real),
            SemanticExpression.Constant constant when TryInteger(constant, out var whole) => whole == 0,
            _ => false
        };

    /// <summary>守卫条件是一次上界与常数的比较，上界本身是纯读（字段、Length / Count 读、局部）。</summary>
    private static bool IsPureComparison(SemanticExpression condition) =>
        condition is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" } compare
        && ForLoopResugaringPass.IsPureBound(compare.Left)
        && ForLoopResugaringPass.IsPureBound(compare.Right);

    /// <summary>
    /// 挪到守卫成立的路上也不会多出副作用或异常的值：常量、局部、形参、守卫已经读过的那个上界（纯读，再读一次抛不出守卫没抛的；
    /// 倒序的 <c>for (i = list.Count - 1; i &gt;= 0; i--)</c>），以及它们之间不含除法 / 取余的运算。
    /// </summary>
    private static bool IsInert(SemanticExpression expression, SemanticExpression tested) =>
        ForLoopResugaringPass.SameBound(expression, tested)
        || expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true } => true,
            SemanticExpression.Unary { Operator: "-" or "~" or "!" or "sign_extend" or "zero_extend" or "truncate" } unary =>
                IsInert(unary.Operand, tested),
            SemanticExpression.Unary { Operator: "cast" } castUnary
                when castUnary.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                    && castUnary.Operand.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum =>
                IsInert(castUnary.Operand, tested),
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un") } binary =>
                IsInert(binary.Left, tested) && IsInert(binary.Right, tested),
            _ => false
        };

    /// <summary>
    /// 有符号整数比较的位宽：非常量的一侧都是不带无符号标记的整数（或枚举）且同宽，常量一侧不看宽度。有符号值的符号扩展按原宽度算
    /// （<c>0 &lt; sign_extend(n)</c> 与 <c>0 &lt; n</c> 是同一个比较：for 的计数器收窄成 int 之前，条件里的上界还带着这层扩展）。
    /// </summary>
    private static int? SignedComparisonWidth(SemanticExpression condition)
    {
        if (condition is not SemanticExpression.Binary compare)
        {
            return null;
        }

        int? width = null;
        foreach (var side in (ReadOnlySpan<SemanticExpression>)[compare.Left, compare.Right])
        {
            if (side.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
                or TypeConstraint.Enum { Underlying.Signedness: Signedness.Unsigned })
            {
                return null;
            }

            if (side is SemanticExpression.Constant)
            {
                continue;
            }

            var compared = side is SemanticExpression.Unary
            {
                Operator: "sign_extend",
                Operand.Type: TypeConstraint.Integer { Signedness: not Signedness.Unsigned } or TypeConstraint.Enum { Underlying.Signedness: not Signedness.Unsigned }
            } extended
                ? extended.Operand
                : side;
            var held = compared.Type switch
            {
                TypeConstraint.Integer integer => integer.Width,
                TypeConstraint.Enum enumeration => enumeration.Underlying.Width,
                _ => (int?)null
            };
            if (held is null || width is { } seen && seen != held)
            {
                return null;
            }

            width = held;
        }

        return width;
    }

    /// <param name="fallthrough">这条语句执行完接着执行什么（块与 if 的臂落出去就是它；循环体、switch、try 不传下去）。</param>
    private static StructuredStatement Nested(StructuredStatement statement, Census census, Fallthrough fallthrough)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                return Block(block, fallthrough, census);
            case StructuredStatement.If conditional:
            {
                var then = Block(conditional.Then, fallthrough, census);
                var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock, fallthrough, census) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? conditional
                    : conditional with { Then = then, Else = otherwise };
            }
            case StructuredStatement.While loop when Block(loop.Body, Fallthrough.Unknown, census) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.DoWhile loop when Block(loop.Body, Fallthrough.Unknown, census) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.For loop when Block(loop.Body, Fallthrough.Unknown, census) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.ForEach loop when Block(loop.Body, Fallthrough.Unknown, census) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.Using scope when Block(scope.Body, Fallthrough.Unknown, census) is var body && !ReferenceEquals(body, scope.Body):
                return scope with { Body = body };
            case StructuredStatement.Switch selection:
            {
                var cases = selection.Cases.Select(item => (Item: item, Body: Block(item.Body, Fallthrough.Unknown, census))).ToList();
                var fallback = Block(selection.Default, Fallthrough.Unknown, census);
                return cases.All(pair => ReferenceEquals(pair.Body, pair.Item.Body)) && ReferenceEquals(fallback, selection.Default)
                    ? selection
                    : selection with { Cases = [.. cases.Select(pair => pair.Item with { Body = pair.Body })], Default = fallback };
            }
            case StructuredStatement.Try guarded:
                return StructuredRewrite.MapBlocks(guarded, child => Block(child, Fallthrough.Unknown, census));
            default:
                return statement;
        }
    }
}
