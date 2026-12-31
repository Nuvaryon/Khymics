using System.Collections.Immutable;
using System.Numerics;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// LLVM（SimplifyCFG、switch 降层）把几个等值比较并成一次位测试：先判范围，再查掩码。<c>(uint)x &gt; 58 || (1L &lt;&lt; x &amp; M) == 0</c>、
/// <c>if ((uint)x &gt; 12) return true; return (M &gt;&gt; x &amp; 1) != 0;</c>、InstCombine 再并一步的 <c>((M &gt;&gt; x) | (x &gt; 9 ? 1 : 0)) &amp; 1</c>。
/// 掩码上的位就是 x 的取值，按 x 写回等值比较（连续三个以上写成区间）；x 是 <c>y - K</c> 的单写局部时写 y 的值（<c>c == '"'</c>、<c>light != Light.Rear</c>）。
/// 只有范围检查能证明 x 落在掩码宽度以内才动：同一个式子里的，或者先于这里的提前退出 / 外层条件。范围已知时掩码取反更短就写取反那边。
/// </summary>
public sealed class StructuredBitTestPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (!StructuredExpressionWalk.All(body).Any(IsShift))
        {
            return body;
        }

        var mutated = MutatedOf(body);
        var walker = new Walker(StructuredComponentwiseVectorPass.Count(body), mutated, IsBoolean(context.Semantic.ReturnType));
        var rewritten = walker.Block(body, Facts.Empty);
        if (!walker.Changed)
        {
            return body;
        }

        // x 的读少了：`x = c - K` 没人读了就删，只剩范围检查一处读就代进去（交给后面的区间测试写回）。
        return new ExpressionInliningPass().Rewrite(new StructuredUnusedAssignPass().Rewrite(rewritten, context), context);
    }

    private static bool IsShift(SemanticExpression node) =>
        node is SemanticExpression.Binary { Operator: "<<", Left: var one } && SemanticConstants.TryInt64(one, out var value) && value == 1
        || node is SemanticExpression.Binary { Operator: ">>u" or ">>", Left: SemanticExpression.Constant };

    private static bool IsBoolean(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 } or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };

    private static (HashSet<int> Locals, HashSet<int> Parameters, bool Anything) MutatedOf(StructuredStatement root)
    {
        var locals = new HashSet<int>();
        var parameters = new HashSet<int>();
        var anything = false;
        void AddSemantic(SemanticStatement statement)
        {
            var m = StructuredLocalWrites.MutatedVariablesOf(statement);
            anything |= m.Anything;
            locals.UnionWith(m.Locals);
            parameters.UnionWith(m.Parameters);
        }

        void AddExpr(SemanticExpression? expression)
        {
            if (expression is not null)
            {
                AddSemantic(new SemanticStatement.Expression(expression, expression.Evidence));
            }
        }

        void Visit(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic sem:
                    AddSemantic(sem.Statement);
                    break;
                case StructuredStatement.Block block:
                    foreach (var s in block.Statements)
                    {
                        Visit(s);
                    }

                    break;
                case StructuredStatement.If branch:
                    AddExpr(branch.Condition);
                    Visit(branch.Then);
                    if (branch.Else is { } els)
                    {
                        Visit(els);
                    }

                    break;
                case StructuredStatement.While loop:
                    AddExpr(loop.Condition);
                    Visit(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Visit(loop.Body);
                    AddExpr(loop.Condition);
                    break;
                case StructuredStatement.For loop:
                    AddSemantic(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var e in loop.ExtraInitializers)
                        {
                            AddSemantic(e);
                        }
                    }

                    AddExpr(loop.Condition);
                    AddSemantic(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var e in loop.ExtraIterators)
                        {
                            AddSemantic(e);
                        }
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    AddExpr(loop.Collection);
                    if (loop.Item is { } item)
                    {
                        locals.Add(item.Id);
                    }

                    Visit(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    AddExpr(scope.Initializer);
                    locals.Add(scope.Resource.Id);
                    Visit(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    AddExpr(selection.Selector);
                    foreach (var caseItem in selection.Cases)
                    {
                        if (!caseItem.Matches.IsDefaultOrEmpty)
                        {
                            foreach (var m in caseItem.Matches)
                            {
                                AddExpr(m);
                            }
                        }

                        Visit(caseItem.Body);
                    }

                    Visit(selection.Default);
                    break;
                case StructuredStatement.GotoCase gotoCase:
                    AddExpr(gotoCase.CaseValue);
                    break;
                case StructuredStatement.Try guarded:
                    Visit(guarded.Body);
                    if (guarded.Exception is { } ex)
                    {
                        locals.Add(ex.Id);
                    }

                    Visit(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var c in guarded.Catches)
                        {
                            AddExpr(c.Filter);
                            if (c.Exception is { } cx)
                            {
                                locals.Add(cx.Id);
                            }

                            Visit(c.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Visit(fin);
                    }

                    break;
            }
        }

        Visit(root);
        return (locals, parameters, anything);
    }

    private sealed record Facts(ImmutableDictionary<int, ulong> Bounds)
    {
        public static Facts Empty { get; } = new(ImmutableDictionary<int, ulong>.Empty);

        public Facts With(int local, ulong bound) =>
            Bounds.TryGetValue(local, out var known) && known <= bound ? this : new Facts(Bounds.SetItem(local, bound));
    }

    private sealed class Walker(
        StructuredComponentwiseVectorPass.Census census,
        (HashSet<int> Locals, HashSet<int> Parameters, bool Anything) mutated,
        bool returnsBoolean)
    {
        public bool Changed { get; private set; }

        public StructuredStatement.Block Block(StructuredStatement.Block block, Facts facts)
        {
            var output = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                output.Add(Statement(statement, ref facts));
            }

            return block with { Statements = output.ToImmutable() };
        }

        private StructuredStatement Statement(StructuredStatement statement, ref Facts facts)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var cast] } } returned } semantic
                    when returnsBoolean && Test(cast) is not null && Lowered(cast, facts) is { } test:
                    Changed = true;
                    return semantic with { Statement = returned with { Value = test } };
                case StructuredStatement.Semantic semantic:
                {
                    var known = facts;
                    return semantic with { Statement = SemanticExpressionMap.Map(semantic.Statement, node => Node(node, known)) };
                }

                case StructuredStatement.Block nested:
                    return Block(nested, facts);
                case StructuredStatement.If branch:
                {
                    var condition = Condition(branch.Condition, facts);
                    var then = Block(branch.Then, Assume(branch.Condition, true, facts));
                    var otherwise = branch.Else is { } other ? Block(other, Assume(branch.Condition, false, facts)) : null;
                    if (Exits(branch.Then) && (otherwise is null || !Exits(otherwise)))
                    {
                        facts = Assume(branch.Condition, false, facts);
                    }
                    else if (otherwise is not null && Exits(otherwise) && !Exits(branch.Then))
                    {
                        facts = Assume(branch.Condition, true, facts);
                    }

                    return branch with { Condition = condition, Then = then, Else = otherwise };
                }

                case StructuredStatement.While loop:
                    return loop with { Condition = Condition(loop.Condition, facts), Body = Block(loop.Body, Assume(loop.Condition, true, facts)) };
                case StructuredStatement.DoWhile loop:
                    return loop with { Body = Block(loop.Body, facts), Condition = Condition(loop.Condition, facts) };
                case StructuredStatement.For loop:
                    return loop with { Condition = Condition(loop.Condition, facts), Body = Block(loop.Body, Assume(loop.Condition, true, facts)) };
                case StructuredStatement.ForEach loop:
                    return loop with { Body = Block(loop.Body, facts) };
                case StructuredStatement.Using scope:
                    return scope with { Body = Block(scope.Body, facts) };
                case StructuredStatement.Switch selection:
                {
                    var known = facts;
                    return selection with
                    {
                        Selector = SemanticExpressionMap.Map(selection.Selector, node => Node(node, known)),
                        Cases =
                        [
                            .. selection.Cases.Select(item => item with
                            {
                                Matches = item.Matches.IsDefault
                                    ? item.Matches
                                    : [.. item.Matches.Select(match => SemanticExpressionMap.Map(match, node => Node(node, known)))],
                                Body = Block(item.Body, known)
                            })
                        ],
                        Default = Block(selection.Default, known)
                    };
                }

                case StructuredStatement.Label:
                    facts = Facts.Empty;
                    return statement;
                case StructuredStatement.Try guarded:
                    return guarded with
                    {
                        Body = Block(guarded.Body, facts),
                        Handler = Block(guarded.Handler, Facts.Empty),
                        Catches = guarded.Catches.IsDefault
                            ? guarded.Catches
                            : [.. guarded.Catches.Select(c => c with
                            {
                                Filter = c.Filter is { } filter ? Condition(filter, Facts.Empty) : null,
                                Body = Block(c.Body, Facts.Empty)
                            })],
                        Finally = guarded.Finally is { } fin ? Block(fin, Facts.Empty) : null
                    };
                default:
                    return statement;
            }
        }

        private SemanticExpression Condition(SemanticExpression condition, Facts facts) =>
            // 条件里裸的 `(M >> x) & 1` 就是真假。
            Test(condition) is not null && Lowered(condition, facts) is { } test
                ? Done(test)
                : SemanticExpressionMap.Map(condition, node => Node(node, facts));

        private SemanticExpression Done(SemanticExpression result)
        {
            Changed = true;
            return result;
        }

        private SemanticExpression Node(SemanticExpression node, Facts facts)
        {
            switch (node)
            {
                // `(uint)x > N || 不在掩码里`：超范围也不在掩码里，范围检查是多余的。
                case SemanticExpression.Binary { Operator: "||", Left: var left, Right: var right } either:
                    if (Bound(left, whenTrue: false) is var (above, limit)
                        && Test(right) is { Member: false, Value: var value } test
                        && StructuralEquality.Equal(above, value)
                        && Chain(test, limit, either, restricted: false) is { } outside)
                    {
                        return Done(outside);
                    }

                    return either with { Right = Condition(right, Assume(left, false, facts)) };
                case SemanticExpression.Binary { Operator: "&&", Left: var left, Right: var right } both:
                    if (Bound(left, whenTrue: true) is var (within, limit2)
                        && Test(right) is { Member: true, Value: var value2 } test2
                        && StructuralEquality.Equal(within, value2)
                        && Chain(test2, limit2, both, restricted: false) is { } inside)
                    {
                        return Done(inside);
                    }

                    return both with { Right = Condition(right, Assume(left, true, facts)) };
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var yes, var no] } select:
                {
                    var whenYes = Lowered(yes, Assume(condition, true, facts));
                    var whenNo = Lowered(no, Assume(condition, false, facts));
                    return whenYes is null && whenNo is null
                        ? select
                        : Done(select with { Arguments = [condition, whenYes ?? yes, whenNo ?? no] });
                }

                default:
                    return Test(node) is { Bare: false } && Lowered(node, facts) is { } direct ? Done(direct) : node;
            }
        }

        /// <summary>位测试在已知范围下写成等值比较；不是位测试、范围不够为 null。</summary>
        private SemanticExpression? Lowered(SemanticExpression node, Facts facts)
        {
            if (Test(node) is not { } test)
            {
                return null;
            }

            if (test.Above is { } above)
            {
                // ((M >> x) | ((uint)x > N)) & 1：范围内查掩码，超出范围按无符号比较（负数同样超出范围！）。
                var unsignedOp = test.Value.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned } or TypeConstraint.Integer { IsCharacter: true }
                    ? ">"
                    : ">u";
                return Chain(test with { Above = null }, above, node, restricted: false) is { } member
                    ? new SemanticExpression.Binary("||", Compare(unsignedOp, test.Value, above, node), member, BooleanOf(node), node.Evidence)
                    : null;
            }

            return test.Value is SemanticExpression.Local { Id: var local }
                && census.Writes.GetValueOrDefault(local) == 1
                && facts.Bounds.TryGetValue(local, out var bound)
                    ? Chain(test, bound, node, restricted: true)
                    : null;
        }

        private static SemanticExpression.Binary Compare(string test, SemanticExpression value, ulong constant, SemanticExpression at) =>
            new(test, value, new SemanticExpression.Constant(unchecked((long)constant), value.Type, at.Evidence), BooleanOf(at), at.Evidence);

        private static TypeConstraint BooleanOf(SemanticExpression at) => new TypeConstraint.Integer(1, Signedness.Unsigned, at.Evidence);

        /// <summary>按 x 的取值写：取值落在 [0, bound] 内的那些位；<paramref name="restricted"/>（范围已知）时掩码取反更短就写取反那边。</summary>
        private SemanticExpression? Chain(BitTest test, ulong bound, SemanticExpression at, bool restricted)
        {
            if (bound >= (ulong)test.Width)
            {
                return null;
            }

            var domain = bound == 63 ? ulong.MaxValue : (1UL << (int)bound + 1) - 1;
            var bits = test.Mask & domain;
            var complement = ~test.Mask & domain;
            if (bits == 0 || complement == 0)
            {
                return null;
            }

            var (value, offset) = Based(test.Value);
            var member = test.Member;
            if (restricted && Terms(complement) < Terms(bits))
            {
                (bits, member) = (complement, !member);
            }

            SemanticExpression? chain = null;
            foreach (var (first, last) in Runs(bits))
            {
                long lo, hi;
                try
                {
                    lo = checked(first + offset);
                    hi = checked(last + offset);
                }
                catch (OverflowException)
                {
                    return null;
                }

                if (!FitsInIntegerType(value.Type, lo, hi))
                {
                    return null;
                }

                var term = Term(value, lo, hi, member, at);
                if (last - first == 1)
                {
                    chain = Join(chain, Term(value, lo, lo, member, at), member, at);
                    term = Term(value, hi, hi, member, at);
                }

                chain = Join(chain, term, member, at);
            }

            return chain;
        }

        private static SemanticExpression Join(SemanticExpression? chain, SemanticExpression term, bool member, SemanticExpression at) =>
            chain is null ? term : new SemanticExpression.Binary(member ? "||" : "&&", chain, term, BooleanOf(at), at.Evidence);

        private static SemanticExpression Term(SemanticExpression value, long first, long last, bool member, SemanticExpression at)
        {
            SemanticExpression Test(string test, long constant) =>
                new SemanticExpression.Binary(test, value, new SemanticExpression.Constant(constant, value.Type, at.Evidence), BooleanOf(at), at.Evidence);

            return first == last
                ? Test(member ? "==" : "!=", first)
                : new SemanticExpression.Binary(
                    member ? "&&" : "||",
                    Test(member ? ">=" : "<", first),
                    Test(member ? "<=" : ">", last),
                    BooleanOf(at),
                    at.Evidence);
        }

        /// <summary>连续的位：一段算一项（两个连续的值写两项，三个以上写区间），只用来比两边谁短。</summary>
        private static int Terms(ulong bits) =>
            Runs(bits).Sum(run => run.Last - run.First == 1 ? 2 : 1);

        private static IEnumerable<(long First, long Last)> Runs(ulong bits)
        {
            while (bits != 0)
            {
                var first = BitOperations.TrailingZeroCount(bits);
                var length = BitOperations.TrailingZeroCount(~(bits >> first));
                yield return (first, first + length - 1);
                bits = length + first >= 64 ? 0 : bits & ~(((1UL << length) - 1) << first);
            }
        }

        /// <summary>x 是 <c>y - K</c> 的单写局部、y 读几遍都一样：比较 y（取值加回 K）。</summary>
        private (SemanticExpression Value, long Offset) Based(SemanticExpression x)
        {
            if (x is SemanticExpression.Local { Id: var id }
                && census.Writes.GetValueOrDefault(id) == 1
                && census.Values.TryGetValue(id, out var defined)
                && defined is SemanticExpression.Binary { Operator: "-" or "+", Left: var left, Right: var right }
                && SemanticConstants.TryInt64(right, out var amount)
                && Unconverted(left) is var root
                && IsStable(root))
            {
                // w 寄存器上的加减按 32 位回绕：`mov w9, #-0xfe81; add w10, w8, w9`，常数读出来是 0xFFFF017F，当 64 位加回去就成了 `letter != -4294902143L`（恒真）。
                if (amount is < int.MinValue or > int.MaxValue
                    && (defined.Type is TypeConstraint.Integer { Width: <= 32 } || root.Type is TypeConstraint.Integer { Width: <= 32 } or TypeConstraint.Enum))
                {
                    amount = unchecked((int)amount);
                }

                return (root, defined is SemanticExpression.Binary { Operator: "-" } ? amount : -amount);
            }

            return (x, 0);
        }

        private static bool FitsInIntegerType(TypeConstraint type, long lo, long hi)
        {
            if (type is not TypeConstraint.Integer integer)
            {
                return true;
            }

            if (integer.IsCharacter || integer.Signedness == Signedness.Unsigned)
            {
                if (lo < 0)
                {
                    return false;
                }

                return integer.Width switch
                {
                    8 => hi <= byte.MaxValue,
                    16 => hi <= ushort.MaxValue,
                    32 => hi <= uint.MaxValue,
                    64 => true,
                    _ => false
                };
            }

            if (integer.Signedness == Signedness.Signed)
            {
                return integer.Width switch
                {
                    8 => lo >= sbyte.MinValue && hi <= sbyte.MaxValue,
                    16 => lo >= short.MinValue && hi <= short.MaxValue,
                    32 => lo >= int.MinValue && hi <= int.MaxValue,
                    64 => true,
                    _ => false
                };
            }

            return integer.Width switch
            {
                32 => lo >= int.MinValue && hi <= uint.MaxValue,
                64 => true,
                _ => false
            };
        }

        private bool IsStable(SemanticExpression expression) =>
            !mutated.Anything
            && expression switch
            {
                SemanticExpression.Local { Id: var id } => census.Writes.GetValueOrDefault(id) <= 1,
                SemanticExpression.Parameter { Index: var index } => !mutated.Parameters.Contains(index),
                _ => false
            };

        private Facts Assume(SemanticExpression condition, bool outcome, Facts facts)
        {
            switch (condition)
            {
                case SemanticExpression.Unary { Operator: "!", Operand: var operand }:
                    return Assume(operand, !outcome, facts);
                case SemanticExpression.Binary { Operator: "&&", Left: var left, Right: var right } when outcome:
                    return Assume(right, true, Assume(left, true, facts));
                case SemanticExpression.Binary { Operator: "||", Left: var left, Right: var right } when !outcome:
                    return Assume(right, false, Assume(left, false, facts));
            }

            return Bound(condition, outcome) is var (value, bound)
                && value is SemanticExpression.Local { Id: var local }
                && census.Writes.GetValueOrDefault(local) == 1
                    ? facts.With(local, bound)
                    : facts;
        }

        /// <summary>这个无符号比较得 <paramref name="whenTrue"/> 时 x 的上界。有符号的比较不算（负数按位测试会绕回去）。</summary>
        private static (SemanticExpression Value, ulong Bound)? Bound(SemanticExpression condition, bool whenTrue) =>
            IntegerIntervals.UnsignedComparison(condition, whenTrue) is { Low: 0 } range
                ? (Unconverted(range.Subject), range.High)
                : null;

        private sealed record BitTest(SemanticExpression Value, ulong Mask, bool Member, int Width, bool Bare, ulong? Above = null);

        /// <summary>认位测试的几种写法。Bare：没有比较的 <c>(M &gt;&gt; x) &amp; 1</c>，要在真假位置上才算。</summary>
        private static BitTest? Test(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.Unary { Operator: "!", Operand: var operand } when Test(operand) is { } negated:
                    return negated with { Member = !negated.Member, Bare = false };
                case SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right } compare
                    when SemanticConstants.TryInt64(right, out var zero) && zero == 0 && Masked(left) is { } masked:
                    return masked with { Member = compare.Operator == "!=", Bare = false };
                case SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right } compare
                    when SemanticConstants.TryInt64(left, out var zero) && zero == 0 && Masked(right) is { } masked:
                    return masked with { Member = compare.Operator == "!=", Bare = false };
                default:
                    return Masked(node);
            }
        }

        /// <summary><c>1L &lt;&lt; x &amp; M</c> 或 <c>(M &gt;&gt; x) &amp; 1</c>（中间可以有整数转换）。</summary>
        private static BitTest? Masked(SemanticExpression node)
        {
            if (Unconverted(node) is not SemanticExpression.Binary { Operator: "&", Left: var left, Right: var right })
            {
                return null;
            }

            if (SemanticConstants.TryInt64(right, out var rightConstant))
            {
                return Pair(left, rightConstant);
            }

            return SemanticConstants.TryInt64(left, out var leftConstant) ? Pair(right, leftConstant) : null;

            static ulong MaskBits(SemanticExpression.Binary shift, long bits, int width) =>
                width == 32 && shift.Operator == ">>u" ? unchecked((uint)bits) : unchecked((ulong)bits);

            static BitTest? Pair(SemanticExpression shifted, long constant) =>
                Unconverted(shifted) switch
                {
                    SemanticExpression.Binary { Operator: "<<", Left: var one, Right: var amount } shift
                        when SemanticConstants.TryInt64(one, out var unit) && unit == 1 && IsSubject(amount) =>
                        new BitTest(Unconverted(amount), unchecked((ulong)constant), true, WidthOf(shift, constant), false),
                    SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var mask, Right: var amount } shift
                        when constant == 1 && SemanticConstants.TryInt64(mask, out var bits) && IsSubject(amount) =>
                        new BitTest(Unconverted(amount), MaskBits(shift, bits, WidthOf(shift, bits)), true, WidthOf(shift, bits), true),
                    // InstCombine 把范围检查并进来：((M >> x) | (x > N ? 1 : 0)) & 1。
                    SemanticExpression.Binary { Operator: "|", Left: var one, Right: var other } when constant == 1 =>
                        Merged(one, other) ?? Merged(other, one),
                    _ => null
                };

            static BitTest? Merged(SemanticExpression shifted, SemanticExpression range) =>
                Unconverted(shifted) is SemanticExpression.Binary { Operator: ">>u" or ">>", Left: var mask, Right: var amount } shift
                && SemanticConstants.TryInt64(mask, out var bits)
                && IsSubject(amount)
                && Bound(Unconverted(range), whenTrue: false) is var (value, bound)
                && StructuralEquality.Equal(value, Unconverted(amount))
                    ? new BitTest(value, MaskBits(shift, bits, WidthOf(shift, bits)), true, WidthOf(shift, bits), true, bound)
                    : null;
        }

        private static int WidthOf(SemanticExpression.Binary shift, long constant) =>
            shift.Type is TypeConstraint.Integer { Width: 64 } || constant > uint.MaxValue || constant < int.MinValue ? 64 : 32;

        /// <summary>x 能读第二遍：局部、形参，或它们的整数转换。</summary>
        private static bool IsSubject(SemanticExpression amount) =>
            Unconverted(amount) is SemanticExpression.Local or SemanticExpression.Parameter;

        private static SemanticExpression Unconverted(SemanticExpression expression)
        {
            while (expression is SemanticExpression.Unary { Operator: "cast" or "truncate" or "int_convert" or "uint_convert" or "sign_extend" or "zero_extend", Operand: var operand } unary
                && !IsNarrowingCast(unary))
            {
                expression = operand;
            }

            return expression;
        }

        private static bool IsNarrowingCast(SemanticExpression.Unary unary) =>
            unary.Type is TypeConstraint.Integer target
            && unary.Operand.Type is TypeConstraint.Integer source
            && (target.Width < source.Width
                || (unary.Operator == "truncate" && target.Width < 32));

        private static bool Exits(StructuredStatement.Block block) =>
            !StructuredContinuation.CanCompleteNormally(block);
    }
}
