using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把同一选择子上、被关系枢轴劈开的两张 <c>switch</c> 合成一张。
///
/// 编译器（clang / il2cpp，Unity 2020–6000 都是这套）对稀疏
/// <c>switch (c)</c> 生成二分树：<c>if (c &lt;= P) switch; else switch</c>。
/// 两侧 case 不重叠、且各自落在枢轴对应半区间时，源码就是一张
/// <c>switch</c>。else 侧常带汇合临时量
/// <c>t = …; 共享尾; x = t</c>——那是 SSA phi，不是第二份控制流；
/// 先折回 <c>x</c> 再比 default。区间叶子（两侧 default 不同）不动。
/// 不绑脚本、不写关系模式。
/// </summary>
public sealed class StructuredPivotSwitchMergePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block) =>
        StructuredStatementFactory.Block(block.Statements.Select(RewriteNested));

    private static StructuredStatement RewriteIf(StructuredStatement.If conditional)
    {
        var rewritten = new StructuredStatement.If(
            conditional.Condition,
            RewriteBlock(conditional.Then),
            conditional.Else is { } otherwise ? RewriteBlock(otherwise) : null,
            conditional.Evidence);
        return TryMerge(rewritten, out var merged) ? merged : rewritten;
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.If conditional => RewriteIf(conditional),
            _ => StructuredRewrite.MapBlocks(statement, RewriteBlock)
        };

    private static bool TryMerge(
        StructuredStatement.If conditional,
        out StructuredStatement.Switch merged)
    {
        merged = null!;
        if (conditional.Else is null
            || !TryPivot(conditional.Condition, out var selector, out var @operator, out var bound, out var unsigned))
        {
            return false;
        }

        if (!TrySplitArm(conditional.Then, out var thenPrefix, out var thenSwitch, out var thenSuffix)
            || !TrySplitArm(conditional.Else, out var elsePrefix, out var elseSwitch, out var elseSuffix))
        {
            return false;
        }

        if (thenSwitch.Cases.Length == 0 || elseSwitch.Cases.Length == 0)
        {
            return false;
        }

        if (ContainsGotoCase(thenSwitch) || ContainsGotoCase(elseSwitch))
        {
            return false;
        }

        if (!SameSelector(Peel(selector), Peel(thenSwitch.Selector))
            || !SameSelector(Peel(selector), Peel(elseSwitch.Selector)))
        {
            return false;
        }

        if (!TryArrangeArms(
                thenPrefix,
                thenSwitch,
                thenSuffix,
                elsePrefix,
                elseSwitch,
                elseSuffix,
                out var clean,
                out var dirty,
                out var suffix,
                out var prefix))
        {
            return false;
        }

        if (!TryCaseValues(thenSwitch, out var thenValues)
            || !TryCaseValues(elseSwitch, out var elseValues))
        {
            return false;
        }

        if (thenValues.Overlaps(elseValues))
        {
            return false;
        }

        if (thenValues.Any(value => !Satisfies(value, @operator, bound, unsigned, selector.Type)))
        {
            return false;
        }

        if (elseValues.Any(value => Satisfies(value, @operator, bound, unsigned, selector.Type)))
        {
            return false;
        }

        if (suffix.Statements.Length > 0
            && (dirty.Cases.Any(item => HasInternalBreak(item.Body)) || HasInternalBreak(dirty.Default)))
        {
            return false;
        }

        var foldedCases = new List<StructuredStatement.SwitchCase>(dirty.Cases.Length);
        foreach (var item in dirty.Cases)
        {
            foldedCases.Add(item with { Body = FoldCopies(Concat(item.Body, suffix)) });
        }

        var foldedDefault = FoldCopies(Concat(dirty.Default, suffix));
        if (!SameBare(clean.Default, foldedDefault))
        {
            return false;
        }

        var temps = PrefixLocals(prefix);
        var proposed = BuildSwitch(
            clean.Selector,
            clean.Cases,
            foldedCases,
            clean.Default,
            conditional.Evidence);
        if (temps.Any(id => MentionsLocal(proposed, id)))
        {
            return false;
        }

        merged = proposed;
        return true;
    }

    private static StructuredStatement.Switch BuildSwitch(
        SemanticExpression selector,
        ImmutableArray<StructuredStatement.SwitchCase> left,
        List<StructuredStatement.SwitchCase> right,
        StructuredStatement.Block fallback,
        EvidenceSet evidence)
    {
        var groups = new List<(List<SemanticExpression> Matches, StructuredStatement.Block Body, EvidenceSet Evidence)>();
        foreach (var item in left.Concat(right.Select(arm => arm with { Body = Terminate(arm.Body) })))
        {
            var index = groups.FindIndex(group => SameBare(group.Body, item.Body));
            if (index >= 0)
            {
                groups[index].Matches.AddRange(item.Matches);
                continue;
            }

            groups.Add((item.Matches.ToList(), item.Body, item.Evidence));
        }

        return new StructuredStatement.Switch(
            selector,
            groups
                .Select(group => new StructuredStatement.SwitchCase(
                    group.Matches.ToImmutableArray(),
                    group.Body,
                    group.Evidence))
                .ToImmutableArray(),
            fallback,
            evidence);
    }

    private static bool TryArrangeArms(
        ImmutableArray<StructuredStatement> thenPrefix,
        StructuredStatement.Switch thenSwitch,
        ImmutableArray<StructuredStatement> thenSuffix,
        ImmutableArray<StructuredStatement> elsePrefix,
        StructuredStatement.Switch elseSwitch,
        ImmutableArray<StructuredStatement> elseSuffix,
        out StructuredStatement.Switch clean,
        out StructuredStatement.Switch dirty,
        out StructuredStatement.Block suffix,
        out ImmutableArray<StructuredStatement> prefix)
    {
        clean = null!;
        dirty = null!;
        suffix = StructuredStatementFactory.Block([]);
        prefix = [];
        var thenClean = thenPrefix.Length == 0 && thenSuffix.Length == 0;
        var elseClean = elsePrefix.Length == 0 && elseSuffix.Length == 0;
        if (thenClean && IsPhiPrefix(elsePrefix))
        {
            clean = thenSwitch;
            dirty = elseSwitch;
            suffix = StructuredStatementFactory.Block(elseSuffix);
            prefix = elsePrefix;
            return true;
        }

        if (elseClean && IsPhiPrefix(thenPrefix))
        {
            clean = elseSwitch;
            dirty = thenSwitch;
            suffix = StructuredStatementFactory.Block(thenSuffix);
            prefix = thenPrefix;
            return true;
        }

        return false;
    }

    private static bool TrySplitArm(
        StructuredStatement.Block arm,
        out ImmutableArray<StructuredStatement> prefix,
        out StructuredStatement.Switch selection,
        out ImmutableArray<StructuredStatement> suffix)
    {
        prefix = [];
        selection = null!;
        suffix = [];
        var flattened = StructuredBlocks.Flatten(arm).Statements;
        var index = -1;
        for (var i = 0; i < flattened.Length; i++)
        {
            if (flattened[i] is not StructuredStatement.Switch)
            {
                continue;
            }

            if (index >= 0)
            {
                return false;
            }

            index = i;
        }

        if (index < 0 || flattened[index] is not StructuredStatement.Switch found)
        {
            return false;
        }

        selection = found;
        prefix = flattened.RemoveRange(index, flattened.Length - index);
        suffix = flattened.RemoveRange(0, index + 1);
        return true;
    }

    private static bool IsPhiPrefix(ImmutableArray<StructuredStatement> prefix)
    {
        foreach (var statement in prefix)
        {
            if (statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: { } value
                    }
                }
                || !IsPhiInitializer(value))
            {
                return false;
            }
        }

        return true;
    }

    private static bool IsPhiInitializer(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic
        {
            Name: "Default" or "Uninitialized"
        }
        || (value is SemanticExpression.Constant
                || IntegerWidthMasks.PeelWidening(value) is SemanticExpression.Constant)
            && SemanticConstants.TryInt64(IntegerWidthMasks.PeelWidening(value), out var bits)
            && bits == 0;

    private static List<int> PrefixLocals(ImmutableArray<StructuredStatement> prefix)
    {
        var locals = new List<int>();
        foreach (var statement in prefix)
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    }
                })
            {
                locals.Add(local.Id);
            }
        }

        return locals;
    }

    private static bool TryCaseValues(
        StructuredStatement.Switch selection,
        out HashSet<long> values)
    {
        values = [];
        foreach (var item in selection.Cases)
        {
            foreach (var match in item.Matches)
            {
                if (!TryConstant(match, out var value) || !values.Add(value))
                {
                    values = [];
                    return false;
                }
            }
        }

        return true;
    }

    private static bool TryPivot(
        SemanticExpression condition,
        out SemanticExpression selector,
        out string @operator,
        out long bound,
        out bool unsigned)
    {
        selector = default!;
        @operator = "";
        bound = 0;
        unsigned = false;
        condition = UnwrapNot(condition, out var negated);
        if (condition is not SemanticExpression.Binary binary
            || binary.Operator is not ("<" or "<=" or ">" or ">="
                or "<u" or "<=u" or ">u" or ">=u"
                or "lt" or "le" or "gt" or "ge"
                or "cmp.lt" or "cmp.le" or "cmp.gt" or "cmp.ge"))
        {
            return false;
        }

        unsigned = binary.Operator.EndsWith('u')
            || binary.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || binary.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
        var op = CanonicalRelation(binary.Operator);
        if (TryConstant(binary.Right, out bound) && IsSwitchSelector(binary.Left))
        {
            selector = binary.Left;
            @operator = negated ? InverseRelation(op) : op;
            return true;
        }

        if (TryConstant(binary.Left, out bound) && IsSwitchSelector(binary.Right))
        {
            selector = binary.Right;
            // 常量在左侧（如 `5 < x` 等价于 `x > 5`）必须做镜像翻转，绝不能做逻辑取反（`InverseRelation("<")` 会错成 `>=`）！
            var mirrored = MirrorRelation(op);
            @operator = negated ? InverseRelation(mirrored) : mirrored;
            return true;
        }

        return false;
    }

    private static string CanonicalRelation(string op) => op switch
    {
        "lt" or "cmp.lt" or "<u" => "<",
        "le" or "cmp.le" or "<=u" => "<=",
        "gt" or "cmp.gt" or ">u" => ">",
        "ge" or "cmp.ge" or ">=u" => ">=",
        _ => op
    };

    private static string MirrorRelation(string op) => op switch
    {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        _ => op
    };

    private static string InverseRelation(string op) => op switch
    {
        "<" => ">=",
        "<=" => ">",
        ">" => "<=",
        ">=" => "<",
        _ => op
    };

    private static bool Satisfies(long value, string @operator, long bound, bool unsigned, TypeConstraint selectorType)
    {
        if (!unsigned)
        {
            return @operator switch
            {
                "<" => value < bound,
                "<=" => value <= bound,
                ">" => value > bound,
                ">=" => value >= bound,
                _ => false
            };
        }

        var uValue = (ulong)value;
        var uBound = (ulong)bound;
        if (selectorType is TypeConstraint.Integer { Width: > 0 and < 64 and var width })
        {
            var mask = (1UL << width) - 1UL;
            uValue &= mask;
            uBound &= mask;
        }

        return @operator switch
        {
            "<" => uValue < uBound,
            "<=" => uValue <= uBound,
            ">" => uValue > uBound,
            ">=" => uValue >= uBound,
            _ => false
        };
    }

    private static bool HasInternalBreak(StructuredStatement.Block body) =>
        FreeJumps.Of(Bare(body)).Break;

    private static bool IsSwitchSelector(SemanticExpression expression)
    {
        var peeled = Peel(expression);
        return peeled is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            || (peeled is SemanticExpression.Call call
                && (Semantics.KnownPureCalls.IsPure(call) || Semantics.InlinedAccessorPurity.IsPureLoad(call)));
    }

    private static SemanticExpression UnwrapNot(SemanticExpression condition, out bool negated)
    {
        negated = false;
        while (condition is SemanticExpression.Unary { Operator: "!" } unary)
        {
            negated = !negated;
            condition = unary.Operand;
        }

        return condition;
    }

    private static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(IntegerWidthMasks.PeelWidening(expression), out value);

    private static SemanticExpression Peel(SemanticExpression expression) =>
        IntegerWidthMasks.PeelWidening(expression);

    private static bool SameSelector(SemanticExpression left, SemanticExpression right) =>
        (Peel(left), Peel(right)) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && ((first.Receiver, second.Receiver) is (null, null)
                    || first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameSelector(leftReceiver, rightReceiver)),
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && ((first.Receiver, second.Receiver) is (null, null)
                    || first.Receiver is { } leftCall
                        && second.Receiver is { } rightCall
                        && SameSelector(leftCall, rightCall))
                && first.Arguments.Length == second.Arguments.Length
                && first.Arguments
                    .Zip(second.Arguments, SameSelector)
                    .All(same => same),
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                SameSelector(first.Array, second.Array)
                && SameSelector(first.Index, second.Index)
                && ((first.Second, second.Second) is (null, null)
                    || first.Second is { } leftIndex
                        && second.Second is { } rightIndex
                        && SameSelector(leftIndex, rightIndex))
                && (first.ExtraIndices.IsDefaultOrEmpty ? second.ExtraIndices.IsDefaultOrEmpty
                    : !second.ExtraIndices.IsDefaultOrEmpty
                        && first.ExtraIndices.Length == second.ExtraIndices.Length
                        && first.ExtraIndices.Zip(second.ExtraIndices, SameSelector).All(same => same)),
            _ => false
        };

    private static StructuredStatement.Block Concat(
        StructuredStatement.Block left,
        StructuredStatement.Block right) =>
        StructuredStatementFactory.Block(Bare(left).Statements.AddRange(Bare(right).Statements));

    private static StructuredStatement.Block Bare(StructuredStatement.Block body)
    {
        var flattened = StructuredBlocks.Flatten(body);
        var statements = flattened.Statements.ToList();
        while (statements.Count > 0 && statements[^1] is StructuredStatement.Break)
        {
            statements.RemoveAt(statements.Count - 1);
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static bool SameBare(StructuredStatement.Block left, StructuredStatement.Block right) =>
        SameStatementLoose(Bare(left), Bare(right));

    private static bool SameStatementLoose(StructuredStatement left, StructuredStatement right) =>
        (left, right) switch
        {
            (StructuredStatement.Break, StructuredStatement.Break) => true,
            (StructuredStatement.Continue, StructuredStatement.Continue) => true,
            (StructuredStatement.Block first, StructuredStatement.Block second) =>
                first.Statements.Length == second.Statements.Length
                && first.Statements
                    .Zip(second.Statements, SameStatementLoose)
                    .All(same => same),
            (StructuredStatement.If first, StructuredStatement.If second) =>
                SameExpressionLoose(first.Condition, second.Condition)
                && SameStatementLoose(first.Then, second.Then)
                && (first.Else, second.Else) switch
                {
                    (null, null) => true,
                    ({ } leftElse, { } rightElse) => SameStatementLoose(leftElse, rightElse),
                    _ => false
                },
            (StructuredStatement.Semantic first, StructuredStatement.Semantic second) =>
                SameSemanticLoose(first.Statement, second.Statement),
            _ => StructuredEquality.SameStatement(left, right)
        };

    private static bool SameSemanticLoose(SemanticStatement left, SemanticStatement right) =>
        (left, right) switch
        {
            (SemanticStatement.Assign first, SemanticStatement.Assign second) =>
                SameExpressionLoose(first.Target, second.Target)
                && SameExpressionLoose(first.Value, second.Value),
            (SemanticStatement.Expression first, SemanticStatement.Expression second) =>
                SameExpressionLoose(first.Value, second.Value),
            (SemanticStatement.Return first, SemanticStatement.Return second) =>
                SameExpressionLoose(first.Value, second.Value),
            (SemanticStatement.Throw first, SemanticStatement.Throw second) =>
                SameExpressionLoose(first.Value, second.Value),
            _ => StructuredEquality.SameStatement(
                new StructuredStatement.Semantic(left, left.Evidence),
                new StructuredStatement.Semantic(right, right.Evidence))
        };

    private static bool SameExpressionLoose(
        SemanticExpression? left,
        SemanticExpression? right)
    {
        if (left is null || right is null)
        {
            return left is null && right is null;
        }

        left = Peel(left);
        right = Peel(right);
        if (left is SemanticExpression.Call first && right is SemanticExpression.Call second)
        {
            return first.DisplayName == second.DisplayName
                && first.Dispatch == second.Dispatch
                && (first.Method is null
                    || second.Method is null
                    || Equals(first.Method, second.Method))
                && SameExpressionLoose(first.Receiver, second.Receiver)
                && first.Arguments.Length == second.Arguments.Length
                && first.Arguments
                    .Zip(second.Arguments, SameExpressionLoose)
                    .All(same => same);
        }

        return StructuredEquality.Same(left, right);
    }

    private static StructuredStatement.Block FoldCopies(StructuredStatement.Block body)
    {
        var statements = Bare(body).Statements.ToList();
        for (var index = statements.Count - 1; index >= 0; index--)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local destination,
                        Value: { } copied
                    }
                }
                || !TryAsLocal(copied, out var source)
                || destination.Id == source.Id)
            {
                continue;
            }

            var definition = -1;
            for (var look = 0; look < index; look++)
            {
                if (statements[look] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local written
                        }
                    }
                    && written.Id == source.Id)
                {
                    if (definition >= 0)
                    {
                        definition = -1;
                        break;
                    }

                    definition = look;
                }
            }

            if (definition < 0
                || statements[definition] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Value: { } value }
                } assigned)
            {
                continue;
            }

            var blocked = false;
            for (var look = 0; look < statements.Count; look++)
            {
                if (look == definition || look == index)
                {
                    continue;
                }

                if (MentionsLocal(statements[look], source.Id)
                    || look > definition
                        && look < index
                        && (MentionsLocal(statements[look], destination.Id)
                            || StructuredLabels.ContainsJumpOrLabel(statements[look])
                            || !StructuredContinuation.CanCompleteNormally(statements[look])
                            || MayThrowOrCall(statements[look])))
                {
                    blocked = true;
                    break;
                }
            }

            if (blocked)
            {
                continue;
            }

            if (IsIdentity(destination, value))
            {
                statements.RemoveAt(index);
                statements.RemoveAt(definition);
                index = statements.Count;
                continue;
            }

            statements[definition] = new StructuredStatement.Semantic(
                assigned.Statement is SemanticStatement.Assign copy
                    ? copy with { Target = destination, Value = value }
                    : assigned.Statement,
                assigned.Evidence);
            statements.RemoveAt(index);
            index = statements.Count;
        }

        statements.RemoveAll(IsIdentityAssign);
        return StructuredStatementFactory.Block(statements);
    }

    private static bool TryAsLocal(SemanticExpression expression, out SemanticExpression.Local local)
    {
        local = null!;
        if (Peel(expression) is SemanticExpression.Local peeled)
        {
            local = peeled;
            return true;
        }

        return false;
    }

    private static bool IsIdentity(SemanticExpression.Local destination, SemanticExpression value) =>
        TryAsLocal(value, out var source) && source.Id == destination.Id;

    private static bool IsIdentityAssign(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local destination,
                Value: SemanticExpression.Local source
            }
        }
        && destination.Id == source.Id;

    private static StructuredStatement.Block Terminate(StructuredStatement.Block body)
    {
        var bare = Bare(body);
        if (bare.Statements.Length == 0)
        {
            return StructuredStatementFactory.Block(
                [new StructuredStatement.Break(body.Evidence)]);
        }

        return EndsWithJump(bare.Statements[^1])
            ? bare
            : StructuredStatementFactory.Block(
                bare.Statements.Add(new StructuredStatement.Break(body.Evidence)));
    }

    private static bool EndsWithJump(StructuredStatement statement) =>
        statement is StructuredStatement.Break
            or StructuredStatement.Continue
            or StructuredStatement.Goto
            or StructuredStatement.GotoCase
            or StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            }
        || !StructuredContinuation.CanCompleteNormally(statement);

    private static bool MayThrowOrCall(StructuredStatement statement) =>
        statement is StructuredStatement.Try
            or StructuredStatement.Semantic { Statement: SemanticStatement.Throw };

    private static bool ContainsGotoCase(StructuredStatement statement) =>
        statement is StructuredStatement.GotoCase
        || StructuredBlocks.Children(statement)
            .SelectMany(block => block.Statements)
            .Any(ContainsGotoCase);

    private static bool MentionsLocal(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement)
            .OfType<SemanticExpression.Local>()
            .Any(local => local.Id == id);
}
