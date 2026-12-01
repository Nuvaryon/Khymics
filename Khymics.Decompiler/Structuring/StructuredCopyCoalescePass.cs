using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把 <c>t = expr; dest = t</c> 收成对 <c>dest</c> 的直接写入。
///
/// il2cpp（2020–6000）把 <c>x += dt</c> 拆成临时量：先算 <c>t = x + dt</c>，
/// 再写回 <c>x = t</c>，比较却还用 <c>t</c>。源码里比较的就是写回后的 <c>x</c>。
/// 发射层的复合赋值只能看到 <c>dest = dest + …</c>，临时量挡在中间就写不出来。
///
/// 两种收法：
/// <list type="number">
/// <item>
/// <c>t</c> 的读都能换成 <c>dest</c>（写回后 <c>dest</c> 没有先改再被 <c>t</c> 用）
/// → <c>dest = expr</c>，后面的 <c>t</c> 换成 <c>dest</c>。
/// </item>
/// <item>
/// <c>t</c> 还是汇合局部（包围 if 之后仍被读，或 <c>dest</c> 随后被改）
/// → <c>dest = expr; t = dest</c>。真支里的 <c>t = call(); field = t</c>
/// 不能丢掉对 <c>t</c> 的赋值，否则假支给 <c>t</c>、汇合后用 <c>t</c> 时真支是未赋值。
/// 再读 <c>dest</c> 必须没有副作用。
/// </item>
/// </list>
/// 只在定义与写回相邻（中间只有 ABI 占位）时做。不绑字段名或脚本。
/// </summary>
public sealed class StructuredCopyCoalescePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var reads = new Dictionary<int, int>();
        CountReads(body, reads);
        return RewriteBlock(body, reads, context.FieldLookup);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        Dictionary<int, int> reads,
        IInstanceFieldLookup? lookup)
    {
        var statements = StructuredBlocks.Flatten(
                StructuredStatementFactory.Block(
                    block.Statements.Select(statement => RewriteNested(statement, reads, lookup))))
            .Statements
            .ToList();
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            if (TryCoalesce(statements, index, reads, lookup, out var rewritten, out var consumed))
            {
                output.AddRange(rewritten);
                index = consumed;
                continue;
            }

            output.Add(statements[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        Dictionary<int, int> reads,
        IInstanceFieldLookup? lookup) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, reads, lookup),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then, reads, lookup),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise, reads, lookup) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, reads, lookup) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, reads, lookup) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, reads, lookup) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body, reads, lookup) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, reads, lookup)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, reads, lookup),
                Handler = RewriteBlock(guarded.Handler, reads, lookup)
            },
            _ => statement
        };

    private static bool TryCoalesce(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        Dictionary<int, int> reads,
        IInstanceFieldLookup? lookup,
        out List<StructuredStatement> rewritten,
        out int consumed)
    {
        rewritten = [];
        consumed = start;
        if (statements[start] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local temp,
                    Value: var expr
                } define
            })
        {
            return false;
        }

        var copyAt = StructuredContinuation.NextVisible(statements, start);
        if (copyAt >= statements.Count
            || statements[copyAt] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: var dest,
                    Value: SemanticExpression.Local copied
                } assign
            }
            || copied.Id != temp.Id
            || !IsStorage(dest)
            || SameStorage(dest, temp)
            || !TypesAgree(temp.Type, dest.Type, lookup)
            || RhsMutatesDestAddress(dest, expr))
        {
            return false;
        }

        // 后面每一处读 t 都能换成 dest（从写回到那里的每条路上 dest 与 t 都没被改过），
        // t 就整个消失；有一处换不了就留下 t = dest。
        var replacer = new ReadReplacer(temp.Id, dest);
        var clean = true;
        var tail = statements.Skip(copyAt + 1).ToList();
        var replacedTail = replacer.Walk(tail, ref clean);
        var canReplaceReads = !PartiallyRewritten(statements, copyAt, temp.Id)
            && reads.GetValueOrDefault(temp.Id) == replacer.Replaced + 1;
        if (!canReplaceReads && !CanReread(dest))
        {
            return false;
        }

        rewritten.Add(new StructuredStatement.Semantic(
            define with { Target = dest },
            statements[start].Evidence));
        for (var index = start + 1; index < copyAt; index++)
        {
            rewritten.Add(statements[index]);
        }

        var destLocals = new Dictionary<int, int>();
        SemanticSubstitution.CountUses(dest, destLocals);
        if (canReplaceReads)
        {
            rewritten.AddRange(replacedTail);
            reads[temp.Id] = 0;
            foreach (var (local, count) in destLocals)
            {
                reads[local] = reads.GetValueOrDefault(local) + replacer.Replaced * count;
            }
        }
        else
        {
            rewritten.Add(new StructuredStatement.Semantic(
                assign with { Target = temp, Value = dest },
                statements[copyAt].Evidence));
            rewritten.AddRange(tail);
            reads[temp.Id] = reads.GetValueOrDefault(temp.Id) - 1;
            foreach (var (local, count) in destLocals)
            {
                reads[local] = reads.GetValueOrDefault(local) + count;
            }
        }

        consumed = statements.Count - 1;
        return true;
    }

    /// <summary>
    /// C# 赋值先求值左值地址再求值右值：<c>t = Mutate(ref i); arr[i] = t;</c> 合并成 <c>arr[i] = Mutate(ref i);</c>
    /// 会把右值写进旧下标 <c>arr[old_i]</c>！当 dest 含寻址子表达式且 rhs 有写副作用、可能改写寻址所读的变量或内存时禁止合并。
    /// </summary>
    private static bool RhsMutatesDestAddress(SemanticExpression dest, SemanticExpression rhs)
    {
        IEnumerable<SemanticExpression> addressRoots = dest switch
        {
            SemanticExpression.Field { IsStatic: false, Receiver: { } rec } => [rec],
            SemanticExpression.ArrayElement element =>
                new SemanticExpression[] { element.Array, element.Index }
                    .Concat(element.Second is { } second ? [second] : [])
                    .Concat(element.ExtraIndices.IsDefaultOrEmpty ? [] : element.ExtraIndices),
            SemanticExpression.Dereference deref => [deref.Pointer],
            _ => []
        };

        var roots = addressRoots.ToArray();
        if (roots.Length == 0 || !SemanticSubstitution.Writes(rhs))
        {
            return false;
        }

        var rhsStatement = new SemanticStatement.Expression(rhs, rhs.Evidence);
        foreach (var node in roots.SelectMany(SemanticExpressionWalk.All))
        {
            switch (node)
            {
                case SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference:
                    return true;
                case SemanticExpression.Local local when StructuredLocalWrites.Writes(rhsStatement, local.Id):
                    return true;
                case SemanticExpression.Parameter param
                    when StructuredLocalWrites.Writes(rhsStatement, expr => expr is SemanticExpression.Parameter p && p.Index == param.Index):
                    return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 整体重新赋值之前，<c>t</c> 被部分改写（值类型字段写、作为 ref / out 实参交出去）：之后读到的 <c>t</c>
    /// 是改过的那颗，仍要靠写回前的定义补齐其余部分，不能把它的定义收进 <c>dest</c>。
    /// </summary>
    private static bool PartiallyRewritten(
        IReadOnlyList<StructuredStatement> statements,
        int copyAt,
        int tempId)
    {
        for (var index = copyAt + 1; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local whole }
                }
                && whole.Id == tempId)
            {
                return false;
            }

            if (StructuredLocalWrites.Writes(statements[index], tempId))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 按执行顺序走写回之后的语句，把「干净」位置上的 <c>t</c> 换成 <c>dest</c>。
    /// 干净：从写回到这里的每条路上，没有写 <c>t</c>、没有可能改 <c>dest</c> 的语句。
    /// 可能改 <c>dest</c>：写同一存储、改了 <c>dest</c> 里用到的局部；<c>dest</c> 在内存里（字段 / 元素）
    /// 时还包括任何可能写内存的语句（调用、存储、分配、yield）；值类型局部做接收者 / 实参的调用。
    /// 循环里只要有一处写，整个循环都不换（回边会把写带到读前面）；标签处可能从别处跳进来，不再干净。
    /// </summary>
    private sealed class ReadReplacer(int tempId, SemanticExpression dest)
    {
        private readonly HashSet<int> _destLocals = SemanticExpressionWalk.All(dest)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();

        public int Replaced { get; private set; }

        public List<StructuredStatement> Walk(IReadOnlyList<StructuredStatement> statements, ref bool clean)
        {
            var output = new List<StructuredStatement>(statements.Count);
            foreach (var statement in statements)
            {
                output.Add(Visit(statement, ref clean));
            }

            return output;
        }

        private StructuredStatement.Block WalkBlock(StructuredStatement.Block block, ref bool clean) =>
            block with { Statements = [.. Walk(block.Statements, ref clean)] };

        private StructuredStatement Visit(StructuredStatement statement, ref bool clean)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                {
                    var next = clean ? semantic with { Statement = ReplaceStatement(semantic.Statement) } : semantic;
                    clean &= !MayWrite(semantic.Statement);
                    return next;
                }
                case StructuredStatement.Block block:
                    return WalkBlock(block, ref clean);
                case StructuredStatement.Label:
                    clean = false;
                    return statement;
                case StructuredStatement.If conditional:
                {
                    var condition = clean ? ReplaceExpression(conditional.Condition) : conditional.Condition;
                    var afterCondition = clean && !MayWrite(conditional.Condition);
                    var thenClean = afterCondition;
                    var then = WalkBlock(conditional.Then, ref thenClean);
                    var elseClean = afterCondition;
                    var otherwise = conditional.Else is { } block ? WalkBlock(block, ref elseClean) : null;
                    clean = thenClean && elseClean;
                    return new StructuredStatement.If(condition, then, otherwise, conditional.Evidence);
                }
                case StructuredStatement.Switch selection:
                {
                    var selector = clean ? ReplaceExpression(selection.Selector) : selection.Selector;
                    var afterSelector = clean && !MayWrite(selection.Selector);
                    var allClean = afterSelector;
                    var cases = ImmutableArray.CreateBuilder<StructuredStatement.SwitchCase>();
                    foreach (var item in selection.Cases)
                    {
                        var caseClean = afterSelector && !StructuredLabels.ContainsLabel(item.Body);
                        cases.Add(item with { Body = WalkBlock(item.Body, ref caseClean) });
                        allClean &= caseClean;
                    }

                    var defaultClean = afterSelector && !StructuredLabels.ContainsLabel(selection.Default);
                    var fallback = WalkBlock(selection.Default, ref defaultClean);
                    clean = allClean && defaultClean;
                    return selection with { Selector = selector, Cases = cases.ToImmutable(), Default = fallback };
                }
                case StructuredStatement.Try guarded when clean && !MayWriteAnywhere(guarded.Body) && !StructuredLabels.ContainsLabel(guarded):
                {
                    var bodyClean = true;
                    var body = WalkBlock(guarded.Body, ref bodyClean);
                    var handlerClean = guarded.Exception is not { } exception || exception.Id != tempId;
                    var handler = WalkBlock(guarded.Handler, ref handlerClean);
                    clean = handlerClean;
                    return guarded with { Body = body, Handler = handler };
                }
                case StructuredStatement.While or StructuredStatement.DoWhile or StructuredStatement.For
                    or StructuredStatement.ForEach or StructuredStatement.Using
                    when clean && !MayWriteAnywhere(statement) && !StructuredLabels.ContainsLabel(statement):
                    // 整个循环里没有任何写：每一处读都是写回时的值。
                    return ReplaceEverywhere(statement);
                case StructuredStatement.Goto or StructuredStatement.Break or StructuredStatement.Continue:
                    return statement;
                default:
                    clean = false;
                    return statement;
            }
        }

        private StructuredStatement ReplaceEverywhere(StructuredStatement statement)
        {
            var clean = true;
            return statement switch
            {
                StructuredStatement.While loop => loop with
                {
                    Condition = ReplaceExpression(loop.Condition),
                    Body = WalkBlock(loop.Body, ref clean)
                },
                StructuredStatement.DoWhile loop => loop with
                {
                    Body = WalkBlock(loop.Body, ref clean),
                    Condition = ReplaceExpression(loop.Condition)
                },
                StructuredStatement.For loop => loop with
                {
                    Initializer = (SemanticStatement.Assign)ReplaceStatement(loop.Initializer),
                    Condition = ReplaceExpression(loop.Condition),
                    Iterator = (SemanticStatement.Assign)ReplaceStatement(loop.Iterator),
                    Body = WalkBlock(loop.Body, ref clean)
                },
                StructuredStatement.ForEach loop => loop with
                {
                    Collection = ReplaceExpression(loop.Collection),
                    Body = WalkBlock(loop.Body, ref clean)
                },
                StructuredStatement.Using scope => scope with
                {
                    Initializer = ReplaceExpression(scope.Initializer),
                    Body = WalkBlock(scope.Body, ref clean)
                },
                _ => statement
            };
        }

        private SemanticStatement ReplaceStatement(SemanticStatement statement) =>
            statement switch
            {
                // 目标以 t 为根（t 本身、值类型 t 的字段）是对 t 的写，不是读：换成 dest 会把写挪到 dest 上。
                SemanticStatement.Assign assign => assign with
                {
                    Target = assign.Target is SemanticExpression.Local
                        || SameStorage(assign.Target, dest)
                        || StructuredLocalWrites.IsRootedAt(assign.Target, tempId)
                        ? assign.Target
                        : ReplaceExpression(assign.Target),
                    Value = ReplaceExpression(assign.Value)
                },
                SemanticStatement.Expression expression =>
                    expression with { Value = ReplaceExpression(expression.Value) },
                SemanticStatement.Return { Value: { } value } returned =>
                    returned with { Value = ReplaceExpression(value) },
                SemanticStatement.Throw thrown =>
                    thrown with { Value = ReplaceExpression(thrown.Value) },
                SemanticStatement.StoreIntrinsic store => store with
                {
                    Arguments = [.. store.Arguments.Select(ReplaceExpression)]
                },
                _ => statement
            };

        private SemanticExpression ReplaceExpression(SemanticExpression expression)
        {
            var before = Occurrences(expression);
            if (before == 0)
            {
                return expression;
            }

            var next = StructuredCopyCoalescePass.ReplaceExpression(expression, tempId, dest);
            Replaced += before - Occurrences(next);
            return next;
        }

        private int Occurrences(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Count(item => item is SemanticExpression.Local local && local.Id == tempId);

        private bool MayWrite(SemanticExpression expression) =>
            MayWrite(new SemanticStatement.Expression(expression, EvidenceSet.Empty));

        private bool MayWrite(SemanticStatement statement)
        {
            // 值类型局部的字段写、按 ref / out 交出去，都改写了这颗值（见 StructuredLocalWrites）。
            if (StructuredLocalWrites.Writes(statement, tempId)
                || _destLocals.Any(local => StructuredLocalWrites.Writes(statement, local)))
            {
                return true;
            }

            if (statement is SemanticStatement.Assign { Target: var target })
            {
                if (target is SemanticExpression.Local local
                    && (local.Id == tempId || _destLocals.Contains(local.Id)))
                {
                    return true;
                }

                if (SameStorage(target, dest))
                {
                    return true;
                }
            }

            if (dest is not (SemanticExpression.Local or SemanticExpression.Parameter))
            {
                return SemanticValueStability.WritesMemory(statement);
            }

            // 值类型局部：调用可能原地改它（接收者 / 按引用实参）。
            return dest.Type is not TypeConstraint.ManagedReference
                && SemanticExpressionWalk.All(statement).Any(item => item is SemanticExpression.Call call
                    && SemanticExpressionWalk.All(call).Skip(1).Any(inner => SameStorage(inner, dest)));
        }

        private bool MayWriteAnywhere(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => MayWrite(semantic.Statement),
                StructuredStatement.Block block => block.Statements.Any(MayWriteAnywhere),
                StructuredStatement.If conditional => MayWrite(conditional.Condition)
                    || MayWriteAnywhere(conditional.Then)
                    || (conditional.Else is { } otherwise && MayWriteAnywhere(otherwise)),
                StructuredStatement.While loop => MayWrite(loop.Condition) || MayWriteAnywhere(loop.Body),
                StructuredStatement.DoWhile loop => MayWrite(loop.Condition) || MayWriteAnywhere(loop.Body),
                StructuredStatement.For loop => MayWrite(loop.Initializer) || MayWrite(loop.Condition)
                    || MayWrite(loop.Iterator) || MayWriteAnywhere(loop.Body),
                StructuredStatement.ForEach loop => loop.Item is { } item && (item.Id == tempId || _destLocals.Contains(item.Id))
                    || MayWrite(loop.Collection) || MayWriteAnywhere(loop.Body)
                    || dest is not (SemanticExpression.Local or SemanticExpression.Parameter),
                StructuredStatement.Using scope => scope.Resource.Id == tempId || _destLocals.Contains(scope.Resource.Id)
                    || MayWrite(scope.Initializer) || MayWriteAnywhere(scope.Body)
                    || dest is not (SemanticExpression.Local or SemanticExpression.Parameter),
                StructuredStatement.Switch selection => MayWrite(selection.Selector)
                    || selection.Cases.Any(item => MayWriteAnywhere(item.Body))
                    || MayWriteAnywhere(selection.Default),
                StructuredStatement.Try guarded => MayWriteAnywhere(guarded.Body) || MayWriteAnywhere(guarded.Handler)
                    || guarded.Exception is { } exception && (exception.Id == tempId || _destLocals.Contains(exception.Id)),
                StructuredStatement.Break or StructuredStatement.Continue or StructuredStatement.Goto
                    or StructuredStatement.Label => false,
                _ => true
            };
    }

    /// <summary>每个局部被读的次数（赋值目标本身不算读；目标里的接收者 / 下标算）。</summary>
    private static void CountReads(StructuredStatement statement, Dictionary<int, int> reads)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                CountReads(semantic.Statement, reads);
                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CountReads(child, reads);
                }

                break;
            case StructuredStatement.If conditional:
                CountReads(conditional.Condition, reads);
                CountReads(conditional.Then, reads);
                if (conditional.Else is { } otherwise)
                {
                    CountReads(otherwise, reads);
                }

                break;
            case StructuredStatement.While loop:
                CountReads(loop.Condition, reads);
                CountReads(loop.Body, reads);
                break;
            case StructuredStatement.DoWhile loop:
                CountReads(loop.Condition, reads);
                CountReads(loop.Body, reads);
                break;
            case StructuredStatement.For loop:
                CountReads(loop.Initializer, reads);
                CountReads(loop.Condition, reads);
                CountReads(loop.Iterator, reads);
                CountReads(loop.Body, reads);
                break;
            case StructuredStatement.ForEach loop:
                CountReads(loop.Collection, reads);
                CountReads(loop.Body, reads);
                break;
            case StructuredStatement.Using scope:
                CountReads(scope.Initializer, reads);
                CountReads(scope.Body, reads);
                break;
            case StructuredStatement.Switch selection:
                CountReads(selection.Selector, reads);
                foreach (var item in selection.Cases)
                {
                    CountReads(item.Body, reads);
                }

                CountReads(selection.Default, reads);
                break;
            case StructuredStatement.Try guarded:
                CountReads(guarded.Body, reads);
                CountReads(guarded.Handler, reads);
                break;
        }
    }

    private static void CountReads(SemanticStatement statement, Dictionary<int, int> reads)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign)
        {
            CountReads(assign.Value, reads);
            return;
        }

        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            CountReads(root, reads);
        }
    }

    private static void CountReads(SemanticExpression expression, Dictionary<int, int> reads)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.Local local)
            {
                reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
            }
        }
    }

    /// <summary>
    /// <c>t</c> 与 <c>dest</c> 是两种值类型（8 字节结构体写进它的枚举首字段）时，<c>t = dest</c> 会把枚举当结构体读；
    /// 那不是同一个值的写回，不收。定型未知或同型才收。
    /// 写回里带着一次转换时也不是同一个值：值类型写进引用类型的存储是装箱（Newtonsoft JsonReader.ReadAsInt32 把 int 写进 object 的 <c>_value</c>，
    /// 后面的 <c>new int?(t)</c> 曾被换成 <c>new int?(this._value)</c>，编不过、读到的也是装箱的对象），整数宽度不同、整数与浮点同理。
    /// </summary>
    private static bool TypesAgree(TypeConstraint temp, TypeConstraint dest, IInstanceFieldLookup? lookup) =>
        !Converts(temp, dest)
        && !Reinterprets(temp, dest, lookup)
        && (temp is TypeConstraint.Unknown
            || dest is TypeConstraint.Unknown
            || temp is not TypeConstraint.ManagedValue { Type: { } tempType }
            || dest is not (TypeConstraint.ManagedValue or TypeConstraint.Enum or TypeConstraint.Integer or TypeConstraint.Float)
            || dest is TypeConstraint.ManagedValue { Type: { } destType } && TypeKey.SameDefinition(tempType, destType));

    /// <summary>
    /// 整数寄存器赋给值类型的存储（结构体，或按值类型定型的枚举）只是按位重解释：位宽和值类型的大小不一样就截掉了一部分（字节守恒），
    /// 之后对 t 的读不能换成 dest。sa AffectedRangesForAxis.Ranges：64 位拼出来的值赋给 4 字节的 Range 字段，随后的 <c>t &gt;&gt; 32</c>
    /// 换成「对 4 字节字段右移 32」，再被求成 0——两个 bool 恒写 0。大小查不到时不当成一致。
    /// </summary>
    private static bool Reinterprets(TypeConstraint temp, TypeConstraint dest, IInstanceFieldLookup? lookup) =>
        temp is TypeConstraint.Integer { Width: var bits }
        && dest is TypeConstraint.ManagedValue { Type: { } stored }
        && (lookup?.UnboxedInstanceSize(stored) is not { } size || size * 8 != bits);

    /// <summary>把 <paramref name="temp"/> 赋给 <paramref name="dest"/> 要经过一次转换：装箱 / 拆箱、整数换宽度、整数与浮点互转。</summary>
    private static bool Converts(TypeConstraint temp, TypeConstraint dest) =>
        (temp, dest) switch
        {
            (TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.ManagedValue, TypeConstraint.ManagedReference) => true,
            (TypeConstraint.ManagedReference, TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.ManagedValue) => true,
            (TypeConstraint.Integer { Width: var left }, TypeConstraint.Integer { Width: var right }) => left != right,
            (TypeConstraint.Integer, TypeConstraint.Float) or (TypeConstraint.Float, TypeConstraint.Integer) => true,
            (TypeConstraint.Float { Width: var left }, TypeConstraint.Float { Width: var right }) => left != right,
            _ => false
        };

    /// <summary>
    /// 收成 <c>dest = expr; t = dest</c> 时还要再读一次 <c>dest</c>。
    /// 带副作用的接收者或下标会多算一次，不能倒。
    /// </summary>
    private static bool CanReread(SemanticExpression dest) =>
        dest switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field field =>
                field.Receiver is null || IsPureReceiver(field.Receiver),
            SemanticExpression.ArrayElement element =>
                IsPureReceiver(element.Array) && IsPureIndex(element.Index) && (element.Second is null || IsPureIndex(element.Second)),
            _ => false
        };

    private static bool IsPureReceiver(SemanticExpression receiver) =>
        receiver is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Field { Receiver: null }
        || receiver is SemanticExpression.Field { Receiver: { } inner }
            && IsPureReceiver(inner);

    private static bool IsPureIndex(SemanticExpression index) =>
        index is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant;

    private static bool IsThisReceiver(SemanticExpression? expression) =>
        expression is null
        || expression is SemanticExpression.Parameter { Name: "this" }
        || expression is SemanticExpression.Parameter { Index: < 0 }
        || expression is SemanticExpression.Local { PreferredName: "this" };

    private static bool IsStorage(SemanticExpression expression) =>
        expression is SemanticExpression.Local
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            or SemanticExpression.Parameter;

    private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key == second.Key
                && first.IsStatic == second.IsStatic
                && (first.IsStatic
                    || IsThisReceiver(first.Receiver) && IsThisReceiver(second.Receiver)
                    || first.Receiver is not null
                        && second.Receiver is not null
                        && SameStorage(first.Receiver, second.Receiver)),
            (SemanticExpression.ArrayElement first, SemanticExpression.ArrayElement second) =>
                SameStorage(first.Array, second.Array)
                && SameStorage(first.Index, second.Index)
                && (first.Second is null ? second.Second is null : second.Second is not null && SameStorage(first.Second, second.Second)),
            _ => false
        };

    private static SemanticExpression ReplaceExpression(
        SemanticExpression expression,
        int tempId,
        SemanticExpression dest)
    {
        if (expression is SemanticExpression.Local local && local.Id == tempId)
        {
            return dest;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? ReplaceExpression(receiver, tempId, dest)
                    : null,
                Arguments =
                [
                    .. call.Arguments.Select(item => ReplaceExpression(item, tempId, dest))
                ]
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = ReplaceExpression(binary.Left, tempId, dest),
                Right = ReplaceExpression(binary.Right, tempId, dest)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = ReplaceExpression(unary.Operand, tempId, dest) },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? ReplaceExpression(receiver, tempId, dest)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = ReplaceExpression(element.Array, tempId, dest),
                Index = ReplaceExpression(element.Index, tempId, dest),
                Second = element.Second is { } trailing ? ReplaceExpression(trailing, tempId, dest) : null
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments =
                [
                    .. intrinsic.Arguments.Select(item =>
                        ReplaceExpression(item, tempId, dest))
                ]
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments =
                [
                    .. created.Arguments.Select(item => ReplaceExpression(item, tempId, dest))
                ]
            },
            _ => expression
        };
    }
}
