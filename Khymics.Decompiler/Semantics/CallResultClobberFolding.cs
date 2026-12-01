using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record CallResultClobberFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把丢掉的标量浮点返回接到随后的向量寄存器 clobber 上。
///
/// AAPCS64 把 <c>float</c>/<c>double</c> 放在 <c>v0</c>。lowering 在调用类型未知时按
/// <c>x0</c> 收结果，于是真正的返回值被标成「调用破坏了 caller-saved」。随后的
/// <c>/f</c>、<c>*f</c> 用的其实就是这次返回。HFA 那条路已经由
/// <see cref="HfaReturnUseFolding"/> 按值类型接回实参；这里只收标量浮点，而且不碰
/// 已知 void——void 调用破坏的 <c>x0</c> 是 <see cref="VoidCallResultFolding"/> 的事。
/// </summary>
public static class CallResultClobberFolding
{
    /// <param name="declaredOnly">
    /// 只按 metadata 声明的 float / double 返回绑定，不按浮点用法猜。派发 / MethodInfo 折叠刚解出目标时就跑这一档：
    /// 那颗 v0 是硬事实，要赶在按实参配对的趟（<c>Nullable&lt;float&gt;.ctor(&amp;v, s0)</c> 收成 <c>new float?(…)</c>）之前接上，
    /// 否则它们把「调用破坏」的占位当成没有这个实参丢掉。
    /// </param>
    public static CallResultClobberFoldingResult Apply(SemanticMethod method, bool declaredOnly = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var floatUsed = FloatUsedLocals(method);

        // 阶段一：找"丢弃的调用 + 紧随其后的 clobber"，决定这次返回要绑到哪颗局部。
        // 绑定要**整方法**生效：真正的读常在后面的块里（实测 `Bird::CalculateTargetDir`：
        // 调用在 B24、`load.compound_part(v0, 0)` 在 B26），逐块就地改写会漏掉它们。
        var bindAt = new Dictionary<int, Dictionary<int, SemanticExpression.Local>>();
        var dropAt = new HashSet<(int Block, int Index)>();
        var bound = new Dictionary<int, SemanticExpression.Local>();
        var inlineAt = new Dictionary<(int Block, int Index), SemanticExpression.Local>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = HfaReturnUseFolding.Predecessors(method);
        var nextLocal = HfaReturnUseFolding.NextLocalId(method);
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (!TryDiscardedCall(block.Statements[index], out var call))
                {
                    continue;
                }

                // metadata 声明返回 float / double 时不必再猜：AAPCS64 的标量浮点返回就在 v0，紧跟调用的那颗
                // v0 clobber 就是它，怎么用都一样（`data.volume_sound = slider_snd.value` 只是存进 float 字段，
                // 不算「当浮点用」，原来于是写成 `(float)(default(object))`）。类型按声明，不按下面的猜测。
                // 那颗 clobber 只用一次时常被前向代入 / 定义展开抄进了使用点（ObjectBreak：
                // `health = unknown(调用破坏了 caller-saved 寄存器 v0)`），这些内联的读同样是这次返回。
                var declared = DeclaredFloatReturn(call);
                var clobberAt = -1;
                SemanticExpression.Local local;
                var inline = new List<(int Block, int Index)>();
                if (declared is not null)
                {
                    var found = TryFindReturnRegisterClobber(block.Statements, index + 1, out clobberAt, out local);
                    inline = InlineReturnReads(block, index + 1, blocks, predecessors);
                    if (!found)
                    {
                        if (inline.Count == 0)
                        {
                            continue;
                        }

                        local = new SemanticExpression.Local(nextLocal++, null, declared, call.Evidence);
                    }
                }
                else if (declaredOnly || !TryFindFloatClobber(block.Statements, index + 1, floatUsed, out clobberAt, out local))
                {
                    continue;
                }

                if (bound.ContainsKey(local.Id))
                {
                    continue;
                }

                // 类型：lane 0 读的类型（`Single` 是 32 位）优先；没有 lane 读时按既有的
                // "标量浮点返回多半是 double" 猜 64 位；已经是浮点的保持原样。
                var laneReadType = LaneZeroReadType(method, local.Id);
                var typed = declared is not null
                    ? local with { Type = declared }
                    : laneReadType is { } narrowed
                        ? local with { Type = narrowed }
                        : local.Type is TypeConstraint.Float
                            ? local
                            : local with { Type = new TypeConstraint.Float(64, local.Evidence) };

                if (!bindAt.TryGetValue(block.Id, out var perBlock))
                {
                    bindAt[block.Id] = perBlock = [];
                }

                perBlock[index] = typed;
                if (clobberAt >= 0)
                {
                    dropAt.Add((block.Id, clobberAt));
                }

                bound[local.Id] = typed;
                foreach (var site in inline)
                {
                    inlineAt[site] = typed;
                }
            }
        }

        if (bound.Count == 0)
        {
            return FoldJoinedInlineReturnReads(method);
        }

        // 阶段二：绑定 + 删 clobber + 把这次返回的 lane 0 读换成那颗局部。
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (dropAt.Contains((block.Id, index)))
                {
                    changed = true;
                    continue;
                }

                var statement = block.Statements[index];
                if (bindAt.TryGetValue(block.Id, out var perBlock)
                    && perBlock.TryGetValue(index, out var typed)
                    && TryDiscardedCall(statement, out var call))
                {
                    statements.Add(new SemanticStatement.Assign(typed, call, statement.Evidence));
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local stale })
                    {
                        statements.Add(new SemanticStatement.Assign(
                            stale,
                            new SemanticExpression.Unknown("调用破坏了 caller-saved 寄存器 x0", null, stale.Type, statement.Evidence),
                            statement.Evidence));
                    }

                    folded++;
                    changed = true;
                    continue;
                }

                var replaced = Replace.LaneZeroReads(statement, bound);
                if (inlineAt.TryGetValue((block.Id, index), out var returned))
                {
                    replaced = SemanticExpressionMap.Map(
                        replaced,
                        expression => IsInlineReturnRegister(expression) ? returned : expression);
                }

                if (!ReferenceEquals(replaced, statement))
                {
                    statements.Add(replaced);
                    folded++;
                    changed = true;
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var singleResult = folded == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        var joined = FoldJoinedInlineReturnReads(singleResult);
        return new CallResultClobberFoldingResult(joined.Method, folded + joined.Folded);
    }

    /// <summary>
    /// 多前驱汇合块开头读到内联 <c>v0</c> 占位（如 <c>if (vertical) _lastPadder.minHeight; else _lastPadder.minWidth; gameObject.SetActive(v0 &gt; 0f);</c>）：
    /// 当每条前驱路径末尾均以一次声明返回同宽标量浮点（<c>float</c> / <c>double</c>）的丢弃调用收尾且其间无其它调用破坏 <c>v0</c> 时，
    /// 把各前驱的返回值写入同一个汇合局部并在汇合块中替换内联 <c>v0</c> 占位。
    /// </summary>
    private static CallResultClobberFoldingResult FoldJoinedInlineReturnReads(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = HfaReturnUseFolding.Predecessors(method);
        var nextLocal = HfaReturnUseFolding.NextLocalId(method);
        var bindAt = new Dictionary<(int Block, int Index), SemanticExpression.Local>();
        var inlineAt = new Dictionary<(int Block, int Index), SemanticExpression.Local>();

        foreach (var join in method.Blocks)
        {
            if (!predecessors.TryGetValue(join.Id, out var incoming) || incoming.Length < 2)
            {
                continue;
            }

            var reads = new List<int>();
            for (var index = 0; index < join.Statements.Length; index++)
            {
                var statement = join.Statements[index];
                var calls = SemanticExpressionWalk.All(statement).Count(MayCall);
                if ((calls == 0 || calls == 1 && TopLevelCall(statement) is { } top && MayCall(top))
                    && SemanticExpressionWalk.All(statement).Any(IsInlineReturnRegister))
                {
                    reads.Add(index);
                }

                if (calls > 0)
                {
                    break;
                }
            }

            if (reads.Count == 0)
            {
                continue;
            }

            var sources = new List<(int Block, int Index, TypeConstraint FloatType)>();
            TypeConstraint? agreedType = null;
            var ok = true;
            foreach (var predId in incoming.Distinct())
            {
                if (FindTrailingFloatCall(predId, blocks, predecessors) is not { } found)
                {
                    ok = false;
                    break;
                }

                if (bindAt.ContainsKey((found.Block, found.Index)))
                {
                    ok = false;
                    break;
                }

                if (agreedType is null)
                {
                    agreedType = found.FloatType;
                }
                else if (!TypeConstraintShape.Same(agreedType, found.FloatType))
                {
                    ok = false;
                    break;
                }

                sources.Add(found);
            }

            if (!ok || agreedType is null || sources.Count < 2)
            {
                continue;
            }

            var joinedLocal = new SemanticExpression.Local(nextLocal++, null, agreedType, join.Statements[reads[0]].Evidence);
            foreach (var (srcBlock, srcIndex, _) in sources)
            {
                bindAt[(srcBlock, srcIndex)] = joinedLocal;
            }

            foreach (var readIndex in reads)
            {
                inlineAt[(join.Id, readIndex)] = joinedLocal;
            }
        }

        if (bindAt.Count == 0)
        {
            return new CallResultClobberFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (bindAt.TryGetValue((block.Id, index), out var boundLocal)
                    && TryDiscardedCall(statement, out var call))
                {
                    statements.Add(new SemanticStatement.Assign(boundLocal, call, statement.Evidence));
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local stale })
                    {
                        statements.Add(new SemanticStatement.Assign(
                            stale,
                            new SemanticExpression.Unknown("调用破坏了 caller-saved 寄存器 x0", null, stale.Type, statement.Evidence),
                            statement.Evidence));
                    }

                    folded++;
                    changed = true;
                    continue;
                }

                if (inlineAt.TryGetValue((block.Id, index), out var replacement))
                {
                    var replaced = SemanticExpressionMap.Map(
                        statement,
                        expression => IsInlineReturnRegister(expression) ? replacement : expression);
                    if (!ReferenceEquals(replaced, statement))
                    {
                        statements.Add(replaced);
                        folded++;
                        changed = true;
                        continue;
                    }
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new CallResultClobberFoldingResult(method, 0)
            : new CallResultClobberFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    private static (int Block, int Index, TypeConstraint FloatType)? FindTrailingFloatCall(
        int startBlockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors)
    {
        var currentId = startBlockId;
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 4 && seen.Add(currentId) && blocks.TryGetValue(currentId, out var block); depth++)
        {
            for (var index = block.Statements.Length - 1; index >= 0; index--)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Branch)
                {
                    continue;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Unknown clobber }
                    && IsCallerSavedClobber(clobber))
                {
                    continue;
                }

                if (TryDiscardedCall(statement, out var call) && DeclaredFloatReturn(call) is { } floatType)
                {
                    return (block.Id, index, floatType);
                }

                if (SemanticExpressionWalk.All(statement).Any(MayCall))
                {
                    return null;
                }
            }

            if (!predecessors.TryGetValue(currentId, out var above) || above.Length != 1)
            {
                return null;
            }

            currentId = above[0];
        }

        return null;
    }

    /// <summary>这颗 clobber 局部被按 lane 0 读时的读类型（没有就回 null）。</summary>
    private static TypeConstraint? LaneZeroReadType(SemanticMethod method, int localId)
    {
        foreach (var expression in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local host, var laneIndex],
                    Type: TypeConstraint.Float { Width: 32 } readType
                }
                && host.Id == localId
                && SemanticConstants.TryInt64(laneIndex, out var lane)
                && lane == 0)
            {
                return readType;
            }
        }

        return null;
    }

    /// <summary>`load.compound_part(clobber, 0)` → 绑定后的局部本身（没改就返回原对象）。</summary>
    private static class Replace
    {
        public static SemanticStatement LaneZeroReads(
            SemanticStatement statement,
            IReadOnlyDictionary<int, SemanticExpression.Local> bound) =>
            statement switch
            {
                SemanticStatement.Assign assign
                    when LaneZeroReads(assign.Value, bound) is var value && !ReferenceEquals(value, assign.Value) =>
                    assign with { Value = value },
                SemanticStatement.Expression expression
                    when LaneZeroReads(expression.Value, bound) is var value && !ReferenceEquals(value, expression.Value) =>
                    expression with { Value = value },
                SemanticStatement.Return { Value: { } returned }
                    when LaneZeroReads(returned, bound) is var value && !ReferenceEquals(value, returned) =>
                    (statement as SemanticStatement.Return)! with { Value = value },
                SemanticStatement.Throw thrown
                    when LaneZeroReads(thrown.Value, bound) is var value && !ReferenceEquals(value, thrown.Value) =>
                    thrown with { Value = value },
                SemanticStatement.ConditionalBranch branch
                    when LaneZeroReads(branch.Condition, bound) is var value && !ReferenceEquals(value, branch.Condition) =>
                    branch with { Condition = value },
                SemanticStatement.StoreIntrinsic store
                    when RewriteAll(store.Arguments, bound) is var arguments && arguments != store.Arguments =>
                    store with { Arguments = arguments },
                _ => statement
            };

        private static ImmutableArray<SemanticExpression> RewriteAll(
            ImmutableArray<SemanticExpression> expressions,
            IReadOnlyDictionary<int, SemanticExpression.Local> bound)
        {
            if (expressions.IsDefaultOrEmpty)
            {
                return expressions;
            }

            ImmutableArray<SemanticExpression>.Builder? builder = null;
            for (var index = 0; index < expressions.Length; index++)
            {
                var next = LaneZeroReads(expressions[index], bound);
                if (ReferenceEquals(next, expressions[index]))
                {
                    continue;
                }

                builder ??= expressions.ToBuilder();
                builder[index] = next;
            }

            return builder is null ? expressions : builder.ToImmutable();
        }

        private static SemanticExpression LaneZeroReads(
            SemanticExpression expression,
            IReadOnlyDictionary<int, SemanticExpression.Local> bound)
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound_part",
                    Arguments: [SemanticExpression.Local host, var laneIndex]
                }
                && bound.TryGetValue(host.Id, out var replacement)
                && SemanticConstants.TryInt64(laneIndex, out var lane)
                && lane == 0)
            {
                return replacement;
            }

            // 只在子表达式真的变了的时候重建：`with` 总是造新实例，按引用比较会把
            // "没改"也记成一次折叠（`DiscardedUnknownCallFollowedByFloatClobberBecomesTheResult`
            // 就是靠这个计数断言的）。
            switch (expression)
            {
                case SemanticExpression.Binary binary:
                {
                    var left = LaneZeroReads(binary.Left, bound);
                    var right = LaneZeroReads(binary.Right, bound);
                    return ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                        ? binary
                        : binary with { Left = left, Right = right };
                }

                case SemanticExpression.Unary unary:
                {
                    var operand = LaneZeroReads(unary.Operand, bound);
                    return ReferenceEquals(operand, unary.Operand) ? unary : unary with { Operand = operand };
                }

                case SemanticExpression.Call call:
                {
                    var receiver = call.Receiver is { } existing ? LaneZeroReads(existing, bound) : null;
                    var arguments = RewriteAll(call.Arguments, bound);
                    return ReferenceEquals(receiver, call.Receiver) && arguments == call.Arguments
                        ? call
                        : call with { Receiver = call.Receiver is null ? null : receiver, Arguments = arguments };
                }

                case SemanticExpression.Field { Receiver: { } fieldReceiver } field:
                {
                    var receiver = LaneZeroReads(fieldReceiver, bound);
                    return ReferenceEquals(receiver, fieldReceiver) ? field : field with { Receiver = receiver };
                }

                case SemanticExpression.NewObject created:
                {
                    var arguments = RewriteAll(created.Arguments, bound);
                    return arguments == created.Arguments ? created : created with { Arguments = arguments };
                }

                case SemanticExpression.RuntimeIntrinsic intrinsic:
                {
                    var arguments = RewriteAll(intrinsic.Arguments, bound);
                    return arguments == intrinsic.Arguments ? intrinsic : intrinsic with { Arguments = arguments };
                }

                case SemanticExpression.ArrayElement element:
                {
                    var array = LaneZeroReads(element.Array, bound);
                    var index = LaneZeroReads(element.Index, bound);
                    var second = element.Second is { } trailing ? LaneZeroReads(trailing, bound) : null;
                    return ReferenceEquals(array, element.Array) && ReferenceEquals(index, element.Index) && ReferenceEquals(second, element.Second)
                        ? element
                        : element with { Array = array, Index = index, Second = second };
                }

                default:
                    return expression;
            }
        }
    }

    private static bool TryDiscardedCall(SemanticStatement statement, out SemanticExpression call)
    {
        call = null!;
        // 调用类型未知时按 x0 收了结果，后来解出来声明返回 float（`x0 = ReadFloat(reader)`）：x0 这时是被破坏的，后面读它的只是寄存器里的残留。
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { PreferredName: "x0", Type: not TypeConstraint.Float }, Value: { } assigned }
            && IsCallLike(assigned)
            && DeclaredFloatReturn(assigned) is not null)
        {
            call = assigned;
            return true;
        }

        if (statement is not SemanticStatement.Expression { Value: { } value }
            || !IsCallLike(value)
            || !CouldReturnFloat(value.Type))
        {
            return false;
        }

        call = value;
        return true;
    }

    private static bool TryFindFloatClobber(
        ImmutableArray<SemanticStatement> statements,
        int start,
        IReadOnlySet<int> floatUsed,
        out int index,
        out SemanticExpression.Local local)
    {
        index = -1;
        local = null!;
        for (var i = start; i < statements.Length; i++)
        {
            if (statements[i] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.Unknown unknown
                }
                || !IsCallerSavedClobber(unknown))
            {
                return false;
            }

            if (!floatUsed.Contains(target.Id))
            {
                continue;
            }

            index = i;
            local = target;
            return true;
        }

        return false;
    }

    /// <summary>解析出的方法声明返回 float / double 时那个浮点类型（未解析的调用、别的返回类型都回 null）。</summary>
    private static TypeConstraint? DeclaredFloatReturn(SemanticExpression call) => call switch
    {
        SemanticExpression.Call { Type: TypeConstraint.Float { Width: 32 or 64 } type } => type,
        SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type.Namespace: "System", Type.Name: "Single" } type } =>
            new TypeConstraint.Float(32, type.Evidence),
        SemanticExpression.Call { Type: TypeConstraint.ManagedValue { Type.Namespace: "System", Type.Name: "Double" } type } =>
            new TypeConstraint.Float(64, type.Evidence),
        _ => null
    };

    /// <summary>紧跟调用的那串 caller-saved clobber 里定义 v0（标量浮点返回寄存器）的那一句。</summary>
    private static bool TryFindReturnRegisterClobber(
        ImmutableArray<SemanticStatement> statements,
        int start,
        out int index,
        out SemanticExpression.Local local)
    {
        index = -1;
        local = null!;
        for (var i = start; i < statements.Length; i++)
        {
            if (statements[i] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.Unknown unknown
                }
                || !IsCallerSavedClobber(unknown))
            {
                return false;
            }

            if (unknown.Reason.EndsWith(" v0", StringComparison.Ordinal))
            {
                index = i;
                local = target;
                return true;
            }
        }

        return false;
    }

    /// <summary>内联在使用点的「v0 被破坏」占位。</summary>
    private static bool IsInlineReturnRegister(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown unknown
        && IsCallerSavedClobber(unknown)
        && unknown.Reason.EndsWith(" v0", StringComparison.Ordinal);

    /// <summary>
    /// 这次调用之后、下一次可能的调用（会再破坏 v0）之前，沿同块与唯一后继读到内联 v0 占位的语句。
    /// 紧跟调用的那串 clobber 定义是这次调用自己的；之后再出现 clobber 定义，说明中间另有调用破坏过寄存器，停下。
    /// 可能调用的语句处也停下：那句若只有一次顶层调用、其余部分不含调用，它的接收者 / 实参在调用之前求值，
    /// 里面的读仍是这次返回。
    /// </summary>
    private static List<(int Block, int Index)> InlineReturnReads(
        SemanticBlock start,
        int from,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors)
    {
        var reads = new List<(int Block, int Index)>();
        var block = start;
        var index = from;
        var seen = new HashSet<int>();
        var run = true;
        while (seen.Add(block.Id))
        {
            for (; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.Unknown clobber
                    }
                    && IsCallerSavedClobber(clobber))
                {
                    if (run)
                    {
                        continue;
                    }

                    return reads;
                }

                run = false;
                var calls = SemanticExpressionWalk.All(statement).Count(MayCall);
                if ((calls == 0 || calls == 1 && TopLevelCall(statement) is { } top && MayCall(top))
                    && SemanticExpressionWalk.All(statement).Any(IsInlineReturnRegister))
                {
                    reads.Add((block.Id, index));
                }

                if (calls > 0)
                {
                    return reads;
                }
            }

            if (!HfaReturnUseFolding.TryUniqueSuccessor(block, blocks, predecessors, out var next))
            {
                break;
            }

            block = blocks[next];
            index = 0;
            run = false;
        }

        return reads;
    }

    /// <summary>机器上可能是一次调用的节点（内联 getter 只是一次字段读；只读寄存器 / 内存的内建不算）。</summary>
    private static bool MayCall(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Call call => call.InlinedAccessor != InlinedAccessorKind.Getter,
            SemanticExpression.NewObject
                or SemanticExpression.NewArray
                or SemanticExpression.Lambda
                or SemanticExpression.Await => true,
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                !intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                && intrinsic.Name is not ("ssa.select" or "cselect" or "Default" or "abi.return_cast"),
            _ => false
        };

    /// <summary>语句的值本身就是一次调用时那次调用。</summary>
    private static SemanticExpression? TopLevelCall(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Expression { Value: var value } => value,
            SemanticStatement.Assign { Value: var value } => value,
            SemanticStatement.Return { Value: { } value } => value,
            _ => null
        } is { } top && IsCallLike(top)
            ? top
            : null;

    private static bool IsCallLike(SemanticExpression value) =>
        value is SemanticExpression.Call
        || value is SemanticExpression.RuntimeIntrinsic
        {
            Name: "call.unknown" or "call.indirect"
        };

    /// <summary>
    /// 已知整数/引用/非 System 值类型返回不会走 v0 标量。void 更不能当成返回值。
    /// </summary>
    private static bool CouldReturnFloat(TypeConstraint type) =>
        type is TypeConstraint.Unknown or TypeConstraint.Conflict or TypeConstraint.Float
        || type is TypeConstraint.ManagedValue
        {
            Type.Namespace: "System",
            Type.Name: "Single" or "Double" or "Decimal"
        };

    private static bool IsCallerSavedClobber(SemanticExpression.Unknown unknown) =>
        unknown.Reason.StartsWith("调用破坏了 caller-saved", StringComparison.Ordinal);

    private static HashSet<int> FloatUsedLocals(SemanticMethod method)
    {
        var ids = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: var target, Value: var value }:
                    Visit(target, ids);
                    Visit(value, ids);
                    break;
                case SemanticStatement.Expression { Value: var value }:
                    Visit(value, ids);
                    break;
                case SemanticStatement.Return { Value: { } value }:
                    Visit(value, ids);
                    break;
                case SemanticStatement.Throw { Value: var value }:
                    Visit(value, ids);
                    break;
                case SemanticStatement.ConditionalBranch { Condition: var condition }:
                    Visit(condition, ids);
                    break;
                case SemanticStatement.StoreIntrinsic { Arguments: var arguments }:
                    foreach (var argument in arguments)
                    {
                        Visit(argument, ids);
                    }

                    break;
                case SemanticStatement.IndirectBranch { Target: var target }:
                    Visit(target, ids);
                    break;
            }
        }

        return ids;
    }

    private static void Visit(SemanticExpression expression, HashSet<int> ids)
    {
        if (expression is SemanticExpression.Binary
            {
                Operator: "+f" or "-f" or "*f" or "/f"
            } binary)
        {
            AddLocal(binary.Left, ids);
            AddLocal(binary.Right, ids);
        }

        if (expression is SemanticExpression.Unary { Operator: "float_convert" } unary)
        {
            AddLocal(unary.Operand, ids);
        }

        // `load.compound_part(clobberV, 0)`：AAPCS64 的标量浮点返回就在 s0 = v0 的第 0 条 lane，
        // 「调用破坏了 caller-saved 寄存器 v0」那颗值被按 lane 0 读，就是这次返回被当 float 用。
        // 不认这一条的话，返回被读成"未知寄存器的第 0 条 lane"，整条链留成 invoke。
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var laneHost, var laneIndex]
            }
            && SemanticConstants.TryInt64(laneIndex, out var lane)
            && lane == 0)
        {
            AddLocal(laneHost, ids);
        }

        switch (expression)
        {
            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    Visit(receiver, ids);
                }

                for (var index = 0; index < call.Arguments.Length; index++)
                {
                    // 当 float / double 形参传出去也是当浮点用（虚 setter 直接收上一次 getter 留在 v0 的返回）。
                    if (!call.ParameterTypes.IsDefaultOrEmpty
                        && index < call.ParameterTypes.Length
                        && call.ParameterTypes[index] is TypeConstraint.Float)
                    {
                        AddLocal(call.Arguments[index], ids);
                    }

                    Visit(call.Arguments[index], ids);
                }

                break;
            case SemanticExpression.Field { Receiver: { } fieldReceiver } :
                Visit(fieldReceiver, ids);
                break;
            case SemanticExpression.Binary nested:
                Visit(nested.Left, ids);
                Visit(nested.Right, ids);
                break;
            case SemanticExpression.Unary nestedUnary:
                Visit(nestedUnary.Operand, ids);
                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    Visit(argument, ids);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    Visit(argument, ids);
                }

                break;
            case SemanticExpression.ArrayElement element:
                Visit(element.Array, ids);
                Visit(element.Index, ids);
                if (element.Second is { } trailing)
                {
                    Visit(trailing, ids);
                }

                break;
            case SemanticExpression.NewArray array:
                foreach (var operand in array.Operands)
                {
                    Visit(operand, ids);
                }

                break;
            case SemanticExpression.Await awaitExpression:
                Visit(awaitExpression.Expression, ids);
                break;
        }
    }

    private static void AddLocal(SemanticExpression expression, HashSet<int> ids)
    {
        if (expression is SemanticExpression.Local local)
        {
            ids.Add(local.Id);
        }
    }
}
