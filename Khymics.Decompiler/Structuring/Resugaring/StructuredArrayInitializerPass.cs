using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把 <c>a = new T[n]; a[0] = e0; … a[n-1] = e(n-1);</c> 收成 <c>a = new T[] { e0, …, e(n-1) }</c>。
///
/// C# 的数组初始化器（<c>new[] { … }</c>、<c>params</c> 实参、<c>string.Concat(a, b, c, d, …)</c> 的展开）
/// 在 IL 里就是逐元素 <c>stelem</c>，il2cpp 与 Unity 版本无关地保留这个顺序。判据：紧跟在分配之后、
/// 每个下标恰好写一次、按 0..n-1 递增、元素表达式不读这个数组本身、中间不夹别的语句。
/// 编译器常把 <c>field = a</c> 排在最后一个元素写之前（IL 的 <c>dup</c> 序列），允许一条对该数组的
/// 纯拷贝夹在中间，挪到初始化器之后。clang 的指令调度会把后面才用的计算排进分配与元素写之间
/// （AppHarbrAndroid：<c>x0 = new object[1]; num = (int)ahAdSdk; x0[0] = "1.15.0";</c>）：给局部赋一个不会抛、没有副作用的值
/// （常量、局部、形参与它们的非除法运算、数值转换），值不读数组、已收的元素不读这个局部，挪到初始化器前面不改值；
/// 赋的是不会抛的字段读、已收的元素只读不写时也一样（<see cref="Hoistable"/>）。
/// 条件无副作用、两臂都空的 if（拿掉运行时检查之后剩下的 <c>if (enabled) { }</c>，<see cref="StructuredConstantConditionPass"/> 稍后整句删）不算夹着的语句。
/// </summary>
public sealed class StructuredArrayInitializerPass : IStructuredResugaringPass
{
    private const int MaximumElements = 256;

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        return RewriteBlock(body);
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block)
    {
        var statements = block.Statements.Select(RewriteNested).ToList();
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            if (TryFold(statements, index, out var folded, out var consumed))
            {
                output.AddRange(folded);
                index = consumed;
                continue;
            }

            output.Add(statements[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static bool TryFold(
        List<StructuredStatement> statements,
        int start,
        out List<StructuredStatement> folded,
        out int consumed)
    {
        folded = [];
        consumed = start;
        if (statements[start] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local array,
                    Value: SemanticExpression.NewArray { HasInitializer: false, Rank: 1 or 2 } allocation
                } allocate
            }
            || !SemanticConstants.TryInt64(allocation.Length, out var rows)
            || rows <= 0)
        {
            return false;
        }

        // 二维数组按行主序逐格写：a[i, j] 的线性位置是 i * columns + j。
        var columns = 1L;
        if (allocation.Rank == 2
            && (!SemanticConstants.TryInt64(allocation.ExtraLengths[0], out columns) || columns <= 0))
        {
            return false;
        }

        var totalLength = (Int128)rows * columns;
        if (totalLength > MaximumElements)
        {
            return false;
        }

        var length = (long)totalLength;
        var elements = new SemanticExpression[length];
        var filled = 0;
        StructuredStatement? deferredCopy = null;
        SemanticStatement.Assign? deferredCopyAssign = null;
        var hoisted = new List<StructuredStatement>();
        var hoistedLocals = new HashSet<int>();
        var cursor = start + 1;
        while (filled < length && cursor < statements.Count)
        {
            var statement = statements[cursor];
            // newarr 之后的 cbnz + 抛空助手没被认成隐式检查时，会落成
            // 一句没人读的 call.unknown(array)。它不产生元素，跳过才能把
            // 后面的 a[0]..a[n-1] 收成初始化器。收不齐就整段不动。
            if (IsDiscardedArrayProbe(statement, array.Id) || StructuredConstantConditionPass.IsDeadIf(statement))
            {
                cursor++;
                continue;
            }

            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.ArrayElement
                        {
                            Array: SemanticExpression.Local target,
                            Index: var indexExpression,
                            Second: var secondExpression,
                            ExtraIndices.IsDefaultOrEmpty: true
                        },
                        Value: var value
                    }
                }
                && target.Id == array.Id
                && TryLinearSlot(indexExpression, secondExpression, allocation.Rank, rows, columns, out var slot)
                && slot == filled
                && !Mentions(value, array.Id)
                && SafeAfterDeferredCopy(deferredCopyAssign, value))
            {
                elements[filled++] = value;
                cursor++;
                continue;
            }

            // `t = expr; a[i] = t`：元素先落进临时局部。expr 不读数组，t 后面也不再用。两句之间可以夹着死 if
            // （存进 object[] 之前的协变检查拿掉之后剩下的 `if (t != null) { }`）。
            var store = NextLive(statements, cursor + 1);
            if (store < statements.Count
                && statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local temp,
                        Value: var produced
                    }
                }
                && statements[store] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.ArrayElement
                        {
                            Array: SemanticExpression.Local stored,
                            Index: var tempIndex,
                            Second: var tempSecond,
                            ExtraIndices.IsDefaultOrEmpty: true
                        },
                        Value: SemanticExpression.Local used
                    }
                }
                && stored.Id == array.Id
                && used.Id == temp.Id
                && temp.Id != array.Id
                && TryLinearSlot(tempIndex, tempSecond, allocation.Rank, rows, columns, out var tempSlot)
                && tempSlot == filled
                && !Mentions(produced, array.Id)
                && !Mentions(produced, temp.Id)
                && SafeAfterDeferredCopy(deferredCopyAssign, produced)
                && !UsedFrom(statements, store + 1, temp.Id))
            {
                elements[filled++] = produced;
                cursor = store + 1;
                continue;
            }

            // `field = a` / `b = a` 夹在元素写之间：挪到初始化器后面。只允许一次、且是裸拷贝。
            if (deferredCopy is null
                && filled > 0
                && statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: not SemanticExpression.ArrayElement,
                        Value: SemanticExpression.Local copied
                    } copy
                }
                && copied.Id == array.Id
                && !(copy.Target is SemanticExpression.Local sameLocal && sameLocal.Id == array.Id)
                && !SemanticExpressionWalk.All(copy.Target).Any(n => n is SemanticExpression.Call or SemanticExpression.ArrayElement or SemanticExpression.Dereference))
            {
                deferredCopy = statement;
                deferredCopyAssign = copy;
                cursor++;
                continue;
            }

            if (deferredCopy is null
                && statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local moved, Value: var computed }
                }
                && moved.Id != array.Id
                && (IsInert(computed) || Hoistable(computed, elements.Take(filled)))
                && !Mentions(computed, array.Id)
                && !Mentions(allocation.Length, moved.Id)
                && (allocation.ExtraLengths.IsDefaultOrEmpty || !allocation.ExtraLengths.Any(l => Mentions(l, moved.Id)))
                && !hoistedLocals.Any(prev => Mentions(computed, prev))
                && !hoisted.Any(prev => StructuredExpressionWalk.All(prev).OfType<SemanticExpression.Local>().Any(l => l.Id == moved.Id))
                && !elements.Take(filled).Any(element => Mentions(element, moved.Id) || StructuredLocalWrites.Writes(element, moved.Id)))
            {
                hoisted.Add(statement);
                hoistedLocals.Add(moved.Id);
                cursor++;
                continue;
            }

            break;
        }

        if (filled != length)
        {
            return false;
        }

        var initialized = allocation with { Elements = [.. elements] };
        // 五个以上的 `a + b + …` 会变成 `string.Concat(new string[n])` 再逐个赋值。
        // 数组只喂给这一次 Concat 时，把初始化器直接放进 Concat，发射端写成 `+`。
        folded.AddRange(hoisted);
        if (deferredCopy is null && TryAbsorbConcat(statements, cursor, array.Id, initialized, out var absorbed))
        {
            folded.Add(absorbed);
            consumed = cursor;
            return true;
        }

        folded.Add(new StructuredStatement.Semantic(
            allocate with { Value = initialized },
            allocate.Evidence));
        if (deferredCopy is not null)
        {
            folded.Add(deferredCopy);
        }

        consumed = cursor - 1;
        return true;
    }

    /// <summary>
    /// 不会抛的读（<c>this</c> 的字段、栈上值类型的字段，见 <see cref="SemanticSubstitution.CannotThrow"/>）挪到分配与已收元素之前：
    /// 被越过的分配不改已有对象，已收的元素只读不写（没有调用、分配、未建模的内建）时，先读后读看不出差别
    /// （MenuShop.RefreshShop：<c>x0 = new string[9]; x0[0] = " &lt;"; x0[1] = colors[0]; x20 = this.lootcaseMaxSize; x0[2] = …</c>）。
    /// </summary>
    private static bool Hoistable(SemanticExpression value, IEnumerable<SemanticExpression> crossed) =>
        SemanticSubstitution.CannotThrow(value)
        // 引用的强制转换会抛（InvalidCast）：只认数值之间的转换。
        && SemanticExpressionWalk.All(value).All(node => node is not SemanticExpression.Unary { Operator: "cast" or "as" } unary
            || unary.Type is TypeConstraint.Integer or TypeConstraint.Float)
        && crossed.SelectMany(SemanticExpressionWalk.All).All(node => node switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Field or SemanticExpression.ArrayElement => true,
            SemanticExpression.Binary binary => binary.Operator is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un"),
            SemanticExpression.Unary unary => unary.Operator is not ("++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                or "&" or "ref" or "address_of" or "addressof" or "*" or "deref"),
            _ => false
        });

    /// <summary>不会抛、没有副作用的值：常量、局部、形参，它们的非除法运算与数值转换（引用的强制转换会抛，不算）。</summary>
    private static bool IsInert(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Binary binary => binary.Operator is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un"),
            SemanticExpression.Unary { Operator: "cast" } cast => cast.Type is TypeConstraint.Integer or TypeConstraint.Float,
            SemanticExpression.Unary { Operator: "as" or "checked_cast" or "unbox" or "unbox_any" or "box"
                or "*" or "deref" or "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                or "&" or "ref" or "address_of" or "addressof" } => false,
            SemanticExpression.Unary => true,
            _ => false
        });

    private static bool SafeAfterDeferredCopy(SemanticStatement.Assign? deferredCopy, SemanticExpression value)
    {
        if (deferredCopy is null)
        {
            return true;
        }

        if (deferredCopy.Target is SemanticExpression.Local localTarget)
        {
            return !Mentions(value, localTarget.Id);
        }

        return IsInert(value) && SemanticExpressionWalk.All(value).All(node => node is SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Binary or SemanticExpression.Unary);
    }

    /// <summary>
    /// 结果被丢掉、唯一实参就是这个数组的未绑定调用。il2cpp 在
    /// <c>SZArrayNew</c> 之后用它做空检查；2020–6000 的抛出助手都是这个形状。
    /// </summary>
    private static bool IsDiscardedArrayProbe(StructuredStatement statement, int arrayId) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Arguments: [SemanticExpression.Local only]
                }
            }
        }
        && only.Id == arrayId;

    private static bool TryAbsorbConcat(
        List<StructuredStatement> statements,
        int cursor,
        int arrayId,
        SemanticExpression.NewArray initialized,
        out StructuredStatement rewritten)
    {
        rewritten = null!;
        if (cursor >= statements.Count
            || statements[cursor] is not StructuredStatement.Semantic semantic
            || UsedFrom(statements, cursor + 1, arrayId))
        {
            return false;
        }

        var replaced = false;
        var next = SemanticExpressionRewrite.Statement(semantic.Statement, expression =>
        {
            if (expression is not SemanticExpression.Call
                {
                    DisplayName: var name,
                    Arguments: [SemanticExpression.Local local]
                } call
                || local.Id != arrayId
                || !IsStringConcat(name))
            {
                return expression;
            }

            replaced = true;
            return call with { Arguments = [initialized] };
        });
        if (!replaced
            || MentionsStatement(new StructuredStatement.Semantic(next, semantic.Evidence), arrayId))
        {
            return false;
        }

        rewritten = new StructuredStatement.Semantic(next, semantic.Evidence);
        return true;
    }

    private static bool IsStringConcat(string? name) =>
        name is "Concat" or "string.Concat"
        || name is not null && name.EndsWith(".Concat", StringComparison.Ordinal);

    private static bool TryLinearSlot(
        SemanticExpression index,
        SemanticExpression? second,
        int rank,
        long rows,
        long columns,
        out long slot)
    {
        slot = -1;
        if (!SemanticConstants.TryInt64(index, out var row) || row < 0 || row >= rows)
        {
            return false;
        }

        if (rank == 1)
        {
            if (second is not null)
            {
                return false;
            }

            slot = row;
            return true;
        }

        if (second is null || !SemanticConstants.TryInt64(second, out var column) || column < 0 || column >= columns)
        {
            return false;
        }

        slot = row * columns + column;
        return true;
    }

    private static bool Mentions(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression)
            .OfType<SemanticExpression.Local>()
            .Any(local => local.Id == localId);

    /// <summary>从 <paramref name="start"/> 起第一句不是死 if 的语句的位置。</summary>
    private static int NextLive(List<StructuredStatement> statements, int start)
    {
        while (start < statements.Count && StructuredConstantConditionPass.IsDeadIf(statements[start]))
        {
            start++;
        }

        return start;
    }

    /// <summary>
    /// 后面还提到这个局部。死 if 不算：下一个元素的协变检查拿掉之后剩下的 <c>if (v != null) { }</c> 里还留着一句不可见的占位
    /// <c>x0 = unknown(调用破坏了 caller-saved 寄存器 x0)</c>——被删掉的检查调用冲掉了 x0，寄存器 web 名把它并到了同一个临时局部上
    /// （AppHarbrAndroid.Init 的 <c>x0 = getApplicationContext(); …; a[1] = x0; if (x0#1253 != null) { }</c>），发射层也会丢掉它。
    /// </summary>
    private static bool UsedFrom(List<StructuredStatement> statements, int start, int localId)
    {
        for (var index = start; index < statements.Count; index++)
        {
            if (!StructuredConstantConditionPass.IsDeadIf(statements[index]) && MentionsStatement(statements[index], localId))
            {
                return true;
            }
        }

        return false;
    }

    private static bool MentionsStatement(StructuredStatement statement, int localId) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => SemanticExpressionWalk.All(semantic.Statement)
                .OfType<SemanticExpression.Local>()
                .Any(local => local.Id == localId),
            // 嵌套块里看不全，就当成还活着，不把临时局部折进初始化器。
            _ => true
        };

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        StructuredRewrite.MapBlocks(statement, RewriteBlock);
}
