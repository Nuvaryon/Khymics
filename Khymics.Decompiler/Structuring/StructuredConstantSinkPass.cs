using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 局部赋常量的语句放回紧挨着第一次用它的地方（同一块里没人用就放到块尾）。
///
/// 常量没有操作数，前面的 <see cref="RegisterMotionPass"/> 为了让两臂的公共尾巴对得上，把它们一路提到块顶；机器码里它们本来也排在调度器喜欢的任何位置。
/// 收完之后留在那里就是 <c>result = true; Write(x);</c>（源码是 <c>Write(x); result = true;</c>）、<c>int n = 0; …几句无关的…; while (n &lt; m)</c>。
/// 常量何时赋值只有读它的人看得出，所以越过不提它的语句不改值。挡住的情况：语句提到这个局部；块里有标签或跳转（跳进来会绕过）；
/// 中途可能抛而 catch / finally 读它、闭包读它（读的时机不看位置）。必须是所有结构化改写之后的最后几步。
/// </summary>
public sealed class StructuredConstantSinkPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var pinned = new HashSet<int>();
        CollectPinned(body, pinned);
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            pinned.UnionWith(SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Select(local => local.Id));
        }

        // 被取地址（&local）或按 ref/out 传出的局部可能存在别名读，不可把赋值下沉越过后续语句。
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is SemanticExpression.AddressOf addr
                && StructuredLocalWrites.StackRoot(addr.Target) is SemanticExpression.Local addressed)
            {
                pinned.Add(addressed.Id);
            }
            else if (node is SemanticExpression.Call call)
            {
                for (var i = 0; i < call.Arguments.Length; i++)
                {
                    if ((call.Method is null && call.ParameterTypes.IsDefaultOrEmpty
                            || !call.ParameterTypes.IsDefaultOrEmpty && i < call.ParameterTypes.Length && call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                        && StructuredLocalWrites.StackRoot(call.Arguments[i]) is SemanticExpression.Local passed)
                    {
                        pinned.Add(passed.Id);
                    }
                }
            }
            else if (node is SemanticExpression.NewObject created && !created.ParameterTypes.IsDefaultOrEmpty)
            {
                for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                {
                    if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef
                        && StructuredLocalWrites.StackRoot(created.Arguments[i]) is SemanticExpression.Local passed)
                    {
                        pinned.Add(passed.Id);
                    }
                }
            }
        }

        return Sink(body, pinned);
    }

    /// <summary>处理器里读到的局部：try 体中途抛出时读的是当时的值。</summary>
    private static void CollectPinned(StructuredStatement statement, HashSet<int> pinned)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    CollectPinned(item, pinned);
                }

                break;
            case StructuredStatement.If conditional:
                CollectPinned(conditional.Then, pinned);
                if (conditional.Else is { } otherwise)
                {
                    CollectPinned(otherwise, pinned);
                }

                break;
            case StructuredStatement.While loop:
                CollectPinned(loop.Body, pinned);
                break;
            case StructuredStatement.DoWhile loop:
                CollectPinned(loop.Body, pinned);
                break;
            case StructuredStatement.For loop:
                CollectPinned(loop.Body, pinned);
                break;
            case StructuredStatement.ForEach loop:
                CollectPinned(loop.Body, pinned);
                break;
            case StructuredStatement.Using scope:
                CollectPinned(scope.Body, pinned);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectPinned(item.Body, pinned);
                }

                CollectPinned(selection.Default, pinned);
                break;
            case StructuredStatement.Try guarded:
                foreach (var clause in guarded.AllCatches())
                {
                    if (clause.Filter is { } filter)
                    {
                        pinned.UnionWith(SemanticExpressionWalk.All(filter).OfType<SemanticExpression.Local>().Select(local => local.Id));
                    }

                    pinned.UnionWith(StructuredExpressionWalk.All(clause.Body).OfType<SemanticExpression.Local>().Select(local => local.Id));
                    CollectPinned(clause.Body, pinned);
                }

                if (guarded.EffectiveFinally is { } fin)
                {
                    pinned.UnionWith(StructuredExpressionWalk.All(fin).OfType<SemanticExpression.Local>().Select(local => local.Id));
                    CollectPinned(fin, pinned);
                }

                CollectPinned(guarded.Body, pinned);
                break;
        }
    }

    private static StructuredStatement.Block Sink(StructuredStatement.Block block, HashSet<int> pinned)
    {
        var items = block.Statements.Select(item => Nested(item, pinned)).ToList();
        if (!items.Any(StructuredLabels.ContainsJumpOrLabel))
        {
            for (var index = items.Count - 2; index >= 0; index--)
            {
                if (items[index] is not StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Constant }
                    } constant
                    || pinned.Contains(target.Id))
                {
                    continue;
                }

                var stop = index + 1;
                while (stop < items.Count
                    && items[stop] is not StructuredStatement.Semantic { Statement: SemanticStatement.Return or SemanticStatement.Throw }
                    && !LeavesEarly(items[stop])
                    && !StructuredExpressionWalk.CountLocals(items[stop]).ContainsKey(target.Id))
                {
                    stop++;
                }

                if (stop > index + 1)
                {
                    items.RemoveAt(index);
                    items.Insert(stop - 1, constant);
                }
            }
        }

        return items.SequenceEqual(block.Statements) ? block : StructuredStatementFactory.Block(items);
    }

    /// <summary>里面有 break / continue：走这条路的人跳过了挪下去的赋值，循环后面（下一圈）读到的就是旧值。里层循环自己的 break 也算上，宁可少挪。</summary>
    private static bool LeavesEarly(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Break or StructuredStatement.Continue => true,
            StructuredStatement.Block block => block.Statements.Any(LeavesEarly),
            StructuredStatement.If conditional => LeavesEarly(conditional.Then) || conditional.Else is { } otherwise && LeavesEarly(otherwise),
            StructuredStatement.While loop => LeavesEarly(loop.Body),
            StructuredStatement.DoWhile loop => LeavesEarly(loop.Body),
            StructuredStatement.For loop => LeavesEarly(loop.Body),
            StructuredStatement.ForEach loop => LeavesEarly(loop.Body),
            StructuredStatement.Using scope => LeavesEarly(scope.Body),
            StructuredStatement.Switch selection => selection.Cases.Any(item => LeavesEarly(item.Body)) || LeavesEarly(selection.Default),
            StructuredStatement.Try guarded =>
                LeavesEarly(guarded.Body)
                || guarded.AllCatches().Any(c => LeavesEarly(c.Body))
                || guarded.EffectiveFinally is { } fin && LeavesEarly(fin),
            _ => false
        };

    private static StructuredStatement Nested(StructuredStatement statement, HashSet<int> pinned) =>
        statement switch
        {
            StructuredStatement.Block nested => Sink(nested, pinned),
            StructuredStatement.If conditional => conditional with
            {
                Then = Sink(conditional.Then, pinned),
                Else = conditional.Else is { } otherwise ? Sink(otherwise, pinned) : null
            },
            StructuredStatement.While loop => loop with { Body = Sink(loop.Body, pinned) },
            StructuredStatement.DoWhile loop => loop with { Body = Sink(loop.Body, pinned) },
            StructuredStatement.For loop => loop with { Body = Sink(loop.Body, pinned) },
            StructuredStatement.ForEach loop => loop with { Body = Sink(loop.Body, pinned) },
            StructuredStatement.Using scope => scope with { Body = Sink(scope.Body, pinned) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Sink(item.Body, pinned) })],
                Default = Sink(selection.Default, pinned)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Sink(guarded.Body, pinned),
                Handler = Sink(guarded.Handler, pinned),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = Sink(c.Body, pinned) })],
                Finally = guarded.Finally is { } fin ? Sink(fin, pinned) : null
            },
            _ => statement
        };
}
