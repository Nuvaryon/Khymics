using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 去掉「同一条 void 调用被抄进臂里两次」的那份拷贝。
///
/// il2cpp / clang 把调用当成块终结符。tail merge 再把汇合处的同一
/// <c>BL</c> 抄回已经含这次调用的 case 之后，结构化层会看到：
/// <c>Foo(); v0 = unknown(caller-saved); …abi…; Foo();</c>。
/// 语义 CFG 上本来只有一次。
///
/// 调用若是块终结符，clang 还会在「提前 return」的守卫后面留下同一条
/// <c>BL</c>：<c>Foo(); if (c) { …; return; } v0 = caller-saved; Foo();</c>。
/// 抄来的那次仍然没有自己的 caller-saved。
///
/// 判据是 ISA 事实：两句来自同一条 <c>bl</c>（证据里的指令地址相同）才是拷贝。用户连写两次相同调用是两条 <c>bl</c>，
/// 接收者不同的调用也是（<c>BulletNormal.CheckBulletHit</c> 四个方向四次 <c>DoVerticalBoom</c>）。中间可以是 ABI 占位、空语句，或两侧都终止的守卫。
/// 不绑方法名、脚本或 Unity 版本。
/// </summary>
public sealed class StructuredDuplicatedCallPass : IStructuredResugaringPass
{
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
        var output = new List<StructuredStatement>();
        var statements = Flatten(block.Statements)
            .Select(RewriteNested)
            .ToList();
        for (var index = 0; index < statements.Count; index++)
        {
            // 结果被丢掉的内联访问器读只是一次字段读，不是要保住的调用。
            if (TryCall(statements[index]) is { } load
                && Semantics.InlinedAccessorPurity.IsPureLoad(load)
                && load.Receiver is { } receiver
                && !ContainsCall(receiver))
            {
                continue;
            }

            if (TryCall(statements[index]) is { } call
                && TryDuplicatedCopy(statements, index, call, out var copyAt))
            {
                output.Add(statements[index]);
                for (var between = index + 1; between < copyAt; between++)
                {
                    output.Add(statements[between]);
                }

                index = copyAt;
                continue;
            }

            // 有返回值的同一条调用：结果被丢掉的那次紧跟着「x = 同一调用」。
            // 语义层把定义顺着 φ 拷贝展开时留下的原句就是这样——源码只调一次，
            // 留下赋值那次。
            if (TryCall(statements[index]) is { } discarded
                && IsAssignedSameCall(statements, index, discarded))
            {
                continue;
            }

            output.Add(statements[index]);
        }

        return StructuredStatementFactory.Block(output);
    }

    private static bool IsAssignedSameCall(
        IReadOnlyList<StructuredStatement> statements,
        int callAt,
        SemanticExpression.Call call)
    {
        for (var index = callAt + 1; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.Semantic { Statement: { } semantic })
            {
                return false;
            }

            if (SemanticAbi.IsPlaceholderStatement(semantic))
            {
                continue;
            }

            return semantic is SemanticStatement.Assign { Value: SemanticExpression.Call assigned }
                && SameInstruction(call, assigned);
        }

        return false;
    }

    private static bool TryDuplicatedCopy(
        IReadOnlyList<StructuredStatement> statements,
        int callAt,
        SemanticExpression.Call call,
        out int copyAt)
    {
        copyAt = -1;
        for (var index = callAt + 1; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.If guard
                && IsTransparentGuard(guard))
            {
                continue;
            }

            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: { } semantic
                })
            {
                return false;
            }

            if (SemanticAbi.IsPlaceholderStatement(semantic))
            {
                continue;
            }

            if (TryCall(statements[index]) is not { } other
                || !SameInstruction(call, other))
            {
                return false;
            }

            copyAt = index;
            return true;
        }

        return false;
    }

    /// <summary>同一条机器指令发出的两份调用：指令证据地址相同且不空。</summary>
    // 一条指令可以折出几次不同的调用（一次宽写盖住几个字段，内联 setter 各折回一个）：那不是拷贝。
    private static bool SameInstruction(SemanticExpression.Call left, SemanticExpression.Call right) =>
        left.DisplayName == right.DisplayName
        && Sites(left) is { Length: > 0 } sites
        && sites.SequenceEqual(Sites(right));

    private static ulong[] Sites(SemanticExpression.Call call) =>
        [.. call.Evidence.Items
            .Where(item => item.SourceKind == EvidenceSourceKind.Instruction && item.AddressStart is not null)
            .Select(item => item.AddressStart!.Value)
            .Distinct()
            .Order()];

    /// <summary>
    /// 提前退出的守卫：每个写出的臂都以 return / throw / break / continue
    /// 结束。没有「做完事再往下走」的臂，后面那句调用才可能是汇合抄来的。
    /// </summary>
    private static bool IsTransparentGuard(StructuredStatement.If guard) =>
        IsTerminating(guard.Then)
        && (guard.Else is null || IsTerminating(guard.Else));

    private static bool IsTerminating(StructuredStatement.Block block)
    {
        StructuredStatement? last = null;
        foreach (var statement in Flatten(block.Statements))
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: { } semantic
                }
                && SemanticAbi.IsPlaceholderStatement(semantic))
            {
                continue;
            }

            last = statement;
        }

        return last switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Return or SemanticStatement.Throw
            } => true,
            StructuredStatement.Break or StructuredStatement.Continue => true,
            StructuredStatement.If nested => IsTransparentGuard(nested),
            _ => false
        };
    }

    private static bool ContainsCall(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node =>
            node is SemanticExpression.Call call && !Semantics.InlinedAccessorPurity.IsPureLoad(call)
            || node is SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await
            || node is SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] });

    private static SemanticExpression.Call? TryCall(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Expression
            {
                Value: SemanticExpression.Call call
            }
        }
            ? call
            : null;

    private static IEnumerable<StructuredStatement> Flatten(
        ImmutableArray<StructuredStatement> statements)
    {
        foreach (var statement in statements)
        {
            if (statement is StructuredStatement.Block nested)
            {
                foreach (var inner in Flatten(nested.Statements))
                {
                    yield return inner;
                }

                continue;
            }

            yield return statement;
        }
    }

    private static StructuredStatement RewriteNested(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                RewriteBlock(conditional.Then),
                conditional.Else is { } otherwise ? RewriteBlock(otherwise) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = RewriteBlock(item.Body) })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body),
                Handler = RewriteBlock(guarded.Handler)
            },
            _ => statement
        };
}
