using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 降层时签名未知的调用（<c>call.indirect</c> / <c>call.unknown</c> / <c>call.plt</c> / <c>call.target</c>）把此刻实参寄存器里定义着的值
/// 都挂成「可能的实参」。同一个寄存器在两条路上装着不相干的两颗值、汇合后被这样的调用「读」一次，出 SSA 时两段就经汇合拷贝并进一个局部，
/// 类型按两边统一：DOTween <c>RectPlugin.SetFrom</c> 一条路 <c>ldr q4, [sp]</c> 把溢出的整颗 Rect 读回来写进 startValue，另一条路
/// <c>ldr s4</c> 读 startValue.x 来加；汇合后 v4 挂在签名未知的 setter 上，并出来的局部定成 f32，HFA 打包随后把整颗 Rect 截成它的第 0 个分量（错码）。
/// 分派、委托、MethodInfo 各趟解出签名之后，多余的「可能实参」从调用上去掉，汇合拷贝没人读了：删掉这些拷贝再拆一次 web，
/// 各段按自己的定义定型（<see cref="SplitWebTyping"/>）。
/// 只删这种局部（解出签名之前被未解调用读、之后谁也不读）的拷贝 / 占位赋值，不做一般的死赋值删除：这时别处看着死的赋值后面的帧恢复、计数器还原还要用。
/// 那些拷贝也可能已经被解签名那几趟自己的清理删掉了（接口快路径折掉之后的死局部清理）：只要有这样的局部不再被读，汇合就可能已经断开，
/// 照样拆一次——不然循环里前后两段装着不相干值的寄存器局部（Spine Skin.GetAttachments 的 q0 / q1：进循环读一次结构体的两段、
/// 写元素前换了位置再读回）一直并在一个局部里，按单一定义看值的各趟全都看不穿。
/// </summary>
public static class ResolvedCallWebSplitting
{
    /// <summary>被签名未知的调用当（可能的）实参读的局部。</summary>
    public static HashSet<int> PendingArguments(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pending = new HashSet<int>();
        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is not SemanticExpression.RuntimeIntrinsic { Name: "call.indirect" or "call.unknown" or "call.plt" or "call.target" } call)
            {
                continue;
            }

            foreach (var argument in call.Arguments.Concat(call.FloatRegisters.IsDefault ? [] : call.FloatRegisters))
            {
                if (argument is SemanticExpression.Local local)
                {
                    pending.Add(local.Id);
                }
            }
        }

        return pending;
    }

    public static SemanticMethod Apply(
        SemanticMethod method,
        IReadOnlySet<int> pending,
        Func<SemanticMethod, Structuring.ControlFlowGraph> graph,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(pending);
        ArgumentNullException.ThrowIfNull(graph);
        if (pending.Count == 0)
        {
            return method;
        }

        // 删了 `v = u` 之后 u 也可能没人读了（u 自己也挂在那次调用上）：到不动为止。
        var current = method;
        var removed = 0;
        var released = false;
        for (var round = 0; round < 8; round++)
        {
            var read = ReadLocals(current);
            var dropped = pending.Where(id => !read.Contains(id)).ToHashSet();
            if (dropped.Count == 0)
            {
                break;
            }

            released = true;

            var count = 0;
            var blocks = current.Blocks.Select(block =>
            {
                var statements = block.Statements.Where(statement =>
                {
                    var copy = statement is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local target,
                            Value: SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Unknown
                        }
                        && dropped.Contains(target.Id);
                    count += copy ? 1 : 0;
                    return !copy;
                }).ToImmutableArray();
                return statements.Length == block.Statements.Length ? block : block with { Statements = statements };
            }).ToImmutableArray();
            if (count == 0)
            {
                break;
            }

            removed += count;
            current = AccessPathFolding.WithBlocks(current, blocks);
        }

        // 拆出来没人读的那几段（进循环的边上抄进来的旧值：`v0 = 上一次调用留下的 v0`，循环里先重新定义才读）里没有副作用的赋值一并删掉，
        // 与降层后第一次拆 web 同一个口径：留着的话那颗局部仍是多次赋值，按单一定义看值的各趟照样看不穿。
        // 没去掉可能实参时也拆一次（不删死的纯定义）：尾巴按臂复制、共用的调用拆回各臂之后，汇合前的 φ 局部在各臂的定义只到达本臂那次调用，
        // 已是互不相交的几张网；不拆的话局部只有一个类型——BackgroundSize 那臂往 x2 放帧上副本的地址、Length 那几臂放值，地址被当成
        // `val Length` 拆成 m_Value 交给形参（ComputedStyle.StartAnimation），帧上那一格也认不出是按值实参的副本。
        return SplitWebTyping.Apply(
            current,
            Structuring.LocalWebSplitting.Apply(current, graph(current), dropDeadPureDefinitions: released),
            lookup);
    }

    /// <summary>有人读的局部：除了做赋值目标本身之外，出现在哪里都算读（字段写的接收者、写入的值、条件、调用实参……）。</summary>
    private static HashSet<int> ReadLocals(SemanticMethod method)
    {
        var read = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                ? [value]
                : SemanticExpressionWalk.Roots(statement);
            foreach (var node in roots.SelectMany(SemanticExpressionWalk.All))
            {
                if (node is SemanticExpression.Local local)
                {
                    read.Add(local.Id);
                }
            }
        }

        return read;
    }
}
