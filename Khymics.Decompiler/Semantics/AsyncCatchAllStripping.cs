using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record AsyncCatchAllStrippingResult(SemanticMethod Method, int Folded);

/// <summary>
/// async 状态机的 <c>MoveNext</c> 整段裹在编译器的 <c>catch (Exception ex) { state = -2; builder.SetException(ex); }</c> 里。
/// 源码里没有这层：异常从 async 方法体里抛出去，就是交给返回的 Task。用户自己的 finally / catch 再抛时，经异常边落到的
/// 正是这层 catch-all，于是「再抛」在 IR 里不是方法出口——finally 落地点、leave 目标分派的折叠都按出口认它，认不出来。
///
/// 在这些折叠之前把指向编译器 catch-all 落地点（沿正常流走到 state = -2 再把异常交给 builder 的那种）的异常边摘掉，用户区域的形状就与普通
/// 方法一样。只作用于状态机类型上的 MoveNext。落地点块本身留着（变成不可达），折回宿主时
/// 由 <see cref="AsyncStateMachineGraph"/> 按入口重走，不会再走进去。
/// </summary>
public static class AsyncCatchAllStripping
{
    public static AsyncCatchAllStrippingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (!DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name)
            || !(string.Equals(method.Method.Name, "MoveNext", StringComparison.Ordinal)
                || method.Method.Name.EndsWith(".MoveNext", StringComparison.Ordinal)))
        {
            return new AsyncCatchAllStrippingResult(method, 0);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var pads = AsyncStateMachineGraph.FindCompilerCatchAllPads(blocks);
        if (pads.Count == 0)
        {
            return new AsyncCatchAllStrippingResult(method, 0);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            if (block.ExceptionSuccessors.IsDefaultOrEmpty || !block.ExceptionSuccessors.Any(pads.Contains))
            {
                result.AddBlock(block);
                continue;
            }

            folded++;
            result.AddBlock(block with { ExceptionSuccessors = [.. block.ExceptionSuccessors.Where(pad => !pads.Contains(pad))] });
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return new AsyncCatchAllStrippingResult(result, folded);
    }
}
