using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 一次写的尾巴随即被同一基址上的下一次写盖掉：<c>stur x24, [x0, #20]; str d0, [x0, #24]</c>。clang 把「整颗拷贝再改一个字段」的 memcpy
/// 裁成按活字节搬，裁出来的块常常跨过字段边界（这里是 4 字节填充加上 double 的低半，而 double 马上整颗重写）。
/// 被盖掉的那几个字节谁也看不见，这次写的访问宽度只算头上那截（同一块里、两次写之间没有调用和读）。
/// 判据只看基址、位移和访问宽度。
/// </summary>
public static class ShadowedStoreNarrowing
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: > 0 } store
                    && Address(store) is var (root, offset)
                    && LiveWidth(block.Statements, index, root, offset, store.AccessWidth) is { } live)
                {
                    statements = statements.SetItem(index, store with { AccessWidth = live });
                }
            }

            if (!ReferenceEquals(statements, block.Statements) && statements != block.Statements)
            {
                rewritten[block.Id] = block with { Statements = statements };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>往下走到盖住 [offset, offset + width) 尾部的那次写，给出头上没被盖住的字节数。先碰到调用或读就没有答案。</summary>
    private static int? LiveWidth(ImmutableArray<SemanticStatement> statements, int index, SemanticExpression root, long offset, int width)
    {
        for (var next = index + 1; next < statements.Length; next++)
        {
            var statement = statements[next];
            if (statement is SemanticStatement.Throw or SemanticStatement.MemoryFence
                || SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).Any(ReadsOrCalls))
            {
                return null;
            }

            // 中间若改写了 root 所依赖的任何局部（如 `x0 = x0 + 8`），后续写目标已不再是同一个地址！
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local written }
                && SemanticExpressionWalk.All(root).Any(n => n is SemanticExpression.Local l && l.Id == written.Id))
            {
                return null;
            }

            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", AccessWidth: > 0 } later
                && Address(later) is var (laterRoot, laterOffset)
                && SemanticDefinitions.StructurallyEqual(laterRoot, root)
                && laterOffset > offset
                && laterOffset < offset + width
                && laterOffset + later.AccessWidth >= offset + width)
            {
                return (int)(laterOffset - offset);
            }
        }

        return null;
    }

    private static bool ReadsOrCalls(SemanticExpression expression) =>
        expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
            or SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Unknown
            or SemanticExpression.Dereference or SemanticExpression.AddressOf
            or SemanticExpression.Unary { Operator: "++" or "--" or "post++" or "post--" }
            or SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or ['l', 'o', 'a', 'd', '.', ..] };

    private static (SemanticExpression Root, long Offset)? Address(SemanticStatement.StoreIntrinsic store)
    {
        if (UnreadValueLocalStores.Destination(store) is not { } root)
        {
            return null;
        }

        return ReferenceEquals(store.Arguments[^1], root)
            ? (root, 0)
            : SemanticConstants.TryInt64(store.Arguments[^1], out var offset) ? (root, offset) : null;
    }
}
