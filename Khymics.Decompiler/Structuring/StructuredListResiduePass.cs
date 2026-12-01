using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// <see cref="StructuredInlineListAddPass"/> 对不上的内联 <c>List&lt;T&gt;</c> 留下的几句私有字段：这些字段从 List 外面写不到（CS1061），写它们的只能是内联进来的 BCL 方法。
/// <list type="bullet">
/// <item><c>AddWithResize</c> 是私有的、只由 Add 调用：调它的那条分支和写 <c>_size</c>、写元素的另一条分支就是一次 Add，不管中间的 n 经过几道局部
/// （<c>this.size = size + 1; n = this.size; … R._size = size + 2</c>）。慢路径上放在调用前的几句纯赋值（给实参备值）留着。</item>
/// <item><c>R._size = 0</c> 是 Clear。</item>
/// <item>写 <c>_version</c> 只影响枚举器的失效检查，自身没有别的效果：它前后的 Add / Remove / Clear 已经折回成调用，这一次写是抄到分支里或者合并进来的
/// （<c>_version += 2</c> 是 Clear 和紧跟着内联 Add 的 ++ 被合成了一句），调用本身会加。</item>
/// </list>
/// 判据是 BCL List 的实现，不绑游戏或方法名。
/// </summary>
public sealed class StructuredListResiduePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var touched = StructuredExpressionWalk.All(body).Any(node =>
            node is SemanticExpression.Field { Key.Name: "_version" or "_size", Key.DeclaringType: var owner } && CollectionAddFolding.IsList(owner)
            || node is SemanticExpression.Call { DisplayName: "AddWithResize" });
        return touched ? Block(body) : body;
    }

    private static StructuredStatement.Block Block(StructuredStatement.Block block)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            var rewritten = StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => Block(child));
            if (rewritten is StructuredStatement.If { Else: { } otherwise } conditional
                && (InlinedAdd(conditional.Then, otherwise) ?? InlinedAdd(otherwise, conditional.Then)) is { } add)
            {
                output.AddRange(add);
                changed = true;
                continue;
            }

            if (rewritten is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Field { Key.Name: var name, Key.DeclaringType: var owner, Receiver: { } receiver }, Value: var value } } plain
                && CollectionAddFolding.IsList(owner))
            {
                if (name == "_version")
                {
                    changed = true;
                    continue;
                }

                if (name == "_size" && SemanticConstants.TryInt64(value, out var size) && size == 0)
                {
                    output.Add(plain with { Statement = new SemanticStatement.Expression(Clear(owner, receiver, plain.Evidence), plain.Evidence) });
                    changed = true;
                    continue;
                }
            }

            changed |= !ReferenceEquals(rewritten, statement);
            output.Add(rewritten);
        }

        return changed ? block with { Statements = [.. output] } : block;
    }

    private static SemanticExpression.Call Clear(TypeKey list, SemanticExpression receiver, Evidence.EvidenceSet evidence) =>
        new(new MethodKey(list, "Clear"), "Clear", receiver, [], CallDispatch.Direct, new TypeConstraint.ManagedValue(new TypeKey(string.Empty, "System", "Void"), evidence), evidence, []);

    /// <summary>慢路径以 <c>R.AddWithResize(x)</c> 收尾，快路径写了 R 的 <c>_size</c> 和一个元素：换成慢路径的备值加 <c>R.Add(x)</c>。</summary>
    private static List<StructuredStatement>? InlinedAdd(StructuredStatement.Block slow, StructuredStatement.Block fast)
    {
        if (slow.Statements is not [.. var prefix, StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call { DisplayName: "AddWithResize", Receiver: { } receiver, Arguments: [var item] } resize } } last]
            || receiver.Type is not TypeConstraint.ManagedReference { Type: { } list }
            || !CollectionAddFolding.IsList(list)
            || !prefix.All(IsLocalWork)
            || !IsFastPath(fast))
        {
            return null;
        }

        return
        [
            .. prefix,
            last with { Statement = new SemanticStatement.Expression(CollectionAddFolding.AddCall(list, receiver, item, resize.Evidence), last.Evidence) }
        ];
    }

    /// <summary>一句写 <c>_size</c>，其余是写数组元素（整颗或逐字段）和只写局部的纯计算。</summary>
    private static bool IsFastPath(StructuredStatement.Block fast)
    {
        var size = false;
        var element = false;
        foreach (var statement in fast.Statements)
        {
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Field { Key.Name: "_size", Key.DeclaringType: var owner } } }
                && CollectionAddFolding.IsList(owner))
            {
                size = true;
                continue;
            }

            if (WrittenPath(statement) is { } written && IsElement(written))
            {
                element = true;
                continue;
            }

            if (!IsLocalWork(statement))
            {
                return false;
            }
        }

        return size && element;
    }

    /// <summary>这一句写的那条路径：赋值的目标，或折回成内联 setter 的字段写的接收者（二进制里就是一次字段写）。</summary>
    private static SemanticExpression? WrittenPath(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target } } => target,
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Setter, Receiver: { } receiver } } } => receiver,
            _ => null
        };

    private static bool IsElement(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.ArrayElement => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => IsElement(receiver),
            _ => false
        };

    /// <summary>只写局部（或局部上的值字段）、不调用的一句。</summary>
    private static bool IsLocalWork(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic { Statement: var semantic }
        && WrittenPath(statement) is { } target
        && IsLocalPath(target)
        && !SemanticExpressionWalk.All(semantic).Any(node => node is SemanticExpression.Call { InlinedAccessor: not (InlinedAccessorKind.Getter or InlinedAccessorKind.Setter) } or SemanticExpression.NewArray or SemanticExpression.Await);

    private static bool IsLocalPath(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => receiver.Type is TypeConstraint.ManagedValue && IsLocalPath(receiver),
            _ => false
        };
}
