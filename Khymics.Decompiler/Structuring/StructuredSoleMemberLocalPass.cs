using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 值类型局部每次出现都是读写同一个字段（或者清零）：这颗值其实只是那个字段的值，类型是帧上那格、或者寄存器被按整颗结构体定的型。
/// <list type="bullet">
/// <item>一格栈先后装过枚举和 int（装箱前的临时量），拆网之后这一张写的是 <c>t.value__ = arr.Length</c>。C# 写不了枚举的 <c>value__</c>。</item>
/// <item>q0 按整颗 Rect 定了型，<c>fdiv s0, s0, s1</c> 只算第一条 lane：<c>Rect r = default; r.x = safeArea.x / w; new Vector2(r.xMin, …)</c>。</item>
/// </list>
/// 局部定成字段的类型，<c>t.f</c> 写成局部本身，清零写成字段类型的零。存储只有这一个字段被碰过，别的字段写没写都没人读，换掉看不出差别。
/// 整颗读（当实参、赋给别处、取地址）一处就不动。
/// </summary>
public sealed class StructuredSoleMemberLocalPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var members = new Dictionary<int, (FieldKey Field, TypeConstraint Type, int Count)>();
        var mixed = new HashSet<int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (Member(node) is var (local, field, type))
            {
                if (members.TryGetValue(local.Id, out var known))
                {
                    if (known.Field.Name != field.Name)
                    {
                        mixed.Add(local.Id);
                    }

                    members[local.Id] = known with { Count = known.Count + 1 };
                }
                else
                {
                    members[local.Id] = (field, type, 1);
                }
            }
        }

        foreach (var id in mixed)
        {
            members.Remove(id);
        }

        if (members.Count == 0)
        {
            return body;
        }

        var written = new HashSet<int>();
        var zeroed = new Dictionary<int, int>();
        StructuredExpressionMap.Map(body, node => node, statement =>
        {
            if (statement is SemanticStatement.Assign { Target: var target, Value: var value })
            {
                if (Member(target) is var (local, _, _) && members.ContainsKey(local.Id))
                {
                    written.Add(local.Id);
                }
                else if (target is SemanticExpression.Local whole && members.ContainsKey(whole.Id) && IsZero(value))
                {
                    zeroed[whole.Id] = zeroed.GetValueOrDefault(whole.Id) + 1;
                }
            }

            return statement;
        });
        var counts = StructuredExpressionWalk.CountLocals(body);
        var scalars = members.Keys
            .Where(id => written.Contains(id) && counts.GetValueOrDefault(id) == members[id].Count + zeroed.GetValueOrDefault(id))
            .ToHashSet();
        if (scalars.Count == 0)
        {
            return body;
        }

        SemanticExpression Node(SemanticExpression node) =>
            Member(node) is var (local, _, type) && scalars.Contains(local.Id) ? local with { Type = type } : node;

        return StructuredExpressionMap.Map(body, Node, statement =>
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local whole, Value: var value } zero && scalars.Contains(whole.Id) && IsZero(value))
            {
                var type = members[whole.Id].Type;
                return zero with
                {
                    Target = whole with { Type = type },
                    Value = type is TypeConstraint.Integer or TypeConstraint.Float
                        ? new SemanticExpression.Constant(0, type, value.Evidence)
                        : new SemanticExpression.RuntimeIntrinsic("Default", [], type, value.Evidence)
                };
            }

            return SemanticExpressionMap.Map(statement, Node);
        });
    }

    private static (SemanticExpression.Local Local, FieldKey Field, TypeConstraint Type)? Member(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Field { IsStatic: false, Key: var key, Type: var type, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local } => (local, key, type),
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } key, Type: var type, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local } => (local, key, type),
            _ => null
        };

    private static bool IsZero(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
        || value is SemanticExpression.Constant && SemanticConstants.TryInt64(value, out var bits) && bits == 0;
}
