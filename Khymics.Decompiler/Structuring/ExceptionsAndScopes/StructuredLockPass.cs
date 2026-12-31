using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// <c>bool t = false; try { Monitor.Enter(o, ref t); … } finally { if (t) Monitor.Exit(o); }</c> 就是 C# 编译器给 <c>lock (o) { … }</c> 生成的写法（ECMA-334 §13.13，C# 4 起），逐句对应，写回 <c>lock</c>。
/// 标志 t 只能出现在这几处（寄存器分配可能让几个 lock 共用一个局部，一起算）；o 的初值没有副作用、除此之外没人读时代进 <c>lock (…)</c>。
/// </summary>
public sealed class StructuredLockPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var counts = StructuredExpressionWalk.CountLocals(body);
        var numbering = new StructuredLocalNumbering(body);
        var flags = new HashSet<int>();
        var changed = false;
        StructuredStatement.Block Visit(StructuredStatement.Block block)
        {
            var output = new List<StructuredStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is StructuredStatement.Try { IsFinally: true } guarded
                    && TryLock(guarded, output, counts, numbering, Visit, out var flag) is { } locked)
                {
                    flags.Add(flag);
                    output.Add(locked);
                    changed = true;
                    continue;
                }

                output.Add(StructuredRewrite.MapBlocks(statement, Visit));
            }

            return block with { Statements = [.. output] };
        }

        var result = Visit(body);
        if (!changed)
        {
            return body;
        }

        var after = StructuredExpressionWalk.CountLocals(result);
        return flags.Any(after.ContainsKey) ? body : result;
    }

    private static StructuredStatement? TryLock(
        StructuredStatement.Try guarded,
        List<StructuredStatement> before,
        Dictionary<int, int> counts,
        StructuredLocalNumbering numbering,
        Func<StructuredStatement.Block, StructuredStatement.Block> visit,
        out int flag)
    {
        flag = 0;
        if (guarded.Body.Statements.FirstOrDefault() is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call { Method: { Name: "Enter", DeclaringType: { Namespace: "System.Threading", Name: "Monitor" } }, Arguments: [var entered, SemanticExpression.Local taken] }
                }
            }
            || guarded.Handler.Statements is not [StructuredStatement.If
            {
                Else: null,
                Condition: SemanticExpression.Local tested,
                Then.Statements: [StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call { Method: { Name: "Exit", DeclaringType: { Namespace: "System.Threading", Name: "Monitor" } }, Arguments: [var exited] }
                    }
                }]
            }]
            || tested.Id != taken.Id
            || !StructuralEquality.Equal(entered, exited)
            || StructuredLocalWrites.Writes(guarded.Body, expr => StructuralEquality.Equal(expr, entered)))
        {
            return null;
        }

        // try 前面把标志清零的那句：之间不许有别的语句碰标志，也不许跨过标签或 goto。
        var cleared = -1;
        for (var index = before.Count - 1; index >= 0 && cleared < 0; index--)
        {
            if (before[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value }
                }
                && target.Id == taken.Id)
            {
                if (!(value is SemanticExpression.Constant { Value: false } || SemanticConstants.TryInt64(value, out var bits) && bits == 0))
                {
                    return null;
                }

                cleared = index;
            }
            else if (StructuredLabels.ContainsJumpOrLabel(before[index])
                || StructuredExpressionWalk.CountLocals(before[index]).ContainsKey(taken.Id))
            {
                return null;
            }
        }

        if (cleared < 0 || numbering.Allocate(taken.Id) is not { } id)
        {
            return null;
        }

        before.RemoveAt(cleared);
        var resource = entered;
        if (entered is SemanticExpression.Local holder
            && counts.GetValueOrDefault(holder.Id) == 3
            && Holder(before, holder.Id) is { } definition)
        {
            resource = definition.Value;
            before.RemoveAt(definition.Index);
        }

        flag = taken.Id;
        var body = visit(guarded.Body with { Statements = guarded.Body.Statements[1..] });
        var placeholder = new SemanticExpression.Local(id, null, resource.Type, guarded.Evidence);
        return new StructuredStatement.Using(placeholder, resource, body, guarded.Evidence, IsLock: true);
    }

    /// <summary>紧挨在前面的 <c>o = 没有副作用的读</c>：中间只隔着不覆写该读所依赖局部的常量赋值（清零、占位）。</summary>
    private static (int Index, SemanticExpression Value)? Holder(List<StructuredStatement> before, int id)
    {
        var overwritten = new HashSet<int>();
        for (var index = before.Count - 1; index >= 0; index--)
        {
            if (before[index] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } })
            {
                return null;
            }

            if (target.Id == id)
            {
                return IsPlainRead(value)
                    && !SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Local read && overwritten.Contains(read.Id))
                    ? (index, value)
                    : null;
            }

            if (value is not (SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default" }))
            {
                return null;
            }

            overwritten.Add(target.Id);
        }

        return null;
    }

    private static bool IsPlainRead(SemanticExpression value) =>
        value switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field field => field.Receiver is null || IsPlainRead(field.Receiver),
            _ => false
        };
}
