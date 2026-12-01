using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 运行时 helper（isinst / castclass / box / unbox / object_new / array_new / class_init）的类型实参是写多次的局部，
/// 而在调用点上唯一到达的那次定义是类型令牌（<c>metadata.type:T</c>）：把令牌代进实参。
///
/// 寄存器在几处强转之间复用（每处之前各装一个类），各处的失败路径又汇进同一个抛 InvalidCastException 的块，块里还读这个寄存器
/// （<c>raise_invalid_cast(obj, klass)</c>）：几个版本被 φ 并成一个局部，按「全方法唯一定义」取不到类型，强转就整个折不成
/// （colordots DotDef.InitGameState 里六个委托字段的 <c>(Action&lt;…&gt;)Delegate.Combine(…)</c> 全成了 <c>call.unknown</c>）。
/// 类型令牌是纯值，在调用点抄一份不改语义；用的是到达定义，不看寄存器复用的形状。
/// </summary>
public static class HelperTypeOperandForwarding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assigned = new Dictionary<int, int>();
        // 尾合并的两臂各装一次同一个类（`x ? a.Length : 0` 装箱前两臂都是 typeof(Int32)）：到达定义不唯一，但每一次都是这个令牌。
        var sameToken = new Dictionary<int, SemanticExpression?>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var defined })
            {
                assigned[local.Id] = assigned.GetValueOrDefault(local.Id) + 1;
                sameToken[local.Id] = defined is SemanticExpression.RuntimeIntrinsic { Name: var name }
                    && name.StartsWith("metadata.type:", StringComparison.Ordinal)
                    && (!sameToken.TryGetValue(local.Id, out var seen) || seen is SemanticExpression.RuntimeIntrinsic { Name: var earlier } && earlier == name)
                        ? defined
                        : null;
            }
        }

        ReachingDefinitions? reaching = null;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        var changed = false;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var use = (block.Id, index);
                var statement = block.Statements[index];
                var rewritten = SemanticExpressionRewrite.Statement(statement, expression =>
                {
                    if (expression is not SemanticExpression.RuntimeIntrinsic
                        {
                            Operation: RuntimeOperation.IsInst or RuntimeOperation.CastClass or RuntimeOperation.Box or RuntimeOperation.Unbox
                                or RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew or RuntimeOperation.ClassInit
                        } call
                        || !call.Arguments.Any(Reused))
                    {
                        return expression;
                    }

                    var arguments = call.Arguments.Select(argument => Forward(argument, use)).ToImmutableArray();
                    return arguments.SequenceEqual(call.Arguments) ? expression : call with { Arguments = arguments };
                });
                changed |= !ReferenceEquals(rewritten, statement);
                statements.Add(rewritten);
            }

            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        return changed ? AccessPathFolding.WithBlocks(method, blocks) : method;

        bool Reused(SemanticExpression argument) =>
            argument is SemanticExpression.Local local && assigned.GetValueOrDefault(local.Id) >= 2;

        SemanticExpression Forward(SemanticExpression argument, (int Block, int Index) use)
        {
            if (!Reused(argument))
            {
                return argument;
            }

            var id = ((SemanticExpression.Local)argument).Id;
            if (sameToken.GetValueOrDefault(id) is { } token)
            {
                return token;
            }

            return (reaching ??= new ReachingDefinitions(method)).TryResolve(id, use, out var value)
                && value is SemanticExpression.RuntimeIntrinsic { Name: var name }
                && name.StartsWith("metadata.type:", StringComparison.Ordinal)
                    ? value
                    : argument;
        }
    }
}
