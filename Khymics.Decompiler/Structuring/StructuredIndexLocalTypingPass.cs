using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 只当数组下标用的局部按 int 定型。
///
/// il2cpp 的下标就是 C# 的 int：<c>SetAt((il2cpp_array_size_t)i, …)</c>，越界检查按 <c>(uint32_t)i</c> 比；算元素地址前把 32 位值
/// sxtw 成 64 位只是寻址。clang 把这次抬宽算一次、几处下标共用时，局部就被定成了 long
/// （TaskCenterManager.SetMaxTaskValue 的 <c>long num = (long)task; … tasks_type_value[1][num]</c>，源码 <c>int id = (int)task</c>；
/// RopeVisual 的 <c>long num7 = (long)(segments - 1)</c>）。
///
/// 判据：唯一的一次定义是 32 位以内的整数 / 枚举值的抬宽（或操作数都在 32 位以内的加减乘——clang 借 <c>nsw</c> 把
/// <c>sext(a + b)</c> 改写成 64 位加法），而每一处读都直接是下标。定义改成那颗 32 位的值（枚举写成到 int 的转换），局部改成 int。
/// 被 lambda 提到的局部不动。只看数据流与 il2cpp 的下标语义，不绑类型名、方法名或 Unity 版本。
/// </summary>
public sealed class StructuredIndexLocalTypingPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var counts = StructuredExpressionWalk.CountLocals(body);
        var indexed = new Dictionary<int, int>();
        var captured = new HashSet<int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            switch (node)
            {
                case SemanticExpression.ArrayElement element:
                    foreach (var index in element.Second is { } second ? new[] { element.Index, second } : new[] { element.Index })
                    {
                        if (index is SemanticExpression.Local local)
                        {
                            indexed[local.Id] = indexed.GetValueOrDefault(local.Id) + 1;
                        }
                    }

                    break;
                case SemanticExpression.Lambda lambda:
                    captured.UnionWith(SemanticExpressionWalk.Children(lambda)
                        .SelectMany(SemanticExpressionWalk.All)
                        .OfType<SemanticExpression.Local>()
                        .Select(local => local.Id));
                    break;
            }
        }

        var definitions = new Dictionary<int, List<SemanticStatement.Assign>>();
        CollectDefinitions(body, definitions);
        var narrowed = new Dictionary<int, SemanticExpression>();
        foreach (var (id, assigns) in definitions)
        {
            if (assigns is [{ Target: SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 64 } } } definition]
                && indexed.GetValueOrDefault(id) is > 0 and var reads
                && counts.GetValueOrDefault(id) == reads + 1
                && !captured.Contains(id)
                && Narrow(definition.Value) is { } value)
            {
                narrowed[id] = value;
            }
        }

        if (narrowed.Count == 0)
        {
            return body;
        }

        var defined = Define(body, narrowed);
        return StructuredExpressionMap.Map(defined, node =>
            node is SemanticExpression.Local local && narrowed.ContainsKey(local.Id)
                ? local with { Type = Int32(local.Type.Evidence) }
                : node);
    }

    private static TypeConstraint.Integer Int32(EvidenceSet evidence) => new(32, Signedness.Signed, evidence);

    /// <summary>抬宽之前那颗 32 位以内的值；枚举值写成到 int 的转换。认不出返回 null。</summary>
    private static SemanticExpression? Narrow(SemanticExpression value)
    {
        switch (value)
        {
            case SemanticExpression.Unary
            {
                Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" or "cast",
                Operand: var inner
            }:
                return inner.Type switch
                {
                    TypeConstraint.Integer { Width: <= 32 } => inner,
                    TypeConstraint.Enum { Underlying.Width: <= 32 } => new SemanticExpression.Unary("cast", inner, Int32(inner.Evidence), inner.Evidence),
                    _ => null
                };
            case SemanticExpression.Binary { Operator: "+" or "-" or "*", Type: TypeConstraint.Integer { Width: 64 } } binary
                when Operand(binary.Left) is { } left && Operand(binary.Right) is { } right:
                return binary with { Left = left, Right = right, Type = Int32(binary.Evidence) };
            default:
                return null;
        }
    }

    private static SemanticExpression? Operand(SemanticExpression operand) =>
        Narrow(operand) ?? operand switch
        {
            SemanticExpression.Constant constant
                when SemanticConstants.TryInt64(constant, out var number) && number is >= int.MinValue and <= int.MaxValue =>
                constant with { Value = (int)number, Type = Int32(constant.Evidence) },
            SemanticExpression.Constant => null,
            { Type: TypeConstraint.Integer { Width: <= 32 } } => operand,
            _ => null
        };

    private static void CollectDefinitions(StructuredStatement statement, Dictionary<int, List<SemanticStatement.Assign>> definitions)
    {
        void Add(SemanticStatement.Assign assign)
        {
            if (assign.Target is SemanticExpression.Local target)
            {
                if (!definitions.TryGetValue(target.Id, out var list))
                {
                    list = [];
                    definitions[target.Id] = list;
                }

                list.Add(assign);
            }
        }

        switch (statement)
        {
            case StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }:
                Add(assign);
                break;
            case StructuredStatement.For loop:
                Add(loop.Initializer);
                Add(loop.Iterator);
                CollectDefinitions(loop.Body, definitions);
                break;
            default:
                foreach (var child in Children(statement))
                {
                    CollectDefinitions(child, definitions);
                }

                break;
        }
    }

    private static IEnumerable<StructuredStatement> Children(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block => block.Statements,
            StructuredStatement.If conditional => conditional.Else is { } otherwise ? [conditional.Then, otherwise] : [conditional.Then],
            StructuredStatement.While loop => [loop.Body],
            StructuredStatement.DoWhile loop => [loop.Body],
            StructuredStatement.For loop => [loop.Body],
            StructuredStatement.ForEach loop => [loop.Body],
            StructuredStatement.Using scope => [scope.Body],
            StructuredStatement.Switch selection => [.. selection.Cases.Select(item => (StructuredStatement)item.Body), selection.Default],
            StructuredStatement.Try guarded => [guarded.Body, guarded.Handler],
            _ => []
        };

    /// <summary>把被改定型的局部那一次定义的值换成 32 位的那颗。</summary>
    private static StructuredStatement.Block Define(StructuredStatement.Block block, IReadOnlyDictionary<int, SemanticExpression> narrowed) =>
        StructuredStatementFactory.Block(block.Statements.Select(statement => Define(statement, narrowed)));

    private static StructuredStatement Define(StructuredStatement statement, IReadOnlyDictionary<int, SemanticExpression> narrowed) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } assign } semantic
                when narrowed.TryGetValue(target.Id, out var value) =>
                semantic with { Statement = assign with { Value = value } },
            StructuredStatement.Block block => Define(block, narrowed),
            StructuredStatement.If conditional => conditional with
            {
                Then = Define(conditional.Then, narrowed),
                Else = conditional.Else is { } otherwise ? Define(otherwise, narrowed) : null
            },
            StructuredStatement.While loop => loop with { Body = Define(loop.Body, narrowed) },
            StructuredStatement.DoWhile loop => loop with { Body = Define(loop.Body, narrowed) },
            StructuredStatement.For loop => loop with { Body = Define(loop.Body, narrowed) },
            StructuredStatement.ForEach loop => loop with { Body = Define(loop.Body, narrowed) },
            StructuredStatement.Using scope => scope with { Body = Define(scope.Body, narrowed) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Define(item.Body, narrowed) })],
                Default = Define(selection.Default, narrowed)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Define(guarded.Body, narrowed),
                Handler = Define(guarded.Handler, narrowed)
            },
            _ => statement
        };
}
