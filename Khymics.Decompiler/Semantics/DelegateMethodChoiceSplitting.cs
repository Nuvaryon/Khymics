using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record DelegateMethodChoiceSplittingResult(SemanticMethod Method, int Split);

/// <summary>
/// 方法在运行时才选定的委托构造：<c>new D(t, c ? M1 : M2)</c>。C# 没有方法指针值，源码只能是两颗委托之一
/// （<c>Func&lt;bool&gt; CheckEnd = destinationReached ? (() =&gt; …) : (() =&gt; …)</c>，clang 把两次构造合成一次、只选方法）。
/// 拆回 <c>c ? new D(t, M1) : new D(t, M2)</c>，闭包折叠才认得出每一颗是哪个闭包方法的 lambda
/// （colordots DotDef.MoveBack：两个闭包方法以前只能写成方法组，再往前连方法都认不出，见 <see cref="MetadataSlotDerefFolding"/>）。
/// 只在目标与条件都没有副作用（局部、形参、常量、它们上的字段与算术）时拆：拆完条件先于目标求值，次序不能有可见差别。
/// </summary>
public static class DelegateMethodChoiceSplitting
{
    public static DelegateMethodChoiceSplittingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var split = 0;
        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement => SemanticExpressionRewrite.Statement(
                statement,
                expression => Split(SeeChoice(expression, definitions), ref split)))]
        }).ToList();
        return split == 0
            ? new DelegateMethodChoiceSplittingResult(method, 0)
            : new DelegateMethodChoiceSplittingResult(AccessPathFolding.WithBlocks(method, blocks), split);
    }

    /// <summary>
    /// 选方法的 csel 常落在构造之前的一句（<c>x2 = c ? M1 : M2; new D(t, x2)</c>）。方法用法是常量，条件只读单定义的局部和形参时，两处读到的是同一个选择。
    /// </summary>
    private static SemanticExpression SeeChoice(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        expression is SemanticExpression.NewObject { Arguments: [var target, SemanticExpression.Local chosen] } created
        && definitions.TryGetValue(chosen.Id, out var value)
        && value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, _, _] }
        && SemanticExpressionWalk.All(condition).All(node => node is not (SemanticExpression.Field or SemanticExpression.Call)
            && (node is not SemanticExpression.Local read || definitions.ContainsKey(read.Id)))
            ? created with { Arguments = [target, value] }
            : expression;

    private static SemanticExpression Split(SemanticExpression expression, ref int split)
    {
        if (expression is not SemanticExpression.NewObject
            {
                Arguments: [var target, SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var first, var second] } choice]
            } created
            || !IsMethodUsage(first)
            || !IsMethodUsage(second)
            || !IsQuiet(target)
            || !IsQuiet(condition))
        {
            return expression;
        }

        split++;
        return choice with
        {
            Arguments = [condition, created with { Arguments = [target, first] }, created with { Arguments = [target, second] }],
            Type = created.Type
        };
    }

    /// <summary>方法用法槽里的值（MethodInfo*）：委托构造的方法实参。</summary>
    private static bool IsMethodUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { IsSlotAddress: false } usage
        && usage.Name.StartsWith("metadata.method:", StringComparison.Ordinal);

    private static bool IsQuiet(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Field field => field.Receiver is null || IsQuiet(field.Receiver),
            SemanticExpression.Unary unary => IsQuiet(unary.Operand),
            SemanticExpression.Binary { Operator: not ("/" or "%") } binary => IsQuiet(binary.Left) && IsQuiet(binary.Right),
            _ => false
        };
}
