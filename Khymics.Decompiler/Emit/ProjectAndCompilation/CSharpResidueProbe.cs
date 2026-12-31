using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Structuring;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Khymics.Decompiler.Emit;

/// <summary>
/// 一条运行时指令到了发射端会不会写成 <c>Il2CppIntrinsics.Invoke</c>。
/// 发射器认得的写法（typeof、Math 调用、select、捕获的异常……）不算残留；
/// 判定直接借发射器试发一次最外层，不维护另一份名单。
/// </summary>
internal sealed class CSharpResidueProbe
{
    private static readonly HashSet<string> IntrinsicMethodNames = new(StringComparer.Ordinal)
    {
        "Unknown",
        "CallUnknown",
        "Binary",
        "Unary",
        "FromPointer",
        "ToPointer",
        "Invoke",
        "InvokeVoid"
    };

    private readonly CSharpExpressionEmitter _emitter;

    public CSharpResidueProbe(SemanticMethod method)
    {
        var names = new CSharpSymbolNames(
            method.Parameters,
            allowThis: !method.IsStatic,
            new StructuredStatement.Block([], EvidenceSet.Empty));
        _emitter = new CSharpExpressionEmitter(names, declaringType: method.Method.DeclaringType, ownerMethod: method.Method.Name)
        {
            IsProbe = true
        };
    }

    public bool IsResidue(SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        try
        {
            var emitted = _emitter.Emit(intrinsic);
            while (true)
            {
                if (emitted is ParenthesizedExpressionSyntax paren)
                {
                    emitted = paren.Expression;
                }
                else if (emitted is CastExpressionSyntax cast)
                {
                    emitted = cast.Expression;
                }
                else
                {
                    break;
                }
            }

            return emitted is InvocationExpressionSyntax
            {
                Expression: MemberAccessExpressionSyntax
                {
                    Expression: IdentifierNameSyntax { Identifier.ValueText: "Il2CppIntrinsics" },
                    Name: var name
                }
            } && IntrinsicMethodNames.Contains(name.Identifier.ValueText);
        }
        catch (NotSupportedException)
        {
            return true;
        }
        catch (InvalidOperationException)
        {
            return true;
        }
    }

    /// <summary>
    /// 结构化结果里会写成 <c>Il2CppIntrinsics.Invoke</c> / <c>InvokeVoid</c> 的运行时指令个数：表达式里的残留，加上整条的 store 语句。
    /// 语句发射器按语句写的几种不算：<c>yield return x</c> / <c>yield break</c>（x 里面的照算），
    /// <c>x = Uninitialized()</c>（不带初值的声明），见 <see cref="CSharpStatementEmitter"/>。
    /// </summary>
    public int Count(StructuredStatement statement)
    {
        var statementForms = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        var stores = 0;
        foreach (var leaf in SemanticLeaves(statement))
        {
            switch (leaf)
            {
                case SemanticStatement.StoreIntrinsic:
                    stores++;
                    break;
                case SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: "yield.return" or "yield.break" } yielded }:
                    statementForms.Add(yielded);
                    break;
                case SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Name: "yield.return" or "yield.break" } yielded }:
                    statementForms.Add(yielded);
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" } declared }:
                    statementForms.Add(declared);
                    break;
            }
        }

        return stores + StructuredExpressionWalk.All(statement).Count(item =>
            item is SemanticExpression.RuntimeIntrinsic intrinsic
            && !statementForms.Contains(intrinsic)
            && IsResidue(intrinsic));
    }

    private static IEnumerable<SemanticStatement> SemanticLeaves(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic { Statement: var inner } => [inner],
            StructuredStatement.Block block => block.Statements.SelectMany(SemanticLeaves),
            StructuredStatement.If conditional => SemanticLeaves(conditional.Then)
                .Concat(conditional.Else is { } otherwise ? SemanticLeaves(otherwise) : []),
            StructuredStatement.While loop => SemanticLeaves(loop.Body),
            StructuredStatement.DoWhile loop => SemanticLeaves(loop.Body),
            StructuredStatement.For loop => SemanticLeaves(loop.Body).Prepend(loop.Initializer).Append(loop.Iterator),
            StructuredStatement.ForEach loop => SemanticLeaves(loop.Body),
            StructuredStatement.Using resource => SemanticLeaves(resource.Body),
            StructuredStatement.Switch selection => selection.Cases.SelectMany(item => SemanticLeaves(item.Body))
                .Concat(SemanticLeaves(selection.Default)),
            StructuredStatement.Try guarded =>
                SemanticLeaves(guarded.Body)
                    .Concat(guarded.AllCatches().SelectMany(c => SemanticLeaves(c.Body)))
                    .Concat(guarded.EffectiveFinally is { } fin ? SemanticLeaves(fin) : []),
            _ => []
        };
}
