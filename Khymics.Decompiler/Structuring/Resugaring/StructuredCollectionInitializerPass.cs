using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把 <c>x = new T(…); x.Add(a); x.Add(b, c); …</c> 收成集合初始化器 <c>x = new T(…) { a, { b, c }, … }</c>。
///
/// C# 的集合初始化器就是构造之后逐项调 Add（Roslyn 先放进临时量，全部加完才赋给目标），il2cpp 照这个顺序生成调用，与 Unity 版本无关
/// （NicknameGenerator.InitializeNameParts 的三个 <c>new List&lt;string&gt; { … }</c> 摊开是一千八百多句 Add）。判据：紧跟在构造之后、
/// 中间不夹别的语句；每句都是对这个刚建的对象调 Add、结果丢弃；实参不读这个对象（初始化器里还看不到它，读到的是赋值之前的旧值），
/// 也不含 lambda；至少两项（只一项时源码写成单独一句 Add 的不少，保持原样）。类型要能当 <c>System.Collections.IEnumerable</c> 用——
/// C# 只对这种类型认集合初始化器——按 metadata 查，查不到不收。
/// </summary>
public sealed partial class StructuredCollectionInitializerPass : IStructuredResugaringPass
{
    private static readonly TypeKey EnumerableInterface = new("mscorlib.dll", "System.Collections", "IEnumerable");

    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        body = FoldInlineListAdds(body, context);
        return context.FieldLookup is { } lookup ? RewriteBlock(body, lookup) : body;
    }

    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, IInstanceFieldLookup lookup)
    {
        var statements = block.Statements
            .Select(statement => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => RewriteBlock(child, lookup)))
            .ToList();
        var output = new List<StructuredStatement>(statements.Count);
        for (var index = 0; index < statements.Count; index++)
        {
            if (TryFold(statements, index, lookup, out var folded, out var last))
            {
                output.Add(folded);
                index = last;
                continue;
            }

            output.Add(statements[index]);
        }

        return output.Count == block.Statements.Length && output.Zip(block.Statements).All(pair => ReferenceEquals(pair.First, pair.Second))
            ? block
            : StructuredStatementFactory.Block(output);
    }

    private static bool TryFold(
        List<StructuredStatement> statements,
        int start,
        IInstanceFieldLookup lookup,
        out StructuredStatement folded,
        out int last)
    {
        folded = null!;
        last = start;
        if (statements[start] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local collection,
                    Value: SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference } created
                } construct
            } semantic
            || !created.Members.IsDefaultOrEmpty
            || !created.CollectionItems.IsDefaultOrEmpty)
        {
            return false;
        }

        var adds = new List<SemanticExpression.Call>();
        for (var cursor = start + 1; cursor < statements.Count; cursor++)
        {
            if (statements[cursor] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            Receiver: SemanticExpression.Local receiver,
                            Arguments.Length: > 0,
                            StructureReturn: null,
                            Dispatch: not (CallDispatch.Base or CallDispatch.LocalFunction or CallDispatch.Delegate)
                        } add
                    }
                }
                || receiver.Id != collection.Id
                || (add.Method is { } method ? method.Name : add.DisplayName) != "Add"
                || (add.Method?.Name.Contains('.') ?? false)
                || (!add.ParameterTypes.IsDefaultOrEmpty && add.ParameterTypes.Any(p => p is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.In }))
                || add.Arguments.Any(argument => SemanticExpressionWalk.All(argument).Any(node =>
                    node is SemanticExpression.Lambda
                        or SemanticExpression.AddressOf
                        or SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "address_of" or "addressof" }
                    || node is SemanticExpression.Local local && local.Id == collection.Id)))
            {
                break;
            }

            adds.Add(add);
        }

        if (adds.Count < 2 || lookup.IsAssignableTo(created.ObjectType, EnumerableInterface) is not true)
        {
            return false;
        }

        // 形参类型按实参一一对齐：构造的那几个在前，各项 Add 的依次接上；不知道的记 Unknown。
        var types = Aligned(created.ParameterTypes, created.Arguments.Length, created.Evidence)
            .Concat(adds.SelectMany(add => Aligned(add.ParameterTypes, add.Arguments.Length, add.Evidence)));
        var initialized = created with
        {
            Arguments = [.. created.Arguments, .. adds.SelectMany(add => add.Arguments)],
            ParameterTypes = [.. types],
            CollectionItems = [.. adds.Select(add => new CollectionInitializerItem(add.Method, add.Arguments.Length))]
        };
        folded = new StructuredStatement.Semantic(construct with { Value = initialized }, semantic.Evidence);
        last = start + adds.Count;
        return true;
    }

    private static IEnumerable<TypeConstraint> Aligned(ImmutableArray<TypeConstraint> types, int count, EvidenceSet evidence) =>
        Enumerable.Range(0, count).Select(index =>
            !types.IsDefault && index < types.Length ? types[index] : new TypeConstraint.Unknown(evidence));
}
