using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 刚清零的值类型局部上再写零的字段写：<c>NodePathfindingData data = default; data.f = 0f; data.hasParent = false; return data;</c>、
/// <c>Ray ray = default; ray.m_Direction = new Vector3(0f, 0f, 0f);</c>、<c>Log? log = default; log.value.type = LogType.Error; log.hasValue = false;</c>。
/// il2cpp 照 <c>.locals init</c> 清零的那次 memset 被折成逐字段写 0，又和一次 <c>default</c> 叠在一起。写进去的就是那处存储现有的值，
/// 删掉不改任何一次读到的值；留着不光多几句，写的是私有字段（<c>Ray.m_Direction</c>、<c>Nullable.hasValue</c>、
/// <c>Dictionary.Enumerator._version</c>）时还编不过（CS0122 / CS1061）。<see cref="StructuredDeadFieldStorePass"/> 只删之后读不到的写，
/// 这里的写之后有读（整颗 return），但它不改值。
/// <para>
/// 判据：同一块里 <c>v = default</c> 之后顺序往下看。写 v 里内嵌的字段（访问链上每一层都是值类型；引用类型的字段是另一个对象）、
/// 值按位是零（null、false、整数 0、+0.0、default、平凡构造器的全零实参）、且那处存储还没被写过别的值（与之前写过的访问链不重叠）的，删。
/// 写 v 内嵌字段的别的值记下访问链接着看（值里读 v 就停）；别的语句不提 v 就跳过，提到就停；碰到标签停（从别处跳进来时 v 不一定是零）。
/// v 被 lambda 捕获时不动（夹着的调用可能经闭包改它）。
/// </para>
/// <para>
/// 平凡构造器刚造出来的值同理：<c>t = new UniTask&lt;T&gt;(source, token); t.result = default;</c>。平凡构造器
/// （<see cref="ITrivialConstructorLookup"/>）只把形参原样写进各自的字段，别的字段是零（体里写的也只能是零）；形参写的那几个字段记成已经写过，
/// 其余字段上的零值写就是把零再写一遍。内联进来的构造体里那句 <c>this.result = default</c> 排在构造调用认回来之后时就是这个样子。
/// </para>
/// </summary>
public sealed class StructuredZeroedFieldStorePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var captured = CollectCapturedLocals(body);
        return RewriteBlock(body, captured, context.FieldLookup as ITrivialConstructorLookup);
    }

    private static HashSet<int> CollectCapturedLocals(StructuredStatement.Block body)
    {
        var outer = new HashSet<int>();
        var inner = new HashSet<int>();
        foreach (var statement in StructuredExpressionWalk.Semantics(body))
        {
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                Visit(root, insideLambda: false);
            }
        }

        outer.IntersectWith(inner);
        return outer;

        void Visit(SemanticExpression expression, bool insideLambda)
        {
            if (expression is SemanticExpression.Lambda lambda)
            {
                foreach (var node in SemanticExpressionWalk.All(lambda))
                {
                    if (node is SemanticExpression.Local local)
                    {
                        inner.Add(local.Id);
                    }
                }

                return;
            }

            if (expression is SemanticExpression.Local loc)
            {
                if (insideLambda)
                {
                    inner.Add(loc.Id);
                }
                else
                {
                    outer.Add(loc.Id);
                }
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                Visit(child, insideLambda);
            }
        }
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        HashSet<int> captured,
        ITrivialConstructorLookup? constructors)
    {
        var statements = block.Statements
            .Select(statement => StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) => RewriteBlock(child, captured, constructors)))
            .ToList();
        var dropped = new HashSet<int>();
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local zeroed,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                    }
                }
                && !captured.Contains(zeroed.Id))
            {
                Sweep(statements, index, zeroed.Id, dropped, constructors, []);
            }
            else if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } constructed,
                        Value: SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, CollectionItems.IsDefaultOrEmpty: true, Arguments.Length: > 0 } created
                    }
                }
                && !captured.Contains(constructed.Id)
                && constructors?.TrivialConstructorFields(created.ObjectType, created.Arguments.Length) is { } assigned)
            {
                Sweep(statements, index, constructed.Id, dropped, constructors, [.. assigned.Select(field => new List<string> { field.Name })]);
            }
        }

        if (dropped.Count == 0 && statements.Zip(block.Statements).All(pair => ReferenceEquals(pair.First, pair.Second)))
        {
            return block;
        }

        return StructuredStatementFactory.Block(statements.Where((_, index) => !dropped.Contains(index)));
    }

    /// <summary>从清零（或平凡构造）那句往下删零值写，直到 v 被别的方式提到或碰到标签。<paramref name="written"/>：那一句之后已经不是零的字段。</summary>
    private static void Sweep(
        List<StructuredStatement> statements,
        int start,
        int local,
        HashSet<int> dropped,
        ITrivialConstructorLookup? constructors,
        List<List<string>> written)
    {
        for (var index = start + 1; index < statements.Count; index++)
        {
            var labels = new List<string>();
            StructuredLabels.CollectLabels(statements[index], labels);
            if (labels.Count > 0)
            {
                return;
            }

            if (TryFieldWrite(statements[index], out var target, out var value)
                && Chain(target, local) is { } chain
                && !SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Local { Id: var id } && id == local))
            {
                if (WholeValueZeroing.IsZero(value, constructors) && !written.Any(other => Overlaps(other, chain)))
                {
                    dropped.Add(index);
                }
                else
                {
                    written.Add(chain);
                }

                continue;
            }

            if (StructuredExpressionWalk.CountLocals(statements[index]).ContainsKey(local))
            {
                return;
            }
        }
    }

    /// <summary>
    /// 统一提取字段写（含已折回成内联平凡 setter/getter 后备字段的属性赋值）：
    /// 仅当访问器已通过体核验绑定到明确的后备字段（<c>InlinedField</c>）时视同对该字段的直接写入。
    /// </summary>
    private static bool TryFieldWrite(StructuredStatement statement, out SemanticExpression target, out SemanticExpression value)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: false } fieldTarget, Value: var assigned }
            }:
                target = fieldTarget;
                value = assigned;
                return true;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Call
                    {
                        InlinedAccessor: InlinedAccessorKind.Getter,
                        InlinedField: { } getterField,
                        Receiver: { } getterReceiver
                    },
                    Value: var assigned
                } assign
            }:
                target = new SemanticExpression.Field(getterField, getterReceiver, false, assigned.Type, assign.Evidence);
                value = assigned;
                return true;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        InlinedAccessor: InlinedAccessorKind.Setter,
                        InlinedField: { } setterField,
                        Receiver: { } setterReceiver,
                        Arguments: [var setterValue]
                    } call
                }
            }:
                target = new SemanticExpression.Field(setterField, setterReceiver, false, setterValue.Type, call.Evidence);
                value = setterValue;
                return true;
            default:
                target = null!;
                value = null!;
                return false;
        }
    }

    /// <summary>
    /// v 里内嵌字段的访问链（从 v 往里的字段名）：每一层接收者都是值类型、最底下是 v 本身。v 本身（整颗写）、
    /// 静态字段（没有接收者）、经引用类型的字段返回 null；v 是引用类型（default 是 null）时也是 null。
    /// </summary>
    private static List<string>? Chain(SemanticExpression target, int local)
    {
        var chain = new List<string>();
        for (var current = target; ;)
        {
            string fieldName;
            SemanticExpression receiver;
            if (current is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } fieldRec } field)
            {
                fieldName = field.Key.Name;
                receiver = fieldRec;
            }
            else if (current is SemanticExpression.Call
                {
                    InlinedAccessor: InlinedAccessorKind.Getter,
                    InlinedField: { } backedField,
                    Receiver: { Type: TypeConstraint.ManagedValue } getterRec
                })
            {
                fieldName = backedField.Name;
                receiver = getterRec;
            }
            else
            {
                return null;
            }

            chain.Insert(0, fieldName);
            if (receiver is SemanticExpression.Local { Id: var id })
            {
                return id == local ? chain : null;
            }

            current = receiver;
        }
    }

    /// <summary>一条链是另一条的前缀：写的是同一处存储，或一处包含另一处。</summary>
    private static bool Overlaps(List<string> left, List<string> right) =>
        left.Zip(right).All(pair => pair.First == pair.Second);
}
