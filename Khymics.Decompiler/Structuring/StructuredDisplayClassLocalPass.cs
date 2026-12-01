using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 语义层扫描时显示类实例还经 φ 拷贝流向共用的尾巴（LLVM 把几条臂相同的代码并了：<c>x22 = d_k; … load(x22, 16) …</c>），不敢展开。
/// 结构化把尾巴抄回各臂之后，每条臂只读自己的实例；这时实例只剩字段读写（lambda 已折回，体里同样只读写字段），它就是那几个被捕获的局部变量。
/// C# 的 lambda 按引用捕获，字段换成局部之后两边共享的还是同一份存储。分配在循环里时局部的声明落在循环体里（作用域归一化按出现算），每圈一份的语义不变。
/// 判据只看结构：实例的每次出现都是分配目标或字段接收者；还被当值用（方法组委托、传参、比较）的不动。
/// </summary>
public sealed class StructuredDisplayClassLocalPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var allocations = new Dictionary<int, int>();
        var definitions = new Dictionary<int, int>();
        Visit(body, statement =>
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                definitions[target.Id] = definitions.GetValueOrDefault(target.Id) + 1;
                if (value is SemanticExpression.NewObject created && DisplayClassLambdaFolding.IsDisplayClassName(created.ObjectType.Name))
                {
                    allocations[target.Id] = allocations.GetValueOrDefault(target.Id) + 1;
                }
            }
        });
        if (allocations.Count == 0)
        {
            return body;
        }

        // 每次出现都数：外层、lambda 的直线体、块图、结构化体（块图和结构化体各数一遍，读和接收者同样多算，不影响等式）。
        var occurrences = new Dictionary<int, int>();
        var receivers = new Dictionary<int, int>();
        var fields = new Dictionary<(int Owner, string Name), SemanticExpression.Field>();
        var lambdaWritten = new HashSet<(int Owner, string Name)>();
        StructuredExpressionMap.Map(body, expression =>
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
                    break;
                case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field:
                    receivers[owner.Id] = receivers.GetValueOrDefault(owner.Id) + 1;
                    fields.TryAdd((owner.Id, Key(field)), field);
                    break;
                case SemanticExpression.Lambda lambda:
                    NoteLambdaWrites(lambda, lambdaWritten);
                    break;
            }

            return expression;
        });
        var accepted = allocations.Keys
            .Where(id => definitions[id] == allocations[id]
                && occurrences.GetValueOrDefault(id) == receivers.GetValueOrDefault(id) + definitions[id])
            .ToHashSet();
        if (accepted.Count == 0)
        {
            return body;
        }

        var hostWrites = new Dictionary<(int Owner, string Name), List<SemanticExpression>>();
        var written = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        var writtenParameters = new HashSet<int>(
            context.Semantic.Parameters
                .Where(parameter => parameter.Type is TypeConstraint.ManagedByRef)
                .Select(parameter => parameter.Index));
        Visit(body, statement =>
        {
            foreach (var handedOut in DisplayClassLambdaFolding.ByRefArguments(statement))
            {
                switch (handedOut)
                {
                    case SemanticExpression.Parameter { Index: var index }:
                        writtenParameters.Add(index);
                        break;
                    case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field when accepted.Contains(owner.Id):
                        lambdaWritten.Add((owner.Id, Key(field)));
                        break;
                }
            }

            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Parameter parameter }:
                    writtenParameters.Add(parameter.Index);
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local owner } field, Value: var value } when accepted.Contains(owner.Id):
                    (hostWrites.TryGetValue((owner.Id, Key(field)), out var list) ? list : hostWrites[(owner.Id, Key(field))] = []).Add(value);
                    written.Add(field);
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Local owner, Value: SemanticExpression.NewObject { Members: { IsDefaultOrEmpty: false } members, Arguments: var values } } when accepted.Contains(owner.Id):
                    for (var index = 0; index < members.Length; index++)
                    {
                        var key = (owner.Id, CompilerGeneratedNames.Normalize(members[index].Name));
                        (hostWrites.TryGetValue(key, out var initialized) ? initialized : hostWrites[key] = []).Add(values[index]);
                    }

                    break;
            }
        });

        // 第一次出现是读的字段：分配时那份默认值还要留着。
        var readFirst = new HashSet<(int Owner, string Name)>();
        var seen = new HashSet<(int Owner, string Name)>();
        foreach (var expression in StructuredExpressionWalk.All(body))
        {
            if (expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field
                && accepted.Contains(owner.Id)
                && seen.Add((owner.Id, Key(field)))
                && !written.Contains(field)
                && !hostWrites.ContainsKey((owner.Id, Key(field))))
            {
                readFirst.Add((owner.Id, Key(field)));
            }
        }

        var numbering = new StructuredLocalNumbering(body);
        var replacements = new Dictionary<(int Owner, string Name), SemanticExpression>();
        foreach (var ((owner, name), field) in fields.Where(pair => accepted.Contains(pair.Key.Owner)))
        {
            // 只写过一次、值是没被改过的形参（<>4__this = this）：就是那个形参。
            if (!lambdaWritten.Contains((owner, name))
                && hostWrites.GetValueOrDefault((owner, name)) is [SemanticExpression.Parameter parameter]
                && !writtenParameters.Contains(parameter.Index))
            {
                replacements[(owner, name)] = parameter;
                continue;
            }

            if (numbering.Allocate(owner) is not { } id)
            {
                return body;
            }

            replacements[(owner, name)] = new SemanticExpression.Local(
                id,
                CompilerGeneratedNames.UserCaptureName(field.Key.Name) ?? name,
                field.Type,
                field.Evidence);
        }

        var rewritten = Block(body, accepted, replacements, readFirst);
        return StructuredExpressionMap.Map(rewritten, expression =>
            expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } field
            && accepted.Contains(owner.Id)
            && replacements.TryGetValue((owner.Id, Key(field)), out var replacement)
                ? replacement
                : expression);
    }

    private static string Key(SemanticExpression.Field field) => CompilerGeneratedNames.Normalize(field.Key.Name);

    private static void NoteLambdaWrites(SemanticExpression.Lambda lambda, HashSet<(int Owner, string Name)> written)
    {
        void Note(SemanticStatement statement)
        {
            // 写值类型字段的成员（d.v.x = 1）、按引用交出去都是写这个捕获变量。
            foreach (var target in DisplayClassLambdaFolding.ByRefArguments(statement).Concat(statement is SemanticStatement.Assign { Target: var assigned } ? [assigned] : []))
            {
                var current = target;
                while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
                {
                    if (receiver is SemanticExpression.Local owner)
                    {
                        written.Add((owner.Id, Key(field)));
                        break;
                    }

                    current = receiver;
                }
            }
        }

        foreach (var statement in lambda.BodyStatements)
        {
            Note(statement);
        }

        if (lambda.StructuredBody is { } structured)
        {
            Visit(structured, Note);
        }
    }

    private static void Visit(StructuredStatement.Block block, Action<SemanticStatement> visit)
    {
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    visit(semantic.Statement);
                    break;
                case StructuredStatement.For loop:
                    visit(loop.Initializer);
                    visit(loop.Iterator);
                    Visit(loop.Body, visit);
                    break;
                default:
                    StructuredRewrite.MapChildren(statement, JumpScope.Root(null), (child, _) =>
                    {
                        Visit(child, visit);
                        return child;
                    });
                    break;
            }
        }
    }

    /// <summary>分配换成各字段的初值；转发成形参的字段写删掉。</summary>
    private static StructuredStatement.Block Block(
        StructuredStatement.Block block,
        IReadOnlySet<int> accepted,
        IReadOnlyDictionary<(int Owner, string Name), SemanticExpression> replacements,
        IReadOnlySet<(int Owner, string Name)> readFirst)
    {
        var statements = new List<StructuredStatement>(block.Statements.Length);
        foreach (var original in block.Statements)
        {
            var statement = StructuredRewrite.MapChildren(original, JumpScope.Root(null), (child, _) => Block(child, accepted, replacements, readFirst));
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local owner, Value: SemanticExpression.NewObject created } assign } when accepted.Contains(owner.Id):
                    if (!created.Members.IsDefaultOrEmpty)
                    {
                        for (var index = 0; index < created.Members.Length; index++)
                        {
                            if (replacements.GetValueOrDefault((owner.Id, CompilerGeneratedNames.Normalize(created.Members[index].Name))) is SemanticExpression.Local local)
                            {
                                statements.Add(new StructuredStatement.Semantic(new SemanticStatement.Assign(local, created.Arguments[index], assign.Evidence), assign.Evidence));
                            }
                        }
                    }

                    foreach (var pair in readFirst.Where(pair => pair.Owner == owner.Id))
                    {
                        if (replacements.GetValueOrDefault(pair) is SemanticExpression.Local local)
                        {
                            statements.Add(new StructuredStatement.Semantic(new SemanticStatement.Assign(
                                local,
                                new SemanticExpression.RuntimeIntrinsic("Default", [], local.Type, assign.Evidence),
                                assign.Evidence), assign.Evidence));
                        }
                    }

                    break;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local owner } field } }
                    when accepted.Contains(owner.Id) && replacements.GetValueOrDefault((owner.Id, Key(field))) is SemanticExpression.Parameter:
                    break;
                default:
                    statements.Add(statement);
                    break;
            }
        }

        return block with { Statements = [.. statements] };
    }
}
