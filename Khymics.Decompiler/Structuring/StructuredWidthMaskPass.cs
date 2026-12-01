using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 结构化之后再剥一次整宽相与，并把 <c>t = c</c> 的纯拷贝代回使用点。
///
/// 语义层已经收过一遍，但内联 / 作用域提升之后还会长出
/// <c>x8 = 65535 &amp; chars</c>，发射层若按掩码的 i32 类型去套目标
/// <c>char</c>，就会写成 <c>char character = (char)chars</c>。
/// 必须先证明操作数是字符，不能把任意 <c>ushort &amp; 0xFFFF</c> 收成 char。
/// </summary>
public sealed class StructuredWidthMaskPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var definitions = SemanticDefinitions.Collect(context.Semantic);
        CollectAssigns(body, definitions);
        var characters = CharacterLocals(body, definitions);
        var peeled = RewriteBlock(body, definitions, characters);
        return PropagateCopies(peeled);
    }

    private static StructuredStatement.Block RewriteBlock(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> characters) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(statement => RewriteNested(statement, definitions, characters)));

    private static StructuredStatement RewriteNested(
        StructuredStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> characters) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, definitions, characters),
            StructuredStatement.If conditional => new StructuredStatement.If(
                Rewrite(conditional.Condition, definitions, characters),
                RewriteBlock(conditional.Then, definitions, characters),
                conditional.Else is { } otherwise
                    ? RewriteBlock(otherwise, definitions, characters)
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = Rewrite(loop.Condition, definitions, characters),
                Body = RewriteBlock(loop.Body, definitions, characters)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = Rewrite(loop.Condition, definitions, characters),
                Body = RewriteBlock(loop.Body, definitions, characters)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = Rewrite(loop.Initializer, definitions, characters),
                ExtraInitializers = loop.ExtraInitializers.IsDefault
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(e => Rewrite(e, definitions, characters))],
                Condition = Rewrite(loop.Condition, definitions, characters),
                Iterator = Rewrite(loop.Iterator, definitions, characters),
                ExtraIterators = loop.ExtraIterators.IsDefault
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(e => Rewrite(e, definitions, characters))],
                Body = RewriteBlock(loop.Body, definitions, characters)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Collection = Rewrite(loop.Collection, definitions, characters),
                Body = RewriteBlock(loop.Body, definitions, characters)
            },
            StructuredStatement.Using scoped => scoped with
            {
                Initializer = Rewrite(scoped.Initializer, definitions, characters),
                Body = RewriteBlock(scoped.Body, definitions, characters)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = Rewrite(selection.Selector, definitions, characters),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = [.. item.Matches.Select(match =>
                            Rewrite(match, definitions, characters))],
                        Body = RewriteBlock(item.Body, definitions, characters)
                    })
                    .ToImmutableArray(),
                Default = RewriteBlock(selection.Default, definitions, characters)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, definitions, characters),
                Handler = RewriteBlock(guarded.Handler, definitions, characters),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with
                    {
                        Filter = c.Filter is { } f ? Rewrite(f, definitions, characters) : null,
                        Body = RewriteBlock(c.Body, definitions, characters)
                    })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, definitions, characters) : null
            },
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = Rewrite(semantic.Statement, definitions, characters)
            },
            _ => statement
        };

    private static SemanticStatement.Assign Rewrite(
        SemanticStatement.Assign assign,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> characters) =>
        assign with { Value = Rewrite(assign.Value, definitions, characters) };

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> characters) =>
        statement switch
        {
            SemanticStatement.Assign assign => Rewrite(assign, definitions, characters),
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, characters)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, definitions, characters) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, definitions, characters)
            },
            _ => statement
        };

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> characters)
    {
        var rewritten = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, characters),
                Right = Rewrite(binary.Right, definitions, characters)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, definitions, characters)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, characters)
                    : null,
                Arguments = [.. call.Arguments.Select(argument =>
                    Rewrite(argument, definitions, characters))]
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, characters)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, characters),
                Index = Rewrite(element.Index, definitions, characters),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, characters) : null
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = [.. intrinsic.Arguments.Select(argument =>
                    Rewrite(argument, definitions, characters))]
            },
            _ => expression
        };

        return IntegerWidthMasks.TryPeel(
                rewritten,
                operand => IntegerWidthMasks.IsCharacterLike(operand, definitions, characters))
            ?? rewritten;
    }

    private static void CollectAssigns(
        StructuredStatement statement,
        Dictionary<int, SemanticExpression> definitions)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var nested in block.Statements)
                {
                    CollectAssigns(nested, definitions);
                }

                break;
            case StructuredStatement.If conditional:
                CollectAssigns(conditional.Then, definitions);
                if (conditional.Else is { } otherwise)
                {
                    CollectAssigns(otherwise, definitions);
                }

                break;
            case StructuredStatement.While loop:
                CollectAssigns(loop.Body, definitions);
                break;
            case StructuredStatement.DoWhile loop:
                CollectAssigns(loop.Body, definitions);
                break;
            case StructuredStatement.For loop:
                NoteAssign(loop.Initializer, definitions);
                CollectAssigns(loop.Body, definitions);
                NoteAssign(loop.Iterator, definitions);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectAssigns(item.Body, definitions);
                }

                CollectAssigns(selection.Default, definitions);
                break;
            case StructuredStatement.Try guarded:
                CollectAssigns(guarded.Body, definitions);
                CollectAssigns(guarded.Handler, definitions);
                break;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            }:
                NoteAssign(assign, definitions);
                break;
        }
    }

    private static void NoteAssign(
        SemanticStatement.Assign assign,
        Dictionary<int, SemanticExpression> definitions)
    {
        if (assign.Target is SemanticExpression.Local local
            && !definitions.ContainsKey(local.Id))
        {
            definitions[local.Id] = assign.Value;
        }
    }

    private static HashSet<int> CharacterLocals(
        StructuredStatement body,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        CollectCharacterAssigns(body, assigns);
        var characters = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var (id, values) in assigns)
            {
                if (!characters.Add(id))
                {
                    continue;
                }

                if (!values.All(value =>
                        IntegerWidthMasks.IsCharacterLike(value, definitions, characters)))
                {
                    characters.Remove(id);
                    continue;
                }

                changed = true;
            }
        }

        return characters;
    }

    private static void CollectCharacterAssigns(
        StructuredStatement statement,
        Dictionary<int, List<SemanticExpression>> assigns)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var nested in block.Statements)
                {
                    CollectCharacterAssigns(nested, assigns);
                }

                break;
            case StructuredStatement.If conditional:
                CollectCharacterAssigns(conditional.Then, assigns);
                if (conditional.Else is { } otherwise)
                {
                    CollectCharacterAssigns(otherwise, assigns);
                }

                break;
            case StructuredStatement.While loop:
                CollectCharacterAssigns(loop.Body, assigns);
                break;
            case StructuredStatement.DoWhile loop:
                CollectCharacterAssigns(loop.Body, assigns);
                break;
            case StructuredStatement.For loop:
                NoteCharacterAssign(loop.Initializer, assigns);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        NoteCharacterAssign(extra, assigns);
                    }
                }

                CollectCharacterAssigns(loop.Body, assigns);
                NoteCharacterAssign(loop.Iterator, assigns);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        NoteCharacterAssign(extra, assigns);
                    }
                }

                break;
            case StructuredStatement.ForEach loop:
                CollectCharacterAssigns(loop.Body, assigns);
                break;
            case StructuredStatement.Using scoped:
                CollectCharacterAssigns(scoped.Body, assigns);
                break;
            case StructuredStatement.Switch selection:
                foreach (var item in selection.Cases)
                {
                    CollectCharacterAssigns(item.Body, assigns);
                }

                CollectCharacterAssigns(selection.Default, assigns);
                break;
            case StructuredStatement.Try guarded:
                CollectCharacterAssigns(guarded.Body, assigns);
                CollectCharacterAssigns(guarded.Handler, assigns);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        CollectCharacterAssigns(clause.Body, assigns);
                    }
                }

                if (guarded.Finally is { } fin)
                {
                    CollectCharacterAssigns(fin, assigns);
                }

                break;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            }:
                NoteCharacterAssign(assign, assigns);
                break;
        }
    }

    private static void NoteCharacterAssign(
        SemanticStatement.Assign assign,
        Dictionary<int, List<SemanticExpression>> assigns)
    {
        if (assign.Target is not SemanticExpression.Local local)
        {
            return;
        }

        if (!assigns.TryGetValue(local.Id, out var values))
        {
            values = [];
            assigns[local.Id] = values;
        }

        values.Add(assign.Value);
    }

    private static StructuredStatement.Block PropagateCopies(StructuredStatement.Block body)
    {
        var gotos = new Dictionary<string, int>(StringComparer.Ordinal);
        StructuredLabels.CountGotos(body, gotos);
        var captured = StructuredLiveness.CollectCaptured(body);
        var rewritten = PropagateBlock(body, gotos, captured);
        return DropUnusedCopies(rewritten, captured);
    }

    private static StructuredStatement.Block PropagateBlock(
        StructuredStatement.Block block,
        IReadOnlyDictionary<string, int> gotos,
        IReadOnlySet<int> captured)
    {
        var statements = StructuredBlocks.Flatten(
                StructuredStatementFactory.Block(
                    block.Statements.Select(statement => PropagateNested(statement, gotos, captured))))
            .Statements
            .ToList();
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.Local source
                    }
                }
                || target.Id == source.Id
                || captured.Contains(target.Id)
                || captured.Contains(source.Id)
                || !CompatibleCopyType(target.Type, source.Type))
            {
                continue;
            }

            // 字段写、ref/out 实参也改写局部：值类型局部被部分改写或交给调用之后，t 不再等于 s。
            var end = index + 1;
            while (end < statements.Count
                && !StructuredLocalWrites.Writes(statements[end], target.Id)
                && !StructuredLocalWrites.Writes(statements[end], source.Id))
            {
                end++;
            }

            if (gotos.Count > 0)
            {
                end = WithoutForeignLabels(statements, index + 1, end, gotos);
            }
            for (var use = index + 1; use < end; use++)
            {
                statements[use] = ReplaceLocal(statements[use], target.Id, source);
            }
        }

        return StructuredStatementFactory.Block(statements);
    }

    private static bool CompatibleCopyType(TypeConstraint target, TypeConstraint source) =>
        target is TypeConstraint.Unknown
        || source is TypeConstraint.Unknown
        || TypeConstraintShape.Same(target, source);

    /// <summary>
    /// 拷贝 <c>t = s</c> 之后 [start, end) 这段里 t、s 都没被改写。段里的标签若有段外的 goto 进来，
    /// 那条路没走过这次拷贝，传播只能停在那个标签之前；段收窄之后，原先算作段内、实则落在被切掉部分
    /// 的 goto 也成了段外，再查一遍直到不动。goto 全在段内的标签，进来的路径上 t 仍等于 s。
    /// </summary>
    private static int WithoutForeignLabels(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        int end,
        IReadOnlyDictionary<string, int> gotos)
    {
        while (true)
        {
            var inside = new Dictionary<string, int>(StringComparer.Ordinal);
            for (var index = start; index < end; index++)
            {
                StructuredLabels.CountGotos(statements[index], inside);
            }

            var narrowed = end;
            for (var index = start; index < end; index++)
            {
                var labels = new List<string>();
                StructuredLabels.CollectLabels(statements[index], labels);
                if (labels.Exists(label => inside.GetValueOrDefault(label) != gotos.GetValueOrDefault(label)))
                {
                    narrowed = index;
                    break;
                }
            }

            if (narrowed == end)
            {
                return end;
            }

            end = narrowed;
        }
    }

    private static StructuredStatement PropagateNested(
        StructuredStatement statement,
        IReadOnlyDictionary<string, int> gotos,
        IReadOnlySet<int> captured) =>
        statement switch
        {
            StructuredStatement.Block nested => PropagateBlock(nested, gotos, captured),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                PropagateBlock(conditional.Then, gotos, captured),
                conditional.Else is { } otherwise ? PropagateBlock(otherwise, gotos, captured) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = PropagateBlock(loop.Body, gotos, captured) },
            StructuredStatement.DoWhile loop => loop with { Body = PropagateBlock(loop.Body, gotos, captured) },
            StructuredStatement.For loop => loop with { Body = PropagateBlock(loop.Body, gotos, captured) },
            StructuredStatement.ForEach loop => loop with { Body = PropagateBlock(loop.Body, gotos, captured) },
            StructuredStatement.Using scoped => scoped with { Body = PropagateBlock(scoped.Body, gotos, captured) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = PropagateBlock(item.Body, gotos, captured) })
                    .ToImmutableArray(),
                Default = PropagateBlock(selection.Default, gotos, captured)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = PropagateBlock(guarded.Body, gotos, captured),
                Handler = PropagateBlock(guarded.Handler, gotos, captured),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = PropagateBlock(c.Body, gotos, captured) })],
                Finally = guarded.Finally is { } fin ? PropagateBlock(fin, gotos, captured) : null
            },
            _ => statement
        };

    private static StructuredStatement.Block DropUnusedCopies(StructuredStatement.Block body, IReadOnlySet<int> captured)
    {
        var uses = new Dictionary<int, int>();
        CountReads(body, uses);
        return DropUnusedCopies(body, uses, captured);
    }

    private static StructuredStatement.Block DropUnusedCopies(
        StructuredStatement.Block block,
        IReadOnlyDictionary<int, int> uses,
        IReadOnlySet<int> captured) =>
        StructuredStatementFactory.Block(
            block.Statements
                .Select(statement => DropUnusedNested(statement, uses, captured))
                .Where(statement => !IsUnusedCopy(statement, uses, captured)));

    private static StructuredStatement DropUnusedNested(
        StructuredStatement statement,
        IReadOnlyDictionary<int, int> uses,
        IReadOnlySet<int> captured) =>
        statement switch
        {
            StructuredStatement.Block nested => DropUnusedCopies(nested, uses, captured),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                DropUnusedCopies(conditional.Then, uses, captured),
                conditional.Else is { } otherwise ? DropUnusedCopies(otherwise, uses, captured) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with { Body = DropUnusedCopies(loop.Body, uses, captured) },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = DropUnusedCopies(loop.Body, uses, captured)
            },
            StructuredStatement.For loop => loop with { Body = DropUnusedCopies(loop.Body, uses, captured) },
            StructuredStatement.ForEach loop => loop with { Body = DropUnusedCopies(loop.Body, uses, captured) },
            StructuredStatement.Using scoped => scoped with { Body = DropUnusedCopies(scoped.Body, uses, captured) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = DropUnusedCopies(item.Body, uses, captured) })
                    .ToImmutableArray(),
                Default = DropUnusedCopies(selection.Default, uses, captured)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = DropUnusedCopies(guarded.Body, uses, captured),
                Handler = DropUnusedCopies(guarded.Handler, uses, captured),
                Catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = DropUnusedCopies(c.Body, uses, captured) })],
                Finally = guarded.Finally is { } fin ? DropUnusedCopies(fin, uses, captured) : null
            },
            _ => statement
        };

    private static bool IsUnusedCopy(
        StructuredStatement statement,
        IReadOnlyDictionary<int, int> uses,
        IReadOnlySet<int> captured) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local target,
                Value: SemanticExpression.Local source
            }
        }
        && target.Id != source.Id
        && !captured.Contains(target.Id)
        && uses.GetValueOrDefault(target.Id) == 0;

    private static void CountReads(StructuredStatement statement, Dictionary<int, int> uses)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                foreach (var nested in block.Statements)
                {
                    CountReads(nested, uses);
                }

                break;
            case StructuredStatement.If conditional:
                CountReads(conditional.Condition, uses);
                CountReads(conditional.Then, uses);
                if (conditional.Else is { } otherwise)
                {
                    CountReads(otherwise, uses);
                }

                break;
            case StructuredStatement.While loop:
                CountReads(loop.Condition, uses);
                CountReads(loop.Body, uses);
                break;
            case StructuredStatement.DoWhile loop:
                CountReads(loop.Condition, uses);
                CountReads(loop.Body, uses);
                break;
            case StructuredStatement.For loop:
                CountReads(loop.Initializer.Value, uses);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        CountReads(extra, uses);
                    }
                }

                CountReads(loop.Condition, uses);
                CountReads(loop.Iterator.Value, uses);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        CountReads(extra, uses);
                    }
                }

                CountReads(loop.Body, uses);
                break;
            case StructuredStatement.Switch selection:
                CountReads(selection.Selector, uses);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        CountReads(match, uses);
                    }

                    CountReads(item.Body, uses);
                }

                CountReads(selection.Default, uses);
                break;
            case StructuredStatement.Semantic semantic:
                CountReads(semantic.Statement, uses);
                break;
            case StructuredStatement.Try guarded:
                CountReads(guarded.Body, uses);
                CountReads(guarded.Handler, uses);
                if (!guarded.Catches.IsDefaultOrEmpty)
                {
                    foreach (var clause in guarded.Catches)
                    {
                        if (clause.Filter is { } filter)
                        {
                            CountReads(filter, uses);
                        }

                        CountReads(clause.Body, uses);
                    }
                }

                if (guarded.Finally is { } fin)
                {
                    CountReads(fin, uses);
                }

                break;
            case StructuredStatement.ForEach loop:
                CountReads(loop.Collection, uses);
                CountReads(loop.Body, uses);
                break;
            case StructuredStatement.Using scoped:
                CountReads(scoped.Initializer, uses);
                CountReads(scoped.Body, uses);
                break;
        }
    }

    /// <summary>
    /// 赋值之外的语句（存储、条件跳转……）里出现的局部都是读。g3 I2.Loc.HindiFixer.Fix 的 <c>arr[i + 1] = (char)0</c>：
    /// 一条路上地址是游标的拷贝 <c>x10 = x24</c>，唯一的用处是 <c>store.unknown(0, x10)</c>，以前不算读，拷贝被当成没人用删掉，
    /// x10 只剩定值补的 <c>char[] array3 = null</c>，写进了 null（<b>错码</b>）。
    /// </summary>
    private static void CountReads(SemanticStatement statement, Dictionary<int, int> uses)
    {
        if (statement is not SemanticStatement.Assign assign)
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local local)
                {
                    uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
                }
            }

            return;
        }

        CountReads(assign.Value, uses);
        if (assign.Target is not SemanticExpression.Local)
        {
            CountReads(assign.Target, uses);
        }
    }

    private static void CountReads(SemanticExpression expression, Dictionary<int, int> uses)
    {
        if (expression is SemanticExpression.Local local)
        {
            uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
        }

        foreach (var child in SemanticExpressionWalk.All(expression).Skip(1))
        {
            if (child is SemanticExpression.Local nested)
            {
                uses[nested.Id] = uses.GetValueOrDefault(nested.Id) + 1;
            }
        }
    }

    private static bool AssignsLocal(StructuredStatement statement, int id) =>
        statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                }
            } => local.Id == id,
            StructuredStatement.Block block =>
                block.Statements.Any(nested => AssignsLocal(nested, id)),
            StructuredStatement.If conditional =>
                AssignsLocal(conditional.Then, id)
                || conditional.Else is { } otherwise && AssignsLocal(otherwise, id),
            StructuredStatement.While loop => AssignsLocal(loop.Body, id),
            StructuredStatement.DoWhile loop => AssignsLocal(loop.Body, id),
            StructuredStatement.For loop =>
                (loop.Initializer.Target is SemanticExpression.Local init && init.Id == id)
                || (loop.Iterator.Target is SemanticExpression.Local step && step.Id == id)
                || AssignsLocal(loop.Body, id),
            StructuredStatement.Switch selection =>
                selection.Cases.Any(item => AssignsLocal(item.Body, id))
                || AssignsLocal(selection.Default, id),
            StructuredStatement.Try guarded =>
                AssignsLocal(guarded.Body, id) || AssignsLocal(guarded.Handler, id),
            _ => false
        };

    private static StructuredStatement ReplaceLocal(
        StructuredStatement statement,
        int id,
        SemanticExpression.Local source) =>
        statement switch
        {
            StructuredStatement.Block block => StructuredStatementFactory.Block(
                block.Statements.Select(nested => ReplaceLocal(nested, id, source))),
            StructuredStatement.If conditional => new StructuredStatement.If(
                ReplaceLocal(conditional.Condition, id, source),
                (StructuredStatement.Block)ReplaceLocal(conditional.Then, id, source),
                conditional.Else is { } otherwise
                    ? (StructuredStatement.Block)ReplaceLocal(otherwise, id, source)
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = ReplaceLocal(loop.Condition, id, source),
                Body = (StructuredStatement.Block)ReplaceLocal(loop.Body, id, source)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = ReplaceLocal(loop.Condition, id, source),
                Body = (StructuredStatement.Block)ReplaceLocal(loop.Body, id, source)
            },
            StructuredStatement.For loop => loop with
            {
                Condition = ReplaceLocal(loop.Condition, id, source),
                Body = (StructuredStatement.Block)ReplaceLocal(loop.Body, id, source)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = ReplaceLocal(selection.Selector, id, source),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Body = (StructuredStatement.Block)ReplaceLocal(item.Body, id, source)
                    })
                    .ToImmutableArray(),
                Default = (StructuredStatement.Block)ReplaceLocal(selection.Default, id, source)
            },
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = ReplaceLocal(semantic.Statement, id, source)
            },
            _ => statement
        };

    private static SemanticStatement ReplaceLocal(
        SemanticStatement statement,
        int id,
        SemanticExpression.Local source) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = ReplaceLocal(assign.Value, id, source)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = ReplaceLocal(expression.Value, id, source)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = ReplaceLocal(value, id, source) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = ReplaceLocal(thrown.Value, id, source)
            },
            _ => statement
        };

    private static SemanticExpression ReplaceLocal(
        SemanticExpression expression,
        int id,
        SemanticExpression.Local source)
    {
        if (expression is SemanticExpression.Local local && local.Id == id)
        {
            return source;
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = ReplaceLocal(binary.Left, id, source),
                Right = ReplaceLocal(binary.Right, id, source)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = ReplaceLocal(unary.Operand, id, source)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? ReplaceLocal(receiver, id, source)
                    : null,
                Arguments = [.. call.Arguments.Select(argument =>
                    ReplaceLocal(argument, id, source))]
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? ReplaceLocal(receiver, id, source)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = ReplaceLocal(element.Array, id, source),
                Index = ReplaceLocal(element.Index, id, source),
                Second = element.Second is { } trailing ? ReplaceLocal(trailing, id, source) : null
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = [.. intrinsic.Arguments.Select(argument =>
                    ReplaceLocal(argument, id, source))]
            },
            _ => expression
        };
    }
}
