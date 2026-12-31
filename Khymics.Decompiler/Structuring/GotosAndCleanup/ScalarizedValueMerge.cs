using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// LLVM 的 SROA 把按值走的结构体拆成每个字段一颗标量：两路选一颗值（<c>v = c ? a : b</c>）、循环里换值，到机器码里是每个字段各一个 φ。
/// 结构化之后是一组局部，每次都整组地从同一颗该类型的值按字段赋：
/// <c>if (c) { f1 = a.f1; f2 = a.f2; … } else { f1 = b.f1; f2 = b.f2; … }  t.f1 = f1; t.f2 = f2; …</c>
/// （g3 PatrolRewardsManager：ObscuredDouble 的六个私有字段各一个局部，逐字段写回另一个 ObscuredDouble，CS0122）。
/// <para>
/// 这组局部就是一颗该类型的值：每一串换成 <c>v = a;</c>，读 fk 的地方读 <c>v.fk</c>，后面的逐字段拷贝随之收成 <c>t = v</c>。
/// 判据只看数据流和 metadata 布局：一串是同一块里相邻的几句，盖住这个值类型的全部实例字段、读同一个纯来源；
/// 组里每个局部的每次写都落在这样的串里（按引用传、foreach / using / catch 绑定都不行），串数至少两串
/// （只有一串时是普通的逐字段读，「局部即字段」已经处理）。lambda 里提到组里的局部时不动。
/// </para>
/// </summary>
internal static class ScalarizedValueMerge
{
    private const int Invalid = 1 << 20;

    private sealed record Run(SemanticExpression Source, TypeKey Type, ImmutableArray<(FieldKey Field, SemanticExpression.Local Local)> Members, int Length)
    {
        public string Signature { get; } = string.Join(";", Members.OrderBy(member => member.Field.Name, StringComparer.Ordinal).Select(member => member.Field.Name + ":" + member.Local.Id))
            + "@" + Type;
    }

    public static StructuredStatement.Block Merge(StructuredStatement.Block body, Func<TypeKey, ImmutableArray<ValueTypeField>?> fields)
    {
        var runs = new List<Run>();
        Collect(body, fields, runs);
        if (runs.Count < 2)
        {
            return body;
        }

        var captured = StructuredLiveness.CollectCaptured(body);
        var numbering = new StructuredLocalNumbering(body);
        var accepted = new Dictionary<string, SemanticExpression.Local>(StringComparer.Ordinal);
        var members = new Dictionary<int, (FieldKey Field, TypeConstraint Type, SemanticExpression.Local Value)>();
        foreach (var group in runs.GroupBy(run => run.Signature, StringComparer.Ordinal))
        {
            var count = group.Count();
            var first = group.First();
            if (count < 2
                || first.Members.Any(member => captured.Contains(member.Local.Id) || members.ContainsKey(member.Local.Id) || Writes(body, member.Local.Id) != count)
                || numbering.Allocate(first.Members[0].Local.Id) is not { } valueId)
            {
                continue;
            }

            var evidence = first.Source.Evidence;
            var value = new SemanticExpression.Local(valueId, null, new TypeConstraint.ManagedValue(first.Type, evidence), evidence);
            accepted[group.Key] = value;
            foreach (var (field, local) in first.Members)
            {
                members[local.Id] = (field, FieldType(fields(first.Type), field) ?? local.Type, value);
            }
        }

        if (accepted.Count == 0)
        {
            return body;
        }

        var merged = (StructuredStatement.Block)Replace(body, fields, accepted);
        return StructuredExpressionMap.Map(merged, node =>
            node is SemanticExpression.Local { Id: var id } local && members.TryGetValue(id, out var member)
                ? new SemanticExpression.Field(member.Field, member.Value, false, member.Type, local.Evidence)
                : node);
    }

    private sealed record PartialRun(SemanticExpression.Local Whole, SemanticExpression Source, ImmutableArray<(FieldKey Field, SemanticExpression.Local Local)> Members, int Length)
    {
        public string Signature { get; } = string.Join(";", Members.OrderBy(member => member.Field.Name, StringComparer.Ordinal).Select(member => member.Field.Name + ":" + member.Local.Id))
            + "|" + Whole.Id;
    }

    /// <summary>
    /// 半拆：SROA 只把值类型的一部分字段拆成单独的 φ，其余整颗走（g3 DifficultyManager.SyncBombsAttack：ObscuredFloat 尾部的两个 bool）。
    /// 结构化之后是 <c>if (c) { f = a.f; w = a; } else { f = b.f; w = b; }  w.f = f;</c>：每一串是同一块里相邻的一句整颗读 <c>w = s</c>
    /// 加几句同一纯来源的字段读 <c>Lk = s.fk</c>，汇合之后逐字段写回 <c>w.fk = Lk</c>。
    /// <para>
    /// w 只被这些串整颗写、被这些写回按字段写，Lk 只在这些串里写（声明占位不算）时，每串之后 <c>w.fk == Lk</c>，写回之间也保持：
    /// 写回重写的是 w 里已有的值，删掉。没人再读的 <c>Lk = s.fk</c> 随之删掉（字段私有时那是 CS0122）。lambda 里提到的不动。
    /// </para>
    /// </summary>
    public static StructuredStatement.Block DropRestoredFields(StructuredStatement.Block body, Func<TypeKey, ImmutableArray<ValueTypeField>?> fields)
    {
        var runs = new List<PartialRun>();
        CollectPartial(body, fields, runs);
        if (runs.Count == 0)
        {
            return body;
        }

        var captured = StructuredLiveness.CollectCaptured(body);
        var restores = new HashSet<StructuredStatement>(ReferenceEqualityComparer.Instance);
        var dropped = new HashSet<int>();
        foreach (var group in runs.GroupBy(run => run.Signature, StringComparer.Ordinal))
        {
            var count = group.Count();
            var first = group.First();
            if (captured.Contains(first.Whole.Id)
                || first.Members.Any(member => captured.Contains(member.Local.Id) || dropped.Contains(member.Local.Id) || DeclaredWrites(body, member.Local.Id) != count))
            {
                continue;
            }

            var found = Restores(body, first).ToList();
            if (found.Count == 0 || DeclaredWrites(body, first.Whole.Id) != count + found.Count)
            {
                continue;
            }

            restores.UnionWith(found);
            dropped.UnionWith(first.Members.Select(member => member.Local.Id));
        }

        if (restores.Count == 0)
        {
            return body;
        }

        body = Without(body, restores.Contains);
        var counts = StructuredExpressionWalk.CountLocals(body);
        var unread = dropped.Where(id => counts.GetValueOrDefault(id) == Writes(body, id)).ToHashSet();
        return unread.Count == 0
            ? body
            : Without(body, statement => statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } }
                && unread.Contains(id));
    }

    private static void CollectPartial(StructuredStatement statement, Func<TypeKey, ImmutableArray<ValueTypeField>?> fields, List<PartialRun> runs)
    {
        if (statement is StructuredStatement.Block block)
        {
            for (var index = 0; index < block.Statements.Length;)
            {
                if (PartialRunAt(block.Statements, index, fields) is { } run)
                {
                    runs.Add(run);
                    index += run.Length;
                    continue;
                }

                CollectPartial(block.Statements[index], fields, runs);
                index++;
            }

            return;
        }

        foreach (var child in Children(statement))
        {
            CollectPartial(child, fields, runs);
        }
    }

    /// <summary>从 <paramref name="start"/> 起相邻的一句 <c>w = s</c> 和至少一句 <c>Lk = s.fk</c>（次序不限）：同一个纯来源 s（有布局的值类型），字段、局部各不相同。</summary>
    private static PartialRun? PartialRunAt(ImmutableArray<StructuredStatement> statements, int start, Func<TypeKey, ImmutableArray<ValueTypeField>?> fields)
    {
        var source = WholeRead(statements[start]) is var (_, whole) ? whole : Read(statements[start]) is var (_, read, _) ? read : null;
        if (source is not { Type: TypeConstraint.ManagedValue { Type: var type } }
            || fields(type) is not { Length: > 1 } layout
            || !IsPure(source))
        {
            return null;
        }

        SemanticExpression.Local? target = null;
        var members = ImmutableArray.CreateBuilder<(FieldKey Field, SemanticExpression.Local Local)>();
        var end = start;
        for (; end < statements.Length; end++)
        {
            if (WholeRead(statements[end]) is var (local, value) && target is null && StructuralEquality.Equal(value, source))
            {
                target = local;
            }
            else if (Read(statements[end]) is var (member, from, key)
                && StructuralEquality.Equal(from, source)
                && layout.Any(item => FieldKey.SameDefinition(item.Key, key))
                && members.All(other => !FieldKey.SameDefinition(other.Field, key) && other.Local.Id != member.Id))
            {
                members.Add((key, member));
            }
            else
            {
                break;
            }
        }

        var locals = members.Select(member => member.Local.Id).ToHashSet();
        return target is not null
            && members.Count > 0
            && !locals.Contains(target.Id)
            && !SemanticExpressionWalk.All(source).OfType<SemanticExpression.Local>().Any(inner => inner.Id == target.Id || locals.Contains(inner.Id))
                ? new PartialRun(target, source, members.ToImmutable(), end - start)
                : null;
    }

    /// <summary><c>w = s</c>：值类型局部整颗读一个同型的值。</summary>
    private static (SemanticExpression.Local Local, SemanticExpression Value)? WholeRead(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Assign
            {
                Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: var held } } local,
                Value: { Type: TypeConstraint.ManagedValue { Type: var read } } value
            }
        }
        && TypeKey.SameDefinition(held, read)
            ? (local, value)
            : null;

    /// <summary>写回 <c>w.fk = Lk</c>，字段与局部正是这一组里的一对。</summary>
    private static IEnumerable<StructuredStatement> Restores(StructuredStatement statement, PartialRun run)
    {
        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Key: var key, Receiver: SemanticExpression.Local { Id: var owner } },
                    Value: SemanticExpression.Local { Id: var value }
                }
            }
            && owner == run.Whole.Id
            && run.Members.Any(member => member.Local.Id == value && FieldKey.SameDefinition(member.Field, key)))
        {
            return [statement];
        }

        return Children(statement).SelectMany(child => Restores(child, run));
    }

    /// <summary>局部被写了几句，仅体开头的声明占位（<c>Uninitialized</c> / <c>Default</c>）不算；体中或循环里的占位赋值算真写。</summary>
    private static int DeclaredWrites(StructuredStatement.Block body, int id)
    {
        var leadingDeclarations = 0;
        foreach (var statement in body.Statements)
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Id: var target },
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.IsDefaultOrEmpty: true }
                    }
                })
            {
                if (target == id)
                {
                    leadingDeclarations++;
                }

                continue;
            }

            break;
        }

        return Writes(body, id) - leadingDeclarations;
    }

    private static StructuredStatement.Block Without(StructuredStatement.Block block, Func<StructuredStatement, bool> drop) =>
        block with { Statements = [.. block.Statements.Where(statement => !drop(statement)).Select(statement => Without(statement, drop))] };

    private static StructuredStatement Without(StructuredStatement statement, Func<StructuredStatement, bool> drop) =>
        statement switch
        {
            StructuredStatement.Block block => Without(block, drop),
            StructuredStatement.If conditional => conditional with
            {
                Then = Without(conditional.Then, drop),
                Else = conditional.Else is { } otherwise ? Without(otherwise, drop) : null
            },
            StructuredStatement.While loop => loop with { Body = Without(loop.Body, drop) },
            StructuredStatement.DoWhile loop => loop with { Body = Without(loop.Body, drop) },
            StructuredStatement.For loop => loop with { Body = Without(loop.Body, drop) },
            StructuredStatement.ForEach loop => loop with { Body = Without(loop.Body, drop) },
            StructuredStatement.Using scope => scope with { Body = Without(scope.Body, drop) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Without(item.Body, drop) })],
                Default = Without(selection.Default, drop)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Without(guarded.Body, drop),
                Handler = Without(guarded.Handler, drop),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = Without(clause.Body, drop) })],
                Finally = guarded.Finally is { } fin ? Without(fin, drop) : null
            },
            _ => statement
        };

    private static TypeConstraint? FieldType(ImmutableArray<ValueTypeField>? layout, FieldKey field) =>
        layout is { } fields ? fields.FirstOrDefault(item => FieldKey.SameDefinition(item.Key, field))?.Type : null;

    private static void Collect(StructuredStatement statement, Func<TypeKey, ImmutableArray<ValueTypeField>?> fields, List<Run> runs)
    {
        if (statement is StructuredStatement.Block block)
        {
            for (var index = 0; index < block.Statements.Length;)
            {
                if (RunAt(block.Statements, index, fields) is { } run)
                {
                    runs.Add(run);
                    index += run.Length;
                    continue;
                }

                Collect(block.Statements[index], fields, runs);
                index++;
            }

            return;
        }

        foreach (var child in Children(statement))
        {
            Collect(child, fields, runs);
        }
    }

    private static StructuredStatement Replace(StructuredStatement statement, Func<TypeKey, ImmutableArray<ValueTypeField>?> fields, Dictionary<string, SemanticExpression.Local> accepted)
    {
        switch (statement)
        {
            case StructuredStatement.Block block:
                var items = new List<StructuredStatement>(block.Statements.Length);
                for (var index = 0; index < block.Statements.Length;)
                {
                    if (RunAt(block.Statements, index, fields) is { } run && accepted.TryGetValue(run.Signature, out var value))
                    {
                        items.Add(new StructuredStatement.Semantic(
                            new SemanticStatement.Assign(value, run.Source, block.Statements[index].Evidence),
                            block.Statements[index].Evidence));
                        index += run.Length;
                        continue;
                    }

                    items.Add(Replace(block.Statements[index], fields, accepted));
                    index++;
                }

                return block with { Statements = [.. items] };
            case StructuredStatement.If conditional:
                return conditional with
                {
                    Then = (StructuredStatement.Block)Replace(conditional.Then, fields, accepted),
                    Else = conditional.Else is { } otherwise ? (StructuredStatement.Block)Replace(otherwise, fields, accepted) : null
                };
            case StructuredStatement.While loop:
                return loop with { Body = (StructuredStatement.Block)Replace(loop.Body, fields, accepted) };
            case StructuredStatement.DoWhile loop:
                return loop with { Body = (StructuredStatement.Block)Replace(loop.Body, fields, accepted) };
            case StructuredStatement.For loop:
                return loop with { Body = (StructuredStatement.Block)Replace(loop.Body, fields, accepted) };
            case StructuredStatement.ForEach loop:
                return loop with { Body = (StructuredStatement.Block)Replace(loop.Body, fields, accepted) };
            case StructuredStatement.Using scope:
                return scope with { Body = (StructuredStatement.Block)Replace(scope.Body, fields, accepted) };
            case StructuredStatement.Switch selection:
                return selection with
                {
                    Cases = [.. selection.Cases.Select(item => item with { Body = (StructuredStatement.Block)Replace(item.Body, fields, accepted) })],
                    Default = (StructuredStatement.Block)Replace(selection.Default, fields, accepted)
                };
            case StructuredStatement.Try guarded:
                return guarded with
                {
                    Body = (StructuredStatement.Block)Replace(guarded.Body, fields, accepted),
                    Handler = (StructuredStatement.Block)Replace(guarded.Handler, fields, accepted),
                    Catches = guarded.Catches.IsDefaultOrEmpty
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(clause => clause with { Body = (StructuredStatement.Block)Replace(clause.Body, fields, accepted) })],
                    Finally = guarded.Finally is { } fin ? (StructuredStatement.Block)Replace(fin, fields, accepted) : null
                };
            default:
                return statement;
        }
    }

    /// <summary>从 <paramref name="start"/> 起相邻的几句 <c>Lk = S.fk</c>：同一个纯来源 S（值类型 T），字段各不相同、局部各不相同，正好盖住 T 的全部实例字段。</summary>
    private static Run? RunAt(ImmutableArray<StructuredStatement> statements, int start, Func<TypeKey, ImmutableArray<ValueTypeField>?> fields)
    {
        if (Read(statements[start]) is not var (_, firstSource, _)
            || firstSource.Type is not TypeConstraint.ManagedValue { Type: var type }
            || fields(type) is not { Length: > 1 } layout
            || !IsPure(firstSource))
        {
            return null;
        }

        var members = ImmutableArray.CreateBuilder<(FieldKey Field, SemanticExpression.Local Local)>();
        var end = start;
        while (end < statements.Length
            && members.Count < layout.Length
            && Read(statements[end]) is var (local, source, field)
            && StructuralEquality.Equal(source, firstSource)
            && layout.Any(item => FieldKey.SameDefinition(item.Key, field))
            && members.All(member => !FieldKey.SameDefinition(member.Field, field) && member.Local.Id != local.Id)
            && !SemanticExpressionWalk.All(source).OfType<SemanticExpression.Local>().Any(inner => inner.Id == local.Id || members.Any(member => member.Local.Id == inner.Id)))
        {
            members.Add((field, local));
            end++;
        }

        return members.Count == layout.Length ? new Run(firstSource, type, members.ToImmutable(), end - start) : null;
    }

    /// <summary><c>L = S.f</c>：字段读，或折回成取值器的字段读（<c>valueOrDefault = Cpm.GetValueOrDefault()</c> 读的是 Nullable 的 value）。</summary>
    private static (SemanticExpression.Local Local, SemanticExpression Source, FieldKey Field)? Read(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.Field { IsStatic: false, Key: var field, Receiver: { } source }
                }
            } => (local, source, field),
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } field, Receiver: { } source, Arguments.IsEmpty: true }
                }
            } => (local, source, field),
            _ => null
        };

    /// <summary>读它没有副作用、读几次都一样：局部、形参、字段链、下标纯的数组元素。</summary>
    private static bool IsPure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsPure(receiver),
            SemanticExpression.ArrayElement element => IsPure(element.Array)
                && (element.Index is SemanticExpression.Constant || IsPure(element.Index))
                && (element.Second is null or SemanticExpression.Constant || element.Second is { } second && IsPure(second))
                && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(idx => idx is SemanticExpression.Constant || IsPure(idx))),
            _ => false
        };

    /// <summary>局部 <paramref name="id"/> 被写了几句；在 foreach / using / catch 上绑定、或在条件里按引用传出，记成 <see cref="Invalid"/>。</summary>
    internal static int Writes(StructuredStatement statement, int id)
    {
        int Header(SemanticExpression expression) =>
            StructuredLocalWrites.Writes(new SemanticStatement.Expression(expression, expression.Evidence), id) ? Invalid : 0;
        int Bound(SemanticExpression.Local? variable) => variable is { Id: var bound } && bound == id ? Invalid : 0;
        int Step(SemanticStatement step) => StructuredLocalWrites.Writes(step, id) ? 1 : 0;
        return statement switch
        {
            StructuredStatement.Semantic semantic => Step(semantic.Statement),
            StructuredStatement.Block block => block.Statements.Sum(item => Writes(item, id)),
            StructuredStatement.If conditional => Header(conditional.Condition) + Writes(conditional.Then, id) + (conditional.Else is { } otherwise ? Writes(otherwise, id) : 0),
            StructuredStatement.While loop => Header(loop.Condition) + Writes(loop.Body, id),
            StructuredStatement.DoWhile loop => Header(loop.Condition) + Writes(loop.Body, id),
            StructuredStatement.For loop => Step(loop.Initializer)
                + (loop.ExtraInitializers.IsDefaultOrEmpty ? 0 : loop.ExtraInitializers.Sum(Step))
                + Header(loop.Condition)
                + Step(loop.Iterator)
                + (loop.ExtraIterators.IsDefaultOrEmpty ? 0 : loop.ExtraIterators.Sum(Step))
                + Writes(loop.Body, id),
            StructuredStatement.ForEach loop => Bound(loop.Item) + Header(loop.Collection) + Writes(loop.Body, id),
            StructuredStatement.Using scope => Bound(scope.Resource) + Header(scope.Initializer) + Writes(scope.Body, id),
            StructuredStatement.GotoCase { CaseValue: { } caseValue } => Header(caseValue),
            StructuredStatement.Switch selection => Header(selection.Selector)
                + selection.Cases.Sum(item => item.Matches.Sum(Header) + Writes(item.Body, id))
                + Writes(selection.Default, id),
            StructuredStatement.Try guarded =>
                Writes(guarded.Body, id)
                + (guarded.Catches.IsDefaultOrEmpty
                    ? Bound(guarded.Exception) + Writes(guarded.Handler, id)
                    : guarded.Catches.Sum(clause =>
                        Bound(clause.Exception)
                        + (clause.Filter is { } filter ? Header(filter) : 0)
                        + Writes(clause.Body, id)))
                + (guarded.EffectiveFinally is { } fin ? Writes(fin, id) : 0),
            _ => 0
        };
    }

    internal static IEnumerable<StructuredStatement> Children(StructuredStatement statement) =>
        statement is StructuredStatement.Block block
            ? block.Statements
            : StructuredBlocks.Children(statement);
}
