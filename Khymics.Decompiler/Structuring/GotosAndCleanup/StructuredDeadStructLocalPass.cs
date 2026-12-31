using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 从没被读过的值类型局部：<c>Vector3 item = new Vector3(); item.x = s2.point.x; item.y = s2.point.y; item.z = z;</c>，
/// 之后再也不出现（内联的 <c>List&lt;T&gt;.Add(s2.point)</c> 折成调用之后，慢路径拼临时量的那几句就剩成这样，
/// TrackTerrainLine.BuildWallQuad / BuildRibbonQuad）。
/// <see cref="StructuredUnusedAssignPass"/> 把「写局部结构体的字段」当成对它的读，删不掉。这里整组删：这个局部在全方法里
/// 只以赋值目标出现（它本身，或者只经字段链落到它的字段），每个赋值的值都平凡地纯——常量、局部、形参、不含除法的算术与转换、
/// 值类型局部 / 形参 / this 上的字段链、值类型的 <c>new</c>——删掉既不少副作用也不少异常。有一处不满足就整组不动。
/// 判据只看数据流与类型的值 / 引用之分，不绑类型名。
/// </summary>
public sealed class StructuredDeadStructLocalPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var captured = new HashSet<int>(StructuredLiveness.CollectCaptured(body));
        foreach (var sym in context.Semantic.Locals.Symbols.Values)
        {
            if (sym.IsCaptured)
            {
                captured.Add(sym.Id);
            }
        }

        var mentions = StructuredExpressionWalk.CountLocals(body);
        var writes = new Dictionary<int, int>();
        var removable = new HashSet<int>();
        var blocked = new HashSet<int>();
        Collect(body, writes, removable, blocked);
        var dead = removable
            .Where(id => !captured.Contains(id) && !blocked.Contains(id) && mentions.GetValueOrDefault(id) == writes.GetValueOrDefault(id))
            .ToHashSet();
        return dead.Count == 0 ? body : Sweep(body, dead);
    }

    /// <summary>统计每个值类型局部作为赋值目标出现的次数，以及这些赋值能不能删。</summary>
    private static void Collect(StructuredStatement statement, Dictionary<int, int> writes, HashSet<int> removable, HashSet<int> blocked)
    {
        if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }
            && Root(assign.Target) is { } root)
        {
            writes[root.Id] = writes.GetValueOrDefault(root.Id) + 1;
            (IsTriviallyPure(assign.Value) ? removable : blocked).Add(root.Id);
            return;
        }

        foreach (var child in Children(statement))
        {
            Collect(child, writes, removable, blocked);
        }
    }

    private static StructuredStatement.Block Sweep(StructuredStatement.Block block, IReadOnlySet<int> dead)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }
                && Root(assign.Target) is { } root
                && dead.Contains(root.Id))
            {
                changed = true;
                continue;
            }

            var rewritten = Sweep(statement, dead);
            changed |= !ReferenceEquals(rewritten, statement);
            output.Add(rewritten);
        }

        return changed ? block with { Statements = [.. output] } : block;
    }

    private static StructuredStatement Sweep(StructuredStatement statement, IReadOnlySet<int> dead)
    {
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Sweep(nested, dead);
            case StructuredStatement.If conditional:
            {
                var then = Sweep(conditional.Then, dead);
                var otherwise = conditional.Else is { } elseBlock ? Sweep(elseBlock, dead) : null;
                return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                    ? conditional
                    : conditional with { Then = then, Else = otherwise };
            }
            case StructuredStatement.While loop when Sweep(loop.Body, dead) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.DoWhile loop when Sweep(loop.Body, dead) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.For loop when Sweep(loop.Body, dead) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.ForEach loop when Sweep(loop.Body, dead) is var body && !ReferenceEquals(body, loop.Body):
                return loop with { Body = body };
            case StructuredStatement.Using scope when Sweep(scope.Body, dead) is var body && !ReferenceEquals(body, scope.Body):
                return scope with { Body = body };
            case StructuredStatement.Switch selection:
            {
                var cases = selection.Cases.Select(item => (Item: item, Body: Sweep(item.Body, dead))).ToList();
                var fallback = Sweep(selection.Default, dead);
                return cases.All(pair => ReferenceEquals(pair.Body, pair.Item.Body)) && ReferenceEquals(fallback, selection.Default)
                    ? selection
                    : selection with { Cases = [.. cases.Select(pair => pair.Item with { Body = pair.Body })], Default = fallback };
            }
            case StructuredStatement.Try guarded:
            {
                var body = Sweep(guarded.Body, dead);
                var handler = Sweep(guarded.Handler, dead);
                var catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(c => c with { Body = Sweep(c.Body, dead) })];
                var fin = guarded.Finally is { } f ? Sweep(f, dead) : null;
                var catchesChanged = !guarded.Catches.IsDefaultOrEmpty
                    && catches.Where((c, i) => !ReferenceEquals(c.Body, guarded.Catches[i].Body)).Any();
                return ReferenceEquals(body, guarded.Body) && ReferenceEquals(handler, guarded.Handler)
                    && !catchesChanged
                    && ReferenceEquals(fin, guarded.Finally)
                    ? guarded
                    : guarded with { Body = body, Handler = handler, Catches = catches, Finally = fin };
            }
            default:
                return statement;
        }
    }

    /// <summary>赋值目标是值类型局部本身，或沿全值类型字段链落到它（绝不穿过引用类型字段，否则会误删 <c>w.node.value = 42</c> 这类堆写！）。</summary>
    private static SemanticExpression.Local? Root(SemanticExpression target)
    {
        while (target is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } owner }
            || target is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Receiver: { Type: TypeConstraint.ManagedValue } }
                && (owner = ((SemanticExpression.Call)target).Receiver) is not null)
        {
            target = owner;
        }

        return target is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local ? local : null;
    }

    private static bool IsTriviallyPure(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => IsTriviallyPure(receiver),
            SemanticExpression.Unary { Operator: "truncate" or "sign_extend" or "zero_extend" or "float_convert" or "-" or "~" or "!" } unary =>
                IsTriviallyPure(unary.Operand),
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un") } binary =>
                IsTriviallyPure(binary.Left) && IsTriviallyPure(binary.Right),
            SemanticExpression.Field field => IsStructMember(field),
            // 折回来的访问器读就是一次字段读。
            SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } receiver } getter when Semantics.InlinedAccessorPurity.IsPureLoad(getter) =>
                IsTriviallyPure(receiver),
            SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue } created
                when Semantics.KnownPureCalls.IsPure(created)
                     && (created.ParameterTypes.IsDefault || !created.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef)) =>
                created.Arguments.All(IsTriviallyPure),
            _ => false
        };

    /// <summary>值类型局部 / 形参上的字段链（取不到 null），或 this 上的字段（实例方法里 this 不为 null）。</summary>
    private static bool IsStructMember(SemanticExpression.Field field)
    {
        SemanticExpression current = field;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } owner })
        {
            if (owner is SemanticExpression.Parameter { Name: "this" or { Length: > 0 }, Index: < 0 })
            {
                return true;
            }

            if (owner.Type is not TypeConstraint.ManagedValue)
            {
                return false;
            }

            current = owner;
        }

        return current is SemanticExpression.Local or SemanticExpression.Parameter;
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
            StructuredStatement.Switch selection => [.. selection.Cases.Select(item => item.Body), selection.Default],
            StructuredStatement.Try guarded => TryChildren(guarded),
            _ => []
        };

    private static IEnumerable<StructuredStatement> TryChildren(StructuredStatement.Try guarded)
    {
        yield return guarded.Body;
        if (!guarded.Catches.IsDefaultOrEmpty)
        {
            foreach (var clause in guarded.Catches)
            {
                yield return clause.Body;
            }
        }
        else if (!guarded.Handler.Statements.IsDefaultOrEmpty)
        {
            yield return guarded.Handler;
        }

        if (guarded.Finally is { } fin)
        {
            yield return fin;
        }
    }
}
