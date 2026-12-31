using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把一个值类型成员写回它自己：<c>R.m = new T(R.m.a, R.m.b, R.m.c)</c>。结构体的帧拷贝（<c>ldur q0, [x, #f]; ldur x8, [x, #f+16]</c>）按布局切开之后，
/// 后半段拼回来就是这样；源码没有这一句，留着还写到私有成员（<c>ray.m_Direction</c>，CS0122）。R 可以是上一句刚从 S 拷来的局部，
/// 分量读 <c>S.m.a</c> 也算：紧跟着拷贝，两边还是同一个值。分量按布局顺序逐个比，读经内联取值器（<c>R.direction.x</c>）和直接读字段一样。
/// 同样来历的还有整颗拷贝的尾段写回值类型局部（<c>t.value.a = t.value.a</c>，20 字节的 <c>Color?</c> 切成 q0 + w8）。
/// </summary>
public sealed class StructuredSelfWritePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.FieldLookup is not { } lookup)
        {
            return body;
        }

        var rewritten = new Rewriter(lookup, context.Semantic.Method.DeclaringType).Block(body);
        // 删掉写回自己的一句之后，它读的拷贝（`keyframe2 = keyframe`）没人读了、被拷的那颗值只剩一处用（`keys[0] = keyframe`）：
        // 清掉没人读的赋值、把只用一次的临时量代回去。只在这一趟确实删过语句时跑——无条件跑会把临时量代进已经成形的 for 条件。
        return ReferenceEquals(rewritten, body)
            ? body
            : new ExpressionInliningPass().Rewrite(new StructuredUnusedAssignPass().Rewrite(rewritten, context), context);
    }

    private sealed class Rewriter(IInstanceFieldLookup lookup, TypeKey declaring)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var changed = false;
            var output = new List<StructuredStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Field target, Value: var value } }
                    && (value is SemanticExpression.NewObject created && IsSelf(target, created, Copied(output, target))
                        || IsValueLocalPath(target) && SamePath(target, value))
                    || SelfWrite(statement) is var (written, read)
                        && (SameStorage(written, read) || SameStorage(Rerooted(written, output), Rerooted(read, output)))
                        && (IsValueLocalPath(written) || JustWritten(output, written)))
                {
                    changed = true;
                    continue;
                }

                var rewritten = Nested(statement);
                changed |= !ReferenceEquals(rewritten, statement);
                output.Add(rewritten);
            }

            return changed ? block with { Statements = [.. output] } : block;
        }

        private StructuredStatement Nested(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Block nested:
                    return Block(nested);
                case StructuredStatement.If conditional:
                {
                    var then = Block(conditional.Then);
                    var otherwise = conditional.Else is { } elseBlock ? Block(elseBlock) : null;
                    return ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                        ? conditional
                        : conditional with { Then = then, Else = otherwise };
                }
                case StructuredStatement.While loop when Block(loop.Body) is var body && !ReferenceEquals(body, loop.Body):
                    return loop with { Body = body };
                case StructuredStatement.DoWhile loop when Block(loop.Body) is var body && !ReferenceEquals(body, loop.Body):
                    return loop with { Body = body };
                case StructuredStatement.For loop when Block(loop.Body) is var body && !ReferenceEquals(body, loop.Body):
                    return loop with { Body = body };
                case StructuredStatement.ForEach loop when Block(loop.Body) is var body && !ReferenceEquals(body, loop.Body):
                    return loop with { Body = body };
                case StructuredStatement.Using scope when Block(scope.Body) is var body && !ReferenceEquals(body, scope.Body):
                    return scope with { Body = body };
                case StructuredStatement.Switch selection:
                {
                    var cases = selection.Cases.Select(item => (Item: item, Body: Block(item.Body))).ToList();
                    var fallback = Block(selection.Default);
                    return cases.All(pair => ReferenceEquals(pair.Body, pair.Item.Body)) && ReferenceEquals(fallback, selection.Default)
                        ? selection
                        : selection with { Cases = [.. cases.Select(pair => pair.Item with { Body = pair.Body })], Default = fallback };
                }
                case StructuredStatement.Try guarded:
                {
                    var body = Block(guarded.Body);
                    var handler = Block(guarded.Handler);
                    ImmutableArray<StructuredStatement.CatchClause> catches = guarded.Catches;
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        var catchesChanged = false;
                        var rebuilt = ImmutableArray.CreateBuilder<StructuredStatement.CatchClause>(guarded.Catches.Length);
                        foreach (var clause in guarded.Catches)
                        {
                            var clauseBody = Block(clause.Body);
                            catchesChanged |= !ReferenceEquals(clauseBody, clause.Body);
                            rebuilt.Add(ReferenceEquals(clauseBody, clause.Body) ? clause : clause with { Body = clauseBody });
                        }

                        if (catchesChanged)
                        {
                            catches = rebuilt.MoveToImmutable();
                        }
                    }

                    var finallyBlock = guarded.Finally is { } fin ? Block(fin) : null;
                    return ReferenceEquals(body, guarded.Body)
                        && ReferenceEquals(handler, guarded.Handler)
                        && ReferenceEquals(catches.IsDefault ? null : catches, guarded.Catches.IsDefault ? null : guarded.Catches)
                        && ReferenceEquals(finallyBlock, guarded.Finally)
                        ? guarded
                        : guarded with { Body = body, Handler = handler, Catches = catches, Finally = finallyBlock };
                }
                default:
                    return statement;
            }
        }

        /// <summary>目标的根局部若是上一句刚拷来的（<c>L = S</c>），S 上同一条路径读到的也是这个值。</summary>
        private static SemanticExpression? Copied(List<StructuredStatement> before, SemanticExpression.Field target) =>
            before.Count > 0
            && before[^1] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var source } }
            && target.Receiver is SemanticExpression.Local { Id: var id }
            && id == copy.Id
            && !HasImpureExpression(source)
                ? source
                : null;

        private bool IsSelf(SemanticExpression.Field target, SemanticExpression.NewObject created, SemanticExpression? alias)
        {
            if (target.Receiver is null
                || HasImpureExpression(target.Receiver)
                || !created.Members.IsDefaultOrEmpty
                || created.Arguments.IsDefaultOrEmpty
                || lookup.ValueTypeInstanceFields(created.ObjectType, declaring) is not { IsDefaultOrEmpty: false } layout
                || layout.Length != created.Arguments.Length)
            {
                return false;
            }

            var ordered = layout.OrderBy(field => field.Offset).ToArray();
            for (var i = 0; i < ordered.Length; i++)
            {
                for (var j = i + 1; j < ordered.Length; j++)
                {
                    if (SemanticValueStability.FieldsOverlapExplicitly(ordered[i].Key, ordered[j].Key, lookup, created.ObjectType))
                    {
                        return false;
                    }
                }
            }

            for (var index = 0; index < ordered.Length; index++)
            {
                if (Normal(created.Arguments[index]) is not SemanticExpression.Field { IsStatic: false, Receiver: { } holder } component
                    || component.Key.Name != ordered[index].Key.Name
                    || !TypeKey.SameDefinition(component.Key.DeclaringType, created.ObjectType)
                    || Normal(holder) is not SemanticExpression.Field { IsStatic: false, Receiver: { } owner } member
                    || member.Key.Name != target.Key.Name
                    || !TypeKey.SameDefinition(member.Key.DeclaringType, target.Key.DeclaringType)
                    || !(StructuralEquality.Equal(owner, target.Receiver) || alias is not null && StructuralEquality.Equal(owner, alias)))
                {
                    return false;
                }
            }

            return true;
        }

        private static bool HasImpureExpression(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Call { InlinedAccessor: not InlinedAccessorKind.Getter }
                or SemanticExpression.NewObject
                or SemanticExpression.RuntimeIntrinsic
                or SemanticExpression.Lambda
                or SemanticExpression.AddressOf
                or SemanticExpression.StackAlloc
                or SemanticExpression.NewArray
                or SemanticExpression.Await
                || (node is SemanticExpression.Unary unary && SemanticAliasing.IsMutatingUnary(unary)));

        /// <summary>
        /// 写回自己的一句：<c>R.f = R.f</c>，或折回成内联 setter 的 <c>R.set_f(R.get_f())</c>。重叠的两段宽搬运（28 字节的 Keyframe 按
        /// <c>[0, 16)</c> 与 <c>[12, 28)</c> 两条 q 寄存器抄）整颗收回之后，第二段抄的那个字段就成了这样一句。
        /// </summary>
        private static (SemanticExpression Written, SemanticExpression Read)? SelfWrite(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target, Value: var value } }
                    when Normal(target) is SemanticExpression.Field { IsStatic: false } written => (written, value),
                StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Setter, InlinedField: { } field, Receiver: { } receiver, Arguments: [var value] } setter
                    }
                } => (new SemanticExpression.Field(field, receiver, false, value.Type, setter.Evidence), value),
                _ => null
            };

        /// <summary>
        /// 上一句刚写过这条路径所在的那颗存储（整颗写，或它上面的另一个字段）：这一句读写的位置都已经求过值，抛不了异常，写回自己什么也没改。
        /// </summary>
        private static bool JustWritten(List<StructuredStatement> before, SemanticExpression written)
        {
            if (before.Count == 0
                || Normal(written) is not SemanticExpression.Field { Receiver: { } holder }
                || (SelfWrite(before[^1]) is var (previous, _)
                    ? previous
                    : before[^1] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var whole } } ? Normal(whole) : null) is not { } path)
            {
                return false;
            }

            for (var current = path; current is not null; current = Normal(current) is SemanticExpression.Field { IsStatic: false, Receiver: { } inner } ? inner : null)
            {
                if (SameStorage(current, written))
                {
                    return true;
                }

                // 仅当上句写了值类型内嵌宿主（或其根局部/形参）时，内部字段访问才不会空引用；若上句写的是引用类型字段本身（如 `a.b = null`），后续 `a.b.c = a.b.c` 仍可能 NRE。
                if (SameStorage(current, holder)
                    && current.Type is not TypeConstraint.ManagedReference)
                {
                    return true;
                }
            }

            return false;
        }

        /// <summary>同一处存储：字段链按名字逐层比，数组元素比数组与下标（下标要纯），局部比编号；内联的取值器当它的后备字段。</summary>
        private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
            (Normal(left), Normal(right)) switch
            {
                (SemanticExpression.Field { IsStatic: false, Receiver: { } first } a, SemanticExpression.Field { IsStatic: false, Receiver: { } second } b) =>
                    a.Key.Name == b.Key.Name
                    && TypeKey.SameDefinition(a.Key.DeclaringType, b.Key.DeclaringType)
                    && SameStorage(first, second),
                (SemanticExpression.Field { IsStatic: true } a, SemanticExpression.Field { IsStatic: true } b) =>
                    a.Key.Name == b.Key.Name && TypeKey.SameDefinition(a.Key.DeclaringType, b.Key.DeclaringType),
                (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b) =>
                    SameStorage(a.Array, b.Array)
                    && IsPureIndex(a.Index)
                    && StructuralEquality.Equal(a.Index, b.Index)
                    && (a.Second is null ? b.Second is null : b.Second is not null && IsPureIndex(a.Second) && StructuralEquality.Equal(a.Second, b.Second))
                    && ExtraIndicesMatch(a.ExtraIndices, b.ExtraIndices),
                (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
                (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
                _ => false
            };

        private static bool IsPureIndex(SemanticExpression expr) =>
            expr is SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Parameter;

        private static bool ExtraIndicesMatch(ImmutableArray<SemanticExpression> left, ImmutableArray<SemanticExpression> right) =>
            left.IsDefaultOrEmpty
                ? right.IsDefaultOrEmpty
                : !right.IsDefaultOrEmpty
                    && left.Length == right.Length
                    && left.Zip(right).All(pair => IsPureIndex(pair.First) && StructuralEquality.Equal(pair.First, pair.Second));

        /// <summary>同一条字段链，中间可以有内联的取值器（<c>t.GetValueOrDefault().a</c> 读的就是 <c>t.value.a</c>）。</summary>
        private static bool SamePath(SemanticExpression left, SemanticExpression right) =>
            (Normal(left), Normal(right)) switch
            {
                (SemanticExpression.Field { IsStatic: false, Receiver: { } first } a, SemanticExpression.Field { IsStatic: false, Receiver: { } second } b) =>
                    a.Key.Name == b.Key.Name
                    && TypeKey.SameDefinition(a.Key.DeclaringType, b.Key.DeclaringType)
                    && SamePath(first, second),
                (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
                _ => false
            };

        /// <summary>值类型局部上的字段链：读写都碰不到别的存储，也不会空引用。</summary>
        private static bool IsValueLocalPath(SemanticExpression expression) =>
            Normal(expression) switch
            {
                SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => IsValueLocalPath(receiver),
                SemanticExpression.Local { Type: TypeConstraint.ManagedValue } => true,
                _ => false
            };

        /// <summary>
        /// 字段路径的根换成本块里最近一次整颗拷贝进它的那处存储（拷贝之后到这里根与源都没被写过，中间也没有可能写堆的语句）：
        /// RayFire RFParticles.GetCurveSizeOverLifeTime 的 <c>keyframe2 = keyframe; keys[0] = keyframe; keys[0].outTangent = keyframe2.outTangent;</c>
        /// 两边都换回 <c>keyframe.outTangent</c>——重叠的两段搬运整颗收回之后，第二段抄的那个字段是写回自己，只是两边各隔了一次拷贝。
        /// </summary>
        private static SemanticExpression Rerooted(SemanticExpression path, List<StructuredStatement> before)
        {
            var fields = new List<SemanticExpression.Field>();
            var root = Normal(path);
            while (root is SemanticExpression.Field { IsStatic: false, Receiver: { } inner } field)
            {
                fields.Add(field);
                root = Normal(inner);
            }

            if (fields.Count == 0)
            {
                return path;
            }

            for (var depth = 0; depth < 4 && Source(root, before) is { } source; depth++)
            {
                root = source;
            }

            var rebuilt = root;
            for (var index = fields.Count - 1; index >= 0; index--)
            {
                rebuilt = fields[index] with { Receiver = rebuilt };
            }

            return rebuilt;
        }

        /// <summary>块里往回最近一次整颗写进 <paramref name="root"/> 的值（局部 / 字段 / 数组元素这种存储、不含调用）；之后根或源被写过、或有调用 / 写堆就不算。</summary>
        private static SemanticExpression? Source(SemanticExpression root, List<StructuredStatement> before)
        {
            var writtenLocals = new HashSet<int>();
            var heapTouched = false;
            for (var index = before.Count - 1; index >= 0; index--)
            {
                if (before[index] is not StructuredStatement.Semantic { Statement: var statement })
                {
                    return null;
                }

                if (statement is SemanticStatement.Assign { Target: var target, Value: var value } && SameStorage(target, root))
                {
                    var stored = Normal(value);
                    return stored is SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.ArrayElement
                        && !SemanticExpressionWalk.All(stored).Any(node => node is SemanticExpression.Call or SemanticExpression.RuntimeIntrinsic)
                        && !(stored is SemanticExpression.Local { Id: var id } ? writtenLocals.Contains(id) : heapTouched)
                        && !RootedAtWritten(stored, writtenLocals)
                            ? stored
                            : null;
                }

                var hasMutatingUnary = SemanticExpressionWalk.All(statement).Any(node =>
                    node is SemanticExpression.Unary unary && SemanticAliasing.IsMutatingUnary(unary));
                var hasEffect = SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Call or SemanticExpression.RuntimeIntrinsic or SemanticExpression.AddressOf)
                    || hasMutatingUnary
                    || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local }
                    || statement is not (SemanticStatement.Assign or SemanticStatement.Expression);
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } })
                {
                    writtenLocals.Add(assigned);
                }

                foreach (var mutated in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Unary>()
                    .Where(SemanticAliasing.IsMutatingUnary))
                {
                    if (mutated.Operand is SemanticExpression.Local mutatedLocal)
                    {
                        writtenLocals.Add(mutatedLocal.Id);
                    }
                }

                // 根本身在这之后被写过（局部按编号；堆上的根遇到写堆 / 调用就说不清）。
                if (root is SemanticExpression.Local { Id: var rootId } ? writtenLocals.Contains(rootId) : hasEffect)
                {
                    return null;
                }

                heapTouched |= hasEffect;
            }

            return null;
        }

        /// <summary>存储路径的根是之后被写过的局部。</summary>
        private static bool RootedAtWritten(SemanticExpression stored, HashSet<int> writtenLocals)
        {
            var current = Normal(stored);
            while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } inner })
            {
                current = Normal(inner);
            }

            while (current is SemanticExpression.ArrayElement element)
            {
                // 下标（二维数组及更高维数组的额外下标）在之后被改过，路径指的已是另一个元素。
                if (MentionsWrittenLocal(element.Index, writtenLocals)
                    || (element.Second is not null && MentionsWrittenLocal(element.Second, writtenLocals))
                    || (!element.ExtraIndices.IsDefaultOrEmpty && element.ExtraIndices.Any(extra => MentionsWrittenLocal(extra, writtenLocals))))
                {
                    return true;
                }

                current = Normal(element.Array);
            }

            return current is SemanticExpression.Local { Id: var id } && writtenLocals.Contains(id);

            static bool MentionsWrittenLocal(SemanticExpression expr, HashSet<int> written) =>
                SemanticExpressionWalk.All(expr).Any(node => node is SemanticExpression.Local { Id: var lId } && written.Contains(lId));
        }

        /// <summary>折回去的内联取值器（<c>R.direction</c>）就是读它的后备字段。</summary>
        private static SemanticExpression Normal(SemanticExpression value) =>
            value is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } field, Receiver: { } receiver, Type: var type, Evidence: var evidence }
                ? new SemanticExpression.Field(field, receiver, false, type, evidence)
                : value;
    }
}
