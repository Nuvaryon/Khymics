using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 只为紧跟的一句而读出来的接收者写回原读：<c>DataShop data = DataShop.data; data.keys_epic_case += GetEpicKeys(…);</c> →
/// <c>DataShop.data.keys_epic_case += GetEpicKeys(…);</c>，<c>GameManager gameManager = _gameManager; gameManager.OnFlight += CheckFailCondition;</c> →
/// <c>_gameManager.OnFlight += CheckFailCondition;</c>（TaskCenterManager / TournamentManager / GameLevelMgr / OffTrackFailTrigger，四个游戏一百多处）。
/// 机器码只读了一次字段，自更新的读和写都用这个寄存器，结构化之后它在那一句里出现两次，内联不收「用两次」的局部；
/// 源码的 <c>P.f op= v</c> 在 C# 里也只求一次 P。
/// <para>
/// 判据：块里一句 <c>L = P</c> 紧跟一句 S，L 在整棵树里只在这两句出现（S 里不写 L——换过去就成了写 P——也不在 lambda 里）；
/// P 是字段链（根是局部 / 形参 / 静态字段，内联访问器折回的 getter 也算一节），没有真调用——S 里对 L 的每次读都在 S 的第一个调用之前求值，
/// 那之前只有读，几次求 P 得到的是同一个值，写成复合运算与否都一样；L 是引用类型（值类型的局部是副本，写它的字段不等于写 P 的字段）；
/// L 与 P 写出来是同一个类型。
/// </para>
/// </summary>
public sealed partial class StructuredSingleStatementReceiverPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        body = RewriteReloadedReadsAndStoreBacks(body, context);
        var mentions = new Dictionary<int, int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is SemanticExpression.Local local)
            {
                mentions[local.Id] = mentions.GetValueOrDefault(local.Id) + 1;
            }
        }

        var aliased = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, aliased, aliasedParams);
        return new Rewriter(mentions, aliased, aliasedParams, context.FieldLookup, context.Semantic.Method.DeclaringType).Block(body);
    }

    private sealed class Rewriter(
        IReadOnlyDictionary<int, int> mentions,
        HashSet<int> aliasedLocals,
        HashSet<int> aliasedParams,
        IInstanceFieldLookup? lookup,
        Model.TypeKey declaringType)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var changed = false;
            var statements = new List<StructuredStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (index + 1 < block.Statements.Length
                    && statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local receiver, Value: var read } }
                    && block.Statements[index + 1] is StructuredStatement.Semantic next
                    && Folds(receiver, read, next.Statement))
                {
                    statements.Add(next with
                    {
                        Statement = SemanticExpressionMap.Map(
                            next.Statement,
                            expression => expression is SemanticExpression.Local { Id: var id } && id == receiver.Id ? read : expression)
                    });
                    index++;
                    changed = true;
                    continue;
                }

                var rewritten = Statement(statement);
                changed |= !ReferenceEquals(rewritten, statement);
                statements.Add(rewritten);
            }

            return changed ? StructuredStatementFactory.Block(statements) : block;
        }

        private StructuredStatement Statement(StructuredStatement statement) => statement switch
        {
            StructuredStatement.Block nested => Block(nested),
            StructuredStatement.If conditional => conditional with
            {
                Then = Block(conditional.Then),
                Else = conditional.Else is { } otherwise ? Block(otherwise) : null
            },
            StructuredStatement.While loop => loop with { Body = Block(loop.Body) },
            StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body) },
            StructuredStatement.For loop => loop with { Body = Block(loop.Body) },
            StructuredStatement.ForEach loop => loop with { Body = Block(loop.Body) },
            StructuredStatement.Using scope => scope with { Body = Block(scope.Body) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body) })],
                Default = Block(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Block(guarded.Body),
                Handler = Block(guarded.Handler),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = Block(clause.Body) })],
                Finally = guarded.Finally is { } fin ? Block(fin) : null
            },
            _ => statement
        };

        private bool Folds(SemanticExpression.Local receiver, SemanticExpression read, SemanticStatement use)
        {
            var uses = SemanticExpressionWalk.All(use).Count(node => node is SemanticExpression.Local { Id: var id } && id == receiver.Id);
            return uses > 0
                && !aliasedLocals.Contains(receiver.Id)
                && mentions.GetValueOrDefault(receiver.Id) == uses + 1
                && receiver.Type is TypeConstraint.ManagedReference { Type: { } type }
                && lookup?.IsValueType(type) != true
                && IsPath(read)
                && !SemanticExpressionWalk.All(read).Any(node => node is SemanticExpression.Local { Id: var id } && (id == receiver.Id || aliasedLocals.Contains(id)))
                && !SemanticExpressionWalk.All(read).Any(node => node is SemanticExpression.Parameter { Index: var pIdx } && aliasedParams.Contains(pIdx))
                && CSharpTypeRenderer.RenderName(receiver.Type) == CSharpTypeRenderer.RenderName(read.Type)
                && DeclaredMetadataTypeMatches(receiver.Type, read)
                && !StructuredLocalWrites.Writes(use, receiver.Id)
                && !InsideLambda(use, receiver.Id)
                && ReadsBeforeAnyCall(use, receiver.Id);
        }

        private bool DeclaredMetadataTypeMatches(TypeConstraint receiverType, SemanticExpression read)
        {
            if (lookup is null)
            {
                return true;
            }

            var expected = CSharpTypeRenderer.RenderName(receiverType);
            switch (read)
            {
                case SemanticExpression.Field { IsStatic: false, Key: var key }:
                    if (lookup.FindInstanceFieldByName(key.DeclaringType, key.Name, declaringType) is { } binding)
                    {
                        return CSharpTypeRenderer.RenderName(binding.Type) == expected;
                    }

                    break;
                case SemanticExpression.Field { IsStatic: true, Key: var key }
                    when lookup is IStaticFieldLookup statics
                        && statics.StaticFieldOffset(key) is { } staticOffset
                        && statics.FindStaticField(key.DeclaringType, staticOffset, declaringType) is { } staticBinding:
                    return CSharpTypeRenderer.RenderName(staticBinding.Type) == expected;
                case SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, Method: { } getterMethod, InlinedField: var inlinedField }:
                    if (lookup is IMethodReturnTypeLookup returns && returns.MethodReturnType(getterMethod) is { } returnType)
                    {
                        return CSharpTypeRenderer.RenderName(returnType) == expected;
                    }

                    if (inlinedField is { } fieldKey
                        && lookup.FindInstanceFieldByName(fieldKey.DeclaringType, fieldKey.Name, declaringType) is { } inlinedBinding)
                    {
                        return CSharpTypeRenderer.RenderName(inlinedBinding.Type) == expected;
                    }

                    break;
            }

            return true;
        }

        /// <summary>字段链：根是局部 / 形参 / 静态字段；内联访问器折回的 getter（二进制里就是那次字段读）也算一节。</summary>
        private static bool IsPath(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Field { IsStatic: true, Receiver: null } => true,
                SemanticExpression.Field { Receiver: { } receiver } => IsRoot(receiver) || IsPath(receiver),
                SemanticExpression.Call { Receiver: { } receiver } call when Semantics.InlinedAccessorPurity.IsPureLoad(call) =>
                    IsRoot(receiver) || IsPath(receiver),
                _ => false
            };

        private static bool IsRoot(SemanticExpression expression) =>
            expression is SemanticExpression.Local or SemanticExpression.Parameter;

        /// <summary>lambda 里的读是调用 lambda 时才求值（捕获的是变量），不能换成此刻的 P。</summary>
        private static bool InsideLambda(SemanticStatement use, int id) =>
            SemanticExpressionWalk.All(use).OfType<SemanticExpression.Lambda>().Any(lambda =>
                SemanticExpressionWalk.All(lambda).Skip(1).Any(node => node is SemanticExpression.Local { Id: var inner } && inner == id));

        /// <summary>
        /// 按 C# 的求值次序（接收者、实参从左到右，运算数先左后右；赋值先算目标的接收者 / 下标、再算右边）排出这一句的节点，
        /// 每次读 L 都落在第一个调用之前。
        /// </summary>
        private static bool ReadsBeforeAnyCall(SemanticStatement statement, int id)
        {
            var called = false;
            var late = false;
            void Visit(SemanticExpression? expression)
            {
                switch (expression)
                {
                    case null:
                        return;
                    case SemanticExpression.Local { Id: var local } when local == id:
                        late |= called;
                        return;
                    case SemanticExpression.Field field:
                        Visit(field.Receiver);
                        return;
                    case SemanticExpression.ArrayElement element:
                        Visit(element.Array);
                        Visit(element.Index);
                        Visit(element.Second);
                        if (!element.ExtraIndices.IsDefaultOrEmpty)
                        {
                            foreach (var extra in element.ExtraIndices)
                            {
                                Visit(extra);
                            }
                        }

                        return;
                    case SemanticExpression.Binary binary:
                        Visit(binary.Left);
                        Visit(binary.Right);
                        return;
                    case SemanticExpression.Unary unary:
                        Visit(unary.Operand);
                        if (SemanticAliasing.IsMutatingUnary(unary))
                        {
                            called = true;
                        }

                        return;
                    case SemanticExpression.NewArray array:
                        Visit(array.Length);
                        if (!array.Elements.IsDefaultOrEmpty)
                        {
                            foreach (var elem in array.Elements)
                            {
                                Visit(elem);
                            }
                        }

                        called = true;
                        return;
                    case SemanticExpression.StackAlloc alloc:
                        Visit(alloc.Count);
                        called = true;
                        return;
                    case SemanticExpression.Await awaited:
                        Visit(awaited.Expression);
                        called = true;
                        return;
                    case SemanticExpression.AddressOf addr:
                        Visit(addr.Target);
                        return;
                    case SemanticExpression.Dereference deref:
                        Visit(deref.Pointer);
                        return;
                    case SemanticExpression.Call call:
                        Visit(call.Receiver);
                        foreach (var argument in call.Arguments)
                        {
                            Visit(argument);
                        }

                        called |= !Semantics.InlinedAccessorPurity.IsPureLoad(call);
                        return;
                    case SemanticExpression.NewObject created:
                        foreach (var argument in created.Arguments)
                        {
                            Visit(argument);
                        }

                        called = true;
                        return;
                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        foreach (var argument in intrinsic.Arguments)
                        {
                            Visit(argument);
                        }

                        called |= !intrinsic.Name.StartsWith("arm64.", StringComparison.Ordinal)
                            && !intrinsic.Name.StartsWith("ssa.", StringComparison.Ordinal);
                        return;
                    default:
                        // 别的节点（常量、未调用的 lambda 等）按立即求值子集算：里面有读、前面已有调用就算晚；不把 lambda 体里的调用当成此句立刻发生的调用。
                        var nodes = SemanticExpressionWalk.Evaluated(expression).ToList();
                        if (nodes.Any(node => node is SemanticExpression.Local { Id: var inner } && inner == id))
                        {
                            late |= called;
                        }

                        called |= nodes.Any(node => node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.RuntimeIntrinsic);
                        return;
                }
            }

            switch (statement)
            {
                case SemanticStatement.Assign assign:
                    switch (assign.Target)
                    {
                        case SemanticExpression.Field field:
                            Visit(field.Receiver);
                            break;
                        case SemanticExpression.ArrayElement element:
                            Visit(element.Array);
                            Visit(element.Index);
                            Visit(element.Second);
                            if (!element.ExtraIndices.IsDefaultOrEmpty)
                            {
                                foreach (var extra in element.ExtraIndices)
                                {
                                    Visit(extra);
                                }
                            }

                            break;
                        case SemanticExpression.Dereference deref:
                            Visit(deref.Pointer);
                            break;
                        case SemanticExpression.Local:
                            break;
                        default:
                            return false;
                    }

                    Visit(assign.Value);
                    break;
                case SemanticStatement.Expression expression:
                    Visit(expression.Value);
                    break;
                case SemanticStatement.Return { Value: { } returned }:
                    Visit(returned);
                    break;
                default:
                    return false;
            }

            return !late;
        }
    }
}
