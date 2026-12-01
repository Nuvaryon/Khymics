using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 按引用返回的调用（签名的返回类型带 byref：<c>ref T NextNode { get; }</c>、<c>ref T this[int i]</c>、<c>ref T ElementAt(int)</c>）
/// 在机器码里交回一枚地址，经它读、经它写。C# 里这次调用是一个变量引用（ECMA-334 §9.7）：绑到 ref 局部
/// <c>ref T x = ref M();</c> 之后 x 就是那处存储——读是 <c>x</c>、写是 <c>x = v</c>、取字段是 <c>x.f</c>、再交出去是 <c>ref x</c>；
/// 只用一次的直接写在调用上（<c>item.NextNode = root</c>）。
///
/// 结构化的最后一步、局部的声明都放好之后才做：此前各趟一直按「一枚地址，加经它的访存」对待这颗局部，那才是精确的语义
/// ——经 ref 的写不是对局部的赋值，按局部做的死写消除、复写传播不能碰它。这里把每一处出现都说得清的换成 C# 的写法：
/// 局部只在绑定处赋过一次值，其余出现都落在绑定所在块的后面，而且每一处都是整颗读 / 整颗写 / 取字段 / 按引用实参 / 按引用返回之一。
/// 有一处说不清（地址运算、判空、存到别处、被 lambda 捕获）就整颗不动。
/// </summary>
internal static class RefLocalBinding
{
    internal const string Rule = "local.byref";

    /// <summary>这颗局部是 ref 局部：类型写的是被引用的那个类型，声明处写 <c>ref T x = ref …</c>。</summary>
    internal static bool IsRefLocal(SemanticExpression.Local local) =>
        !local.Evidence.Items.IsDefaultOrEmpty
        && local.Evidence.Items.Any(item => item.RuleId == Rule);

    /// <summary>按引用返回的调用：有解析出来的方法，返回类型带可写 byref（非 ref readonly / in）、引的类型已知。</summary>
    internal static bool IsByRefCall(SemanticExpression? expression, out SemanticExpression.Call call, out TypeKey referent)
    {
        if (expression is SemanticExpression.Call
            {
                Method: not null,
                Type: TypeConstraint.ManagedByRef { Type: { } key, Direction: not ByRefDirection.In }
            } found)
        {
            call = found;
            referent = key;
            return true;
        }

        call = null!;
        referent = default;
        return false;
    }

    public static StructuredStatement.Block Apply(
        StructuredStatement.Block body,
        TypeConstraint returnType,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        ArgumentNullException.ThrowIfNull(body);
        var scan = new Scan(returnType, lookup, context);
        scan.Collect(body);
        if (scan.Candidates.Count == 0)
        {
            return body;
        }

        scan.VisitBlock(body);
        var bound = scan.Candidates.Values.Where(candidate => !candidate.Rejected).ToDictionary(candidate => candidate.Local.Id);
        if (bound.Count == 0)
        {
            return body;
        }

        var captured = StructuredLiveness.CollectCaptured(body);
        return new Rewriter(bound, returnType, captured).Block(body);
    }

    private sealed class Candidate(SemanticExpression.Local local, SemanticExpression.Call call, TypeKey referent, TypeConstraint type, int? width)
    {
        public SemanticExpression.Local Local { get; } = local;

        public SemanticExpression.Call Call { get; } = call;

        public TypeKey Referent { get; } = referent;

        /// <summary>被引用的类型（C# 视角下这颗局部的类型）。</summary>
        public TypeConstraint Type { get; } = type;

        /// <summary>被引用的变量占几个字节；类型形参说不出（泛型代码只能整颗读写它）。</summary>
        public int? Width { get; } = width;

        public bool Rejected { get; set; }

        public int Assignments { get; set; }

        public int Uses { get; set; }

        public SemanticExpression.Local Bound =>
            Local with
            {
                Type = Type,
                Evidence = Local.Evidence.Union(new EvidenceSet(
                [
                    new EvidenceRef(EvidenceSourceKind.Derived, EvidenceConfidence.Fact, Rule, Referent.FullName)
                ]))
            };

        public SemanticExpression.Call Variable => Call with { Type = Type };
    }

    private sealed class Scan(TypeConstraint returnType, IInstanceFieldLookup? lookup, TypeKey context)
    {
        public Dictionary<int, Candidate> Candidates { get; } = [];

        private readonly HashSet<int> _active = [];

        /// <summary>找绑定：<c>L = 按引用返回的调用</c>，并数每颗局部被赋值几次。</summary>
        public void Collect(StructuredStatement.Block body)
        {
            var assigned = new Dictionary<int, int>();
            var declared = new HashSet<int>();
            Declared(body, declared);
            foreach (var statement in StructuredExpressionWalk.Semantics(body))
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    continue;
                }

                assigned[target.Id] = assigned.GetValueOrDefault(target.Id) + 1;
                if (IsByRefCall(assign.Value, out var call, out var referent)
                    && !Candidates.ContainsKey(target.Id)
                    && Referenced(referent) is { } type)
                {
                    Candidates[target.Id] = new Candidate(target, call, referent, type, WidthOf(referent, type));
                }
            }

            foreach (var candidate in Candidates.Values)
            {
                candidate.Assignments = assigned.GetValueOrDefault(candidate.Local.Id);
                // 赋过不止一次（别的路上另有定义、补的占位声明）、由语句自己声明（foreach / using / catch），都不是一次绑定到底的 ref 局部。
                candidate.Rejected = candidate.Assignments != 1 || declared.Contains(candidate.Local.Id);
            }
        }

        private static void Declared(StructuredStatement statement, HashSet<int> declared)
        {
            switch (statement)
            {
                case StructuredStatement.Block block:
                    foreach (var inner in block.Statements)
                    {
                        Declared(inner, declared);
                    }

                    break;
                case StructuredStatement.If branch:
                    Declared(branch.Then, declared);
                    if (branch.Else is { } otherwise)
                    {
                        Declared(otherwise, declared);
                    }

                    break;
                case StructuredStatement.While loop:
                    Declared(loop.Body, declared);
                    break;
                case StructuredStatement.DoWhile loop:
                    Declared(loop.Body, declared);
                    break;
                case StructuredStatement.For loop:
                    // for 的初值 / 步进里绑的局部不在块里，声明形状不同：不认。
                    if (loop.Initializer.Target is SemanticExpression.Local initialized)
                    {
                        declared.Add(initialized.Id);
                    }

                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            if (extra.Target is SemanticExpression.Local extraInit)
                            {
                                declared.Add(extraInit.Id);
                            }
                        }
                    }

                    if (loop.Iterator.Target is SemanticExpression.Local stepped)
                    {
                        declared.Add(stepped.Id);
                    }

                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            if (extra.Target is SemanticExpression.Local extraStep)
                            {
                                declared.Add(extraStep.Id);
                            }
                        }
                    }

                    Declared(loop.Body, declared);
                    break;
                case StructuredStatement.ForEach loop:
                    if (loop.Item is { } item)
                    {
                        declared.Add(item.Id);
                    }

                    Declared(loop.Body, declared);
                    break;
                case StructuredStatement.Using scope:
                    declared.Add(scope.Resource.Id);
                    Declared(scope.Body, declared);
                    break;
                case StructuredStatement.Switch selection:
                    foreach (var arm in selection.Cases)
                    {
                        Declared(arm.Body, declared);
                    }

                    Declared(selection.Default, declared);
                    break;
                case StructuredStatement.Try guarded:
                    if (guarded.Exception is { } caught)
                    {
                        declared.Add(caught.Id);
                    }

                    Declared(guarded.Body, declared);
                    Declared(guarded.Handler, declared);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Exception is { } clauseEx)
                            {
                                declared.Add(clauseEx.Id);
                            }

                            Declared(clause.Body, declared);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Declared(fin, declared);
                    }

                    break;
            }
        }

        /// <summary>被引用类型的约束：基元落成标量，值类型 / 引用类型问 metadata；类型形参按引用写（发射只要名字）。</summary>
        private TypeConstraint? Referenced(TypeKey referent)
        {
            if (string.IsNullOrEmpty(referent.Name))
            {
                return null;
            }

            return lookup?.IsValueType(referent, context) == true
                ? ManagedArrayType.ValueConstraintOf(referent, EvidenceSet.Empty)
                : ManagedArrayType.ConstraintOf(referent, EvidenceSet.Empty);
        }

        private int? WidthOf(TypeKey referent, TypeConstraint type) =>
            type switch
            {
                TypeConstraint.Integer { Width: var bits } => Math.Max(1, bits / 8),
                TypeConstraint.Float { Width: var bits } => bits / 8,
                TypeConstraint.ManagedValue => lookup?.UnboxedInstanceSize(referent, context),
                _ when ManagedArrayType.IsArray(referent) => 8,
                // 说得出是引用类型的 8 字节；说不出的（类型形参）没有宽度可对。
                _ => lookup?.IsValueType(referent, context) == false ? 8 : null
            };

        public void VisitBlock(StructuredStatement.Block block)
        {
            var opened = new List<int>();
            var hasLaterLabel = new bool[block.Statements.Length];
            var seenLabel = false;
            for (var i = block.Statements.Length - 1; i >= 0; i--)
            {
                hasLaterLabel[i] = seenLabel;
                if (block.Statements[i] is StructuredStatement.Label || StructuredLabels.ContainsLabel(block.Statements[i]))
                {
                    seenLabel = true;
                }
            }

            for (var i = 0; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                if (statement is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } binding
                    }
                    && Candidates.TryGetValue(target.Id, out var candidate)
                    && !candidate.Rejected
                    && ReferenceEquals(binding.Value, candidate.Call))
                {
                    // 若绑定之后同块或其子块里存在可被 goto 跳入的标签，C# 不允许 goto 跳过 ref 局部声明（CS0159/CS8174）。
                    if (hasLaterLabel[i])
                    {
                        candidate.Rejected = true;
                        Check(binding.Value);
                        continue;
                    }

                    // 调用自己的实参里不会有它（还没绑）；有的话按出了作用域算。
                    Check(binding.Value);
                    _active.Add(target.Id);
                    opened.Add(target.Id);
                    continue;
                }

                Visit(statement);
            }

            foreach (var id in opened)
            {
                _active.Remove(id);
            }
        }

        private void Visit(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    Check(semantic.Statement);
                    break;
                case StructuredStatement.Block block:
                    VisitBlock(block);
                    break;
                case StructuredStatement.If branch:
                    Check(branch.Condition);
                    VisitBlock(branch.Then);
                    if (branch.Else is { } otherwise)
                    {
                        VisitBlock(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Check(loop.Condition);
                    VisitBlock(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    VisitBlock(loop.Body);
                    Check(loop.Condition);
                    break;
                case StructuredStatement.For loop:
                    Check(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            Check(extra);
                        }
                    }

                    Check(loop.Condition);
                    Check(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            Check(extra);
                        }
                    }

                    VisitBlock(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    Check(loop.Collection);
                    VisitBlock(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    Check(scope.Initializer);
                    VisitBlock(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    Check(selection.Selector);
                    foreach (var arm in selection.Cases)
                    {
                        foreach (var match in arm.Matches)
                        {
                            Check(match);
                        }

                        VisitBlock(arm.Body);
                    }

                    VisitBlock(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    VisitBlock(guarded.Body);
                    VisitBlock(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            if (clause.Filter is { } filter)
                            {
                                Check(filter);
                            }

                            VisitBlock(clause.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        VisitBlock(fin);
                    }

                    break;
            }
        }

        private void Check(SemanticStatement statement)
        {
            switch (statement)
            {
                case SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [var value, SemanticExpression.Local address, .. var rest] } store
                    when Whole(address, rest, store.AccessWidth) is { } written:
                    written.Uses++;
                    Check(value);
                    break;
                case SemanticStatement.Return { Value: SemanticExpression.Local returned }
                    when Live(returned) is { } forwarded && Returns(forwarded):
                    forwarded.Uses++;
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Check(root);
                    }

                    break;
            }
        }

        private void Check(SemanticExpression? expression)
        {
            switch (expression)
            {
                case null:
                    return;
                case SemanticExpression.Local local:
                    // 裸出现：地址被拿去算、比、存。
                    if (Candidates.TryGetValue(local.Id, out var bare))
                    {
                        bare.Rejected = true;
                    }

                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local address, .. var rest] } load
                    when Whole(address, rest, load.AccessWidth) is { } read:
                    read.Uses++;
                    return;
                case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local receiver } field
                    when Live(receiver) is { Type: TypeConstraint.ManagedValue } owner
                        && TypeKey.SameDefinition(field.Key.DeclaringType, owner.Referent):
                    owner.Uses++;
                    return;
                case SemanticExpression.Lambda lambda:
                    // ref 局部不能被 lambda 捕获（CS8175）。
                    foreach (var inner in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        if (Candidates.TryGetValue(inner.Id, out var captured))
                        {
                            captured.Rejected = true;
                        }
                    }

                    return;
                case SemanticExpression.Call call:
                    // 被引用的是值类型时，在它上面调它自己的实例方法就是 x.M()（this 是那处存储的地址）。
                    if (call.Receiver is SemanticExpression.Local target
                        && Live(target) is { Type: TypeConstraint.ManagedValue } invoked
                        && call.Method is { DeclaringType: var declaring }
                        && TypeKey.SameDefinition(declaring, invoked.Referent))
                    {
                        invoked.Uses++;
                    }
                    else
                    {
                        Check(call.Receiver);
                    }

                    Check(call.StructureReturn);
                    Check(call.HiddenMethodInfo);
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (call.Arguments[index] is SemanticExpression.Local argument
                            && Live(argument) is { } passed
                            && !call.ParameterTypes.IsDefaultOrEmpty
                            && index < call.ParameterTypes.Length
                            && call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Type: { } wanted }
                            && TypeKey.SameDefinition(wanted, passed.Referent))
                        {
                            passed.Uses++;
                            continue;
                        }

                        Check(call.Arguments[index]);
                    }

                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        Check(child);
                    }

                    return;
            }
        }

        /// <summary>还在作用域里（绑定所在块、绑定之后）的候选；出了作用域的出现就此否掉。</summary>
        private Candidate? Live(SemanticExpression.Local local)
        {
            if (!Candidates.TryGetValue(local.Id, out var candidate) || candidate.Rejected)
            {
                return null;
            }

            if (!_active.Contains(local.Id))
            {
                candidate.Rejected = true;
                return null;
            }

            return candidate;
        }

        /// <summary>零位移、宽度正是被引用变量那么宽的访存：对它本身的读写。</summary>
        private Candidate? Whole(SemanticExpression.Local address, ImmutableArray<SemanticExpression> rest, int accessWidth)
        {
            if (!(rest.Length == 0 || rest.Length == 1 && SemanticConstants.TryInt64(rest[0], out var offset) && offset == 0)
                || Live(address) is not { } candidate)
            {
                return null;
            }

            return candidate.Width is not { } width || accessWidth == width || accessWidth == 0 && candidate.Type is TypeConstraint.ManagedReference
                ? candidate
                : null;
        }

        private bool Returns(Candidate candidate) =>
            returnType is TypeConstraint.ManagedByRef { Type: { } returned }
            && TypeKey.SameDefinition(returned, candidate.Referent);
    }

    private sealed class Rewriter(Dictionary<int, Candidate> bound, TypeConstraint returnType, IReadOnlySet<int> captured)
    {
        public StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var statements = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                // 只用一次、就在下一句、而且是那一句最先求值的东西：直接写在调用上（求值次序不变：先调用，再算别的）。
                if (Binding(statement) is { Uses: 1 } single
                    && index + 1 < block.Statements.Length
                    && block.Statements[index + 1] is StructuredStatement.Semantic next
                    && Direct(next.Statement, single) is { } direct)
                {
                    statements.Add(next with { Statement = direct });
                    index++;
                    continue;
                }

                statements.Add(Statement(statement));
            }

            return block with { Statements = statements.ToImmutable() };
        }

        private Candidate? Binding(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target } assign }
            && bound.TryGetValue(target.Id, out var candidate)
            && ReferenceEquals(assign.Value, candidate.Call)
                ? candidate
                : null;

        /// <summary>
        /// 紧跟绑定的那一句只用了这颗局部一次时，换成直接写在调用上的写法；不是这几种（调用不是这一句最先求值的）就为 null。
        /// <c>M() = v</c>：C# 先求出左边的变量引用再算右边（ECMA-334 §12.21.2），和「先调用、再算 v、再写」同序。
        /// </summary>
        private SemanticStatement? Direct(SemanticStatement statement, Candidate candidate)
        {
            bool Is(SemanticExpression? expression) => expression is SemanticExpression.Local local && local.Id == candidate.Local.Id;
            bool Mentions(SemanticExpression? expression) => SemanticExpressionWalk.All(expression).Any(Is);
            bool Loads(SemanticExpression? expression) =>
                expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var address, ..] } && Is(address);

            SemanticStatement? direct = statement switch
            {
                SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [var value, var address, ..] } store
                    when Is(address) && !Mentions(value) =>
                    new SemanticStatement.Assign(candidate.Variable, value, store.Evidence),
                SemanticStatement.Assign { Target: var target, Value: var value } assign
                    when Loads(value) && EvaluatesNothing(target, candidate.Call) =>
                    assign with { Value = candidate.Variable },
                SemanticStatement.Return { Value: var value } returned when Loads(value) =>
                    returned with { Value = candidate.Variable },
                SemanticStatement.Return { Value: var value } returned when Is(value) && returnType is TypeConstraint.ManagedByRef =>
                    returned with { Value = candidate.Call },
                _ => null
            };
            // 这一句里别的 ref 局部照常改写。
            return direct is null ? null : SemanticExpressionMap.Map(direct, Leaf);
        }

        /// <summary>
        /// 赋值目标求值时不读内存、不调用，且不会被 <paramref name="call"/> 改写接收者变量：
        /// <c>L = M(ref p); p.F = *L;</c> 若折成 <c>p.F = M(ref p);</c>，C# 先求值旧 <c>p</c> 再调 <c>M(ref p)</c>，会写到旧对象上。
        /// 被 lambda 捕获的局部同样可能被 <paramref name="call"/> 间接改写，必须拒绝。
        /// </summary>
        private bool EvaluatesNothing(SemanticExpression target, SemanticExpression.Call call)
        {
            if (target is SemanticExpression.Local or SemanticExpression.Parameter
                || target is SemanticExpression.Field { Receiver: null })
            {
                return true;
            }

            if (target is not SemanticExpression.Field { Receiver: var receiver })
            {
                return false;
            }

            return receiver switch
            {
                SemanticExpression.Parameter { Index: -1, Type: TypeConstraint.ManagedReference } => true,
                SemanticExpression.Local local => !captured.Contains(local.Id) && !StructuredLocalWrites.Writes(call, local.Id),
                SemanticExpression.Parameter param => !StructuredLocalWrites.Writes(
                    new SemanticStatement.Expression(call, call.Evidence),
                    node => node is SemanticExpression.Parameter p && p.Index == param.Index),
                _ => false
            };
        }

        private StructuredStatement Statement(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Semantic semantic => semantic with { Statement = Semantic(semantic.Statement) },
                StructuredStatement.Block block => Block(block),
                StructuredStatement.If branch => branch with
                {
                    Condition = Expression(branch.Condition),
                    Then = Block(branch.Then),
                    Else = branch.Else is { } otherwise ? Block(otherwise) : null
                },
                StructuredStatement.While loop => loop with { Condition = Expression(loop.Condition), Body = Block(loop.Body) },
                StructuredStatement.DoWhile loop => loop with { Body = Block(loop.Body), Condition = Expression(loop.Condition) },
                StructuredStatement.For loop => loop with
                {
                    Initializer = Semantic(loop.Initializer) as SemanticStatement.Assign ?? loop.Initializer,
                    ExtraInitializers = loop.ExtraInitializers.IsDefault
                        ? loop.ExtraInitializers
                        : [.. loop.ExtraInitializers.Select(e => Semantic(e) as SemanticStatement.Assign ?? e)],
                    Condition = Expression(loop.Condition),
                    Iterator = Semantic(loop.Iterator) as SemanticStatement.Assign ?? loop.Iterator,
                    ExtraIterators = loop.ExtraIterators.IsDefault
                        ? loop.ExtraIterators
                        : [.. loop.ExtraIterators.Select(e => Semantic(e) as SemanticStatement.Assign ?? e)],
                    Body = Block(loop.Body)
                },
                StructuredStatement.ForEach loop => loop with { Collection = Expression(loop.Collection), Body = Block(loop.Body) },
                StructuredStatement.Using scope => scope with { Initializer = Expression(scope.Initializer), Body = Block(scope.Body) },
                StructuredStatement.Switch selection => selection with
                {
                    Selector = Expression(selection.Selector),
                    Cases = [.. selection.Cases.Select(arm => arm with { Matches = [.. arm.Matches.Select(Expression)], Body = Block(arm.Body) })],
                    Default = Block(selection.Default)
                },
                StructuredStatement.Try guarded => guarded with
                {
                    Body = Block(guarded.Body),
                    Handler = Block(guarded.Handler),
                    Catches = guarded.Catches.IsDefault
                        ? guarded.Catches
                        : [.. guarded.Catches.Select(c => c with
                        {
                            Filter = c.Filter is { } f ? Expression(f) : null,
                            Body = Block(c.Body)
                        })],
                    Finally = guarded.Finally is { } fin ? Block(fin) : null
                },
                _ => statement
            };

        private SemanticStatement Semantic(SemanticStatement statement)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    when bound.TryGetValue(target.Id, out var binding) && ReferenceEquals(assign.Value, binding.Call):
                    return assign with { Target = binding.Bound, Value = binding.Variable with { Arguments = [.. binding.Call.Arguments.Select(Expression)], Receiver = binding.Call.Receiver is { } receiver ? Expression(receiver) : null } };
                case SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: [var value, SemanticExpression.Local address, ..] } store
                    when bound.TryGetValue(address.Id, out var written):
                    return new SemanticStatement.Assign(written.Bound, Expression(value), store.Evidence);
                case SemanticStatement.Return { Value: SemanticExpression.Local returned } result
                    when bound.TryGetValue(returned.Id, out var forwarded) && returnType is TypeConstraint.ManagedByRef:
                    return result with { Value = forwarded.Bound };
                default:
                    return SemanticExpressionMap.Map(statement, Leaf);
            }
        }

        private SemanticExpression Expression(SemanticExpression expression) => SemanticExpressionMap.Map(expression, Leaf);

        /// <summary>自底向上：整颗读换成局部本身，其余位置（字段的接收者、按引用实参）上的局部换成 ref 局部。</summary>
        private SemanticExpression Leaf(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local address, ..] }
                    when bound.TryGetValue(address.Id, out var read) => read.Bound,
                SemanticExpression.Local local when bound.TryGetValue(local.Id, out var candidate) && !IsRefLocal(local) => candidate.Bound,
                _ => expression
            };
    }
}
