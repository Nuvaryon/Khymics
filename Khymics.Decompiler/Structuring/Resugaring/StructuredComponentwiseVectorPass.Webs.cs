using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

public sealed partial class StructuredComponentwiseVectorPass
{
    /// <summary>
    /// SLP 只把向量的前两条 lane 并成一次运算，第三条单算：<c>Vector3 t = (a - b) / d; x = new Vector3(t.x, t.y, (a.z - b.z) / d);</c>。t 只给紧接着的这句构造供分量时，
    /// 把 <c>t.x</c> 按它的运算展开成 <c>(a.x - b.x) / d</c>，三个分量对齐了，整颗就是 <c>(a - b) / d</c>。两句紧挨着，中间什么也不执行，运算只读值、没有副作用，在哪句求值都一样；
    /// 展开之后收不成整颗运算的不动。
    /// </summary>
    private sealed class SplitVectorTemporary(Lifter lifter, StructuredStatement.Block body, Census census)
    {
        private readonly Dictionary<int, int> _mentions = StructuredExpressionWalk.CountLocals(body);

        public StructuredStatement.Block? Rewrite() => InBlock(body);

        private StructuredStatement.Block? InBlock(StructuredStatement.Block block)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (index + 1 < block.Statements.Length
                    && block.Statements[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local temporary, Value: SemanticExpression.Call computed } }
                    && census.Writes.GetValueOrDefault(temporary.Id) == 1
                    && IsVectorOperator(computed)
                    && block.Statements[index + 1] is StructuredStatement.Semantic { Statement: var next } following
                    && Expanded(next, temporary, computed) is { } rewritten)
                {
                    return StructuredStatementFactory.Block(
                    [
                        .. block.Statements[..index],
                        following with { Statement = rewritten },
                        .. block.Statements[(index + 2)..]
                    ]);
                }

                if (Nested(block.Statements[index]) is { } nested)
                {
                    return StructuredStatementFactory.Block(block.Statements.SetItem(index, nested));
                }
            }

            return null;
        }

        private StructuredStatement? Nested(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Block nested:
                    return InBlock(nested);
                case StructuredStatement.If conditional:
                    if (InBlock(conditional.Then) is { } then)
                    {
                        return conditional with { Then = then };
                    }

                    return conditional.Else is { } otherwise && InBlock(otherwise) is { } alternative ? conditional with { Else = alternative } : null;
                case StructuredStatement.While loop:
                    return InBlock(loop.Body) is { } whileBody ? loop with { Body = whileBody } : null;
                case StructuredStatement.DoWhile loop:
                    return InBlock(loop.Body) is { } doBody ? loop with { Body = doBody } : null;
                case StructuredStatement.For loop:
                    return InBlock(loop.Body) is { } forBody ? loop with { Body = forBody } : null;
                case StructuredStatement.ForEach loop:
                    return InBlock(loop.Body) is { } eachBody ? loop with { Body = eachBody } : null;
                case StructuredStatement.Using scope:
                    return InBlock(scope.Body) is { } usingBody ? scope with { Body = usingBody } : null;
                case StructuredStatement.Try guarded:
                    if (InBlock(guarded.Body) is { } tryBody)
                    {
                        return guarded with { Body = tryBody };
                    }

                    if (InBlock(guarded.Handler) is { } handler)
                    {
                        return guarded with { Handler = handler };
                    }

                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        for (var at = 0; at < guarded.Catches.Length; at++)
                        {
                            if (InBlock(guarded.Catches[at].Body) is { } catchBody)
                            {
                                return guarded with { Catches = guarded.Catches.SetItem(at, guarded.Catches[at] with { Body = catchBody }) };
                            }
                        }
                    }

                    return guarded.Finally is { } fin && InBlock(fin) is { } finallyBody ? guarded with { Finally = finallyBody } : null;
                case StructuredStatement.Switch selection:
                    for (var at = 0; at < selection.Cases.Length; at++)
                    {
                        if (InBlock(selection.Cases[at].Body) is { } caseBody)
                        {
                            return selection with { Cases = selection.Cases.SetItem(at, selection.Cases[at] with { Body = caseBody }) };
                        }
                    }

                    return InBlock(selection.Default) is { } fallback ? selection with { Default = fallback } : null;
                default:
                    return null;
            }
        }

        private static bool IsVectorOperator(SemanticExpression.Call call) =>
            call is { Receiver: null, Method.Name: "op_Addition" or "op_Subtraction" or "op_Multiply" or "op_Division", Method.DeclaringType: { Namespace: "UnityEngine", Name: "Vector2" or "Vector3" or "Vector4" } }
            && KnownPureCalls.IsPure(call);

        /// <summary>整句只有这颗构造读 t、读的都是分量，展开之后整颗收得成运算时，给出换好的语句。</summary>
        private SemanticStatement? Expanded(SemanticStatement statement, SemanticExpression.Local temporary, SemanticExpression.Call computed)
        {
            var reads = 0;
            var replaced = 0;
            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                reads += SemanticExpressionWalk.All(root).OfType<SemanticExpression.Local>().Count(local => local.Id == temporary.Id);
            }

            if (reads == 0 || reads + 1 != _mentions.GetValueOrDefault(temporary.Id))
            {
                return null;
            }

            if (NextMutatesComputedBeforeCreated(statement, computed, temporary.Id))
            {
                return null;
            }

            var failed = false;
            var result = SemanticExpressionRewrite.Statement(statement, expression =>
            {
                if (expression is not SemanticExpression.NewObject { Members.IsDefault: true } created
                    || !SemanticExpressionWalk.All(created).OfType<SemanticExpression.Local>().Any(local => local.Id == temporary.Id))
                {
                    return expression;
                }

                var arguments = created.Arguments.Select(argument => SemanticExpressionRewrite.Expression(argument, inner =>
                {
                    if (inner is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local owner } component && owner.Id == temporary.Id)
                    {
                        // 写不成分量上的运算就不展开：这一处还读 t，t 的定义不能删。
                        if (Project(computed, component) is { } projected)
                        {
                            replaced++;
                            return projected;
                        }

                        failed = true;
                    }

                    return inner;
                })).ToImmutableArray();
                var expanded = created with { Arguments = arguments };
                if (lifter.TryLift(expanded) is not { } lifted)
                {
                    failed = true;
                    return expression;
                }

                return lifted;
            });
            return !failed && replaced == reads && !ReferenceEquals(result, statement) ? result : null;
        }

        private static bool NextMutatesComputedBeforeCreated(
            SemanticStatement statement,
            SemanticExpression.Call computed,
            int temporaryId)
        {
            var computedNodes = SemanticExpressionWalk.All(computed).ToArray();
            var readLocals = computedNodes.OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
            var readParams = computedNodes.OfType<SemanticExpression.Parameter>().Select(p => p.Index).ToHashSet();
            var readsMemory = computedNodes.Any(node => node is
                SemanticExpression.Field { IsStatic: false }
                or SemanticExpression.Field { IsStatic: true }
                or SemanticExpression.ArrayElement
                or SemanticExpression.Dereference
                || (node is SemanticExpression.Call call && !KnownPureCalls.IsPure(call)));

            var mutated = StructuredLocalWrites.MutatedVariablesOf(statement);
            if (mutated.Anything
                || readLocals.Any(mutated.Locals.Contains)
                || readParams.Any(mutated.Parameters.Contains))
            {
                return true;
            }

            if (!readsMemory)
            {
                return false;
            }

            // 如果 statement 在赋值目标寻址或其他非临时构造位置会写内存，则 computed 中的堆读不能安全推迟到 statement 中。
            if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local })
            {
                return true;
            }

            return SemanticExpressionWalk.All(statement).Any(node =>
                (node is SemanticExpression.Call call && !KnownPureCalls.IsPure(call) && !KnownPureCalls.IsReadOnly(call) && call.InlinedAccessor != InlinedAccessorKind.Getter)
                || (node is SemanticExpression.NewObject created
                    && !SemanticExpressionWalk.All(created).OfType<SemanticExpression.Local>().Any(l => l.Id == temporaryId)
                    && !KnownPureCalls.IsPure(created))
                || node is SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.AddressOf or SemanticExpression.Lambda
                || (node is SemanticExpression.Unary
                {
                    Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                        or "&" or "ref" or "out" or "byref" or "address_of" or "addressof"
                }));
        }

        /// <summary>向量运算结果的一个分量写成分量上的运算。</summary>
        internal static SemanticExpression? Project(SemanticExpression vector, SemanticExpression.Field component)
        {
            switch (vector)
            {
                case SemanticExpression.Call { Method.Name: var additive } sum when additive is "op_Addition" or "op_Subtraction"
                    && sum.Arguments.Length == 2
                    && Project(sum.Arguments[0], component) is { } left
                    && Project(sum.Arguments[1], component) is { } right:
                    return new SemanticExpression.Binary(additive == "op_Addition" ? "+f" : "-f", left, right, component.Type, component.Evidence);
                case SemanticExpression.Call { Method.Name: var multiplicative } scaled when multiplicative is "op_Multiply" or "op_Division"
                    && scaled.Arguments.Length == 2
                    && scaled.Arguments[1].Type is TypeConstraint.Float
                    && Project(scaled.Arguments[0], component) is { } scaledLeft:
                    return new SemanticExpression.Binary(multiplicative == "op_Multiply" ? "*f" : "/f", scaledLeft, scaled.Arguments[1], component.Type, component.Evidence);
                case SemanticExpression.Call { Method.Name: "op_Multiply" } factor when factor.Arguments.Length == 2
                    && factor.Arguments[0].Type is TypeConstraint.Float
                    && Project(factor.Arguments[1], component) is { } factorRight:
                    return new SemanticExpression.Binary("*f", factor.Arguments[0], factorRight, component.Type, component.Evidence);
                // 标量运算的操作数是整颗值（s0 上的 `fmul`，首 lane 寄存器按约定代表整颗 HFA）：读的是它的这个分量。
                case SemanticExpression.Binary { Operator: "+f" or "-f" or "*f" or "/f" } scalar:
                    var scalarLeft = scalar.Left.Type is TypeConstraint.ManagedValue ? Project(scalar.Left, component) : scalar.Left;
                    var scalarRight = scalar.Right.Type is TypeConstraint.ManagedValue ? Project(scalar.Right, component) : scalar.Right;
                    return scalarLeft is null || scalarRight is null ? null : scalar with { Left = scalarLeft, Right = scalarRight, Type = component.Type };
                case SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field:
                    return component with { Receiver = vector };
                case SemanticExpression.Call accessor when InlinedAccessorPurity.IsPureLoad(accessor):
                    return component with { Receiver = vector };
                default:
                    return null;
            }
        }
    }

    /// <summary>
    /// 分量局部有几处定义时也拼回一颗向量：源码里 <c>Vector3 r = Vector3.Cross(d, Vector3.up); if (r.sqrMagnitude &lt;= e) r = Vector3.Cross(d, Vector3.right);</c>
    /// 被 SROA 拆成三个各有两处赋值的标量，以 <see cref="Regrouping"/> 的单赋值判据永远收不回来，后面的 Normalize / Lerp 也就都看不见整颗值。
    /// 这几个局部的每一处定义都成组出现时，它们从头到尾就是同一颗向量的各个分量：每组写成一次整颗赋值，所有读换成 <c>g.x</c>。
    /// 判据：
    /// <list type="bullet">
    /// <item>每个分量的全部写都是块里的普通赋值，不在 lambda 里出现，定义在同一张语句表里能按一格一个地切成窗口；</item>
    /// <item>至少一个窗口是真正的向量运算（<see cref="Lifter.Vector"/>），别的窗口要么也是，要么每个分量都是没有副作用的值（写成构造）；</item>
    /// <item>窗口内的其它语句不读这几个分量（读到的是写了一半的状态）、不改窗口的值读的东西、没有标签和跳转；</item>
    /// <item>后面的分量不读同一窗口里先写的分量：整颗赋值里读到的都是旧值。</item>
    /// </list>
    /// 窗口外的读换成 <c>g.x</c> 值不变：这几个局部总是一起变，任何窗口之外的时刻 g 的各分量就是它们各自的值。
    /// </summary>
    private sealed class WebRegrouping(Lifter lifter, StructuredStatement.Block body, Census census, StructuredLocalNumbering numbering)
    {
        private readonly record struct Definition(StructuredStatement.Block Block, int Index, SemanticExpression.Local Local, SemanticExpression Value);

        private sealed record Tuple(TypeKey Type, TypeConstraint VectorType, string[] Names, FieldKey[] Keys, TypeConstraint.Float Scalar)
        {
            public Definition?[] Members { get; } = new Definition?[Names.Length];
        }

        private readonly Dictionary<int, List<Definition>> _definitions = [];

        private readonly List<StructuredStatement.Block> _blocks = [];

        private readonly HashSet<int> _inLambdas =
        [
            .. StructuredExpressionWalk.All(body)
                .OfType<SemanticExpression.Lambda>()
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
        ];

        public StructuredStatement.Block? Rewrite()
        {
            Collect(body);
            if (!_definitions.Values.Any(list => list.Count > 1))
            {
                return null;
            }

            foreach (var block in _blocks)
            {
                if ((ByOperation(block) ?? ByTemplate(block)) is { } rewritten)
                {
                    return rewritten;
                }
            }

            return ByConstruction();
        }

        /// <summary>
        /// 没有哪个窗口是认得出的运算（各分量是彼此无关的算式、常量）：读它们的构造 <c>new T(x, y, z)</c> 本身就是这几个局部属于同一颗 T 的证据。
        /// 各臂成组赋值、汇合之后才构造（<c>if (d &lt;= e) { x = 0; y = 0; z = 0; } else { x = dx / d; … } return new Vector3(x, y, z);</c>）源码里就是一颗值。
        /// </summary>
        private StructuredStatement.Block? ByConstruction()
        {
            foreach (var created in StructuredExpressionWalk.All(body).OfType<SemanticExpression.NewObject>())
            {
                if (lifter.Shape(created.ObjectType) is not { } shape
                    || shape.Names.Length != created.Arguments.Length
                    || created.Arguments.Any(argument => argument is not SemanticExpression.Local { Type: TypeConstraint.Float { Width: var width } } local
                        || width != shape.Scalar.Width
                        || !Eligible(local.Id)))
                {
                    continue;
                }

                var seed = new Tuple(created.ObjectType, created.Type, shape.Names, shape.Keys, shape.Scalar);
                for (var slot = 0; slot < shape.Names.Length; slot++)
                {
                    seed.Members[slot] = _definitions[((SemanticExpression.Local)created.Arguments[slot]).Id][0];
                }

                if (Regroup(seed, null) is { } rewritten)
                {
                    return rewritten;
                }
            }

            return null;
        }

        private void Collect(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Block block:
                    _blocks.Add(block);
                    for (var index = 0; index < block.Statements.Length; index++)
                    {
                        if (block.Statements[index] is StructuredStatement.Semantic
                            {
                                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.Float } local, Value: var value }
                            })
                        {
                            if (!_definitions.TryGetValue(local.Id, out var list))
                            {
                                _definitions[local.Id] = list = [];
                            }

                            list.Add(new Definition(block, index, local, value));
                        }
                        else
                        {
                            Collect(block.Statements[index]);
                        }
                    }

                    break;
                case StructuredStatement.If conditional:
                    Collect(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Collect(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.For loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    Collect(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    Collect(scope.Body);
                    break;
                case StructuredStatement.Switch selection:
                    selection.Cases.ToList().ForEach(item => Collect(item.Body));
                    Collect(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    Collect(guarded.Body);
                    Collect(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            Collect(clause.Body);
                        }
                    }

                    if (guarded.Finally is { } fin)
                    {
                        Collect(fin);
                    }

                    break;
            }
        }

        /// <summary>全部的写都是块里的普通赋值（计数对得上 <see cref="Census.Writes"/>），不在 lambda 里出现。</summary>
        private bool Eligible(int id) =>
            !_inLambdas.Contains(id)
            && _definitions.TryGetValue(id, out var list)
            && census.Writes.GetValueOrDefault(id) == list.Count;

        private Definition? Candidate(StructuredStatement.Block block, int index) =>
            block.Statements[index] is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.Float } local, Value: var value }
            }
            && Eligible(local.Id)
                ? new Definition(block, index, local, value)
                : null;

        private static int Width(SemanticExpression.Local local) => ((TypeConstraint.Float)local.Type).Width;

        private StructuredStatement.Block? ByOperation(StructuredStatement.Block block)
        {
            var open = new Dictionary<string, Tuple>(StringComparer.Ordinal);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (Candidate(block, index) is not { } definition
                    || lifter.Slot(definition.Value) is not { } slot
                    || lifter.Shape(slot.Type) is not { } shape
                    || shape.Scalar.Width != Width(definition.Local)
                    || (uint)slot.Slot >= (uint)shape.Names.Length)
                {
                    continue;
                }

                if (!open.TryGetValue(slot.Skeleton, out var tuple)
                    || (uint)slot.Slot >= (uint)tuple.Members.Length)
                {
                    tuple = new Tuple(slot.Type, slot.VectorType, shape.Names, shape.Keys, shape.Scalar);
                    open[slot.Skeleton] = tuple;
                }

                tuple.Members[slot.Slot] = definition;
                if (!tuple.Members.All(member => member is not null))
                {
                    continue;
                }

                open.Remove(slot.Skeleton);
                var parts = tuple.Members.Select(member => member!.Value.Value).ToArray();
                if (lifter.Vector(parts, tuple.Type, tuple.Names, tuple.Scalar, tuple.VectorType, block.Statements[index].Evidence) is { } lifted
                    && lifted is not SemanticExpression.NewObject
                    && Regroup(tuple, lifted) is { } rewritten)
                {
                    return rewritten;
                }
            }

            return null;
        }

        private StructuredStatement.Block? ByTemplate(StructuredStatement.Block block)
        {
            var open = new List<(ValueFunctionTemplate Template, Tuple Tuple, ImmutableDictionary<(int Parameter, string Path), SemanticExpression> Bindings)>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (Candidate(block, index) is not { } definition)
                {
                    continue;
                }

                foreach (var template in lifter.VectorTemplates(definition.Value))
                {
                    if (template.Returns is not TypeConstraint.ManagedValue { Type: var type } vector
                        || lifter.Shape(type) is not { } shape
                        || shape.Scalar.Width != Width(definition.Local))
                    {
                        continue;
                    }

                    var joined = false;
                    for (var slot = 0; slot < shape.Names.Length && !joined; slot++)
                    {
                        for (var at = 0; at <= open.Count && !joined; at++)
                        {
                            var (tuple, bindings) = at < open.Count
                                ? (open[at].Template == template && (uint)slot < (uint)open[at].Tuple.Members.Length && open[at].Tuple.Members[slot] is null ? open[at].Tuple : null, open[at].Bindings)
                                : (new Tuple(type, vector, shape.Names, shape.Keys, shape.Scalar), ImmutableDictionary<(int Parameter, string Path), SemanticExpression>.Empty);
                            if (tuple is null || lifter.Extend(template, slot, definition.Value, bindings) is not { } extended)
                            {
                                continue;
                            }

                            tuple.Members[slot] = definition;
                            joined = true;
                            if (at < open.Count)
                            {
                                open[at] = (template, tuple, extended);
                            }
                            else
                            {
                                open.Add((template, tuple, extended));
                                at = open.Count - 1;
                            }

                            if (tuple.Members.All(member => member is not null))
                            {
                                open.RemoveAt(at);
                                if (lifter.Bind(template, extended, block.Statements[index].Evidence) is { } arguments
                                    && Regroup(tuple, Lifter.Invoke(template, arguments, vector, block.Statements[index].Evidence)) is { } rewritten)
                                {
                                    return rewritten;
                                }
                            }
                        }
                    }
                }
            }

            return null;
        }

        private sealed record Site(ImmutableHashSet<int> Indices, int First, SemanticExpression Value, EvidenceSet Evidence);

        private StructuredStatement.Block? Regroup(Tuple seed, SemanticExpression? lifted)
        {
            var members = seed.Members.Select(member => member!.Value).ToArray();
            var ids = members.Select(member => member.Local.Id).ToArray();
            if (ids.Distinct().Count() != ids.Length
                || ids.All(id => _definitions[id].Count == 1))
            {
                return null;
            }

            var sites = new Dictionary<StructuredStatement.Block, List<Site>>(ReferenceEqualityComparer.Instance);
            foreach (var group in ids.SelectMany(id => _definitions[id]).GroupBy(definition => definition.Block, ReferenceEqualityComparer.Instance))
            {
                var block = (StructuredStatement.Block)group.Key!;
                var ordered = group.OrderBy(definition => definition.Index).ToList();
                if (ordered.Count % ids.Length != 0)
                {
                    return null;
                }

                var list = new List<Site>();
                for (var start = 0; start < ordered.Count; start += ids.Length)
                {
                    var window = ordered.GetRange(start, ids.Length);
                    if (window.Select(definition => definition.Local.Id).Distinct().Count() != ids.Length)
                    {
                        return null;
                    }

                    var isSeed = ReferenceEquals(block, members[0].Block) && window.Any(definition => definition.Index == members[0].Index);
                    if (Value(window, ids, seed, isSeed ? lifted : null) is not { } value
                        || !WindowHolds(block, window, value, ids))
                    {
                        return null;
                    }

                    list.Add(new Site(
                        [.. window.Select(definition => definition.Index)],
                        window[0].Index,
                        value,
                        block.Statements[window[0].Index].Evidence));
                }

                sites[block] = list;
            }

            if (numbering.Allocate(ids[0]) is not { } id)
            {
                return null;
            }

            var evidence = members[0].Local.Evidence;
            var vector = new SemanticExpression.Local(id, null, seed.VectorType, evidence);
            var reads = ids
                .Select((local, slot) => (local, Read: (SemanticExpression)new SemanticExpression.Field(seed.Keys[slot], vector, false, members[slot].Local.Type, evidence)))
                .ToDictionary(item => item.local, item => item.Read);
            var regrouped = Replace(body, sites, vector);
            return StructuredExpressionMap.Map(regrouped, expression =>
                expression is SemanticExpression.Local local && reads.TryGetValue(local.Id, out var read) ? read : expression);
        }

        /// <summary>这个窗口的整颗值：种子窗口是认出来的运算；别的窗口先认运算，认不出而各分量都没有副作用时写成构造。</summary>
        private SemanticExpression? Value(List<Definition> window, int[] ids, Tuple seed, SemanticExpression? lifted)
        {
            if (lifted is not null)
            {
                return lifted;
            }

            var parts = ids.Select(id => window.First(definition => definition.Local.Id == id).Value).ToArray();
            var evidence = parts[0].Evidence;
            // 作用域提升给的占位（各臂才赋值的局部）：整颗也是占位（Uninitialized / Default）。
            if (parts.All(part => part is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.Length: 0 })
                || parts.All(part => part is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }))
            {
                return ((SemanticExpression.RuntimeIntrinsic)parts[0]) with { Type = seed.VectorType };
            }

            if (lifter.Vector(parts, seed.Type, seed.Names, seed.Scalar, seed.VectorType, evidence) is { } value and not SemanticExpression.NewObject)
            {
                return value;
            }

            if (parts.All(Lifter.IsSideEffectFree))
            {
                return new SemanticExpression.NewObject(seed.Type, [.. parts], seed.VectorType, evidence);
            }

            // 连续无插队语句的窗口里，至多 1 个分量含无接收者直接调用（如 `SystemInfo.graphicsUVStartsAtTop ? ... : ...`），
            // 其余分量只读栈上/值类型纯值（不抛且不别名堆），整颗构造保持精确求值一次且不重排副作用。
            if (window[^1].Index - window[0].Index + 1 == window.Count)
            {
                var nonPure = 0;
                var allSafe = true;
                foreach (var part in parts)
                {
                    if (Lifter.IsSideEffectFree(part))
                    {
                        if (!IsStackPure(part))
                        {
                            allSafe = false;
                            break;
                        }
                    }
                    else if (IsPlainValue(SemanticExpressionWalk.All(part)))
                    {
                        nonPure++;
                    }
                    else
                    {
                        allSafe = false;
                        break;
                    }
                }

                if (allSafe && nonPure <= 1)
                {
                    return new SemanticExpression.NewObject(seed.Type, [.. parts], seed.VectorType, evidence);
                }
            }

            return null;
        }

        private static bool IsStackPure(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).All(node => node is SemanticExpression.Constant
                or SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Binary or SemanticExpression.Unary
                or SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.Length: 0 }
                or SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments.Length: 3 }
                || node is SemanticExpression.Field field && StructuredLocalWrites.StackRoot(field) is not null);

        private bool WindowHolds(StructuredStatement.Block block, List<Definition> window, SemanticExpression value, int[] ids)
        {
            // 后面的分量读到了同一窗口里先写的分量：整颗赋值里它读的是旧值。
            var written = new HashSet<int>();
            foreach (var definition in window)
            {
                if (SemanticExpressionWalk.All(definition.Value).OfType<SemanticExpression.Local>().Any(local => written.Contains(local.Id)))
                {
                    return false;
                }

                written.Add(definition.Local.Id);
            }

            var reads = SemanticExpressionWalk.All(value).ToArray();
            if (!IsPlainValue(reads))
            {
                return false;
            }

            var locals = reads.OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
            var roots = reads.Where(node => node is SemanticExpression.Local or SemanticExpression.Parameter).ToArray();
            var heap = reads.Any(node => node is SemanticExpression.ArrayElement or SemanticExpression.Call
                || node is SemanticExpression.Field field && StructuredLocalWrites.StackRoot(field) is null);
            var indices = window.Select(definition => definition.Index).ToHashSet();
            for (var index = window[0].Index + 1; index < window[^1].Index; index++)
            {
                if (indices.Contains(index))
                {
                    continue;
                }

                var statement = block.Statements[index];
                if (StructuredLabels.ContainsJumpOrLabel(statement)
                    || StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(local => ids.Contains(local.Id))
                    || heap && (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var assignedValue } }
                                || !Regrouping.OnlyComputes(assignedValue))
                            && !Lifter.WritesOnlyOtherFields(statement, reads)
                    || StructuredExpressionWalk.All(statement).Any(node => roots.Any(root => SameRoot(node, root)))
                        && (statement is not StructuredStatement.Semantic { Statement: var semantic }
                            || roots.Any(root => StructuredLocalWrites.Writes(semantic, node => SameRoot(node, root)))
                            || roots.Any(root => StructuredLocalWrites.HandsOut(semantic, root))))
                {
                    return false;
                }
            }

            return true;
        }

        /// <summary>只有读与算术（含值类型的运算符与纯值函数）：挪到最早那句求值看不出差别。</summary>
        private static bool IsPlainValue(IEnumerable<SemanticExpression> reads) =>
            reads.All(node => node is SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.NewObject
                or SemanticExpression.Call { Receiver: null, Dispatch: CallDispatch.Direct }
                or SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default", Arguments.Length: 0 }
                or SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments.Length: 3 }
                || node is SemanticExpression.Call && Lifter.IsSideEffectFree(node));

        private static bool SameRoot(SemanticExpression node, SemanticExpression root) =>
            node is SemanticExpression.Local local && root is SemanticExpression.Local other && local.Id == other.Id
            || node is SemanticExpression.Parameter parameter && root is SemanticExpression.Parameter which && parameter.Index == which.Index;

        private static StructuredStatement.Block Replace(
            StructuredStatement.Block block,
            Dictionary<StructuredStatement.Block, List<Site>> sites,
            SemanticExpression.Local vector)
        {
            StructuredStatement Inner(StructuredStatement statement) =>
                statement switch
                {
                    StructuredStatement.Block nested => Replace(nested, sites, vector),
                    StructuredStatement.If conditional => conditional with
                    {
                        Then = Replace(conditional.Then, sites, vector),
                        Else = conditional.Else is { } otherwise ? Replace(otherwise, sites, vector) : null
                    },
                    StructuredStatement.While loop => loop with { Body = Replace(loop.Body, sites, vector) },
                    StructuredStatement.DoWhile loop => loop with { Body = Replace(loop.Body, sites, vector) },
                    StructuredStatement.For loop => loop with { Body = Replace(loop.Body, sites, vector) },
                    StructuredStatement.ForEach loop => loop with { Body = Replace(loop.Body, sites, vector) },
                    StructuredStatement.Using scope => scope with { Body = Replace(scope.Body, sites, vector) },
                    StructuredStatement.Switch selection => selection with
                    {
                        Cases = [.. selection.Cases.Select(item => item with { Body = Replace(item.Body, sites, vector) })],
                        Default = Replace(selection.Default, sites, vector)
                    },
                    StructuredStatement.Try guarded => guarded with
                    {
                        Body = Replace(guarded.Body, sites, vector),
                        Handler = Replace(guarded.Handler, sites, vector),
                        Catches = guarded.Catches.IsDefault
                            ? guarded.Catches
                            : [.. guarded.Catches.Select(clause => clause with { Body = Replace(clause.Body, sites, vector) })],
                        Finally = guarded.Finally is { } fin ? Replace(fin, sites, vector) : null
                    },
                    _ => statement
                };

            sites.TryGetValue(block, out var here);
            var output = new List<StructuredStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var site = here?.FirstOrDefault(item => item.Indices.Contains(index));
                if (site is null)
                {
                    output.Add(Inner(block.Statements[index]));
                }
                else if (site.First == index)
                {
                    output.Add(new StructuredStatement.Semantic(new SemanticStatement.Assign(vector, site.Value, site.Evidence), site.Evidence));
                }
            }

            return block with { Statements = [.. output] };
        }
    }

    /// <summary>
    /// 分量拼回整颗值之后，同一套向量数学才看得出来：平方和与开方交给语义层认 <c>sqrMagnitude</c> / <c>magnitude</c> / <c>Distance</c> / <c>Dot</c> 的同一份逻辑
    /// （那几趟跑的时候分量还是散的标量），<c>m &lt;= 1e-5 ? 0 : v / m</c> 的两臂写回 <c>v.normalized</c>。
    /// </summary>
    private static class ComponentMath
    {
        public static StructuredStatement.Block Fold(
            StructuredStatement.Block body,
            SemanticMethod owner,
            Dictionary<int, SemanticExpression> aliases,
            IMethodDeclarationLookup? methods)
        {
            var (values, writes) = Scan(body);
            var folded = StructuredExpressionMap.Map(body, expression => Squares(expression, owner, aliases, values, writes, methods));
            return Normalized(folded, values, writes);
        }

        private static SemanticExpression Squares(
            SemanticExpression expression,
            SemanticMethod owner,
            Dictionary<int, SemanticExpression> aliases,
            Dictionary<int, SemanticExpression> values,
            Dictionary<int, int> writes,
            IMethodDeclarationLookup? methods)
        {
            // 自底向上先收了里面的平方和：Sqrt(v.sqrMagnitude) 就是 v.magnitude。
            if (expression is SemanticExpression.Call { Method.Name: "Sqrt", Arguments: [SemanticExpression.Call { Method: { Name: "get_sqrMagnitude" } squared, Receiver: not null, Arguments.Length: 0 } inner] }
                && DeclaresGetter(methods, squared.DeclaringType, "get_magnitude"))
            {
                return inner with { Method = new MethodKey(squared.DeclaringType, "get_magnitude"), DisplayName = "get_magnitude", Type = expression.Type };
            }

            // 平方和收成 sqrMagnitude 之后，再和 kEpsilon² 比就是 Vector2/3/4 的 operator==（与语义层同一份判据，那时分量还是散的：
            // DOTween DOSpiral 的 `axis == Vector3.zero`，Nullable<Vector3> 按两个通用寄存器传进来，分量到最后才落到 GetValueOrDefault 上）。
            if (expression is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" } compare
                && (compare.Left is SemanticExpression.Call { Method.Name: "get_sqrMagnitude" } || compare.Right is SemanticExpression.Call { Method.Name: "get_sqrMagnitude" })
                && Through(expression, owner, method => Vector3MagnitudeFolding.Apply(method).Method) is SemanticExpression.Binary { Operator: "==" or "!=" } equality)
            {
                return equality;
            }

            // 目标局部的类型可能还是寄存器上的（首 lane 代表整颗值）：看臂里除出来的那颗。
            if (expression is SemanticExpression.RuntimeIntrinsic { Arguments: [var condition, var whenTrue, var whenFalse] } vectorSelect
                && SemanticSubstitution.IsSelect(vectorSelect.Name)
                && (vectorSelect.Type is TypeConstraint.ManagedValue ? vectorSelect.Type : whenTrue.Type is TypeConstraint.ManagedValue ? whenTrue.Type : whenFalse.Type) is TypeConstraint.ManagedValue { Type: var vectorType } selected
                && TryNormalizedValue(condition, whenTrue, whenFalse, vectorType, values, writes, selected, vectorSelect.Evidence) is { } normalized)
            {
                return normalized;
            }

            // 夹取的一层被 clang 并成 fminnm 时，只有代进同一个式子之后才看得出两层是一回事。
            if (expression is SemanticExpression.RuntimeIntrinsic { Arguments: [_, _, _], Type: TypeConstraint.Float } select
                && SemanticSubstitution.IsSelect(select.Name)
                && select.Arguments.Skip(1).Any(arm => arm is SemanticExpression.Call { DisplayName: "Min" or "Max" }))
            {
                return Through(expression, owner, method => FloatClampFolding.Apply(method).Method);
            }

            if (expression is not (SemanticExpression.Binary { Operator: "+f" } or SemanticExpression.Call { Method.Name: "Sqrt" }))
            {
                return expression;
            }

            // 平方和里读的 dy 是 `float dy = t.y - s.y;`：比对时代进去；认不出来时原样留着局部。
            var expanded = SemanticExpressionMap.Map(expression, node =>
                node is SemanticExpression.Local local && aliases.TryGetValue(local.Id, out var aliased) ? aliased : node);
            // 那几趟按字段名认，写回的是 Unity 向量的方法：别的类型上同名字段的和不算（它不一定有 Dot）。
            if (SemanticExpressionWalk.All(expanded).Count(node => node is SemanticExpression.Field
                {
                    Key: { Name: "x" or "y" or "z" or "w", DeclaringType: { Namespace: "UnityEngine", Name: "Vector2" or "Vector3" or "Vector4" } }
                }) < 2)
            {
                return expression;
            }

            SemanticExpression Fold(SemanticExpression value) =>
                Through(value, owner, method => Vector3DotFolding.Apply(Vector3MagnitudeFolding.Apply(method).Method).Method);
            var result = Fold(expanded);
            // 没认出来就原样留着局部：代进去的那份式子长得多。
            if (ReferenceEquals(result, expanded) || StructuralEquality.Equal(result, expanded))
            {
                return expression;
            }

            // 认出来的只是代进来的某一份式子自己里面的平方和（`surfaceDot = Clamp01(n.x * d.x + …) * …` 被代进每个用到它的式子）：
            // 那份式子在它自己的定义处照样会收，这里还原成局部；不然一份式子被抄进每个用处（sa VehicleDamage.DamageApplication）。
            // 被认出的式子吃掉了的局部（`dx * dx + dy * dy` 里的 dy）在结果里已经不是原样，不还原。
            var expansions = SemanticExpressionWalk.All(expression)
                .OfType<SemanticExpression.Local>()
                .Where(local => aliases.ContainsKey(local.Id))
                .DistinctBy(local => local.Id)
                .SelectMany(local => new[] { (Value: aliases[local.Id], Local: local), (Value: Fold(aliases[local.Id]), Local: local) })
                .ToList();
            // 这次新认出的点积 / 模长直接拿来作实参的那一份是被模式吃掉的（`Dot(forward, transformedSample.forward)` 的第二个），照旧代在里面。
            static bool IsFolded(SemanticExpression node) =>
                node is SemanticExpression.Call { Method.Name: "Dot" or "Distance" or "get_magnitude" or "get_sqrMagnitude" };
            var existing = SemanticExpressionWalk.All(expanded).Where(IsFolded).ToList();
            var consumed = SemanticExpressionWalk.All(result)
                .Where(node => IsFolded(node) && !existing.Any(old => StructuralEquality.Equal(old, node)))
                .Cast<SemanticExpression.Call>()
                .SelectMany(call => call.Receiver is { } receiver ? call.Arguments.Prepend(receiver) : call.Arguments)
                .ToList();
            var collapsed = SemanticExpressionMap.Map(result, node =>
                node is not SemanticExpression.Local
                && !consumed.Any(argument => StructuralEquality.Equal(argument, node))
                && expansions.FirstOrDefault(expansion => StructuralEquality.Equal(expansion.Value, node)) is { Local: { } local }
                    ? local
                    : node);
            return StructuralEquality.Equal(collapsed, expression) ? expression : collapsed;
        }

        /// <summary>语义层按语句认的折叠用在一个式子上：包成只有这一句的方法体。</summary>
        private static SemanticExpression Through(SemanticExpression expression, SemanticMethod owner, Func<SemanticMethod, SemanticMethod> fold)
        {
            var method = new SemanticMethod(owner.Method, owner.IsStatic, owner.ReturnType, owner.Parameters) { EntryBlockId = 0 };
            method.AddBlock(new SemanticBlock(0, [new SemanticStatement.Expression(expression, expression.Evidence)], []));
            return fold(method).Blocks[0].Statements[0] is SemanticStatement.Expression { Value: var value } ? value : expression;
        }

        private static (Dictionary<int, SemanticExpression> Values, Dictionary<int, int> Writes) Scan(StructuredStatement.Block body)
        {
            var census = Count(body);
            return (census.Values, census.Writes);
        }

        private static StructuredStatement.Block Normalized(
            StructuredStatement.Block body,
            Dictionary<int, SemanticExpression> values,
            Dictionary<int, int> writes)
        {
            var changed = false;
            StructuredStatement.Block Visit(StructuredStatement.Block block)
            {
                var output = new List<StructuredStatement>(block.Statements.Length);
                var fieldValues = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
                foreach (var statement in block.Statements)
                {
                    var current = statement;
                    if (fieldValues.Count > 0 && current is StructuredStatement.Semantic semantic)
                    {
                        var mapped = SemanticExpressionMap.Map(semantic.Statement, expr =>
                            expr is SemanticExpression.RuntimeIntrinsic { Arguments: [var cond, var whenTrue, var whenFalse] } vectorSelect
                            && SemanticSubstitution.IsSelect(vectorSelect.Name)
                            && (vectorSelect.Type is TypeConstraint.ManagedValue ? vectorSelect.Type : whenTrue.Type is TypeConstraint.ManagedValue ? whenTrue.Type : whenFalse.Type) is TypeConstraint.ManagedValue { Type: var vectorType } selected
                            && TryNormalizedValue(cond, whenTrue, whenFalse, vectorType, values, writes, selected, vectorSelect.Evidence, fieldValues) is { } normalized
                                ? normalized
                                : expr);
                        if (!ReferenceEquals(mapped, semantic.Statement))
                        {
                            current = semantic with { Statement = mapped };
                            changed = true;
                        }
                    }

                    var next = current switch
                    {
                        StructuredStatement.If conditional when TryDiamond(conditional, values, writes, fieldValues) is { } assigned => assigned,
                        StructuredStatement.Block nested => Visit(nested),
                        StructuredStatement.If conditional => conditional with
                        {
                            Then = Visit(conditional.Then),
                            Else = conditional.Else is { } otherwise ? Visit(otherwise) : null
                        },
                        StructuredStatement.While loop => loop with { Body = Visit(loop.Body) },
                        StructuredStatement.DoWhile loop => loop with { Body = Visit(loop.Body) },
                        StructuredStatement.For loop => loop with { Body = Visit(loop.Body) },
                        StructuredStatement.ForEach loop => loop with { Body = Visit(loop.Body) },
                        StructuredStatement.Using scope => scope with { Body = Visit(scope.Body) },
                        StructuredStatement.Switch selection => selection with
                        {
                            Cases = [.. selection.Cases.Select(item => item with { Body = Visit(item.Body) })],
                            Default = Visit(selection.Default)
                        },
                        StructuredStatement.Try guarded => guarded with
                        {
                            Body = Visit(guarded.Body),
                            Handler = Visit(guarded.Handler),
                            Catches = guarded.Catches.IsDefault
                                ? guarded.Catches
                                : [.. guarded.Catches.Select(clause => clause with { Body = Visit(clause.Body) })],
                            Finally = guarded.Finally is { } fin ? Visit(fin) : null
                        },
                        _ => current
                    };
                    changed |= current is StructuredStatement.If && next is StructuredStatement.Semantic;
                    output.Add(next);

                    // 顺着直行块跟踪 `this.f = E`（例如 Unity 6000 的 `m_Direction = direction; m_Direction.Normalize();`），
                    // 遇到控制流、内存写、接收者/被引用变量写或副作用就精确失效/清空。
                    if (next is StructuredStatement.Semantic { Statement: var emitted })
                    {
                        if (HasFieldAliasBarrier(emitted))
                        {
                            fieldValues.Clear();
                        }
                        else
                        {
                            InvalidateFieldValues(emitted, fieldValues);
                            if (emitted is SemanticStatement.Assign
                                {
                                    Target: SemanticExpression.Field { IsStatic: false, Receiver: { } owner, Key.Name: var fieldName },
                                    Value: var storedValue
                                }
                                && FieldAliasKey(owner, fieldName) is { } aliasKey
                                && !SemanticExpressionWalk.All(storedValue).OfType<SemanticExpression.Field>().Any(f =>
                                    f.Key.Name == fieldName || (!f.IsStatic && f.Receiver is { } rec && StructuralEquality.Equal(rec, owner))))
                            {
                                fieldValues[aliasKey] = storedValue;
                            }
                        }
                    }
                    else
                    {
                        fieldValues.Clear();
                    }
                }

                return block with { Statements = [.. output] };
            }

            var result = Visit(body);
            return changed ? result : body;
        }

        private static bool HasFieldAliasBarrier(SemanticStatement statement)
        {
            if (statement is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence)
            {
                return true;
            }

            return SemanticExpressionWalk.All(statement).Any(node => node switch
            {
                SemanticExpression.Call call => !KnownPureCalls.IsPure(call)
                    && !KnownPureCalls.IsPureValueGetter(call)
                    && call.InlinedAccessor != InlinedAccessorKind.Getter,
                SemanticExpression.NewObject created => !KnownPureCalls.IsPure(created),
                SemanticExpression.NewArray or SemanticExpression.Await or SemanticExpression.AddressOf or SemanticExpression.Lambda => true,
                SemanticExpression.Unary
                {
                    Operator: "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                        or "&" or "ref" or "out" or "byref" or "address_of" or "addressof"
                } => true,
                SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic.Name.StartsWith("store.", StringComparison.Ordinal)
                    || intrinsic.Name.StartsWith("atomic.", StringComparison.Ordinal)
                    || intrinsic.Name == "address_of",
                _ => false
            });
        }

        private static void InvalidateFieldValues(SemanticStatement statement, Dictionary<string, SemanticExpression> fieldValues)
        {
            if (fieldValues.Count == 0)
            {
                return;
            }

            var mutated = StructuredLocalWrites.MutatedVariablesOf(statement);
            if (mutated.Anything)
            {
                fieldValues.Clear();
                return;
            }

            string? writtenFieldName = null;
            var writesAnyHeap = false;
            if (statement is SemanticStatement.Assign { Target: var target })
            {
                if (target is SemanticExpression.Field writtenField)
                {
                    writtenFieldName = writtenField.Key.Name;
                    // 若写入的是 owner.field.sub，外层 owner.field 也被改写，记录整条路径涉及的字段名。
                    if (writtenField.Receiver is SemanticExpression.Field outerField)
                    {
                        foreach (var matchingKey in fieldValues.Keys
                            .Where(key => key.EndsWith("." + outerField.Key.Name, StringComparison.Ordinal))
                            .ToList())
                        {
                            fieldValues.Remove(matchingKey);
                        }
                    }
                }
                else if (target is SemanticExpression.ArrayElement or SemanticExpression.Dereference)
                {
                    writesAnyHeap = true;
                }
            }

            foreach (var (key, cachedValue) in fieldValues.ToList())
            {
                var ownerMutated = false;
                if (key.StartsWith("l:", StringComparison.Ordinal))
                {
                    var dot = key.IndexOf('.', 2);
                    if (dot > 2 && int.TryParse(key.AsSpan(2, dot - 2), out var localId) && mutated.Locals.Contains(localId))
                    {
                        ownerMutated = true;
                    }
                }
                else if (key.StartsWith("p:", StringComparison.Ordinal))
                {
                    var dot = key.IndexOf('.', 2);
                    if (dot > 2 && int.TryParse(key.AsSpan(2, dot - 2), out var paramIndex) && mutated.Parameters.Contains(paramIndex))
                    {
                        ownerMutated = true;
                    }
                }

                var keyFieldName = key[(key.IndexOf('.') + 1)..];
                var valueAffected = SemanticExpressionWalk.All(cachedValue).Any(node => node switch
                {
                    SemanticExpression.Local local => mutated.Locals.Contains(local.Id),
                    SemanticExpression.Parameter param => mutated.Parameters.Contains(param.Index),
                    SemanticExpression.Field field => writesAnyHeap || writtenFieldName == field.Key.Name,
                    SemanticExpression.ArrayElement or SemanticExpression.Dereference => writesAnyHeap || writtenFieldName is not null,
                    _ => false
                });

                if (ownerMutated || writtenFieldName == keyFieldName || valueAffected)
                {
                    fieldValues.Remove(key);
                }
            }
        }

        private static string? FieldAliasKey(SemanticExpression receiver, string fieldName) =>
            receiver switch
            {
                SemanticExpression.Parameter parameter => $"p:{parameter.Index}.{fieldName}",
                SemanticExpression.Local local => $"l:{local.Id}.{fieldName}",
                _ => null
            };

        private static StructuredStatement? TryDiamond(
            StructuredStatement.If conditional,
            Dictionary<int, SemanticExpression> values,
            Dictionary<int, int> writes,
            Dictionary<string, SemanticExpression>? fieldValues = null)
        {
            if (conditional.Else is not { Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target } whenFalse }] }
                || conditional.Then.Statements is not [StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var thenTarget } whenTrue }]
                || !StructuralEquality.Equal(thenTarget, target)
                || StructuredLocalWrites.MutatedVariablesOf(
                    new SemanticStatement.Expression(target, target.Evidence)).Locals.Count > 0
                || SemanticExpressionWalk.All(target).Any(n => n is SemanticExpression.Call or SemanticExpression.NewObject)
                || target.Type is not TypeConstraint.ManagedValue { Type: var type }
                || TryNormalizedValue(conditional.Condition, whenTrue.Value, whenFalse.Value, type, values, writes, target.Type, conditional.Evidence, fieldValues) is not { } call)
            {
                return null;
            }

            return new StructuredStatement.Semantic(new SemanticStatement.Assign(target, call, conditional.Evidence), conditional.Evidence);
        }

        /// <summary>
        /// Unity 的 <c>Normalize</c> 就是 <c>m &gt; 1e-5 ? v / m : zero</c>（Vector2 / Vector3 / Vector4 2020–6000 一致）。m 是 <c>v.magnitude</c>，或只赋值一次、值是它的局部；
        /// <c>Vector3.Distance(a, b)</c> 就是 <c>(a - b).magnitude</c>，v 也可以是只赋值一次、值是这个差的局部，或紧邻的同块字段写 <c>this.f = v</c>。
        /// </summary>
        private static SemanticExpression? TryNormalizedValue(
            SemanticExpression condition,
            SemanticExpression whenTrue,
            SemanticExpression whenFalse,
            TypeKey type,
            Dictionary<int, SemanticExpression> values,
            Dictionary<int, int> writes,
            TypeConstraint resultType,
            EvidenceSet evidence,
            Dictionary<string, SemanticExpression>? fieldValues = null)
        {
            if (type is not { Namespace: "UnityEngine", Name: "Vector2" or "Vector3" or "Vector4" }
                || !TryThreshold(condition, out var length, out var aboveWhenTrue))
            {
                return null;
            }

            var (divided, zero) = aboveWhenTrue ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
            // 除法可能还是首 lane 寄存器上的标量运算（`v /f m`，v 代表整颗值）。
            var (vector, divisor) = divided switch
            {
                SemanticExpression.Call { Method.Name: "op_Division", Arguments: [var value, var by] } => (value, by),
                SemanticExpression.Binary { Operator: "/f", Left: { Type: TypeConstraint.ManagedValue } value, Right: var by } => (value, by),
                _ => (null, null)
            };
            if (!IsZeroVector(zero)
                || vector is null
                || !StructuralEquality.Equal(divisor!, length))
            {
                return null;
            }

            SemanticExpression Deref(SemanticExpression expression) =>
                expression is SemanticExpression.Local alias && writes.GetValueOrDefault(alias.Id) == 1 && values.TryGetValue(alias.Id, out var value)
                    ? value
                    : expression is SemanticExpression.Field { IsStatic: false, Receiver: { } owner, Key.Name: var fieldName }
                        && fieldValues is not null
                        && FieldAliasKey(owner, fieldName) is { } aliasKey
                        && fieldValues.TryGetValue(aliasKey, out var fieldValue)
                        ? fieldValue
                        : expression;

            var normalizedReceiver = vector;
            var isLength = false;
            switch (Deref(length))
            {
                case SemanticExpression.Call { Method.Name: "get_magnitude", Receiver: { } receiver }:
                    if (StructuralEquality.Equal(receiver, vector))
                    {
                        isLength = true;
                    }
                    else if (Deref(vector) is var derefed && !ReferenceEquals(derefed, vector) && StructuralEquality.Equal(receiver, derefed))
                    {
                        isLength = true;
                        if (vector is SemanticExpression.Field)
                        {
                            normalizedReceiver = derefed;
                        }
                    }

                    break;
                case SemanticExpression.Call { Method.Name: "Distance", Arguments: [var from, var to] }:
                    isLength = Deref(vector) is SemanticExpression.Call { Method.Name: "op_Subtraction", Arguments: [var left, var right] }
                        && StructuralEquality.Equal(Deref(left), Deref(from))
                        && StructuralEquality.Equal(Deref(right), Deref(to));
                    break;
            }

            return isLength
                ? new SemanticExpression.Call(new MethodKey(type, "get_normalized"), "get_normalized", normalizedReceiver, [], CallDispatch.Direct, resultType, evidence)
                : null;
        }

        private static bool TryThreshold(SemanticExpression condition, out SemanticExpression length, out bool aboveWhenTrue)
        {
            length = condition;
            aboveWhenTrue = true;
            while (condition is SemanticExpression.Unary { Operator: "!", Operand: var inner })
            {
                aboveWhenTrue = !aboveWhenTrue;
                condition = inner;
            }

            if (condition is not SemanticExpression.Binary { Operator: ">" or "<=" or "<" or ">=" } compare
                || !IsNormalizeEpsilon(compare.Right))
            {
                return false;
            }

            length = compare.Left;
            aboveWhenTrue ^= compare.Operator is "<=" or "<";
            return true;
        }

        private static bool IsNormalizeEpsilon(SemanticExpression expression) =>
            expression is SemanticExpression.Constant { Value: var value }
            && value switch
            {
                float single => Math.Abs(single - 1E-05f) < 1E-09f,
                double wide => Math.Abs(wide - 1E-05) < 1E-09,
                _ => false
            };

        private static bool IsZeroVector(SemanticExpression expression) =>
            expression is SemanticExpression.NewObject { Members.IsDefault: true, Arguments: var arguments }
                && arguments.All(argument => argument is SemanticExpression.Constant { Value: var value }
                    && (value is float single && single == 0f && !float.IsNegative(single)
                        || value is double wide && wide == 0d && !double.IsNegative(wide)))
            || expression is SemanticExpression.Field { IsStatic: true, Key.Name: "zero" or "zeroVector" };
    }
}
