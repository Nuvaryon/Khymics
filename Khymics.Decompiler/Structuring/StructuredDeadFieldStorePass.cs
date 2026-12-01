using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 值类型局部上读不到的字段写。il2cpp 照 IL 的 <c>.locals init</c> 把结构体局部清零，<c>memset</c> 被折成逐字段写 0：
/// <c>hit.m_Collider = null; hit.m_Point.x = 0f; …</c>，随后它先被 <c>out</c> 实参整颗写掉（<c>GetGroundHit(out hit)</c>）才读。
/// 清零写在源码里不存在，留着还逼发射端在方法头声明 <c>WheelHit hit = default;</c>。
///
/// 按结构化 AST 对「这个局部上的这条字段路径」做逆向活跃性：一句字段写之后，沿任何路径在这条路径被重写之前都读不到它，就删掉。
/// 重写它的是写这条路径本身或它外面某一层的赋值（<c>m.payload._array = null; … m.payload = seg;</c>：值类型赋值整颗拷贝，里面每个字段都盖掉）、
/// 整颗局部的赋值、一定求值过的 <c>out</c> 实参；读到它的是和这条路径有重叠的读——它本身、它外面的某一层（连同整颗局部）、它里面的某一段。
/// 同一颗值上别的字段（C# 的字段互不重叠）的读写与它无关。
/// 条件的短路按求值顺序算：<c>a || !TryGet(out x)</c> 为假时 TryGet 一定求值过，为真时不一定。
/// 循环按不动点，break / continue 落到各自的去处；try / using 里出现这个局部时按活着算。
/// 只删值平凡地纯的写（字面量、局部、形参），内联 setter 折回的调用（二进制里就是一次字段写）同账。
/// 体里有 goto / 标签 / 分派器、或局部被 lambda 捕获时这个局部整组不动。
/// 判据只看数据流与 C# 的值类型 / out 语义，不绑类型名。路径上每一层都得是值类型：中间隔着一个引用（<c>s.node.value = 0</c>）
/// 写的是堆上的对象，局部死了它也看得见。
/// </summary>
public sealed class StructuredDeadFieldStorePass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (HasUnstructuredFlow(body))
        {
            return body;
        }

        var candidates = new Dictionary<(int Local, string Path), ImmutableArray<FieldKey>>();
        CollectCandidates(body, candidates);
        if (candidates.Count == 0)
        {
            return body;
        }

        var dead = new HashSet<StructuredStatement>(ReferenceEqualityComparer.Instance);
        var escaped = new Dictionary<int, bool>();
        var lookup = context.FieldLookup;
        var declaring = context.Semantic.Method.DeclaringType;
        foreach (var ((local, _), path) in candidates)
        {
            var analysis = new Liveness(local, path, lookup, declaring);
            if (!escaped.TryGetValue(local, out var escapes))
            {
                escaped[local] = escapes = analysis.Escapes(body);
            }

            if (escapes)
            {
                continue;
            }

            analysis.LiveIn(body, false, Flow.None);
            dead.UnionWith(analysis.Dead);
        }

        return dead.Count == 0 ? body : Sweep(body, dead);
    }

    private static void CollectCandidates(StructuredStatement statement, Dictionary<(int Local, string Path), ImmutableArray<FieldKey>> candidates)
    {
        if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }
            && Chain(assign.Target) is { Fields.Length: > 0 } target
            && IsTriviallyPure(assign.Value))
        {
            candidates.TryAdd((target.Root.Id, string.Join('\u0001', target.Fields.Select(f => f.Name))), target.Fields);
            return;
        }

        if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: var value } }
            && InlinedSetterStore(value) is { } setter)
        {
            candidates.TryAdd((setter.Root.Id, string.Join('\u0001', setter.Fields.Select(f => f.Name))), setter.Fields);
            return;
        }

        foreach (var child in Children(statement))
        {
            CollectCandidates(child, candidates);
        }
    }

    /// <summary>
    /// 式子是值类型局部上的一条字段路径（<c>hit.m_Point.x</c> 是 hit 上的 m_Point、x；局部本身是空路径）：每一步的接收者都是值类型，
    /// 所以这处存储就在局部自己的那块里。中间隔着引用类型的（<c>s.node.value</c>）、根不是值类型局部的为 null。
    /// 保留 <see cref="FieldKey"/> 以便识别显式布局联合体（<c>[FieldOffset]</c> 重叠字段）。
    /// </summary>
    private static (SemanticExpression.Local Root, ImmutableArray<FieldKey> Fields)? Chain(SemanticExpression expression)
    {
        var fields = new List<FieldKey>();
        var current = expression;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } owner } field)
        {
            fields.Add(field.Key);
            current = owner;
        }

        if (current is not SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local)
        {
            return null;
        }

        fields.Reverse();
        return (local, [.. fields]);
    }

    /// <summary>
    /// 内联 setter 折回的调用（<c>hitInfo.distance = 0f</c>）：二进制里就是一次字段写（<see cref="InlinedAccessorKind.Setter"/>，写的是
    /// <see cref="SemanticExpression.Call.InlinedField"/>），接收者是值类型局部上的一条路径、写的值平凡地纯时，和直接写那个字段同账。
    /// </summary>
    private static (SemanticExpression.Local Root, ImmutableArray<FieldKey> Fields, SemanticExpression Value)? InlinedSetterStore(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            InlinedAccessor: InlinedAccessorKind.Setter,
            InlinedField: { } written,
            Receiver: { Type: TypeConstraint.ManagedValue } receiver,
            Arguments: [var value]
        }
        && Chain(receiver) is { } holder
        && IsTriviallyPure(value)
            ? (holder.Root, holder.Fields.Add(written), value)
            : null;

    /// <summary>字面量、局部、形参，以及清零留下的 <c>default</c>（按字段类型写的零值：<c>m.payload._array = default</c>）。</summary>
    private static bool IsTriviallyPure(SemanticExpression value) =>
        value is SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter
            or SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 };

    private static bool HasUnstructuredFlow(StructuredStatement statement) =>
        statement is StructuredStatement.Goto or StructuredStatement.Label
        || Children(statement).Any(HasUnstructuredFlow);

    /// <summary>break / continue 落点处的活跃性；不在循环（或 switch）里时为空，按活着算。</summary>
    private readonly record struct Flow(bool? Break, bool? Continue)
    {
        public static Flow None => new(null, null);
    }

    private sealed class Liveness(int local, ImmutableArray<FieldKey> path, IInstanceFieldLookup? lookup, TypeKey declaring)
    {
        /// <summary>
        /// 这条路径和 <paramref name="fields"/> 有重叠：一个是另一个的前缀（同一处、外面的某一层、里面的某一段），
        /// 或者某一步落到显式布局联合体的重叠字段上（<c>[FieldOffset]</c> 重叠，如 <c>u.intVal</c> 与 <c>u.floatVal</c>）。
        /// </summary>
        private bool Overlaps(ImmutableArray<FieldKey> fields)
        {
            var shared = Math.Min(fields.Length, path.Length);
            for (var index = 0; index < shared; index++)
            {
                if (fields[index].Name != path[index].Name)
                {
                    return lookup is not null
                        && TypeKey.SameDefinition(fields[index].DeclaringType, path[index].DeclaringType)
                        && SemanticValueStability.FieldsOverlapExplicitly(fields[index], path[index], lookup, declaring);
                }
            }

            return true;
        }

        /// <summary>写 <paramref name="fields"/> 把这条路径整个盖掉：必须是精确同名（自身或外层，不含部分重叠的联合体兄弟字段）。</summary>
        private bool Covers(ImmutableArray<FieldKey> fields)
        {
            if (fields.Length > path.Length)
            {
                return false;
            }

            for (var index = 0; index < fields.Length; index++)
            {
                if (fields[index].Name != path[index].Name)
                {
                    return false;
                }
            }

            return true;
        }

        /// <summary>只在各层循环的不动点收敛之后记死写：迭代中途按「头不活」算出来的结论不作数。</summary>
        private bool _recording = true;

        public HashSet<StructuredStatement> Dead { get; } = new(ReferenceEqualityComparer.Instance);

        /// <summary>局部出现在 lambda 体里（闭包捕获）或被取地址（<c>&amp;s</c> / <c>&amp;s.a</c>，指针别名可读到写）。</summary>
        public bool Escapes(StructuredStatement body)
        {
            foreach (var node in StructuredExpressionWalk.All(body))
            {
                if (node is SemanticExpression.Lambda lambda && SemanticExpressionWalk.All(lambda).Any(IsLocal))
                {
                    return true;
                }

                if (node is SemanticExpression.AddressOf addr
                    && StructuredLocalWrites.StackRoot(addr.Target) is SemanticExpression.Local escaped
                    && escaped.Id == local)
                {
                    return true;
                }
            }

            return false;
        }

        public bool LiveIn(StructuredStatement statement, bool liveOut, Flow flow)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    return Semantic(semantic, liveOut);
                case StructuredStatement.Block block:
                {
                    var live = liveOut;
                    for (var index = block.Statements.Length - 1; index >= 0; index--)
                    {
                        live = LiveIn(block.Statements[index], live, flow);
                    }

                    return live;
                }

                case StructuredStatement.If conditional:
                {
                    var then = LiveIn(conditional.Then, liveOut, flow);
                    var otherwise = conditional.Else is { } elseBlock ? LiveIn(elseBlock, liveOut, flow) : liveOut;
                    return Uses(conditional.Condition)
                        || then && !KillsOn(conditional.Condition, true)
                        || otherwise && !KillsOn(conditional.Condition, false);
                }

                case StructuredStatement.While loop:
                {
                    bool Head(bool head) =>
                        Uses(loop.Condition)
                        || LiveIn(loop.Body, head, new Flow(liveOut, head)) && !KillsOn(loop.Condition, true)
                        || liveOut && !KillsOn(loop.Condition, false);
                    return Head(Converge(Head));
                }

                case StructuredStatement.DoWhile loop:
                {
                    bool Head(bool head)
                    {
                        var test = Uses(loop.Condition)
                            || head && !KillsOn(loop.Condition, true)
                            || liveOut && !KillsOn(loop.Condition, false);
                        return LiveIn(loop.Body, test, new Flow(liveOut, test));
                    }

                    return Head(Converge(Head));
                }

                case StructuredStatement.For loop:
                {
                    // init; while (cond) { body; step }，continue 落到 step。
                    bool Head(bool head)
                    {
                        var step = head;
                        if (!loop.ExtraIterators.IsDefaultOrEmpty)
                        {
                            for (var i = loop.ExtraIterators.Length - 1; i >= 0; i--)
                            {
                                step = Assign(loop.ExtraIterators[i], step);
                            }
                        }

                        step = Assign(loop.Iterator, step);
                        return Uses(loop.Condition)
                            || LiveIn(loop.Body, step, new Flow(liveOut, step)) && !KillsOn(loop.Condition, true)
                            || liveOut && !KillsOn(loop.Condition, false);
                    }

                    var afterInit = Head(Converge(Head));
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        for (var i = loop.ExtraInitializers.Length - 1; i >= 0; i--)
                        {
                            afterInit = Assign(loop.ExtraInitializers[i], afterInit);
                        }
                    }

                    return Assign(loop.Initializer, afterInit);
                }

                case StructuredStatement.ForEach loop:
                {
                    if (loop.Item is { } item && IsLocal(item))
                    {
                        return true;
                    }

                    bool Head(bool head) => LiveIn(loop.Body, head, new Flow(liveOut, head)) || liveOut;
                    return Uses(loop.Collection) || Head(Converge(Head));
                }

                case StructuredStatement.Switch selection:
                {
                    // 每臂都要走一遍（记死写）：不能让 Any 短路掉后面的臂。
                    var switchFlow = flow with { Break = liveOut };
                    var live = selection.Cases
                        .Select(item => LiveIn(item.Body, liveOut, switchFlow))
                        .Aggregate(LiveIn(selection.Default, liveOut, switchFlow), (any, arm) => any | arm);
                    return Uses(selection.Selector) || selection.Cases.Any(item => item.Matches.Any(Uses)) || live;
                }

                case StructuredStatement.Try guarded:
                    // 抛出可以从体里任何一处转到处理器：这个局部出现在里面就按活着算。
                    if (StructuredExpressionWalk.All(guarded).Any(IsLocal))
                    {
                        return true;
                    }

                    var tryLive = LiveIn(guarded.Body, liveOut, flow);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            tryLive |= LiveIn(clause.Body, liveOut, flow);
                        }
                    }
                    else
                    {
                        tryLive |= LiveIn(guarded.Handler, liveOut, flow);
                    }

                    if (guarded.Finally is { } fin)
                    {
                        tryLive |= LiveIn(fin, liveOut, flow);
                    }

                    return tryLive;

                case StructuredStatement.Using scope:
                    if (StructuredExpressionWalk.All(scope).Any(IsLocal))
                    {
                        return true;
                    }

                    return LiveIn(scope.Body, liveOut, flow);

                case StructuredStatement.Break:
                    return flow.Break ?? true;
                case StructuredStatement.Continue:
                    return flow.Continue ?? true;
                default:
                    return true;
            }
        }

        /// <summary>
        /// 循环头的活跃性从「不活」往上收（布尔格上单调，两圈内收敛），迭代中途不记死写；返回收敛值，由调用方带着记录再走最后一遍。
        /// </summary>
        private bool Converge(Func<bool, bool> head)
        {
            var recording = _recording;
            _recording = false;
            var live = false;
            while (head(live) is var next && next != live)
            {
                live = next;
            }

            _recording = recording;
            return live;
        }

        private bool Semantic(StructuredStatement.Semantic semantic, bool liveOut)
        {
            switch (semantic.Statement)
            {
                case SemanticStatement.Assign assign when Chain(assign.Target) is { } target && target.Root.Id == local:
                    if (!Covers(target.Fields))
                    {
                        // 写的是这条路径里面的一段、或同一颗值上别的字段：路径上的值还在。
                        return Uses(assign.Value) || liveOut;
                    }

                    if (_recording && !liveOut && target.Fields.Length == path.Length && IsTriviallyPure(assign.Value))
                    {
                        Dead.Add(semantic);
                    }

                    return Uses(assign.Value);
                case SemanticStatement.Assign assign when IsLocal(assign.Target):
                    return Uses(assign.Value);
                case SemanticStatement.Assign assign:
                    return Uses(assign.Target) || Uses(assign.Value) || liveOut && !KillsAlways(assign.Value);
                case SemanticStatement.Expression expression
                    when InlinedSetterStore(expression.Value) is { } setter && setter.Root.Id == local:
                    if (!Covers(setter.Fields))
                    {
                        return Uses(setter.Value) || liveOut;
                    }

                    if (_recording && !liveOut && setter.Fields.Length == path.Length)
                    {
                        Dead.Add(semantic);
                    }

                    return Uses(setter.Value);
                case SemanticStatement.Expression expression:
                    return Uses(expression.Value) || liveOut && !KillsAlways(expression.Value);
                case SemanticStatement.Return returned:
                    return returned.Value is { } value && Uses(value);
                case SemanticStatement.Throw thrown:
                    return Uses(thrown.Value);
                default:
                    return SemanticExpressionWalk.All(semantic.Statement).Any(IsLocal) || liveOut;
            }
        }

        private bool Assign(SemanticStatement.Assign assign, bool liveOut) =>
            Chain(assign.Target) is { } target && target.Root.Id == local
                ? Uses(assign.Value) || liveOut && !Covers(target.Fields)
                : IsLocal(assign.Target)
                    ? Uses(assign.Value)
                    : Uses(assign.Target) || Uses(assign.Value) || liveOut && !KillsAlways(assign.Value);

        private bool IsLocal(SemanticExpression expression) =>
            expression is SemanticExpression.Local candidate && candidate.Id == local;

        private bool IsOutArgument(ImmutableArray<SemanticExpression> arguments, ImmutableArray<TypeConstraint> parameterTypes, int index) =>
            IsLocal(arguments[index])
            && !parameterTypes.IsDefaultOrEmpty
            && index < parameterTypes.Length
            && parameterTypes[index] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out };

        /// <summary>表达式读到这条路径上的值：读的那处和它有重叠（整颗局部、外面的某一层、它本身、里面的某一段）。out 实参不算读。</summary>
        private bool Uses(SemanticExpression expression)
        {
            if (Chain(expression) is { } read && read.Root.Id == local)
            {
                return Overlaps(read.Fields);
            }

            // 这一处出现没按值类型定型（认不成路径）：照整颗读算。
            if (IsLocal(expression))
            {
                return true;
            }

            if (expression is SemanticExpression.Call call)
            {
                return call.Receiver is { } receiver && Uses(receiver)
                    || call.Arguments.Where((_, index) => !IsOutArgument(call.Arguments, call.ParameterTypes, index)).Any(Uses)
                    || call.StructureReturn is { } structure && Uses(structure);
            }

            if (expression is SemanticExpression.NewObject created)
            {
                return created.Arguments.Where((_, index) => !IsOutArgument(created.Arguments, created.ParameterTypes, index)).Any(Uses);
            }

            return SemanticExpressionWalk.Children(expression).Any(Uses);
        }

        /// <summary>求值这个表达式一定会经某次调用的 out 实参把局部整颗写掉。短路 / 条件运算只算一定求值的那一侧。</summary>
        private bool KillsAlways(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Call call =>
                    call.Arguments.Where((_, index) => IsOutArgument(call.Arguments, call.ParameterTypes, index)).Any()
                    || call.Receiver is { } receiver && KillsAlways(receiver)
                    || call.Arguments.Any(KillsAlways),
                SemanticExpression.NewObject created =>
                    created.Arguments.Where((_, index) => IsOutArgument(created.Arguments, created.ParameterTypes, index)).Any()
                    || created.Arguments.Any(KillsAlways),
                SemanticExpression.Binary { Operator: "&&" or "||" } logic => KillsAlways(logic.Left),
                SemanticExpression.Binary binary => KillsAlways(binary.Left) || KillsAlways(binary.Right),
                SemanticExpression.Unary unary => KillsAlways(unary.Operand),
                SemanticExpression.Field { Receiver: { } receiver } => KillsAlways(receiver),
                _ => false
            };

        /// <summary>条件求值得到 <paramref name="outcome"/> 时，局部一定已被 out 实参整颗写掉。</summary>
        private bool KillsOn(SemanticExpression condition, bool outcome) =>
            condition switch
            {
                SemanticExpression.Unary { Operator: "!" } negation => KillsOn(negation.Operand, !outcome),
                SemanticExpression.Binary { Operator: "||" } either => outcome
                    ? KillsOn(either.Left, true) && (KillsOn(either.Left, false) || KillsOn(either.Right, true))
                    : KillsOn(either.Left, false) || KillsOn(either.Right, false),
                SemanticExpression.Binary { Operator: "&&" } both => outcome
                    ? KillsOn(both.Left, true) || KillsOn(both.Right, true)
                    : KillsOn(both.Left, false) && (KillsOn(both.Left, true) || KillsOn(both.Right, false)),
                _ => KillsAlways(condition)
            };
    }

    private static StructuredStatement.Block Sweep(StructuredStatement.Block block, IReadOnlySet<StructuredStatement> dead)
    {
        var changed = false;
        var output = new List<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (dead.Contains(statement))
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

    private static StructuredStatement Sweep(StructuredStatement statement, IReadOnlySet<StructuredStatement> dead)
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
            case StructuredStatement.Switch selection:
            {
                var cases = selection.Cases.Select(item => (Item: item, Body: Sweep(item.Body, dead))).ToList();
                var fallback = Sweep(selection.Default, dead);
                return cases.All(pair => ReferenceEquals(pair.Body, pair.Item.Body)) && ReferenceEquals(fallback, selection.Default)
                    ? selection
                    : selection with { Cases = [.. cases.Select(pair => pair.Item with { Body = pair.Body })], Default = fallback };
            }
            default:
                return statement;
        }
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
