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
        body = SweepRedundantZeroFieldStores(body, context);
        body = SweepAdjacentOverwrittenStores(body);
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
        statement is StructuredStatement.Goto or StructuredStatement.GotoCase or StructuredStatement.Label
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
                    && StructuredLocalWrites.AnyLocalRoot(addr.Target) is SemanticExpression.Local escaped
                    && escaped.Id == local)
                {
                    return true;
                }

                if (node is SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "byref" or "address_of" or "addressof" } unary
                    && StructuredLocalWrites.AnyLocalRoot(unary.Operand) is SemanticExpression.Local unaryEscaped
                    && unaryEscaped.Id == local)
                {
                    return true;
                }

                if (node is SemanticExpression.RuntimeIntrinsic { Name: "address_of" or "ref" } intrinsic
                    && intrinsic.Arguments.Any(arg => StructuredLocalWrites.AnyLocalRoot(arg) is SemanticExpression.Local intrinsicEscaped && intrinsicEscaped.Id == local))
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
                {
                    var fin = guarded.EffectiveFinally;
                    var afterTry = fin is not null ? LiveIn(fin, liveOut, flow) : liveOut;
                    var finallyReadsOnThrow = fin is not null && LiveInDry(fin, false, flow);
                    var handlerFlow = fin is not null
                        ? new Flow(
                            flow.Break is { } b ? LiveInDry(fin, b, flow) : null,
                            flow.Continue is { } c ? LiveInDry(fin, c, flow) : null)
                        : flow;

                    var catchLive = false;
                    var savedRecording = _recording;
                    if (finallyReadsOnThrow)
                    {
                        _recording = false;
                    }

                    try
                    {
                        foreach (var clause in guarded.AllCatches())
                        {
                            var clauseLive = (clause.Filter is { } filter && Uses(filter))
                                || LiveIn(clause.Body, afterTry, handlerFlow);
                            if (clause.Exception is { } ex && IsLocal(ex))
                            {
                                clauseLive = false;
                            }

                            catchLive |= clauseLive;
                        }
                    }
                    finally
                    {
                        _recording = savedRecording;
                    }

                    var bodyProtectedByHandler = catchLive || finallyReadsOnThrow;
                    if (bodyProtectedByHandler)
                    {
                        _recording = false;
                    }

                    bool bodyLive;
                    try
                    {
                        bodyLive = LiveIn(guarded.Body, afterTry || bodyProtectedByHandler, handlerFlow);
                    }
                    finally
                    {
                        _recording = savedRecording;
                    }

                    // 抛出可以从体里任何一处转到处理器：这个局部出现在里面就按活着算。
                    return bodyLive || bodyProtectedByHandler || StructuredExpressionWalk.All(guarded).Any(IsLocal);
                }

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

        private bool LiveInDry(StructuredStatement statement, bool liveOut, Flow flow)
        {
            var recording = _recording;
            _recording = false;
            try
            {
                return LiveIn(statement, liveOut, flow);
            }
            finally
            {
                _recording = recording;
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
                var catches = guarded.Catches.IsDefault
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = Sweep(clause.Body, dead) })];
                var catchesChanged = !guarded.Catches.IsDefault
                    && catches.Where((clause, index) => !ReferenceEquals(clause.Body, guarded.Catches[index].Body)).Any();
                var @finally = guarded.Finally is { } fin ? Sweep(fin, dead) : null;
                return ReferenceEquals(body, guarded.Body)
                    && ReferenceEquals(handler, guarded.Handler)
                    && !catchesChanged
                    && ReferenceEquals(@finally, guarded.Finally)
                    ? guarded
                    : guarded with
                    {
                        Body = body,
                        Handler = handler,
                        Catches = catches,
                        Finally = @finally
                    };
            }
            default:
                return statement;
        }
    }

    private static readonly HashSet<string> KnownPureMathTypes = new(StringComparer.Ordinal)
    {
        "UnityEngine.Vector2",
        "UnityEngine.Vector3",
        "UnityEngine.Vector4",
        "UnityEngine.Vector2Int",
        "UnityEngine.Vector3Int",
        "UnityEngine.Quaternion",
        "UnityEngine.Color",
        "UnityEngine.Color32",
        "UnityEngine.Rect",
        "UnityEngine.Bounds",
        "UnityEngine.Matrix4x4",
        "UnityEngine.Keyframe",
        "UnityEngine.Ray",
        "UnityEngine.Plane",
        "System.Numerics.Vector2",
        "System.Numerics.Vector3",
        "System.Numerics.Vector4",
        "System.Numerics.Quaternion"
    };

    private static bool IsKnownPureMathStruct(TypeKey type)
    {
        var fullName = string.IsNullOrEmpty(type.Namespace) ? type.Name : $"{type.Namespace}.{type.Name}";
        return KnownPureMathTypes.Contains(fullName);
    }

    private static StructuredStatement.Block SweepRedundantZeroFieldStores(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        var trivialLookup = context.FieldLookup as ITrivialConstructorLookup;
        var lookup = context.FieldLookup;
        var declaring = context.Semantic.Method.DeclaringType;
        var captured = context.Semantic.Locals.Symbols.Values
            .Where(s => s.IsCaptured)
            .Select(s => s.Id)
            .ToHashSet();
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            foreach (var loc in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
            {
                captured.Add(loc.Id);
            }
        }

        return SweepZeroInBlock(body, trivialLookup, lookup, declaring, captured);

        static StructuredStatement.Block SweepZeroInBlock(
            StructuredStatement.Block block,
            ITrivialConstructorLookup? trivialCtorLookup,
            IInstanceFieldLookup? fieldLookup,
            TypeKey hostType,
            HashSet<int> capturedLocals)
        {
            var active = new Dictionary<int, List<ImmutableArray<FieldKey>>>();
            List<StructuredStatement>? output = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var raw = block.Statements[i];
                var stmt = SweepZeroInNested(raw, trivialCtorLookup, fieldLookup, hostType, capturedLocals);
                if (!ReferenceEquals(stmt, raw) && output is null)
                {
                    output = block.Statements.Take(i).ToList();
                }

                if (stmt is StructuredStatement.Label or StructuredStatement.Goto or StructuredStatement.GotoCase)
                {
                    active.Clear();
                    output?.Add(stmt);
                    continue;
                }

                if (stmt is not StructuredStatement.Semantic { Statement: var sem })
                {
                    if (active.Count > 0)
                    {
                        foreach (var loc in StructuredExpressionWalk.All(stmt).OfType<SemanticExpression.Local>())
                        {
                            active.Remove(loc.Id);
                        }
                    }

                    output?.Add(stmt);
                    continue;
                }

                if (sem is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } targetLocal,
                        Value: var initVal
                    })
                {
                    foreach (var loc in SemanticExpressionWalk.All(initVal).OfType<SemanticExpression.Local>())
                    {
                        active.Remove(loc.Id);
                    }

                    if (!capturedLocals.Contains(targetLocal.Id))
                    {
                        if (initVal is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true }
                            && !initVal.Evidence.Items.IsDefaultOrEmpty)
                        {
                            active[targetLocal.Id] = [];
                        }
                        else if (initVal is SemanticExpression.NewObject
                                 {
                                     ObjectType: var ctorType,
                                     Type: TypeConstraint.ManagedValue,
                                     Members.IsDefaultOrEmpty: true
                                 } created
                                 && trivialCtorLookup?.TrivialConstructorFields(ctorType, created.Arguments.Length) is { } ctorFields)
                        {
                            active[targetLocal.Id] = ctorFields.Select(f => ImmutableArray.Create(f)).ToList();
                        }
                        else
                        {
                            active.Remove(targetLocal.Id);
                        }
                    }

                    output?.Add(stmt);
                    continue;
                }

                if (sem is SemanticStatement.Assign { Target: var fieldTarget, Value: var fieldRhs }
                    && Chain(fieldTarget) is { Fields.Length: > 0 } chain)
                {
                    foreach (var loc in SemanticExpressionWalk.All(fieldRhs).OfType<SemanticExpression.Local>())
                    {
                        active.Remove(loc.Id);
                    }

                    if (active.TryGetValue(chain.Root.Id, out var dirtyPaths))
                    {
                        var overlapsDirty = dirtyPaths.Any(dirty => PathsOverlap(dirty, chain.Fields, fieldLookup, hostType));
                        if (!overlapsDirty && IsBitwiseZeroValue(fieldRhs, trivialCtorLookup))
                        {
                            output ??= block.Statements.Take(i).ToList();
                            continue;
                        }

                        dirtyPaths.Add(chain.Fields);
                    }

                    output?.Add(stmt);
                    continue;
                }

                if (active.Count > 0)
                {
                    foreach (var loc in SemanticExpressionWalk.All(sem).OfType<SemanticExpression.Local>())
                    {
                        active.Remove(loc.Id);
                    }
                }

                output?.Add(stmt);
            }

            return output is null ? block : StructuredStatementFactory.Block(output);
        }

        static StructuredStatement SweepZeroInNested(
            StructuredStatement statement,
            ITrivialConstructorLookup? trivialCtorLookup,
            IInstanceFieldLookup? fieldLookup,
            TypeKey hostType,
            HashSet<int> capturedLocals) =>
            statement switch
            {
                StructuredStatement.Block nested => SweepZeroInBlock(nested, trivialCtorLookup, fieldLookup, hostType, capturedLocals),
                StructuredStatement.If conditional =>
                    SweepZeroInBlock(conditional.Then, trivialCtorLookup, fieldLookup, hostType, capturedLocals) is var then
                    && (conditional.Else is { } el ? SweepZeroInBlock(el, trivialCtorLookup, fieldLookup, hostType, capturedLocals) : null) is var otherwise
                    && ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                        ? conditional
                        : conditional with { Then = then, Else = otherwise },
                StructuredStatement.While loop =>
                    SweepZeroInBlock(loop.Body, trivialCtorLookup, fieldLookup, hostType, capturedLocals) is var b && ReferenceEquals(b, loop.Body)
                        ? loop
                        : loop with { Body = b },
                StructuredStatement.DoWhile loop =>
                    SweepZeroInBlock(loop.Body, trivialCtorLookup, fieldLookup, hostType, capturedLocals) is var b && ReferenceEquals(b, loop.Body)
                        ? loop
                        : loop with { Body = b },
                StructuredStatement.For loop =>
                    SweepZeroInBlock(loop.Body, trivialCtorLookup, fieldLookup, hostType, capturedLocals) is var b && ReferenceEquals(b, loop.Body)
                        ? loop
                        : loop with { Body = b },
                StructuredStatement.ForEach loop =>
                    SweepZeroInBlock(loop.Body, trivialCtorLookup, fieldLookup, hostType, capturedLocals) is var b && ReferenceEquals(b, loop.Body)
                        ? loop
                        : loop with { Body = b },
                StructuredStatement.Using scope =>
                    SweepZeroInBlock(scope.Body, trivialCtorLookup, fieldLookup, hostType, capturedLocals) is var b && ReferenceEquals(b, scope.Body)
                        ? scope
                        : scope with { Body = b },
                StructuredStatement.Switch selection =>
                    selection with
                    {
                        Cases = [.. selection.Cases.Select(c => c with { Body = SweepZeroInBlock(c.Body, trivialCtorLookup, fieldLookup, hostType, capturedLocals) })],
                        Default = SweepZeroInBlock(selection.Default, trivialCtorLookup, fieldLookup, hostType, capturedLocals)
                    },
                StructuredStatement.Try guarded =>
                    guarded with
                    {
                        Body = SweepZeroInBlock(guarded.Body, trivialCtorLookup, fieldLookup, hostType, capturedLocals),
                        Handler = SweepZeroInBlock(guarded.Handler, trivialCtorLookup, fieldLookup, hostType, capturedLocals),
                        Catches = guarded.Catches.IsDefault
                            ? guarded.Catches
                            : [.. guarded.Catches.Select(c => c with { Body = SweepZeroInBlock(c.Body, trivialCtorLookup, fieldLookup, hostType, capturedLocals) })],
                        Finally = guarded.Finally is { } fin ? SweepZeroInBlock(fin, trivialCtorLookup, fieldLookup, hostType, capturedLocals) : null
                    },
                _ => statement
            };

        static bool PathsOverlap(
            ImmutableArray<FieldKey> a,
            ImmutableArray<FieldKey> b,
            IInstanceFieldLookup? fieldLookup,
            TypeKey hostType)
        {
            var shared = Math.Min(a.Length, b.Length);
            for (var idx = 0; idx < shared; idx++)
            {
                if (a[idx].Name != b[idx].Name)
                {
                    return fieldLookup is not null
                        && TypeKey.SameDefinition(a[idx].DeclaringType, b[idx].DeclaringType)
                        && SemanticValueStability.FieldsOverlapExplicitly(a[idx], b[idx], fieldLookup, hostType);
                }
            }

            return true;
        }

        static bool IsBitwiseZeroValue(SemanticExpression expr, ITrivialConstructorLookup? trivialCtorLookup) =>
            expr switch
            {
                SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true } => true,
                SemanticExpression.Constant { Value: null or false } => true,
                SemanticExpression.Constant { Value: float f } => BitConverter.SingleToInt32Bits(f) == 0,
                SemanticExpression.Constant { Value: double d } => BitConverter.DoubleToInt64Bits(d) == 0,
                SemanticExpression.Constant { Value: sbyte or byte or short or ushort or int or uint or long or ulong or char } c =>
                    SemanticConstants.TryInt64(c, out var iv) && iv == 0,
                SemanticExpression.NewObject
                {
                    Type: TypeConstraint.ManagedValue,
                    ObjectType: var ctorType,
                    Arguments: var args,
                    Members: var members
                } => !members.IsDefaultOrEmpty
                    ? (args.Length == members.Length
                        || (args.Length > members.Length && trivialCtorLookup?.TrivialConstructorFields(ctorType, args.Length - members.Length) is not null))
                      && args.All(a => IsBitwiseZeroValue(a, trivialCtorLookup))
                    : trivialCtorLookup?.TrivialConstructorFields(ctorType, args.Length) is not null
                      && args.All(a => IsBitwiseZeroValue(a, trivialCtorLookup)),
                _ => false
            };
    }

    private static StructuredStatement.Block SweepAdjacentOverwrittenStores(StructuredStatement.Block body)
    {
        return SweepBlock(body);

        static StructuredStatement.Block SweepBlock(StructuredStatement.Block block)
        {
            List<StructuredStatement>? output = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var raw = block.Statements[i];
                var stmt = SweepNested(raw);
                if (!ReferenceEquals(stmt, raw) && output is null)
                {
                    output = block.Statements.Take(i).ToList();
                }

                if (i + 1 < block.Statements.Length
                    && stmt is StructuredStatement.Semantic { Statement: SemanticStatement.Assign first }
                    && block.Statements[i + 1] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign second }
                    && IsOverwrittenByNextAssign(first, second))
                {
                    output ??= block.Statements.Take(i).ToList();
                    continue;
                }

                output?.Add(stmt);
            }

            return output is null ? block : StructuredStatementFactory.Block(output);
        }

        static StructuredStatement SweepNested(StructuredStatement statement) =>
            statement switch
            {
                StructuredStatement.Block nested => SweepBlock(nested),
                StructuredStatement.If conditional =>
                    SweepBlock(conditional.Then) is var then
                    && (conditional.Else is { } el ? SweepBlock(el) : null) is var otherwise
                    && ReferenceEquals(then, conditional.Then) && ReferenceEquals(otherwise, conditional.Else)
                        ? conditional
                        : conditional with { Then = then, Else = otherwise },
                StructuredStatement.While loop =>
                    SweepBlock(loop.Body) is var b && ReferenceEquals(b, loop.Body) ? loop : loop with { Body = b },
                StructuredStatement.DoWhile loop =>
                    SweepBlock(loop.Body) is var b && ReferenceEquals(b, loop.Body) ? loop : loop with { Body = b },
                StructuredStatement.For loop =>
                    SweepBlock(loop.Body) is var b && ReferenceEquals(b, loop.Body) ? loop : loop with { Body = b },
                StructuredStatement.ForEach loop =>
                    SweepBlock(loop.Body) is var b && ReferenceEquals(b, loop.Body) ? loop : loop with { Body = b },
                StructuredStatement.Using scope =>
                    SweepBlock(scope.Body) is var b && ReferenceEquals(b, scope.Body) ? scope : scope with { Body = b },
                StructuredStatement.Switch selection =>
                    selection with
                    {
                        Cases = [.. selection.Cases.Select(c => c with { Body = SweepBlock(c.Body) })],
                        Default = SweepBlock(selection.Default)
                    },
                StructuredStatement.Try guarded =>
                    guarded with
                    {
                        Body = SweepBlock(guarded.Body),
                        Handler = SweepBlock(guarded.Handler),
                        Catches = guarded.Catches.IsDefault
                            ? guarded.Catches
                            : [.. guarded.Catches.Select(c => c with { Body = SweepBlock(c.Body) })],
                        Finally = guarded.Finally is { } fin ? SweepBlock(fin) : null
                    },
                _ => statement
            };

        static bool IsOverwrittenByNextAssign(SemanticStatement.Assign first, SemanticStatement.Assign second)
        {
            if (!IsCallFreeLocation(first.Target) || !IsCallFreeLocation(second.Target))
            {
                return false;
            }

            var suffixFields = new List<string>();
            if (!MatchesPrefixLocation(first.Target, second.Target, second.Value.Type, suffixFields))
            {
                return false;
            }

            if (!CannotThrowExpr(first.Value))
            {
                return false;
            }

            if (AddressMayThrow(second.Target) && !CannotThrowExpr(second.Value))
            {
                return false;
            }

            var forbiddenFields = new HashSet<string>(suffixFields, StringComparer.Ordinal);
            if (second.Target is SemanticExpression.Field targetField)
            {
                forbiddenFields.Add(targetField.Key.Name);
            }

            var rootLocalId = FindRootLocalId(second.Target);
            var targetHasArray = ContainsArrayElement(first.Target) || ContainsArrayElement(second.Target);
            foreach (var node in SemanticExpressionWalk.All(second.Value))
            {
                switch (node)
                {
                    case SemanticExpression.Call or SemanticExpression.Await or SemanticExpression.Lambda or SemanticExpression.AddressOf:
                        return false;
                    case SemanticExpression.RuntimeIntrinsic intrinsic
                        when intrinsic.Name is not ("Default" or "Uninitialized") || !intrinsic.Arguments.IsEmpty:
                        return false;
                    case SemanticExpression.NewObject created when !IsKnownPureMathStruct(created.ObjectType):
                        return false;
                    case SemanticExpression.Local loc when rootLocalId == loc.Id:
                        return false;
                    case SemanticExpression.ArrayElement when targetHasArray:
                        return false;
                    case SemanticExpression.Field rf when forbiddenFields.Contains(rf.Key.Name):
                        return false;
                }
            }

            return true;
        }

        static bool MatchesPrefixLocation(
            SemanticExpression inner,
            SemanticExpression outer,
            TypeConstraint outerValueType,
            List<string> suffixFields)
        {
            if (SameLocation(inner, outer))
            {
                return true;
            }

            var cur = inner;
            while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } recv } field)
            {
                suffixFields.Add(field.Key.Name);
                if (SameLocation(recv, outer))
                {
                    return outer.Type is TypeConstraint.ManagedValue
                        || (outer is SemanticExpression.ArrayElement { Type: TypeConstraint.Unknown }
                            && outerValueType is TypeConstraint.ManagedValue);
                }

                if (recv.Type is not TypeConstraint.ManagedValue)
                {
                    return false;
                }

                cur = recv;
            }

            return false;
        }

        static bool SameLocation(SemanticExpression left, SemanticExpression right) =>
            (left, right) switch
            {
                (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
                (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
                (SemanticExpression.Field a, SemanticExpression.Field b) =>
                    a.IsStatic == b.IsStatic
                    && a.Key == b.Key
                    && ((a.Receiver is null && b.Receiver is null)
                        || (a.Receiver is not null && b.Receiver is not null && SameLocation(a.Receiver, b.Receiver))),
                (SemanticExpression.ArrayElement a, SemanticExpression.ArrayElement b) =>
                    SameLocation(a.Array, b.Array)
                    && SameIndexExpr(a.Index, b.Index)
                    && ((a.Second is null && b.Second is null)
                        || (a.Second is not null && b.Second is not null && SameIndexExpr(a.Second, b.Second)))
                    && SameExtraIndices(a.ExtraIndices, b.ExtraIndices),
                _ => false
            };

        static bool SameExtraIndices(ImmutableArray<SemanticExpression> left, ImmutableArray<SemanticExpression> right)
        {
            var leftLen = left.IsDefault ? 0 : left.Length;
            var rightLen = right.IsDefault ? 0 : right.Length;
            if (leftLen != rightLen)
            {
                return false;
            }

            for (var k = 0; k < leftLen; k++)
            {
                if (!SameIndexExpr(left[k], right[k]))
                {
                    return false;
                }
            }

            return true;
        }

        static bool SameIndexExpr(SemanticExpression left, SemanticExpression right)
        {
            if (SemanticConstants.TryInt64(left, out var lv) && SemanticConstants.TryInt64(right, out var rv))
            {
                return lv == rv;
            }

            return (left, right) switch
            {
                (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
                (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
                (SemanticExpression.Unary a, SemanticExpression.Unary b) => a.Operator == b.Operator && SameIndexExpr(a.Operand, b.Operand),
                (SemanticExpression.Binary a, SemanticExpression.Binary b) =>
                    a.Operator == b.Operator && SameIndexExpr(a.Left, b.Left) && SameIndexExpr(a.Right, b.Right),
                _ => StructuralEquality.Equal(left, right)
            };
        }

        static bool IsCallFreeLocation(SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).All(node => node is not (
                SemanticExpression.Call
                or SemanticExpression.Await
                or SemanticExpression.Lambda
                or SemanticExpression.RuntimeIntrinsic
                or SemanticExpression.NewObject
                or SemanticExpression.NewArray));

        static bool CannotThrowExpr(SemanticExpression expr) =>
            expr switch
            {
                SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
                SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized", Arguments.IsEmpty: true } => true,
                SemanticExpression.Field { IsStatic: false, Receiver: { } recv } =>
                    (recv is SemanticExpression.Parameter { Index: -1 })
                    || (recv.Type is TypeConstraint.ManagedValue && CannotThrowExpr(recv)),
                SemanticExpression.Field { IsStatic: true } => true,
                SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue } created when IsKnownPureMathStruct(created.ObjectType) =>
                    created.Arguments.All(CannotThrowExpr),
                SemanticExpression.Unary unary when ConditionEvaluation.IsRegisterOperator(unary) => CannotThrowExpr(unary.Operand),
                SemanticExpression.Binary
                {
                    Operator: not ("/" or "%" or "/u" or "%u" or "div" or "rem" or "udiv" or "urem" or "sdiv" or "srem" or "div.un" or "rem.un")
                } binary => CannotThrowExpr(binary.Left) && CannotThrowExpr(binary.Right),
                _ => false
            };

        static bool AddressMayThrow(SemanticExpression target) =>
            target switch
            {
                SemanticExpression.Local or SemanticExpression.Parameter => false,
                SemanticExpression.Field { IsStatic: true } => false,
                SemanticExpression.Field { IsStatic: false, Receiver: { } recv } =>
                    recv is not SemanticExpression.Parameter { Index: -1 }
                    && (recv.Type is not TypeConstraint.ManagedValue || AddressMayThrow(recv)),
                _ => true
            };

        static int? FindRootLocalId(SemanticExpression expr)
        {
            var cur = expr;
            while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } recv })
            {
                cur = recv;
            }

            return cur is SemanticExpression.Local loc ? loc.Id : null;
        }

        static bool ContainsArrayElement(SemanticExpression expr) =>
            SemanticExpressionWalk.All(expr).Any(node => node is SemanticExpression.ArrayElement);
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
