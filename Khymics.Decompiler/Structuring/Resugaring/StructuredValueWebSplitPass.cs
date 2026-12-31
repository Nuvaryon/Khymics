using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 值类型局部按定义网拆开。LLVM 的栈着色让生命期不重叠的结构体局部共用一个栈槽，帧变量恢复一槽一个局部：
/// PathfindingArrowHandler 的 <c>t</c> 先装方向（三个字段写，当 LookRotation 的实参），后来整颗换成 rotation 的拷贝（当 Slerp 的实参），
/// 两段之间没有任何数据流，却是同一个变量——方法头一句 <c>Quaternion t = default</c>，后一段也内联不掉。
/// <para>
/// 按到达定义把每次读连到能到达它的那些写（并查集）：整颗赋值、<c>out</c> 实参是新值的开始（for 头里重述的初值不是，见 <see cref="StructuredForInitializers"/>）；字段写、<c>ref</c> 实参、
/// 以它为接收者的实例调用是在原值上改（既读又写，同一张网）；条件里短路的那一侧、<c>?:</c> 的两臂只是可能发生。
/// 量得出 metadata 布局时到达定义按字段记：直接字段写 <c>v.f = x</c> 只盖掉 f 那一格，读 <c>v.f</c> 只连 f 那一格的写；整块当另一个值类型 U 的
/// 形参读（按值或 in 引用，栈着色共用的槽当 Vector3 传）只读到 U 的体积盖住的那几格。RotationTowardsObjectSequence 的槽每圈先装方向
/// x / y / z 当 LookRotation 的 Vector3 实参，再逐字段抄进 rotation 的 x / y / z / w 当 Slerp 的实参：上一圈留下的 w 那个方向实参读不到，
/// 两段是两张网。没人读的字段写（死写）不另起一张网，跟着它盖掉的那张。
/// 每张网一个局部（含方法入口那次隐式清零的那张保留原编号）。值不变：每次读看到的仍是同一组写。
/// 体里有 goto / 标签 / 分派器时整个不动；局部出现在 try、lambda、foreach / using / catch 的声明里时这个局部不动。
/// </para>
/// </summary>
public sealed class StructuredValueWebSplitPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (Unstructured(body))
        {
            return body;
        }

        var candidates = Candidates(body);
        if (candidates.Count == 0)
        {
            return body;
        }

        var originalBody = body;
        // 每次出现一个独立的对象：按出现处记网，共用实例会把两处混成一处。
        body = StructuredExpressionMap.Map(body, expression =>
            expression is SemanticExpression.Local local && candidates.Contains(local.Id) ? local with { } : expression);
        var next = new StructuredLocalNumbering(body);
        var renames = new Dictionary<SemanticExpression.Local, int>(ReferenceEqualityComparer.Instance);
        var initialized = new List<(SemanticExpression.Local Local, Layout? Layout)>();
        var layouts = Layouts(body, candidates, context.FieldLookup);
        var restated = StructuredForInitializers.Restated(body);
        foreach (var id in candidates.Order())
        {
            var webs = new Webs(id, layouts.GetValueOrDefault(id), restated);
            if (!webs.Analyse(body) || webs.Classes() is not { Count: > 1 } classes)
            {
                continue;
            }

            // 入口那张网（以及第一张）保留原编号，其余各取新号。
            var keep = webs.EntryClass();
            foreach (var (occurrence, web) in webs.Occurrences)
            {
                if (web != keep)
                {
                    if (!classes.TryGetValue(web, out var assigned))
                    {
                        continue;
                    }

                    if (assigned < 0)
                    {
                        if (next.Allocate(id) is not { } fresh)
                        {
                            break;
                        }

                        classes[web] = assigned = fresh;
                        if (!webs.HasWholeDefinition(web))
                        {
                            initialized.Add((occurrence with { Id = assigned }, layouts.GetValueOrDefault(id)));
                        }
                    }

                    renames[occurrence] = assigned;
                }
            }
        }

        if (renames.Count == 0)
        {
            return originalBody;
        }

        var split = StructuredExpressionMap.Map(body, expression =>
            expression is SemanticExpression.Local local && renames.TryGetValue(local, out var renamed)
                ? local with { Id = renamed }
                : expression);
        foreach (var (local, layout) in initialized)
        {
            split = Scalar(split, local, layout, next) ?? Initialize(split, local);
        }

        return split;
    }

    /// <summary>
    /// 只有字段写、所有出现又都是同一个字段的网（Slingshot：forward2 的槽在 if 两臂各写 x、之后只读 x——一枚 float 借了 Vector3 的槽）：
    /// 那就是这个字段类型（metadata 布局）的一个局部，不是只用一个字段的结构体，也不用先清零。
    /// </summary>
    private static StructuredStatement.Block? Scalar(
        StructuredStatement.Block body,
        SemanticExpression.Local local,
        Layout? layout,
        StructuredLocalNumbering next)
    {
        if (layout is null)
        {
            return null;
        }

        var occurrences = 0;
        var accesses = 0;
        FieldKey? field = null;
        foreach (var expression in StructuredExpressionWalk.All(body))
        {
            if (expression is SemanticExpression.Local { Id: var id } && id == local.Id)
            {
                occurrences++;
            }

            if (expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Id: var owner } } access
                && owner == local.Id)
            {
                accesses++;
                if (field is { } seen && !(seen.Name == access.Key.Name && TypeKey.SameDefinition(seen.DeclaringType, access.Key.DeclaringType)))
                {
                    return null;
                }

                field = access.Key;
            }
        }

        if (field is not { } key
            || accesses != occurrences
            || layout.FieldType(key) is not { } type
            || type is TypeConstraint.Unknown or TypeConstraint.Conflict
            || next.Allocate(local.Id) is not { } fresh)
        {
            return null;
        }

        var scalar = new SemanticExpression.Local(fresh, key.Name, type, local.Evidence);
        var replaced = StructuredExpressionMap.Map(body, expression =>
            expression is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Id: var owner } } && owner == local.Id
                ? scalar with { }
                : expression);

        // 首次赋值常在 if 的一臂里：声明（不带初值）放在包住它所有出现的最近块里，不靠之后的作用域修补（lambda 体里补不上）。
        return Initialize(replaced, scalar, "Uninitialized");
    }

    /// <summary>
    /// 只有字段写、没有整颗定义的网（按字段的到达定义拆出来的新局部）：发射器只认整颗赋值、out 实参这类定义，读会写成「未定义局部值」。
    /// 在包住它所有出现的最近那个块里、第一次出现的那句之前补 <c>v = default</c>。这张网的读只读到它自己的字段写，别的字段读不到，
    /// 清零不改值；落进循环体也一样——读若能被上一圈的写到达，循环前到达的写也会到达它，那就不是只有字段写的网。
    /// </summary>
    private static StructuredStatement.Block Initialize(StructuredStatement.Block block, SemanticExpression.Local local, string initial = "Default")
    {
        var holding = Enumerable.Range(0, block.Statements.Length)
            .Where(index => Mentions(block.Statements[index], local.Id))
            .ToList();
        if (holding.Count == 0)
        {
            return block;
        }

        var first = holding[0];
        if (holding.Count == 1 && Descend(block.Statements[first], local, initial) is { } inner)
        {
            return block with { Statements = block.Statements.SetItem(first, inner) };
        }

        var zero = new StructuredStatement.Semantic(
            new SemanticStatement.Assign(
                local,
                new SemanticExpression.RuntimeIntrinsic(initial, [], local.Type, local.Evidence),
                local.Evidence),
            local.Evidence);
        return block with { Statements = block.Statements.Insert(first, zero) };
    }

    /// <summary>出现全在这一句的某一个子块里（条件、步进这些头部不提它）时，改到那个子块里去补。</summary>
    private static StructuredStatement? Descend(StructuredStatement statement, SemanticExpression.Local local, string initial)
    {
        bool In(SemanticExpression? expression) =>
            expression is not null && SemanticExpressionWalk.All(expression).Any(item => item is SemanticExpression.Local { Id: var id } && id == local.Id);
        bool InBlock(StructuredStatement.Block? block) => block is not null && Mentions(block, local.Id);
        switch (statement)
        {
            case StructuredStatement.Block nested:
                return Initialize(nested, local, initial);
            case StructuredStatement.If conditional when !In(conditional.Condition) && InBlock(conditional.Then) != InBlock(conditional.Else):
                return InBlock(conditional.Then)
                    ? conditional with { Then = Initialize(conditional.Then, local, initial) }
                    : conditional with { Else = Initialize(conditional.Else!, local, initial) };
            case StructuredStatement.While loop when !In(loop.Condition):
                return loop with { Body = Initialize(loop.Body, local, initial) };
            case StructuredStatement.DoWhile loop when !In(loop.Condition):
                return loop with { Body = Initialize(loop.Body, local, initial) };
            case StructuredStatement.For loop
                when !Mentions(new StructuredStatement.Semantic(loop.Initializer, loop.Evidence), local.Id)
                    && !In(loop.Condition)
                    && !Mentions(new StructuredStatement.Semantic(loop.Iterator, loop.Evidence), local.Id):
                return loop with { Body = Initialize(loop.Body, local, initial) };
            case StructuredStatement.ForEach loop when !In(loop.Item) && !In(loop.Collection):
                return loop with { Body = Initialize(loop.Body, local, initial) };
            case StructuredStatement.Using scope when !In(scope.Resource) && !In(scope.Initializer):
                return scope with { Body = Initialize(scope.Body, local, initial) };
            case StructuredStatement.Switch selection
                when !In(selection.Selector) && !selection.Cases.Any(item => item.Matches.Any(In)):
            {
                var arms = selection.Cases.Select(item => InBlock(item.Body)).ToList();
                var inDefault = InBlock(selection.Default);
                if (arms.Count(held => held) + (inDefault ? 1 : 0) != 1)
                {
                    return null;
                }

                return inDefault
                    ? selection with { Default = Initialize(selection.Default, local, initial) }
                    : selection with
                    {
                        Cases = [.. selection.Cases.Select((item, index) => arms[index] ? item with { Body = Initialize(item.Body, local, initial) } : item)]
                    };
            }

            default:
                return null;
        }
    }

    private static bool Mentions(StructuredStatement statement, int id) =>
        StructuredExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(local => local.Id == id);

    /// <summary>每个候选局部的值类型布局（metadata；量不出时没有这一项，整值一格，字段写一律算在原值上改）。</summary>
    private static Dictionary<int, Layout> Layouts(
        StructuredStatement.Block body,
        HashSet<int> candidates,
        Semantics.IInstanceFieldLookup? lookup)
    {
        var layouts = new Dictionary<int, Layout>();
        if (lookup is null)
        {
            return layouts;
        }

        foreach (var local in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>())
        {
            if (candidates.Contains(local.Id)
                && !layouts.ContainsKey(local.Id)
                && local.Type is TypeConstraint.ManagedValue { Type: var type }
                && lookup.ValueTypeInstanceFields(type) is { Length: > 0 } fields
                && !HasOverlappingFields(type, fields, lookup))
            {
                layouts[local.Id] = new Layout(type, fields, lookup);
            }
        }

        return layouts;
    }

    /// <summary>显式布局联合体（字段偏移重叠，如 [FieldOffset(0)] int i; [FieldOffset(0)] float f;）不可按字段分格拆开。</summary>
    private static bool HasOverlappingFields(
        TypeKey type,
        ImmutableArray<Semantics.ValueTypeField> fields,
        Semantics.IInstanceFieldLookup lookup)
    {
        for (var i = 0; i < fields.Length; i++)
        {
            for (var j = i + 1; j < fields.Length; j++)
            {
                if (fields[i].Offset == fields[j].Offset
                    || Semantics.SemanticValueStability.FieldsOverlapExplicitly(fields[i].Key, fields[j].Key, lookup, type))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 值类型局部的存储按实例字段分格（metadata 布局顺序）。当另一个值类型 U 读时读到位移落在 U 体积之内的那些字段——
    /// 字段只要起点在里面就算读到（量不出 U 的体积、或 U 就是这个类型时是全部）。
    /// </summary>
    private sealed class Layout(TypeKey type, ImmutableArray<Semantics.ValueTypeField> fields, Semantics.IInstanceFieldLookup lookup)
    {
        public int Width => fields.Length;

        /// <summary>直接字段 <c>v.f</c> 占哪一格；不是这个值类型自己的字段时为 null（按整值算）。</summary>
        public int? Slot(FieldKey field)
        {
            if (!TypeKey.SameDefinition(field.DeclaringType, type))
            {
                return null;
            }

            for (var slot = 0; slot < fields.Length; slot++)
            {
                if (string.Equals(fields[slot].Key.Name, field.Name, StringComparison.Ordinal))
                {
                    return slot;
                }
            }

            return null;
        }

        /// <summary>直接字段 <c>v.f</c> 的 metadata 类型；不是这个值类型自己的字段时为 null。</summary>
        public TypeConstraint? FieldType(FieldKey field) => Slot(field) is { } slot ? fields[slot].Type : null;

        public IReadOnlySet<int>? View(TypeKey view) =>
            TypeKey.SameDefinition(view, type) || lookup.UnboxedInstanceSize(view) is not { } size
                ? null
                : Enumerable.Range(0, fields.Length).Where(slot => fields[slot].Offset < size).ToHashSet();
    }

    private static bool Unstructured(StructuredStatement statement) =>
        statement is StructuredStatement.Goto or StructuredStatement.Label or StructuredStatement.GotoCase
        || Children(statement).Any(Unstructured);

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
            StructuredStatement.Switch selection => selection.Cases.Select(item => (StructuredStatement)item.Body).Append(selection.Default),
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

    /// <summary>
    /// 值类型局部（出现处都是同一个 ManagedValue），不在 try、lambda、foreach / using / catch 的声明里。
    /// </summary>
    private static HashSet<int> Candidates(StructuredStatement.Block body)
    {
        var types = new Dictionary<int, TypeConstraint.ManagedValue?>();
        var scalars = new Dictionary<int, TypeConstraint?>();
        foreach (var local in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Local>())
        {
            var type = local.Type as TypeConstraint.ManagedValue;
            types[local.Id] = types.TryGetValue(local.Id, out var seen)
                ? seen is not null && type is not null && TypeKey.SameDefinition(seen.Type, type.Type) ? seen : null
                : type;
            var scalar = local.Type is TypeConstraint.Integer or TypeConstraint.Float ? local.Type : null;
            scalars[local.Id] = scalars.TryGetValue(local.Id, out var known)
                ? known is not null && scalar is not null && SameScalar(known, scalar) ? known : null
                : scalar;
        }

        // 基元类型的局部：同一个帧槽被几段互不相干的值复用——Roslyn 给「常量调 ToString」分配的临时槽按地址交出去、
        // 在后面的语句里复用（MenuShop.RefreshShop：t = 0; a = t.ToString(); t = 1; b = t.ToString(); …; t = l + 1）。
        // 只看整颗写了不止一次的：只写一次的本来就是一张网。
        var writes = new Dictionary<int, int>();
        CountWholeWrites(body, writes);

        var excluded = new HashSet<int>();
        ExcludeTry(body, excluded);
        // lambda 体里出现的局部（闭包捕获）与被取地址（&v / &v.f）逃逸的局部不动。
        foreach (var lambda in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Lambda>())
        {
            excluded.UnionWith(SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Select(local => local.Id));
        }

        foreach (var address in StructuredExpressionWalk.All(body).OfType<SemanticExpression.AddressOf>())
        {
            if (StructuredLocalWrites.StackRoot(address.Target) is SemanticExpression.Local escaped)
            {
                excluded.Add(escaped.Id);
            }
        }

        foreach (var unary in StructuredExpressionWalk.All(body).OfType<SemanticExpression.Unary>())
        {
            if (SemanticAliasing.IsAddressTakenUnary(unary)
                && StructuredLocalWrites.StackRoot(unary.Operand) is SemanticExpression.Local escaped)
            {
                excluded.Add(escaped.Id);
            }
        }

        foreach (var keepAlive in StructuredExpressionWalk.All(body).OfType<SemanticExpression.RuntimeIntrinsic>())
        {
            if (keepAlive.Name == "__test.keep_alive__")
            {
                foreach (var keepLocal in SemanticExpressionWalk.All(keepAlive).OfType<SemanticExpression.Local>())
                {
                    excluded.Add(keepLocal.Id);
                }
            }
        }

        return
        [
            .. types.Where(pair => pair.Value is not null).Select(pair => pair.Key)
                .Concat(scalars.Where(pair => pair.Value is not null && writes.GetValueOrDefault(pair.Key) > 1).Select(pair => pair.Key))
                .Where(id => !excluded.Contains(id))
        ];
    }

    /// <summary>同一种基元：整数与整数、浮点与浮点，宽度相同（有无符号只是读法）。</summary>
    private static bool SameScalar(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Integer { Width: var a } && right is TypeConstraint.Integer { Width: var b } && a == b
        || left is TypeConstraint.Float { Width: var c } && right is TypeConstraint.Float { Width: var d } && c == d;

    /// <summary>各局部被整颗赋值的次数（for 的初值、步进也算）。</summary>
    private static void CountWholeWrites(StructuredStatement statement, Dictionary<int, int> writes)
    {
        void Count(SemanticStatement semantic)
        {
            if (semantic is SemanticStatement.Assign { Target: SemanticExpression.Local local })
            {
                writes[local.Id] = writes.GetValueOrDefault(local.Id) + 1;
            }
        }

        switch (statement)
        {
            case StructuredStatement.Semantic semantic:
                Count(semantic.Statement);
                break;
            case StructuredStatement.For loop:
                Count(loop.Initializer);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraInitializers)
                    {
                        Count(extra);
                    }
                }

                Count(loop.Iterator);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in loop.ExtraIterators)
                    {
                        Count(extra);
                    }
                }

                break;
        }

        foreach (var child in Children(statement))
        {
            CountWholeWrites(child, writes);
        }
    }

    /// <summary>try 里出现的局部、foreach / using / catch 声明的局部：异常边和语句自带的声明都不在这里的流里。</summary>
    private static void ExcludeTry(StructuredStatement statement, HashSet<int> excluded)
    {
        switch (statement)
        {
            case StructuredStatement.Try guarded:
                excluded.UnionWith(StructuredExpressionWalk.All(guarded).OfType<SemanticExpression.Local>().Select(local => local.Id));
                return;
            case StructuredStatement.ForEach { Item: { } item }:
                excluded.Add(item.Id);
                break;
            case StructuredStatement.Using scope:
                excluded.Add(scope.Resource.Id);
                break;
        }

        foreach (var child in Children(statement))
        {
            ExcludeTry(child, excluded);
        }
    }

    /// <summary>
    /// 一个局部的到达定义与定义网。定义以出现处的对象为键；方法入口的隐式清零用 <see cref="Entry"/>。
    /// 状态里记的是 <see cref="Fact"/>：哪一格到达的是哪次写（没有布局时只有一格，就是整值）。
    /// </summary>
    private sealed class Webs(int id, Layout? layout, IReadOnlySet<StructuredStatement.For> restated)
    {
        private static readonly object Entry = new();

        private readonly Dictionary<object, object> _parent = new(ReferenceEqualityComparer.Instance);

        private readonly Dictionary<object, ImmutableHashSet<object>> _heads = new(ReferenceEqualityComparer.Instance);

        private readonly Dictionary<object, Fact[]> _facts = new(ReferenceEqualityComparer.Instance);

        private bool _changed;

        private bool _recording;

        private List<ImmutableHashSet<object>> _breaks = [];

        private List<ImmutableHashSet<object>> _continues = [];

        /// <summary>每次出现（读、写）属于哪张网（并查集的根）。</summary>
        public List<(SemanticExpression.Local Occurrence, object Web)> Occurrences { get; } = [];

        private readonly List<(SemanticExpression.Local Occurrence, object Key)> _recorded = [];

        /// <summary>读到旧值的出现（读、在原值上改）所在的网。</summary>
        private readonly List<object> _reads = [];

        /// <summary>直接字段写，和它盖掉的那一格原来到达的写。</summary>
        private readonly List<(object Write, ImmutableArray<object> Killed)> _kills = [];

        /// <summary>整颗定义（整颗赋值、out 实参、结构体返回槽）。</summary>
        private readonly List<object> _whole = [];

        private int Width => layout?.Width ?? 1;

        /// <summary>
        /// 在运行时残留（store.compound / load.* 这类按 lane 搬值的内建）里：那里读到的字段说明不了只读这一格——多半是整颗拷贝丢了几条 lane
        /// （FrameCounter 的 <c>store.compound(cm.Duration, cm.VarFps, cm2)</c> 就是返回整颗 cm），一律按整值读。
        /// </summary>
        private int _residue;

        private static ImmutableHashSet<object> Nothing => ImmutableHashSet.Create<object>(ReferenceEqualityComparer.Instance);

        public bool Analyse(StructuredStatement.Block body)
        {
            var entry = Write(Entry, Nothing, null);
            Find(Entry);
            for (var round = 0; round < 64; round++)
            {
                _changed = false;
                Statement(body, entry);
                if (!_changed)
                {
                    _recording = true;
                    Statement(body, entry);
                    KeepDeadWrites();
                    foreach (var (occurrence, key) in _recorded)
                    {
                        Occurrences.Add((occurrence, Find(key)));
                    }

                    return true;
                }
            }

            return false;
        }

        public object EntryClass() => Find(Entry);

        /// <summary>这张网里有没有整颗定义；只有字段写的网要先清零（见 <see cref="Initialize"/>）。</summary>
        public bool HasWholeDefinition(object web) =>
            ReferenceEquals(web, Find(Entry)) || _whole.Any(key => ReferenceEquals(Find(key), web));

        /// <summary>网的根 → 分配的新编号（尚未分配为 -1）。</summary>
        public Dictionary<object, int>? Classes()
        {
            var roots = new Dictionary<object, int>(ReferenceEqualityComparer.Instance);
            foreach (var (_, web) in Occurrences)
            {
                roots.TryAdd(web, -1);
            }

            return roots;
        }

        private object Find(object key)
        {
            if (!_parent.TryGetValue(key, out var parent))
            {
                _parent[key] = key;
                return key;
            }

            while (!ReferenceEquals(parent, _parent[parent]))
            {
                parent = _parent[parent];
            }

            _parent[key] = parent;
            return parent;
        }

        private void Union(object left, object right)
        {
            var a = Find(left);
            var b = Find(right);
            if (!ReferenceEquals(a, b))
            {
                _parent[a] = b;
            }
        }

        private void Use(SemanticExpression.Local occurrence, ImmutableHashSet<object> state, IReadOnlySet<int>? slots = null)
        {
            object? first = null;
            foreach (var key in Reaching(state, slots))
            {
                if (first is null)
                {
                    first = key;
                }
                else
                {
                    Union(first, key);
                }
            }

            if (_recording && first is not null)
            {
                _recorded.Add((occurrence, first));
                _reads.Add(first);
            }
        }

        /// <summary>
        /// 在原值上改（<paramref name="slots"/> 为 null 是整值）：读到达的那些写，自己也是这张网上的一次写。
        /// 字段写（<paramref name="reads"/> 为假）只为拼出新值才接着原值，算不上有人读了这张网。
        /// </summary>
        private ImmutableHashSet<object> Modify(
            SemanticExpression.Local occurrence,
            ImmutableHashSet<object> state,
            IReadOnlySet<int>? slots = null,
            bool reads = true)
        {
            foreach (var key in Reaching(state, slots))
            {
                Union(occurrence, key);
            }

            Find(occurrence);
            if (_recording)
            {
                _recorded.Add((occurrence, occurrence));
                if (reads)
                {
                    _reads.Add(occurrence);
                }
            }

            return Write(occurrence, state, slots);
        }

        /// <summary>整颗换成新值：一张新网的开始。</summary>
        private ImmutableHashSet<object> Define(SemanticExpression.Local occurrence)
        {
            Find(occurrence);
            if (_recording)
            {
                _recorded.Add((occurrence, occurrence));
                _whole.Add(occurrence);
            }

            return Write(occurrence, Nothing, null);
        }

        /// <summary>直接字段写只换掉那一格：别的格照旧到达原来的写。</summary>
        private ImmutableHashSet<object> Define(SemanticExpression.Local occurrence, ImmutableHashSet<object> state, int slot)
        {
            var only = new HashSet<int> { slot };
            Find(occurrence);
            if (_recording)
            {
                _recorded.Add((occurrence, occurrence));
                _kills.Add((occurrence, [.. Reaching(state, only)]));
            }

            return Write(occurrence, state, only);
        }

        /// <summary>第 <see cref="Slot"/> 格到达的是 <see cref="Def"/> 那次写。每个（写, 格）只造一个，状态按引用比。</summary>
        private sealed class Fact(object def, int slot)
        {
            public object Def { get; } = def;

            public int Slot { get; } = slot;
        }

        private Fact FactOf(object def, int slot)
        {
            if (!_facts.TryGetValue(def, out var row))
            {
                _facts[def] = row = new Fact[Width];
            }

            return row[slot] ??= new Fact(def, slot);
        }

        /// <summary><paramref name="slots"/>（null 是全部格）里到达的那些写。</summary>
        private static IEnumerable<object> Reaching(ImmutableHashSet<object> state, IReadOnlySet<int>? slots) =>
            state.Cast<Fact>().Where(fact => slots is null || slots.Contains(fact.Slot)).Select(fact => fact.Def);

        /// <summary>写完之后 <paramref name="slots"/>（null 是全部格）到达的只有这次写。</summary>
        private ImmutableHashSet<object> Write(object def, ImmutableHashSet<object> state, IReadOnlySet<int>? slots) =>
            state.Where(fact => slots is not null && !slots.Contains(((Fact)fact).Slot))
                .Concat(Enumerable.Range(0, Width).Where(slot => slots is null || slots.Contains(slot)).Select(slot => FactOf(def, slot)))
                .ToImmutableHashSet(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// 没人读的字段写不另起一张网：与按整值分析时一样，并进它盖掉的那一格原来到达的写所在的网（并网只会少拆，值不变）。
        /// 反过来，没人读的网（方法头的清零、随后就被整格盖掉的更深一层字段写）被字段写盖掉、盖掉它的写都在同一张活网里时也并进去——
        /// 按整值分析时那些字段写本来就接着它；盖掉它的写分属几张活网时不并，免得把拆开的值又连回一个变量。
        /// </summary>
        private void KeepDeadWrites()
        {
            var live = _reads.Select(Find).ToHashSet(ReferenceEqualityComparer.Instance);
            foreach (var (write, killed) in _kills)
            {
                if (live.Contains(Find(write)))
                {
                    continue;
                }

                foreach (var key in killed)
                {
                    Union(write, key);
                }
            }

            var overwriters = new Dictionary<object, HashSet<object>>(ReferenceEqualityComparer.Instance);
            foreach (var (write, killed) in _kills)
            {
                var writer = Find(write);
                if (!live.Contains(writer))
                {
                    continue;
                }

                foreach (var key in killed)
                {
                    var dead = Find(key);
                    if (!live.Contains(dead))
                    {
                        if (!overwriters.TryGetValue(dead, out var by))
                        {
                            overwriters[dead] = by = new HashSet<object>(ReferenceEqualityComparer.Instance);
                        }

                        by.Add(writer);
                    }
                }
            }

            foreach (var (dead, by) in overwriters)
            {
                if (by.Count == 1)
                {
                    Union(dead, by.First());
                }
            }
        }

        private static ImmutableHashSet<object> Join(ImmutableHashSet<object> left, ImmutableHashSet<object> right) =>
            left.Union(right);

        private static ImmutableHashSet<object> Join(IEnumerable<ImmutableHashSet<object>> states) =>
            states.Aggregate(ImmutableHashSet.Create<object>(ReferenceEqualityComparer.Instance), Join);

        private bool Mine(SemanticExpression? expression) =>
            expression is SemanticExpression.Local local && local.Id == id;

        /// <summary>值里读到这个局部（out 实参位是写，不算读）。</summary>
        private bool ReadsSelf(SemanticExpression value)
        {
            var written = SemanticExpressionWalk.All(value)
                .OfType<SemanticExpression.Call>()
                .SelectMany(call => call.Arguments.Where((argument, index) =>
                    Mine(argument)
                    && !call.ParameterTypes.IsDefaultOrEmpty
                    && index < call.ParameterTypes.Length
                    && call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out }))
                .ToHashSet(ReferenceEqualityComparer.Instance);
            return SemanticExpressionWalk.All(value).Any(expression => Mine(expression) && !written.Contains(expression));
        }

        /// <summary>字段链的根：<c>v.a.b</c> 是 v。</summary>
        private SemanticExpression.Local? Root(SemanticExpression target)
        {
            while (target is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
            {
                target = receiver;
            }

            return Mine(target) ? (SemanticExpression.Local)target : null;
        }

        /// <summary>字段链上直接挂在这个局部上的那一层：<c>v.a.b</c> 是 <c>v.a</c>。</summary>
        private SemanticExpression.Field? Top(SemanticExpression target)
        {
            while (target is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
            {
                if (Mine(receiver))
                {
                    return field;
                }

                target = receiver;
            }

            return null;
        }

        /// <summary>按值或按 in 引用当形参传：形参是别的值类型时只读到它的体积盖住的那几格。</summary>
        private IReadOnlySet<int>? Viewed(SemanticExpression.Call call, int index) =>
            layout is null || call.ParameterTypes.IsDefaultOrEmpty || index >= call.ParameterTypes.Length
                ? null
                : call.ParameterTypes[index] switch
                {
                    TypeConstraint.ManagedValue { Type: var view } => layout.View(view),
                    TypeConstraint.ManagedByRef { Type: { } view, Direction: ByRefDirection.In } => layout.View(view),
                    _ => null
                };

        private ImmutableHashSet<object> Statement(StructuredStatement statement, ImmutableHashSet<object> state)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: var semantic }:
                    return Semantic(semantic, state);
                case StructuredStatement.Block block:
                    foreach (var item in block.Statements)
                    {
                        state = Statement(item, state);
                    }

                    return state;
                case StructuredStatement.If conditional:
                {
                    var (whenTrue, whenFalse) = Condition(conditional.Condition, state);
                    var then = Statement(conditional.Then, whenTrue);
                    var otherwise = conditional.Else is { } elseBlock ? Statement(elseBlock, whenFalse) : whenFalse;
                    return Join(then, otherwise);
                }

                case StructuredStatement.While loop:
                    return Loop(state, head => Condition(loop.Condition, head), loop.Body, null, default, conditionFirst: true);
                case StructuredStatement.DoWhile loop:
                    return Loop(state, head => Condition(loop.Condition, head), loop.Body, null, default, conditionFirst: false);
                case StructuredStatement.For loop:
                {
                    // 重述的初值（循环变量此刻已经是这个值，见 StructuredForInitializers）只是读：循环前那句与循环是同一张网，
                    // 拆开的话前一句成了死写、计数器成了头部声明，循环后的读就出了作用域。
                    var initialized = restated.Contains(loop)
                        ? Expression(loop.Initializer.Value, Expression(loop.Initializer.Target, state))
                        : Semantic(loop.Initializer, state);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            initialized = Semantic(extra, initialized);
                        }
                    }

                    return Loop(initialized, head => Condition(loop.Condition, head), loop.Body, loop.Iterator, loop.ExtraIterators, conditionFirst: true);
                }

                case StructuredStatement.Switch selection:
                {
                    var selected = Expression(selection.Selector, state);
                    var outerBreaks = _breaks;
                    _breaks = [];
                    var ends = new List<ImmutableHashSet<object>>();
                    foreach (var item in selection.Cases)
                    {
                        ends.Add(Statement(item.Body, selected));
                    }

                    ends.Add(Statement(selection.Default, selected));
                    ends.AddRange(_breaks);
                    _breaks = outerBreaks;
                    return Join(ends);
                }

                case StructuredStatement.ForEach loop:
                {
                    var collected = Expression(loop.Collection, state);
                    return Loop(collected, head => (head, head), loop.Body, null, default, conditionFirst: true);
                }

                case StructuredStatement.Using scope:
                    return Statement(scope.Body, Expression(scope.Initializer, state));
                case StructuredStatement.Try guarded:
                {
                    // 候选局部不在 try 里；try 里的读写与它无关，状态原样穿过。
                    var joined = Statement(guarded.Body, state);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            joined = Join(joined, Statement(clause.Body, state));
                        }
                    }
                    else
                    {
                        joined = Join(joined, Statement(guarded.Handler, state));
                    }

                    if (guarded.Finally is { } fin)
                    {
                        joined = Join(joined, Statement(fin, state));
                    }

                    return joined;
                }
                case StructuredStatement.Break:
                    _breaks.Add(state);
                    return ImmutableHashSet.Create<object>(ReferenceEqualityComparer.Instance);
                case StructuredStatement.Continue:
                    _continues.Add(state);
                    return ImmutableHashSet.Create<object>(ReferenceEqualityComparer.Instance);
                default:
                    return state;
            }
        }

        private ImmutableHashSet<object> Loop(
            ImmutableHashSet<object> entry,
            Func<ImmutableHashSet<object>, (ImmutableHashSet<object> WhenTrue, ImmutableHashSet<object> WhenFalse)> condition,
            StructuredStatement.Block body,
            SemanticStatement.Assign? iterator,
            ImmutableArray<SemanticStatement.Assign> extraIterators,
            bool conditionFirst)
        {
            // 循环头的状态按不动点收：头 = 进来 ∪ 回边（体尾 / continue 经步进）。
            var key = (object)body;
            var head = _heads.TryGetValue(key, out var known) ? Join(known, entry) : entry;
            var outerBreaks = _breaks;
            var outerContinues = _continues;
            ImmutableHashSet<object> exit;
            _breaks = [];
            _continues = [];
            if (conditionFirst)
            {
                var (whenTrue, whenFalse) = condition(head);
                var end = Statement(body, whenTrue);
                var back = Join(_continues.Append(end));
                if (iterator is not null)
                {
                    back = Semantic(iterator, back);
                }

                if (!extraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extra in extraIterators)
                    {
                        back = Semantic(extra, back);
                    }
                }

                Grow(key, head, back);
                exit = Join(_breaks.Append(whenFalse));
            }
            else
            {
                var end = Statement(body, head);
                var (whenTrue, whenFalse) = condition(Join(_continues.Append(end)));
                Grow(key, head, whenTrue);
                exit = Join(_breaks.Append(whenFalse));
            }

            _breaks = outerBreaks;
            _continues = outerContinues;
            return exit;
        }

        private void Grow(object key, ImmutableHashSet<object> head, ImmutableHashSet<object> back)
        {
            var grown = Join(head, back);
            if (!_heads.TryGetValue(key, out var known) || !known.SetEquals(grown))
            {
                _heads[key] = grown;
                _changed = true;
            }
        }

        private ImmutableHashSet<object> Semantic(SemanticStatement statement, ImmutableHashSet<object> state)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: var target, Value: var value }:
                {
                    if (Mine(target))
                    {
                        // 新值读旧值（n = op_Increment(n)、q = q * r）是同一个变量上的更新，源码就是一个变量（n++）：
                        // 接着原来那张网。栈槽复用拆的是互不相关的值，那种整颗赋值不读旧值。
                        var after = Expression(value, state);
                        return ReadsSelf(value)
                            ? Modify((SemanticExpression.Local)target, after)
                            : Define((SemanticExpression.Local)target, after);
                    }

                    if (Root(target) is { } root)
                    {
                        // 目标的接收者是局部本身，不求值；先求右边。直接字段写只换掉那一格，更深的（v.a.b = x）在 a 那一格上改；
                        // 量不出布局时在原值上改。
                        var after = Expression(value, state);
                        if (Top(target) is { } field && layout?.Slot(field.Key) is { } slot)
                        {
                            return ReferenceEquals(field, target)
                                ? Define(root, after, slot)
                                : Modify(root, after, new HashSet<int> { slot }, reads: false);
                        }

                        return Modify(root, after, reads: false);
                    }

                    return Expression(value, Expression(target, state));
                }

                case SemanticStatement.Return or SemanticStatement.Throw:
                {
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        state = Expression(root, state);
                    }

                    return ImmutableHashSet.Create<object>(ReferenceEqualityComparer.Instance);
                }

                default:
                {
                    var residue = statement is SemanticStatement.StoreIntrinsic;
                    _residue += residue ? 1 : 0;
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        state = Expression(root, state);
                    }

                    _residue -= residue ? 1 : 0;
                    return state;
                }
            }
        }

        private ImmutableHashSet<object> Define(SemanticExpression.Local occurrence, ImmutableHashSet<object> afterValue)
        {
            _ = afterValue;
            return Define(occurrence);
        }

        /// <summary>条件求值：给出为真、为假两条路上的状态（短路的另一侧只在一条路上求值）。</summary>
        private (ImmutableHashSet<object> WhenTrue, ImmutableHashSet<object> WhenFalse) Condition(
            SemanticExpression condition,
            ImmutableHashSet<object> state)
        {
            switch (condition)
            {
                case SemanticExpression.Binary { Operator: "&&" } and:
                {
                    var (leftTrue, leftFalse) = Condition(and.Left, state);
                    var (rightTrue, rightFalse) = Condition(and.Right, leftTrue);
                    return (rightTrue, Join(leftFalse, rightFalse));
                }

                case SemanticExpression.Binary { Operator: "||" } or:
                {
                    var (leftTrue, leftFalse) = Condition(or.Left, state);
                    var (rightTrue, rightFalse) = Condition(or.Right, leftFalse);
                    return (Join(leftTrue, rightTrue), rightFalse);
                }

                case SemanticExpression.Unary { Operator: "!" } not:
                {
                    var (whenTrue, whenFalse) = Condition(not.Operand, state);
                    return (whenFalse, whenTrue);
                }

                default:
                {
                    var after = Expression(condition, state);
                    return (after, after);
                }
            }
        }

        /// <summary>表达式按求值顺序走：短路与 ?: 的分支只是可能求值。</summary>
        private ImmutableHashSet<object> Expression(SemanticExpression expression, ImmutableHashSet<object> state)
        {
            switch (expression)
            {
                case SemanticExpression.Local local:
                    if (Mine(local))
                    {
                        Use(local, state);
                    }

                    return state;
                case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local local } field when Mine(local):
                    // 读一个字段只连那一格的写。
                    Use(local, state, _residue == 0 && layout?.Slot(field.Key) is { } slot ? new HashSet<int> { slot } : null);
                    return state;
                case SemanticExpression.Binary { Operator: "&&" or "||" }:
                {
                    var (whenTrue, whenFalse) = Condition(expression, state);
                    return Join(whenTrue, whenFalse);
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "cselect" or "ssa.select", Arguments: [var test, var first, var second] }:
                {
                    var (whenTrue, whenFalse) = Condition(test, state);
                    return Join(Expression(first, whenTrue), Expression(second, whenFalse));
                }

                case SemanticExpression.RuntimeIntrinsic:
                    _residue++;
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        state = Expression(child, state);
                    }

                    _residue--;
                    return state;
                case SemanticExpression.Unary mutate
                    when SemanticAliasing.IsMutatingUnary(mutate):
                    if (Mine(mutate.Operand))
                    {
                        return Modify((SemanticExpression.Local)mutate.Operand, state);
                    }

                    if (Root(mutate.Operand) is { } mutatedRoot)
                    {
                        return Modify(mutatedRoot, state);
                    }

                    return Expression(mutate.Operand, state);
                case SemanticExpression.NewObject created:
                {
                    var outs = new List<SemanticExpression.Local>();
                    for (var index = 0; index < created.Arguments.Length; index++)
                    {
                        var argument = created.Arguments[index];
                        var direction = !created.ParameterTypes.IsDefaultOrEmpty && index < created.ParameterTypes.Length
                            && created.ParameterTypes[index] is TypeConstraint.ManagedByRef byRef
                                ? byRef.Direction
                                : (ByRefDirection?)null;
                        if (Mine(argument) && direction == ByRefDirection.Out)
                        {
                            outs.Add((SemanticExpression.Local)argument);
                        }
                        else if (Mine(argument) && direction == ByRefDirection.Ref)
                        {
                            state = Modify((SemanticExpression.Local)argument, state);
                        }
                        else if (Mine(argument))
                        {
                            Use((SemanticExpression.Local)argument, state);
                        }
                        else if (direction is ByRefDirection.Ref or ByRefDirection.Out && Root(argument) is { } argRoot)
                        {
                            state = Modify(argRoot, state);
                        }
                        else
                        {
                            state = Expression(argument, state);
                        }
                    }

                    foreach (var written in outs)
                    {
                        state = Define(written);
                    }

                    return state;
                }

                case SemanticExpression.Call call:
                {
                    if (call.Receiver is { } receiver)
                    {
                        // 以它为接收者的实例调用：值类型的 this 按引用传，方法里可能改它。
                        state = Mine(receiver) ? Modify((SemanticExpression.Local)receiver, state) : Expression(receiver, state);
                    }

                    var unresolved = call.Method is null && call.ParameterTypes.IsDefaultOrEmpty;
                    var outs = new List<SemanticExpression.Local>();
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        var argument = call.Arguments[index];
                        var direction = !call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length
                            && call.ParameterTypes[index] is TypeConstraint.ManagedByRef byRef
                                ? byRef.Direction
                                : call.ParameterTypes.IsDefault && argument.Type is TypeConstraint.ManagedByRef argByRef
                                    ? argByRef.Direction
                                    : (ByRefDirection?)null;
                        if (Mine(argument) && direction == ByRefDirection.Out)
                        {
                            outs.Add((SemanticExpression.Local)argument);
                        }
                        else if (Mine(argument) && (direction == ByRefDirection.Ref || unresolved))
                        {
                            state = Modify((SemanticExpression.Local)argument, state);
                        }
                        else if (Mine(argument))
                        {
                            Use((SemanticExpression.Local)argument, state, _residue == 0 ? Viewed(call, index) : null);
                        }
                        else if ((direction is ByRefDirection.Ref or ByRefDirection.Out || unresolved) && Root(argument) is { } argRoot)
                        {
                            state = Modify(argRoot, state);
                        }
                        else
                        {
                            state = Expression(argument, state);
                        }
                    }

                    if (call.StructureReturn is { } structure)
                    {
                        state = Mine(structure) ? Define((SemanticExpression.Local)structure) : Expression(structure, state);
                    }

                    // out 实参在调用返回之后才算写。
                    foreach (var written in outs)
                    {
                        state = Define(written);
                    }

                    return state;
                }

                case SemanticExpression.Lambda:
                    return state;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        state = Expression(child, state);
                    }

                    return state;
            }
        }
    }
}
