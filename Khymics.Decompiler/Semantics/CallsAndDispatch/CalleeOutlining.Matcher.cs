using System.Collections.Immutable;
using System.Globalization;
using System.Text;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>一次成功比对：区域怎么切、模板形参绑到调用方的哪些值。</summary>
internal sealed record OutlineMatch(
    int EntryBlock,
    int Start,
    ImmutableHashSet<int> InnerBlocks,
    ImmutableArray<SemanticStatement> Tail,
    (int Block, int Index)? StraightEnd,
    SemanticExpression? Receiver,
    ImmutableArray<SemanticExpression?> Arguments,
    ImmutableArray<SemanticStatement> Deferred = default);

/// <summary>
/// 逐路径的符号等价（v1 多块版的 PreciseSubgraphEquivalence）：模板 CFG 与调用方区域同步走，
/// 每到一个分支点比较这一段的有序副作用（写 / 调用 / 分配逐条一一对应、顺序相同）与分支条件，
/// 读按“最后一次可能别名的写”归一后比较值。任何一侧出现不支持的表达式（Unknown、运行时 intrinsic、
/// store.* 等）整次放弃；部分匹配（副作用条数不同、某条路径没对上）一律拒绝。
/// </summary>
internal sealed class OutlineMatcher
{
    private const int MaxRegionBlocks = 6;
    private const int MaxDeferredStores = 8;

    private readonly IReadOnlyDictionary<int, SemanticBlock> _callerBlocks;
    private readonly SemanticMethod _template;
    private readonly IReadOnlyDictionary<int, SemanticBlock> _templateBlocks;
    private readonly OutlineIdentities _identities;
    private readonly OutlineEvaluator _templateEval;
    private readonly OutlineEvaluator _callerEval;
    private readonly int _entry;
    private readonly int _start;
    private readonly int _argumentEffects;
    private readonly bool _templateBranches;
    private readonly Dictionary<int, OutlineSym> _bindings = [];
    private readonly HashSet<int> _inner = [];
    private readonly HashSet<int> _assigned = [];
    private readonly List<SemanticStatement> _deferred = [];
    private readonly List<DeferredStoreInfo> _deferredInfo = [];
    private readonly List<(OutlineState Template, OutlineState Caller)> _paths = [];
    private Dictionary<int, OutlineSym>? _entryLocals;
    private int _regionStart = -1;
    private bool _exitSet;
    private ImmutableArray<SemanticStatement> _tail;
    private string? _tailKey;
    private (int Block, int Index)? _straightEnd;

    /// <summary>区域入口处必非空的调用方局部（区域前已解引用过）。</summary>
    private readonly Prefix _prefix;

    public OutlineMatcher(
        IReadOnlyDictionary<int, SemanticBlock> callerBlocks,
        SemanticMethod template,
        IReadOnlyDictionary<int, SemanticBlock> templateBlocks,
        OutlineIdentities identities,
        int entry,
        int start,
        int argumentEffects,
        PrefixCache prefixes)
    {
        _callerBlocks = callerBlocks;
        _template = template;
        _templateBlocks = templateBlocks;
        _identities = identities;
        _templateEval = new OutlineEvaluator(identities, template: true);
        _prefix = prefixes.Before(callerBlocks[entry], start);
        _callerEval = _prefix.Evaluator.Fork();
        _entry = entry;
        _start = start;
        _argumentEffects = argumentEffects;
        _templateBranches = templateBlocks.Values
            .Any(block => block.Statements.Any(statement => statement is SemanticStatement.ConditionalBranch));
    }

    public string Reason { get; private set; } = "";

    /// <summary>比对走到多远（对上的副作用 + 分支）：追踪时报告走得最远的那次失败。</summary>
    public int Progress { get; private set; }

    private int BodyStart => _regionStart + _argumentEffects;

    internal sealed class Prefix(int start, SemanticBlock block, Lazy<NonNullFlow> flow,
        OutlineEvaluator evaluator, OutlineState state, string? failure)
    {
        private IReadOnlySet<int>? _nonNull;

        public int Start { get; } = start;
        public OutlineEvaluator Evaluator { get; } = evaluator;
        public OutlineState State { get; } = state;
        public string? Failure { get; } = failure;
        public IReadOnlySet<int> NonNull => _nonNull ??= flow.Value.NonNullBefore(block, Start);
    }

    /// <summary>
    /// 同一前缀反复用于不同模板和实参切法。只保存回看窗口里的原始状态，后继前缀和每次匹配各用副本。
    /// 冻结失效读、路径分叉和为 lambda 编号均不能影响下一次尝试。
    /// </summary>
    internal sealed class PrefixCache(OutlineIdentities identities, int window, Lazy<NonNullFlow> flow)
    {
        private readonly Dictionary<int, Prefix?[]> _blocks = [];

        public Prefix Before(SemanticBlock block, int start)
        {
            if (!_blocks.TryGetValue(block.Id, out var entries))
            {
                _blocks.Add(block.Id, entries = new Prefix?[window]);
            }

            var slot = start % window;
            if (entries[slot] is { } hit && hit.Start == start)
            {
                return hit;
            }

            Prefix? previous = null;
            foreach (var entry in entries)
            {
                if (entry is not null && entry.Start < start && (previous is null || previous.Start < entry.Start))
                {
                    previous = entry;
                }
            }

            var evaluator = previous?.Evaluator.Fork() ?? new OutlineEvaluator(identities, template: false);
            var state = previous?.State.Clone() ?? new OutlineState();
            var failure = previous?.Failure ?? Advance(block, evaluator, state, previous?.Start ?? 0, start);
            return entries[slot] = new Prefix(start, block, flow, evaluator, state, failure);
        }

        private static string? Advance(SemanticBlock block, OutlineEvaluator evaluator, OutlineState callerState,
            int from, int start)
        {
            for (var index = from; index < start; index++)
            {
                var statement = block.Statements[index];
                if (IsTerminator(statement))
                {
                    return "前缀里有终结语句";
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter })
                {
                    return "前缀给形参赋值";
                }

                try
                {
                    evaluator.Execute(statement, callerState, assigned: null);
                }
                catch (OutlineUnsupportedException)
                {
                    // 前缀里不支持的语句：它定义的局部换成新的不透明值；除非它只写调用方自己的
                    // 值类型局部、且没有调用，否则可能改任何内存——记一次屏障副作用，
                    // 之前读到的值在区域起点都不再算数。
                    var fresh = FreshObjectStore(statement, callerState);
                    ForgetDefinitions(statement, callerState, index);
                    if (fresh is not null)
                    {
                        callerState.Effects.Add(Barrier with { FreshRoot = fresh });
                    }
                    else if (!WritesOnlyValueLocal(statement))
                    {
                        callerState.Effects.Add(Barrier);
                    }
                }
            }

            return null;
        }
    }

    public OutlineMatch? Run()
    {
        try
        {
            if (_prefix.Failure is { } failure)
            {
                return Fail(failure);
            }

            var callerState = _prefix.State.Clone();
            var entryBlock = _callerBlocks[_entry];
            _regionStart = callerState.Effects.Count;
            FreezeStalePrefixLocals(callerState, entryBlock);
            _entryLocals = new Dictionary<int, OutlineSym>(callerState.Locals);
            if (!Walk(
                    new TemplatePos(_template.EntryBlockId, 0),
                    new CallerPos(_entry, _start, Entered: true),
                    new OutlineState(),
                    callerState,
                    matched: 0))
            {
                return null;
            }

            if (!_exitSet)
            {
                return Fail("没有出口");
            }

            if (!_tail.IsDefault
                && _tail[^1] is SemanticStatement.Branch { TargetBlock: var exit }
                && (exit == _entry || _inner.Contains(exit)))
            {
                return Fail("出口落在区域里");
            }

            if (!CheckDerefs())
            {
                return null;
            }

            return Materialize();
        }
        catch (OutlineUnsupportedException exception)
        {
            return Fail(exception.Message);
        }
    }

    private OutlineMatch? Fail(string reason)
    {
        Reason = reason;
        return null;
    }

    /// <summary>
    /// 前缀局部是读出来那一刻的快照：读之后前缀里又有可能别名的副作用时，它已经不等于
    /// 区域起点上同一处内存的值，只能当原子（就是那个局部）用，不能再按读展开。
    /// </summary>
    private void FreezeStalePrefixLocals(OutlineState state, SemanticBlock entry)
    {
        foreach (var (id, value) in state.Locals.ToArray())
        {
            if (ValidAtRegionStart(value, state))
            {
                continue;
            }

            SemanticExpression.Local? node = null;
            for (var index = _start - 1; index >= 0 && node is null; index--)
            {
                if (entry.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local }
                    && local.Id == id)
                {
                    node = local;
                }
            }

            if (node is null)
            {
                state.Locals.Remove(id);
                continue;
            }

            // 键带上“前缀快照”标记：不能与同一局部的块入口值混同。
            state.Locals[id] = new OutlineAtom("l" + id.ToString(CultureInfo.InvariantCulture) + "@prefix", node);
        }
    }

    private bool ValidAtRegionStart(OutlineSym sym, OutlineState state) => sym switch
    {
        OutlineLoad load => NoAliasBetween(state, load.Time, _regionStart, effect => MayAlias(effect, load.Loc))
            && ValidAtRegionStart(load.Loc, state),
        OutlinePure pure => NoAliasBetween(state, pure.Time, _regionStart, effect => MayAlias(effect, pure.Footprint, pure.Receiver))
            && (pure.Receiver is null || ValidAtRegionStart(pure.Receiver, state))
            && pure.Args.All(arg => ValidAtRegionStart(arg, state)),
        OutlineOp op => op.Args.All(arg => ValidAtRegionStart(arg, state)),
        OutlineProject project => ValidAtRegionStart(project.Value, state),
        OutlineLength length => ValidAtRegionStart(length.Array, state),
        _ => true
    };

    private bool ValidAtRegionStart(OutlineLoc loc, OutlineState state) => loc switch
    {
        OutlineFieldLoc field => ValidAtRegionStart(field.Root, state),
        OutlineElementLoc element => ValidAtRegionStart(element.Array, state) && element.Indices.All(idx => ValidAtRegionStart(idx, state)),
        _ => true
    };

    private static bool NoAliasBetween(OutlineState state, int from, int to, Func<OutlineEffect, bool> alias)
    {
        for (var index = from; index < to && index < state.Effects.Count; index++)
        {
            if (alias(state.Effects[index]))
            {
                return false;
            }
        }

        return true;
    }

    private static readonly OutlineEffect Barrier = new(
        OutlineEffectKind.Call,
        null,
        null,
        "?barrier",
        CallDispatch.Direct,
        null,
        [],
        null);

    /// <summary>
    /// 语句只写调用方自己的局部（值类型局部的字段，或 <c>store.*</c> 的目的地址就是值类型局部），
    /// 求值里也没有调用 / 堆分配：它碰不到堆上的任何字段。
    /// </summary>
    private static bool WritesOnlyValueLocal(SemanticStatement statement)
    {
        IEnumerable<SemanticExpression> inputs;
        SemanticExpression? destination;
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                destination = assign.Target;
                while (destination is SemanticExpression.Field { Receiver: { } receiver }
                    && OutlineEvaluator.IsValueReceiver(receiver))
                {
                    destination = receiver;
                }

                inputs = [assign.Value];
                break;
            case SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store
                when store.Name.StartsWith("store.", StringComparison.Ordinal):
                destination = AddressOfStore(store);
                inputs = store.Arguments;
                break;
            default:
                return false;
        }

        if (destination is not SemanticExpression.Local
            || (statement is SemanticStatement.StoreIntrinsic && destination.Type is not TypeConstraint.ManagedValue))
        {
            return false;
        }

        return inputs.SelectMany(SemanticExpressionWalk.All).All(expression => expression switch
        {
            SemanticExpression.Call or SemanticExpression.NewArray or SemanticExpression.Lambda
                or SemanticExpression.Await => false,
            SemanticExpression.NewObject created => created.Type is TypeConstraint.ManagedValue,
            SemanticExpression.RuntimeIntrinsic intrinsic => IsReadOnlyIntrinsic(intrinsic.Name),
            _ => true
        });
    }

    /// <summary>
    /// <c>store.*</c> 的目的地址是本前缀里刚分配出来的对象（构造后的逐字段初始化）、实参里没有调用：
    /// 只改那个新对象。返回它的符号值；否则 null。
    /// </summary>
    private static OutlineSym? FreshObjectStore(SemanticStatement statement, OutlineState state)
    {
        // 写到哪个对象上：store.* 的目的地址，或（剥掉值类型字段链之后）字段写的接收者。
        SemanticExpression? destination = null;
        IEnumerable<SemanticExpression> inputs = [];
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store
                when store.Name.StartsWith("store.", StringComparison.Ordinal):
                destination = AddressOfStore(store);
                inputs = store.Arguments;
                break;
            case SemanticStatement.Assign { Target: SemanticExpression.Field } assign:
                var target = assign.Target;
                while (target is SemanticExpression.Field { Receiver: { } receiver } && OutlineEvaluator.IsValueReceiver(receiver))
                {
                    target = receiver;
                }

                destination = (target as SemanticExpression.Field)?.Receiver;
                inputs = [assign.Value];
                break;
        }

        if (destination is not SemanticExpression.Local local
            || !state.Locals.TryGetValue(local.Id, out var value)
            || value is not OutlineResult result
            || result.Effect >= state.Effects.Count
            || state.Effects[result.Effect].Kind != OutlineEffectKind.Allocate
            || Escaped(result, state))
        {
            return null;
        }

        return inputs.SelectMany(SemanticExpressionWalk.All).All(expression => expression switch
        {
            SemanticExpression.Call or SemanticExpression.NewArray or SemanticExpression.Lambda
                or SemanticExpression.Await => false,
            SemanticExpression.NewObject created => created.Type is TypeConstraint.ManagedValue,
            SemanticExpression.RuntimeIntrinsic intrinsic => IsReadOnlyIntrinsic(intrinsic.Name),
            _ => true
        })
            ? value
            : null;
    }

    /// <summary>新对象分配之后被写进别处、或当实参 / 接收者交给过调用：可能有别的引用指着它。</summary>
    private static bool Escaped(OutlineResult allocation, OutlineState state)
    {
        bool Mentions(OutlineSym? sym) => sym switch
        {
            null => false,
            OutlineResult result => result.Effect == allocation.Effect,
            OutlineOp op => op.Args.Any(Mentions),
            OutlineLoad load => load.Loc switch
            {
                OutlineFieldLoc field => Mentions(field.Root),
                OutlineElementLoc element => Mentions(element.Array) || element.Indices.Any(Mentions),
                _ => false
            },
            OutlinePure pure => Mentions(pure.Receiver) || pure.Args.Any(Mentions),
            OutlineProject project => Mentions(project.Value),
            OutlineLength length => Mentions(length.Array),
            _ => false
        };

        for (var index = allocation.Effect + 1; index < state.Effects.Count; index++)
        {
            var effect = state.Effects[index];
            if (Mentions(effect.Value) || Mentions(effect.Receiver) || effect.Args.Any(Mentions)
                || (effect.Loc is OutlineElementLoc element && element.Indices.Any(Mentions)))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>只读 / 纯换算的运行时占位：读内存、ABI 搬运、指针换算、未定义值。其余一律当可能写内存。</summary>
    private static bool IsReadOnlyIntrinsic(string name) =>
        name.StartsWith("load.", StringComparison.Ordinal)
        || name.StartsWith("abi.", StringComparison.Ordinal)
        || name.StartsWith("insert.", StringComparison.Ordinal)
        || name.StartsWith("extract.", StringComparison.Ordinal)
        || name is "ToPointer" or "FromPointer" or "Default" or "Uninitialized";

    /// <summary>
    /// 重新定义的局部是一个新值：键里带上定义位置，不与它先前的值（同一局部号）混同。
    /// 对值类型局部的字段写（<c>v.x = …</c>）同样改了这个局部。
    /// </summary>
    private static void ForgetDefinitions(SemanticStatement statement, OutlineState state, int index)
    {
        var target = statement switch
        {
            SemanticStatement.Assign assign => assign.Target,
            SemanticStatement.StoreIntrinsic { Arguments.Length: >= 2 } store
                when store.Name.StartsWith("store.", StringComparison.Ordinal) => AddressOfStore(store),
            _ => null
        };
        while (target is SemanticExpression.Field { Receiver: { } receiver } && OutlineEvaluator.IsValueReceiver(receiver))
        {
            target = receiver;
        }

        if (target is SemanticExpression.Local local)
        {
            state.Locals[local.Id] = new OutlineAtom(
                "l" + local.Id.ToString(CultureInfo.InvariantCulture) + "@" + index.ToString(CultureInfo.InvariantCulture),
                local);
        }
    }

    private static SemanticExpression? AddressOfStore(SemanticStatement.StoreIntrinsic store)
    {
        if (store.Arguments.Length < 2)
        {
            return null;
        }

        if (store.KnownAddressStart is { } known && known >= 0 && known < store.Arguments.Length)
        {
            return store.Arguments[known];
        }

        if (store.Name == "store.compound")
        {
            var index = FrameByteIntervals.ValueOperandCount(store);
            return index >= 0 && index < store.Arguments.Length ? store.Arguments[index] : null;
        }

        return store.Arguments[1];
    }

    private readonly record struct TemplatePos(int Block, int Index);

    /// <param name="Entered">false：停在块首、还没决定这块是区域内部还是出口。</param>
    private readonly record struct CallerPos(int Block, int Index, bool Entered);

    private bool Walk(
        TemplatePos t,
        CallerPos c,
        OutlineState ts,
        OutlineState cs,
        int matched)
    {
        // 1. 模板走到下一个终结语句（跟随 goto，模板无环）。
        var steps = 0;
        SemanticStatement templateTerminator;
        while (true)
        {
            if (++steps > 256)
            {
                return FailB("模板路径过长");
            }

            var block = _templateBlocks[t.Block];
            if (t.Index >= block.Statements.Length)
            {
                return FailB("模板块没有终结语句");
            }

            var statement = block.Statements[t.Index];
            if (statement is SemanticStatement.Branch jump)
            {
                t = new TemplatePos(jump.TargetBlock, 0);
                continue;
            }

            if (IsTerminator(statement))
            {
                templateTerminator = statement;
                break;
            }

            _templateEval.Execute(statement, ts, assigned: null);
            t = t with { Index = t.Index + 1 };
        }

        var templateEffects = ts.Effects.Count;
        var templateReturns = templateTerminator is SemanticStatement.Return;
        if (templateTerminator is SemanticStatement.Return { Value: not null })
        {
            return FailB("v1 只写回无返回值的被调方法");
        }

        // 模板在这里按形参分支，调用方却可能没有这个分支：实参是常量，内联后分支被折掉了。按调用方走的那一臂特化；
        // 调用方真有这个分支时两臂都走不通（它在模板那一臂没有的地方分支），退回下面的逐臂比对。
        if (templateTerminator is SemanticStatement.ConditionalBranch folded)
        {
            var condition = _templateEval.Eval(folded.Condition, ts);
            var checkpoint = Save();
            foreach (var arm in (ReadOnlySpan<bool>)[true, false])
            {
                if (Decide(condition, arm)
                    && Walk(new TemplatePos(arm ? folded.TrueBlock : folded.FalseBlock, 0), c, ts.Clone(), cs.Clone(), matched))
                {
                    return true;
                }

                Restore(checkpoint);
            }
        }

        // 2. 调用方走到对应位置。
        while (true)
        {
            if (++steps > 512)
            {
                return FailB("调用方路径过长");
            }

            if (!c.Entered)
            {
                // 模板这一段没有副作用就返回：这块是出口，不进入。
                if (templateReturns && BodyEffects(cs) == templateEffects)
                {
                    return SyncEffects(ts, cs, matched, templateEffects)
                        && RecordTail([new SemanticStatement.Branch(c.Block, EvidenceSet.Empty)], ts, cs);
                }

                if (!EnterBlock(c.Block))
                {
                    return false;
                }

                c = c with { Index = 0, Entered = true };
            }

            var block = _callerBlocks[c.Block];
            if (c.Index >= block.Statements.Length)
            {
                return FailB("调用方块没有终结语句");
            }

            var statement = block.Statements[c.Index];
            if (templateReturns && BodyEffects(cs) == templateEffects && cs.Effects.Count > _regionStart)
            {
                // 模板这一路做完副作用就返回，调用方这一路的最后一次副作用是已证不返回的调用（后面只剩合成的终结符）：
                // 模板里那次调用是尾调用（`b ThrowCore`），写出来是「调用；return」，可调用既然不返回，return 到不了——两边等价。
                // 这一路没有出口，不记尾巴（`Error.ThrowArgumentNullException(x, nameof(x))`：`cbz x0; … b ThrowArgumentNullExceptionCore`
                // 内联进调用方成了 `bl ThrowArgumentNullExceptionCore` 加死胡同）。
                if (statement is SemanticStatement.Throw ended && SyntheticNoreturn.IsTerminator(ended))
                {
                    if (!SyncEffects(ts, cs, matched, templateEffects))
                    {
                        return false;
                    }

                    _paths.Add((ts, cs));
                    return true;
                }

                if (!_templateBranches)
                {
                    // 直线模板：副作用全部对上之后立刻收尾，后面的语句留在原处。
                    return SyncEffects(ts, cs, matched, templateEffects)
                        && RecordStraightExit(c, ts, cs);
                }

                // 有分支的模板：各臂剩下的语句（编译器复制进每一臂的后续）就是出口尾巴。
                return SyncEffects(ts, cs, matched, templateEffects)
                    && RecordTail(block.Statements.AsSpan()[c.Index..], ts, cs);
            }

            if (statement is SemanticStatement.Branch jump)
            {
                c = new CallerPos(jump.TargetBlock, 0, Entered: false);
                continue;
            }

            if (IsTerminator(statement))
            {
                break;
            }

            // 直线模板余下全是不读内存的同根字段写时（如内联构造里紧跟 base(...) 的默认字段初始化）：
            // clang 指令调度常把调用方对同一非空新对象互不重叠字段的纯写插进这串初始化中间。
            // 这类写与余下模板字段写可交换且不会抛异常，跳过并按原序挪到外提调用之后执行。
            if (!_templateBranches
                && templateReturns
                && _deferred.Count < MaxDeferredStores
                && BodyEffects(cs) is var currentBody
                && currentBody > 0
                && currentBody < templateEffects
                && CanDeferInterleavedFieldStore(statement, ts, cs, currentBody, templateEffects, out var deferredInfo))
            {
                _deferred.Add(statement);
                _deferredInfo.Add(deferredInfo!);
                c = c with { Index = c.Index + 1 };
                continue;
            }

            _callerEval.Execute(statement, cs, _assigned);
            if (_deferredInfo.Count > 0 && HasDeferredLocalClobber(statement))
            {
                return FailB("延迟字段写依赖的局部在区域内被改写");
            }

            if (BodyEffects(cs) > templateEffects)
            {
                return FailB("调用方多出副作用");
            }

            c = c with { Index = c.Index + 1 };
        }

        var callerTerminator = _callerBlocks[c.Block].Statements[c.Index];
        if (!SyncEffects(ts, cs, matched, templateEffects))
        {
            return false;
        }

        switch (templateTerminator)
        {
            case SemanticStatement.Return:
                return FailB("模板返回处调用方不在出口");
            case SemanticStatement.Throw templateThrow:
                if (callerTerminator is not SemanticStatement.Throw callerThrow)
                {
                    return FailB("模板抛出处调用方不抛出");
                }

                if (SyntheticNoreturn.IsTerminator(templateThrow)
                    && SyntheticNoreturn.IsTerminator(callerThrow))
                {
                    _paths.Add((ts, cs));
                    return true;
                }

                return FailB("v1 只认已证不返回调用之后的合成抛出");
            case SemanticStatement.ConditionalBranch templateBranch:
            {
                if (callerTerminator is not SemanticStatement.ConditionalBranch callerBranch)
                {
                    return FailB("分支形状不同");
                }

                var conditionT = _templateEval.Eval(templateBranch.Condition, ts);
                var conditionC = _callerEval.Eval(callerBranch.Condition, cs);
                if (ts.Effects.Count != templateEffects || BodyEffects(cs) != templateEffects)
                {
                    return FailB("分支条件里有副作用");
                }

                int callerTrue;
                int callerFalse;
                Progress++;
                var snapshot = new Dictionary<int, OutlineSym>(_bindings);
                if (Unify(conditionT, conditionC, ts, cs))
                {
                    callerTrue = callerBranch.TrueBlock;
                    callerFalse = callerBranch.FalseBlock;
                }
                else
                {
                    Restore(snapshot);
                    if (Negate(conditionC) is not { } negated || !Unify(conditionT, negated, ts, cs))
                    {
                        return FailB($"分支条件不同：{CanonTemplate(conditionT, ts, cs)} ≠ {CanonCaller(conditionC, cs)}");
                    }

                    callerTrue = callerBranch.FalseBlock;
                    callerFalse = callerBranch.TrueBlock;
                }

                return Walk(
                        new TemplatePos(templateBranch.TrueBlock, 0),
                        new CallerPos(callerTrue, 0, Entered: false),
                        ts.Clone(),
                        cs.Clone(),
                        templateEffects)
                    && Walk(
                        new TemplatePos(templateBranch.FalseBlock, 0),
                        new CallerPos(callerFalse, 0, Entered: false),
                        ts,
                        cs,
                        templateEffects);
            }

            default:
                return FailB("模板终结语句 " + templateTerminator.GetType().Name);
        }
    }

    private int BodyEffects(OutlineState callerState) => callerState.Effects.Count - BodyStart;

    /// <summary>
    /// 回溯点：一条特化臂没对上时，比对状态整组退回去再试另一臂。直线出口不在其中：特化只发生在按形参分支的模板里，
    /// 那种模板只记尾巴出口（<see cref="RecordTail"/>）。
    /// </summary>
    private sealed record Checkpoint(
        Dictionary<int, OutlineSym> Bindings,
        HashSet<int> Inner,
        HashSet<int> Assigned,
        int Paths,
        bool ExitSet,
        ImmutableArray<SemanticStatement> Tail,
        string? TailKey,
        int Deferred);

    private Checkpoint Save() =>
        new(new Dictionary<int, OutlineSym>(_bindings), [.. _inner], [.. _assigned], _paths.Count, _exitSet, _tail, _tailKey, _deferred.Count);

    private void Restore(Checkpoint checkpoint)
    {
        Restore(checkpoint.Bindings);
        Reset(_inner, checkpoint.Inner);
        Reset(_assigned, checkpoint.Assigned);
        _paths.RemoveRange(checkpoint.Paths, _paths.Count - checkpoint.Paths);
        _deferred.RemoveRange(checkpoint.Deferred, _deferred.Count - checkpoint.Deferred);
        _deferredInfo.RemoveRange(checkpoint.Deferred, _deferredInfo.Count - checkpoint.Deferred);
        _exitSet = checkpoint.ExitSet;
        _tail = checkpoint.Tail;
        _tailKey = checkpoint.TailKey;

        static void Reset(HashSet<int> set, HashSet<int> saved)
        {
            set.Clear();
            set.UnionWith(saved);
        }
    }

    private bool FailB(string reason)
    {
        Reason = reason;
        return false;
    }

    private bool EnterBlock(int block)
    {
        if (block == _entry || !_callerBlocks.ContainsKey(block))
        {
            return FailB("区域回到入口或目标缺失");
        }

        if (_inner.Add(block) && _inner.Count > MaxRegionBlocks)
        {
            return FailB("区域块数超限");
        }

        return true;
    }

    /// <summary>穿过只有 goto 的空块；落到只有 <c>return;</c> 的块时出口就是返回。</summary>
    private SemanticStatement ResolveExit(int block)
    {
        var visited = new HashSet<int>();
        var current = block;
        while (visited.Add(current) && _callerBlocks.TryGetValue(current, out var found))
        {
            if (found.Statements is [SemanticStatement.Branch jump])
            {
                current = jump.TargetBlock;
                continue;
            }

            if (found.Statements is [SemanticStatement.Return { Value: null } returned])
            {
                return returned;
            }

            break;
        }

        return new SemanticStatement.Branch(current, EvidenceSet.Empty);
    }

    /// <summary>
    /// 出口尾巴：模板返回时调用方本臂剩下的语句（以 goto / return 收尾）。各路径的尾巴必须逐句相同，
    /// 写回后它们原样接在调用之后。只剩一条 goto 时穿过空块归一。
    /// </summary>
    private bool RecordTail(ReadOnlySpan<SemanticStatement> statements, OutlineState ts, OutlineState cs)
    {
        if (statements.Length == 0
            || statements[^1] is not (SemanticStatement.Branch or SemanticStatement.Return))
        {
            return FailB("出口尾巴不以 goto / return 收尾");
        }

        for (var index = 0; index < statements.Length - 1; index++)
        {
            if (IsTerminator(statements[index]))
            {
                return FailB("出口尾巴中间有终结语句");
            }
        }

        var tail = statements.ToArray();
        if (tail[^1] is SemanticStatement.Branch jump)
        {
            tail[^1] = ResolveExit(jump.TargetBlock);
        }

        if (_straightEnd is not null)
        {
            return FailB("出口形状不一致");
        }

        var key = string.Join("\n", tail.Select(SemanticDump.Statement));
        if (_exitSet && !string.Equals(_tailKey, key, StringComparison.Ordinal))
        {
            return FailB("各路径出口不同");
        }

        _exitSet = true;
        _tail = [.. tail];
        _tailKey = key;
        _paths.Add((ts, cs));
        return true;
    }

    private bool RecordStraightExit(CallerPos c, OutlineState ts, OutlineState cs)
    {
        if (_exitSet)
        {
            return FailB("直线出口重复");
        }

        _exitSet = true;
        _straightEnd = (c.Block, c.Index);
        _paths.Add((ts, cs));
        return true;
    }

    private bool SyncEffects(OutlineState ts, OutlineState cs, int matched, int count)
    {
        if (ts.Effects.Count != count || BodyEffects(cs) != count)
        {
            return FailB($"副作用条数不同（模板 {ts.Effects.Count}，调用方 {BodyEffects(cs)}）");
        }

        for (var index = matched; index < count; index++)
        {
            Progress++;
            var snapshot = new Dictionary<int, OutlineSym>(_bindings);
            if (UnifyEffect(ts.Effects[index], cs.Effects[BodyStart + index], ts, cs))
            {
                continue;
            }

            Restore(snapshot);
            if (FieldStoreRun(ts.Effects, index, count) is var run and >= 2
                && UnifyReorderedStores(ts, cs, index, run))
            {
                Progress += run - 1;
                index += run - 1;
                continue;
            }

            return FailB($"第 {index} 条副作用不同：{DescribeEffect(ts.Effects[index], ts, cs, template: true)} ≠ {DescribeEffect(cs.Effects[BodyStart + index], ts, cs, template: false)}");
        }

        if (_deferredInfo.Count > 0 && !ValidateDeferredStores(cs))
        {
            return FailB("延迟字段写与后续读或写冲突");
        }

        return true;
    }

    /// <summary>
    /// 从 <paramref name="start"/> 起连着几条写同一个根上互不相同字段的存储，值都不读内存。这样一串写的先后不影响结果：
    /// 字段互不重叠，值里没有读，谁先写都一样。clang 内联构造之后按寄存器 / <c>stp</c> 配对重排了它们
    /// （RFMaterial 的构造体按 name、density、drag… 写，内联进 RFMaterialPresets 之后成了 solidity、density、drag、name…）。
    /// 值类型字段的分量写按字段路径记（<c>m_input→accelerator</c>）：整颗写 <c>m_input</c> 之后再写它的分量（或更深的分量）重叠，这一串到此为止；
    /// 反过来的次序（先分量后整颗）在另一侧（模板或调用方）的同一串里照样断开，两侧对不上就不换先后。
    /// </summary>
    private static int FieldStoreRun(List<OutlineEffect> effects, int start, int end)
    {
        if (start >= end
            || effects[start] is not { Kind: OutlineEffectKind.Store, Loc: OutlineFieldLoc first, Value: { } value }
            || ReadsMemory(value))
        {
            return 0;
        }

        var fields = new HashSet<string>(StringComparer.Ordinal) { first.Field };
        var length = 1;
        while (start + length < end
            && effects[start + length] is { Kind: OutlineEffectKind.Store, Loc: OutlineFieldLoc next, Value: { } nextValue }
            && next.Root == first.Root
            && !ReadsMemory(nextValue)
            && !fields.Any(field => next.Field.StartsWith(field + "→", StringComparison.Ordinal))
            && fields.Add(next.Field))
        {
            length++;
        }

        return length;
    }

    private static bool ReadsMemory(OutlineSym value) => value switch
    {
        OutlineLoad or OutlinePure => true,
        OutlineOp op => op.Args.Any(ReadsMemory),
        OutlineProject projected => ReadsMemory(projected.Value),
        OutlineLength length => ReadsMemory(length.Array),
        _ => false
    };

    /// <summary>模板的一串字段写与调用方同位置、同条数的一串按字段配对：字段集合相同，同字段的那两条逐条合一。</summary>
    private bool UnifyReorderedStores(OutlineState ts, OutlineState cs, int start, int run)
    {
        var callerStart = BodyStart + start;
        if (FieldStoreRun(cs.Effects, callerStart, callerStart + run) != run)
        {
            return false;
        }

        var snapshot = new Dictionary<int, OutlineSym>(_bindings);
        for (var offset = 0; offset < run; offset++)
        {
            var template = ts.Effects[start + offset];
            var field = ((OutlineFieldLoc)template.Loc!).Field;
            var partner = cs.Effects
                .Skip(callerStart)
                .Take(run)
                .FirstOrDefault(effect => string.Equals(((OutlineFieldLoc)effect.Loc!).Field, field, StringComparison.Ordinal));
            if (partner is null || !UnifyEffect(template, partner, ts, cs))
            {
                Restore(snapshot);
                return false;
            }
        }

        return true;
    }

    private bool UnifyEffect(OutlineEffect t, OutlineEffect c, OutlineState ts, OutlineState cs)
    {
        if (t.Kind != c.Kind || t.Synthetic != c.Synthetic)
        {
            return false;
        }

        switch (t.Kind)
        {
            case OutlineEffectKind.Store:
                return UnifyLoc(t.Loc!, c.Loc!, ts, cs) && Unify(t.Value!, c.Value!, ts, cs);
            case OutlineEffectKind.Call:
            case OutlineEffectKind.Allocate:
                if (!string.Equals(t.Method, c.Method, StringComparison.Ordinal)
                    || t.Dispatch != c.Dispatch
                    || (t.Receiver is null) != (c.Receiver is null)
                    || t.Args.Length != c.Args.Length)
                {
                    return false;
                }

                if (t.Receiver is not null && !Unify(t.Receiver, c.Receiver!, ts, cs))
                {
                    return false;
                }

                for (var index = 0; index < t.Args.Length; index++)
                {
                    if (!Unify(t.Args[index], c.Args[index], ts, cs))
                    {
                        return false;
                    }
                }

                return true;
            default:
                return false;
        }
    }

    // ---- 合一 ----

    private bool Restore(Dictionary<int, OutlineSym> snapshot)
    {
        _bindings.Clear();
        foreach (var (key, value) in snapshot)
        {
            _bindings[key] = value;
        }

        return true;
    }

    /// <summary>
    /// 让模板的条件取 <paramref name="value"/>：条件只由形参与常量组成（<c>p</c>、<c>!p</c>、<c>p == 常量</c>、<c>p != 常量</c>）。
    /// 已绑定成常量的形参直接算；没绑定的形参绑成使条件成立的那个常量——值唯一时才行（bool 形参两臂都唯一，
    /// 整数形参只有「等于」那一臂唯一）。条件里有读、调用、区域外的值时不由形参决定，返回 false。
    /// </summary>
    private bool Decide(OutlineSym condition, bool value)
    {
        switch (condition)
        {
            case OutlineParam parameter:
                return _bindings.TryGetValue(parameter.Index, out var bound)
                    ? bound is OutlineConst known && IsTrue(known) == value
                    : IsBooleanParameter(parameter.Index) && Bind(parameter.Index, value);
            case OutlineOp { Key: var key, Args: [var operand] } when key.StartsWith("u!|", StringComparison.Ordinal):
                return Decide(operand, !value);
            case OutlineOp { Key: var key, Args: [var left, var right] } when key.StartsWith("b==|", StringComparison.Ordinal) || key.StartsWith("b!=|", StringComparison.Ordinal):
            {
                var (parameter, constant) = (left, right) switch
                {
                    (OutlineParam leftParameter, OutlineConst rightConstant) => (leftParameter, rightConstant),
                    (OutlineConst leftConstant, OutlineParam rightParameter) => (rightParameter, leftConstant),
                    _ => (null, null)
                };
                if (parameter is null || constant is null)
                {
                    return false;
                }

                // 形参要等于这个常量（== 取真、!= 取假）还是不等于。
                var equal = key.StartsWith("b==|", StringComparison.Ordinal) == value;
                if (_bindings.TryGetValue(parameter.Index, out var compared))
                {
                    return compared is OutlineConst value_
                        && string.Equals(OutlineConstants.Key(value_.Value), OutlineConstants.Key(constant.Value), StringComparison.Ordinal) == equal;
                }

                if (equal)
                {
                    return Bind(parameter.Index, constant.Value);
                }

                // 不等于某个值只对 bool 形参唯一：不等于 0 就是 true，不等于 1 就是 false。
                return IsBooleanParameter(parameter.Index) && Bind(parameter.Index, OutlineConstants.Key(constant.Value) == "i:0");
            }

            default:
                return false;
        }
    }

    private static bool IsTrue(OutlineConst constant) => OutlineConstants.Key(constant.Value) != "i:0";

    private bool IsBooleanParameter(int index) =>
        _template.Parameters.FirstOrDefault(parameter => parameter.Index == index)?.Type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type: { Name: "Boolean", Namespace: "System" } };

    /// <summary>形参特化成常量：写回时它就是那个常量实参（类型取形参自己的）。</summary>
    private bool Bind(int index, object? value)
    {
        if (_template.Parameters.FirstOrDefault(parameter => parameter.Index == index) is not { } parameter)
        {
            return false;
        }

        _bindings[index] = new OutlineConst(value, new SemanticExpression.Constant(value, parameter.Type, parameter.Evidence));
        return true;
    }

    private bool Unify(OutlineSym t, OutlineSym c, OutlineState ts, OutlineState cs)
    {
        if (!HasUnboundParameter(t))
        {
            return string.Equals(CanonTemplate(t, ts, cs), CanonCaller(c, cs), StringComparison.Ordinal);
        }

        switch (t)
        {
            case OutlineParam parameter:
                if (!Bindable(c, cs))
                {
                    return false;
                }

                _bindings[parameter.Index] = c;
                return true;
            case OutlineOp op:
            {
                var snapshot = new Dictionary<int, OutlineSym>(_bindings);
                if (c is OutlineOp other
                    && string.Equals(op.Key, other.Key, StringComparison.Ordinal)
                    && op.Args.Length == other.Args.Length)
                {
                    if (UnifyAll(op.Args, other.Args, ts, cs)
                        || (Restore(snapshot) && op.Args.Length == 2 && IsCommutative(op.Key) && UnifyAll([op.Args[1], op.Args[0]], other.Args, ts, cs)))
                    {
                        return true;
                    }

                    Restore(snapshot);
                }

                // 实参是常量时 clang 把数学运算也折掉了（`SetHeight(2f)`：`_height = MathF.Max(height, 0f)` 成了 `_height = 2f`）：形参取这个常量，算出来还是它就对得上。
                if (c is OutlineConst folded
                    && FoldedMathParameter(op, folded) is { } foldedParameter
                    && Bindable(c, cs))
                {
                    _bindings[foldedParameter.Index] = c;
                    return true;
                }

                // 实参是常量时 clang 把选择折掉了，调用方只剩一臂：挑那一臂，条件里的形参随之特化成常量。
                // 真臂是形参时它什么值都对得上，放到后面试：`on ? handler : null` 对上 null 先当作 on = false。
                if (op is { Key: OutlineEvaluator.SelectKey, Args: [var condition, var whenTrue, var whenFalse] })
                {
                    foreach (var arm in whenTrue is OutlineParam ? (ReadOnlySpan<bool>)[false, true] : [true, false])
                    {
                        if (Decide(condition, arm) && Unify(arm ? whenTrue : whenFalse, c, ts, cs))
                        {
                            return true;
                        }

                        Restore(snapshot);
                    }
                }

                return false;
            }

            case OutlineLoad load:
                return c is OutlineLoad otherLoad
                    && UnifyLoc(load.Loc, otherLoad.Loc, ts, cs)
                    && string.Equals(
                        TemplateClobber(load.Loc, load.Time, ts),
                        CallerClobber(otherLoad.Loc, otherLoad.Time, cs),
                        StringComparison.Ordinal);
            case OutlinePure pure:
            {
                if (c is not OutlinePure otherPure
                    || !string.Equals(pure.Method, otherPure.Method, StringComparison.Ordinal)
                    || (pure.Receiver is null) != (otherPure.Receiver is null)
                    || pure.Args.Length != otherPure.Args.Length)
                {
                    return false;
                }

                if (pure.Receiver is not null && !Unify(pure.Receiver, otherPure.Receiver!, ts, cs))
                {
                    return false;
                }

                return UnifyAll(pure.Args, otherPure.Args, ts, cs)
                    && string.Equals(
                        TemplateFootprintClobber(pure, ts),
                        CallerFootprintClobber(otherPure, cs),
                        StringComparison.Ordinal);
            }

            case OutlineProject project:
                return c is OutlineProject otherProject
                    && string.Equals(project.Field, otherProject.Field, StringComparison.Ordinal)
                    && Unify(project.Value, otherProject.Value, ts, cs);
            case OutlineLength length:
                return c is OutlineLength otherLength && Unify(length.Array, otherLength.Array, ts, cs);
            default:
                return false;
        }
    }

    /// <summary>取上界 / 下界的数学运算里那个还没绑定的形参，前提是它取 <paramref name="result"/> 时运算结果就是它自己。</summary>
    private OutlineParam? FoldedMathParameter(OutlineOp op, OutlineConst result)
    {
        if (result.Value is not (float or double) || op.Args is not [var first, var second])
        {
            return null;
        }

        var (parameter, bound) = (first, second) switch
        {
            (OutlineParam left, OutlineConst right) => (left, right),
            (OutlineConst left, OutlineParam right) => (right, left),
            _ => (null, null)
        };
        if (parameter is null
            || _bindings.ContainsKey(parameter.Index)
            || bound?.Value is not (float or double or int or long))
        {
            return null;
        }

        var value = Convert.ToDouble(result.Value, CultureInfo.InvariantCulture);
        var limit = Convert.ToDouble(bound.Value, CultureInfo.InvariantCulture);
        return op.Key.StartsWith("m?:math::Max`", StringComparison.Ordinal) && value >= limit
            || op.Key.StartsWith("m?:math::Min`", StringComparison.Ordinal) && value <= limit
                ? parameter
                : null;
    }

    private bool UnifyAll(
        ImmutableArray<OutlineSym> t,
        ImmutableArray<OutlineSym> c,
        OutlineState ts,
        OutlineState cs)
    {
        for (var index = 0; index < t.Length; index++)
        {
            if (!Unify(t[index], c[index], ts, cs))
            {
                return false;
            }
        }

        return true;
    }

    private bool UnifyLoc(OutlineLoc t, OutlineLoc c, OutlineState ts, OutlineState cs) =>
        (t, c) switch
        {
            (OutlineFieldLoc tf, OutlineFieldLoc cf) =>
                string.Equals(tf.Field, cf.Field, StringComparison.Ordinal) && Unify(tf.Root, cf.Root, ts, cs),
            (OutlineStaticLoc tsl, OutlineStaticLoc csl) =>
                string.Equals(tsl.Field, csl.Field, StringComparison.Ordinal),
            (OutlineElementLoc te, OutlineElementLoc ce) =>
                te.Indices.Length == ce.Indices.Length
                && Unify(te.Array, ce.Array, ts, cs)
                && te.Indices.Zip(ce.Indices).All(pair => Unify(pair.First, pair.Second, ts, cs)),
            _ => false
        };

    private static bool IsCommutative(string key) =>
        key.StartsWith("b+|", StringComparison.Ordinal)
        || key.StartsWith("b+f|", StringComparison.Ordinal)
        || key.StartsWith("b*|", StringComparison.Ordinal)
        || key.StartsWith("b*f|", StringComparison.Ordinal)
        || key.StartsWith("b&|", StringComparison.Ordinal)
        || key.StartsWith("b||", StringComparison.Ordinal)
        || key.StartsWith("b^|", StringComparison.Ordinal)
        || key.StartsWith("b==|", StringComparison.Ordinal)
        || key.StartsWith("b!=|", StringComparison.Ordinal);

    /// <summary>
    /// 调用方条件取反。整数比较翻成对偶运算符（操作数种类不变）；浮点比较有 NaN，只认显式 <c>!</c>。
    /// </summary>
    private static OutlineSym? Negate(OutlineSym condition)
    {
        if (condition is OutlineOp { Key: var key, Args: [var operand] } && key.StartsWith("u!|", StringComparison.Ordinal))
        {
            return operand;
        }

        if (condition is not OutlineOp { Args.Length: 2 } op || !op.Key.StartsWith('b'))
        {
            return null;
        }

        var bar = op.Key.IndexOf('|');
        var operation = op.Key[1..bar];
        var kinds = op.Key[bar..];
        if (kinds.Contains("|f", StringComparison.Ordinal) || kinds.Contains("|?", StringComparison.Ordinal))
        {
            return null;
        }

        var inverted = operation switch
        {
            "==" => "!=",
            "!=" => "==",
            "<" => ">=",
            ">=" => "<",
            ">" => "<=",
            "<=" => ">",
            _ => null
        };
        return inverted is null ? null : op with { Key = "b" + inverted + kinds };
    }

    private bool HasUnboundParameter(OutlineSym sym) => sym switch
    {
        OutlineParam parameter => !_bindings.ContainsKey(parameter.Index),
        OutlineOp op => op.Args.Any(HasUnboundParameter),
        OutlineLoad load => HasUnboundParameter(load.Loc),
        OutlinePure pure => (pure.Receiver is not null && HasUnboundParameter(pure.Receiver))
            || pure.Args.Any(HasUnboundParameter),
        OutlineProject project => HasUnboundParameter(project.Value),
        OutlineLength length => HasUnboundParameter(length.Array),
        _ => false
    };

    private bool HasUnboundParameter(OutlineLoc loc) => loc switch
    {
        OutlineFieldLoc field => HasUnboundParameter(field.Root),
        OutlineElementLoc element => HasUnboundParameter(element.Array) || element.Indices.Any(HasUnboundParameter),
        _ => false
    };

    /// <summary>
    /// 能绑给形参的调用方值：只依赖区域开始之前的状态（区域前的局部 / 形参 / 常量、
    /// 读之后没被区域里的副作用改过），或是作为实参求值的那几条前导调用的结果。
    /// </summary>
    private bool Bindable(OutlineSym sym, OutlineState cs) => sym switch
    {
        OutlineAtom or OutlineConst => true,
        OutlineOp op => op.Args.All(arg => Bindable(arg, cs)),
        OutlineLoad load => CallerClobber(load.Loc, load.Time, cs) == "-1" && BindableLoc(load.Loc, cs),
        OutlinePure pure => CallerFootprintClobber(pure, cs) == "-1"
            && (pure.Receiver is null || Bindable(pure.Receiver, cs))
            && pure.Args.All(arg => Bindable(arg, cs)),
        OutlineProject project => Bindable(project.Value, cs),
        OutlineLength length => Bindable(length.Array, cs),
        OutlineResult result => result.Effect < BodyStart,
        _ => false
    };

    private bool BindableLoc(OutlineLoc loc, OutlineState cs) => loc switch
    {
        OutlineFieldLoc field => Bindable(field.Root, cs),
        OutlineElementLoc element => Bindable(element.Array, cs) && element.Indices.All(idx => Bindable(idx, cs)),
        _ => true
    };

    // ---- 归一：读 / 纯读取器的值由“最后一次可能别名的副作用”决定 ----

    private static bool MayAlias(OutlineEffect effect, OutlineLoc loc) => effect.FreshRoot is { } fresh
        ? loc switch
        {
            OutlineFieldLoc field => ReferenceEquals(field.Root, fresh),
            OutlineElementLoc element => ReferenceEquals(element.Array, fresh),
            _ => false
        }
        : effect.Kind switch
    {
        OutlineEffectKind.Call => true,
        OutlineEffectKind.Store => (effect.Loc, loc) switch
        {
            (OutlineFieldLoc a, OutlineFieldLoc b) => string.Equals(a.Field, b.Field, StringComparison.Ordinal),
            (OutlineStaticLoc a, OutlineStaticLoc b) => string.Equals(a.Field, b.Field, StringComparison.Ordinal),
            (OutlineElementLoc, OutlineElementLoc) => true,
            _ => false
        },
        _ => false
    };

    private static bool MayAlias(OutlineEffect effect, ImmutableArray<string> footprint, OutlineSym? receiver) => effect.FreshRoot is { } fresh
        ? receiver is null || ReferenceEquals(receiver, fresh)
        : effect.Kind switch
    {
        OutlineEffectKind.Call => true,
        OutlineEffectKind.Store => footprint.Contains(EverywhereIdentity) || effect.Loc switch
        {
            OutlineFieldLoc field => footprint.Contains(field.Field),
            OutlineStaticLoc field => footprint.Contains(field.Field),
            _ => false
        },
        _ => false
    };

    /// <summary>纯读取器的“读任何地方”（见 <see cref="ICalleeOutliningFacts.PureReads"/>）。</summary>
    internal const string EverywhereIdentity = "f:-1";

    private static int LastAlias(List<OutlineEffect> effects, int time, Func<OutlineEffect, bool> alias)
    {
        for (var index = Math.Min(time, effects.Count) - 1; index >= 0; index--)
        {
            if (alias(effects[index]))
            {
                return index;
            }
        }

        return -1;
    }

    private static string TemplateClobber(OutlineLoc loc, int time, OutlineState ts) =>
        LastAlias(ts.Effects, time, effect => MayAlias(effect, loc)).ToString(CultureInfo.InvariantCulture);

    private static string TemplateFootprintClobber(OutlinePure pure, OutlineState ts) =>
        LastAlias(ts.Effects, pure.Time, effect => MayAlias(effect, pure.Footprint, pure.Receiver)).ToString(CultureInfo.InvariantCulture);

    private string CallerClobber(OutlineLoc loc, int time, OutlineState cs) =>
        NormalizeCaller(time, cs, effect => MayAlias(effect, loc));

    private string CallerFootprintClobber(OutlinePure pure, OutlineState cs) =>
        NormalizeCaller(pure.Time, cs, effect => MayAlias(effect, pure.Footprint, pure.Receiver));

    /// <summary>
    /// 调用方的读按函数体起点（前导实参求值之后）归一：最后一次别名写在体内就记体内序号，
    /// 在体前就是 -1；体前发生的读若在它与体起点之间被别名写过，值已经不是体起点的值，记成不可比。
    /// </summary>
    private string NormalizeCaller(int time, OutlineState cs, Func<OutlineEffect, bool> alias)
    {
        var last = LastAlias(cs.Effects, time, alias);
        if (last >= BodyStart)
        {
            return (last - BodyStart).ToString(CultureInfo.InvariantCulture);
        }

        if (time < BodyStart)
        {
            for (var index = time; index < BodyStart && index < cs.Effects.Count; index++)
            {
                if (alias(cs.Effects[index]))
                {
                    return "x" + time.ToString(CultureInfo.InvariantCulture);
                }
            }
        }

        return "-1";
    }

    // ---- 规范串：参数都绑定之后按串比较 ----

    private string CanonTemplate(OutlineSym sym, OutlineState ts, OutlineState cs) => sym switch
    {
        OutlineParam parameter => _bindings.TryGetValue(parameter.Index, out var bound)
            ? CanonCaller(bound, cs)
            : "?p" + parameter.Index.ToString(CultureInfo.InvariantCulture),
        OutlineConst constant => "c:" + OutlineConstants.Key(constant.Value),
        // 条件已定成常量（形参特化成了常量）的选择就是那一臂。
        OutlineOp { Key: OutlineEvaluator.SelectKey, Args: [var condition, var whenTrue, var whenFalse] } select =>
            CanonTemplate(condition, ts, cs) switch
            {
                "c:i:0" => CanonTemplate(whenFalse, ts, cs),
                ['c', ':', 'i', ':', ..] => CanonTemplate(whenTrue, ts, cs),
                var other => CanonOp(select.Key, [other, CanonTemplate(whenTrue, ts, cs), CanonTemplate(whenFalse, ts, cs)])
            },
        OutlineOp op => CanonOp(op.Key, op.Args.Select(arg => CanonTemplate(arg, ts, cs))),
        OutlineLoad load => "l:" + CanonLocTemplate(load.Loc, ts, cs) + "@" + TemplateClobber(load.Loc, load.Time, ts),
        OutlineResult result => "r:b" + result.Effect.ToString(CultureInfo.InvariantCulture),
        OutlinePure pure => "q:" + pure.Method + "("
            + (pure.Receiver is null ? "-" : CanonTemplate(pure.Receiver, ts, cs)) + ";"
            + string.Join(",", pure.Args.Select(arg => CanonTemplate(arg, ts, cs))) + ")@"
            + TemplateFootprintClobber(pure, ts),
        OutlineProject project => "j:" + project.Field + "(" + CanonTemplate(project.Value, ts, cs) + ")",
        OutlineLength length => "n:(" + CanonTemplate(length.Array, ts, cs) + ")",
        _ => "?" + sym.GetType().Name
    };

    /// <summary>可交换运算的操作数按规范串排序，<c>1 + c</c> 与 <c>c + 1</c> 同串。</summary>
    private static string CanonOp(string key, IEnumerable<string> args)
    {
        var parts = args.ToArray();
        if (parts.Length == 2 && IsCommutative(key))
        {
            Array.Sort(parts, StringComparer.Ordinal);
        }

        return "o:" + key + "(" + string.Join(",", parts) + ")";
    }

    private string CanonLocTemplate(OutlineLoc loc, OutlineState ts, OutlineState cs) => loc switch
    {
        OutlineFieldLoc field => "F" + field.Field + "[" + CanonTemplate(field.Root, ts, cs) + "]",
        OutlineStaticLoc field => "S" + field.Field,
        OutlineElementLoc element =>
            "E[" + CanonTemplate(element.Array, ts, cs) + "][" + string.Join(",", element.Indices.Select(idx => CanonTemplate(idx, ts, cs))) + "]",
        _ => "?"
    };

    private string CanonCaller(OutlineSym sym, OutlineState cs) => sym switch
    {
        OutlineAtom atom => "a:" + atom.Key,
        OutlineConst constant => "c:" + OutlineConstants.Key(constant.Value),
        OutlineOp op => CanonOp(op.Key, op.Args.Select(arg => CanonCaller(arg, cs))),
        OutlineLoad load => "l:" + CanonLocCaller(load.Loc, cs) + "@" + CallerClobber(load.Loc, load.Time, cs),
        OutlineResult result => result.Effect >= BodyStart
            ? "r:b" + (result.Effect - BodyStart).ToString(CultureInfo.InvariantCulture)
            : "r:p" + result.Effect.ToString(CultureInfo.InvariantCulture),
        OutlinePure pure => "q:" + pure.Method + "("
            + (pure.Receiver is null ? "-" : CanonCaller(pure.Receiver, cs)) + ";"
            + string.Join(",", pure.Args.Select(arg => CanonCaller(arg, cs))) + ")@"
            + CallerFootprintClobber(pure, cs),
        OutlineProject project => "j:" + project.Field + "(" + CanonCaller(project.Value, cs) + ")",
        OutlineLength length => "n:(" + CanonCaller(length.Array, cs) + ")",
        _ => "?" + sym.GetType().Name
    };

    private string CanonLocCaller(OutlineLoc loc, OutlineState cs) => loc switch
    {
        OutlineFieldLoc field => "F" + field.Field + "[" + CanonCaller(field.Root, cs) + "]",
        OutlineStaticLoc field => "S" + field.Field,
        OutlineElementLoc element => "E[" + CanonCaller(element.Array, cs) + "][" + string.Join(",", element.Indices.Select(idx => CanonCaller(idx, cs))) + "]",
        _ => "?"
    };

    // ---- 区域之后的检查 ----

    /// <summary>
    /// 潜在 NRE 的位置：每个可能为 null 的根值，第一次解引用之前已有的体内副作用条数两侧必须相同。
    /// 写回的接收者由调用点先做空检查（callvirt），所以调用方必须在体内任何副作用之前就解引用过它。
    /// </summary>
    private bool CheckDerefs()
    {
        var receiver = _bindings.GetValueOrDefault(-1);
        foreach (var (ts, cs) in _paths)
        {
            var templateFirst = new Dictionary<string, int>(StringComparer.Ordinal);
            foreach (var (root, count) in ts.Derefs)
            {
                if (root is OutlineParam { Index: -1 } || IsAllocation(root, ts))
                {
                    continue;
                }

                templateFirst.TryAdd(CanonTemplate(root, ts, cs), count);
            }

            // 前导实参求值里的解引用由写回后的实参表达式按同样顺序重现，不参与比较；
            // 绑定值内部（接收者链上的纯读取 / 字段读）在体内第一条副作用之前的解引用同理。
            var bindingDerefs = BindingDerefs(cs);
            var callerFirst = new Dictionary<string, int>(StringComparer.Ordinal);
            foreach (var (root, count) in cs.Derefs)
            {
                if (count < BodyStart || KnownNonNull(root) || IsAllocation(root, cs))
                {
                    continue;
                }

                callerFirst.TryAdd(CanonCaller(root, cs), count - BodyStart);
            }

            foreach (var key in bindingDerefs)
            {
                if (callerFirst.TryGetValue(key, out var first) && first == 0)
                {
                    callerFirst.Remove(key);
                }
            }

            string? receiverKey = null;
            if (receiver is not null && !KnownNonNull(receiver))
            {
                receiverKey = CanonCaller(receiver, cs);
                // 体开头的几次静态只读调用（`Time.time`：不写托管对象、不抛）被 clang 提到了接收者的空检查前面：
                // 先读后判空和先判空后读看不出差别，空检查算在它们之前（CharacterCombat.RegisterAnimatedAbilityBegin 的 `lastAttackBegin = Time.time`）。
                var quiet = 0;
                while (BodyStart + quiet < cs.Effects.Count
                    && cs.Effects[BodyStart + quiet] is { Kind: OutlineEffectKind.Call, Origin: SemanticExpression.Call { Receiver: null } quietCall }
                    && (KnownPureCalls.IsReadOnly(quietCall) || KnownPureCalls.IsPure(quietCall)))
                {
                    quiet++;
                }

                var early = cs.Derefs.Any(item => item.EffectCount >= _regionStart
                    && item.EffectCount <= BodyStart + quiet
                    && string.Equals(CanonCaller(item.Root, cs), receiverKey, StringComparison.Ordinal));
                if (!early && !PrefixDereferences(receiverKey, cs))
                {
                    return FailB("接收者的空检查不在体内副作用之前");
                }
            }

            foreach (var key in templateFirst.Keys.Union(callerFirst.Keys))
            {
                if (key == receiverKey)
                {
                    continue;
                }

                if (!templateFirst.TryGetValue(key, out var t)
                    || !callerFirst.TryGetValue(key, out var c)
                    || t != c)
                {
                    return FailB("潜在空引用的位置不同：" + key);
                }
            }
        }

        return true;
    }

    /// <summary>绑定值求值时会解引用的根（纯读取的接收者、字段读的对象、数组）。</summary>
    private HashSet<string> BindingDerefs(OutlineState cs)
    {
        var keys = new HashSet<string>(StringComparer.Ordinal);
        void Visit(OutlineSym sym)
        {
            switch (sym)
            {
                case OutlineOp op:
                    foreach (var arg in op.Args)
                    {
                        Visit(arg);
                    }

                    break;
                case OutlineLoad { Loc: OutlineFieldLoc field }:
                    keys.Add(CanonCaller(field.Root, cs));
                    Visit(field.Root);
                    break;
                case OutlineLoad { Loc: OutlineElementLoc element }:
                    keys.Add(CanonCaller(element.Array, cs));
                    Visit(element.Array);
                    foreach (var idx in element.Indices)
                    {
                        Visit(idx);
                    }

                    break;
                case OutlinePure pure:
                    if (pure.Receiver is not null)
                    {
                        keys.Add(CanonCaller(pure.Receiver, cs));
                        Visit(pure.Receiver);
                    }

                    foreach (var arg in pure.Args)
                    {
                        Visit(arg);
                    }

                    break;
                case OutlineProject project:
                    Visit(project.Value);
                    break;
                case OutlineLength length:
                    keys.Add(CanonCaller(length.Array, cs));
                    Visit(length.Array);
                    break;
            }
        }

        foreach (var bound in _bindings.Values)
        {
            Visit(bound);
        }

        return keys;
    }

    /// <summary>接收者在区域前缀里就被解引用过、其后再没有副作用：调用点的空检查已经发生过。</summary>
    private bool PrefixDereferences(string receiverKey, OutlineState cs) =>
        _regionStart == BodyStart
        && cs.Derefs.Any(item => item.EffectCount == _regionStart
            && string.Equals(CanonCaller(item.Root, cs), receiverKey, StringComparison.Ordinal));

    /// <summary>
    /// this，或在区域起点处必非空的局部（块入口值、前缀里最后一次定义——含不透明的定义、失效读的快照）。
    /// 前缀里被换掉之前抄走的旧值不必在这里排除：它一旦绑到写回调用上，物化时就因 <see cref="HoldsAtRegionStart"/> 不成立而整次放弃。
    /// </summary>
    private bool KnownNonNull(OutlineSym sym) =>
        sym is OutlineAtom { Origin: SemanticExpression.Parameter { Index: -1 } }
        || sym is OutlineAtom { Origin: SemanticExpression.Local local }
        && _prefix.NonNull.Contains(local.Id);

    /// <summary>
    /// 原子就是这个局部在区域起点（写回的调用处）的值：前缀里写过它时（区域起点的局部表里有它）就是那时的最后一个值（同一个对象），
    /// 前缀没写过时是块入口值。前缀里写过的局部都在那张表里（不能代入的定义换成「@位置」原子、失效的读换成前缀快照）。
    /// </summary>
    private bool HoldsAtRegionStart(OutlineAtom atom, int local) =>
        _entryLocals is not { } current || !current.TryGetValue(local, out var latest) || ReferenceEquals(latest, atom);

    /// <summary>分配的结果不会是 null。</summary>
    private static bool IsAllocation(OutlineSym sym, OutlineState state) =>
        sym is OutlineResult result
        && result.Effect < state.Effects.Count
        && state.Effects[result.Effect].Kind == OutlineEffectKind.Allocate;

    private OutlineMatch? Materialize()
    {
        // 每条路径的调用方状态在区域起点之前是同一份，取哪条都一样。
        var cs = _paths[0].Caller;
        foreach (var (_, other) in _paths)
        {
            if (other.Effects.Count < BodyStart)
            {
                return Fail("路径缺少前导实参求值");
            }
        }

        var materializer = new OutlineMaterializer(this, cs);
        SemanticExpression? receiver = null;
        if (!_template.IsStatic)
        {
            if (!_bindings.TryGetValue(-1, out var self))
            {
                return Fail("this 没有绑定");
            }

            receiver = materializer.Materialize(self);
            if (receiver is null)
            {
                return Fail("接收者写不回：" + materializer.Reason);
            }
        }

        var arguments = ImmutableArray.CreateBuilder<SemanticExpression?>();
        foreach (var parameter in _template.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index))
        {
            if (!_bindings.TryGetValue(parameter.Index, out var bound))
            {
                // 模板体里没用到的形参：传什么都等价，由写回方决定。
                arguments.Add(null);
                continue;
            }

            var argument = materializer.Materialize(bound);
            if (argument is null)
            {
                return Fail($"形参 {parameter.Index} 写不回：" + materializer.Reason);
            }

            arguments.Add(argument);
        }

        if (materializer.NextArgumentEffect != BodyStart)
        {
            return Fail("前导调用没有全部成为实参");
        }

        return new OutlineMatch(
            _entry,
            _start,
            _inner.ToImmutableHashSet(),
            _tail,
            _straightEnd,
            receiver,
            arguments.ToImmutable(),
            _deferred.Count == 0 ? default : _deferred.ToImmutableArray());
    }

    private sealed record DeferredStoreInfo(
        SemanticStatement Statement,
        OutlineSym CallerRoot,
        string CandidateField,
        int EffectsCountAtDeferral,
        HashSet<int> ReadLocals);

    private bool HasDeferredLocalClobber(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLocal }
            && _deferredInfo.Any(info => info.ReadLocals.Contains(assignedLocal.Id)))
        {
            return true;
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Unary
                {
                    Operator: "&" or "ref" or "out",
                    Operand: SemanticExpression.Local addressLocal
                }
                && _deferredInfo.Any(info => info.ReadLocals.Contains(addressLocal.Id)))
            {
                return true;
            }
        }

        return false;
    }

    private bool ValidateDeferredStores(OutlineState cs)
    {
        foreach (var info in _deferredInfo)
        {
            for (var index = info.EffectsCountAtDeferral; index < cs.Effects.Count; index++)
            {
                var effect = cs.Effects[index];
                if (effect.Kind == OutlineEffectKind.Store && effect.Loc is OutlineFieldLoc storeLoc)
                {
                    if ((FieldConflicts(info.CandidateField, storeLoc.Field)
                            && !DistinctNonEscapedAllocations(info.CallerRoot, storeLoc.Root, cs))
                        || SymMentionsConflictingMemory(storeLoc.Root, info, cs))
                    {
                        return false;
                    }
                }
                else if (effect.Loc is OutlineElementLoc elementLoc
                    && (SymMentionsConflictingMemory(elementLoc.Array, info, cs)
                        || elementLoc.Indices.Any(idx => SymMentionsConflictingMemory(idx, info, cs))))
                {
                    return false;
                }

                if (SymMentionsConflictingMemory(effect.Value, info, cs)
                    || SymMentionsConflictingMemory(effect.Receiver, info, cs)
                    || effect.Args.Any(arg => SymMentionsConflictingMemory(arg, info, cs)))
                {
                    return false;
                }
            }

            foreach (var bound in _bindings.Values)
            {
                if (SymMentionsConflictingMemory(bound, info, cs))
                {
                    return false;
                }
            }
        }

        return true;

        static bool SymMentionsConflictingMemory(OutlineSym? sym, DeferredStoreInfo info, OutlineState cs) => sym switch
        {
            null => false,
            OutlineLoad { Loc: OutlineFieldLoc loc, Time: var time } =>
                (time >= info.EffectsCountAtDeferral
                    && FieldConflicts(info.CandidateField, loc.Field)
                    && !DistinctNonEscapedAllocations(info.CallerRoot, loc.Root, cs))
                || SymMentionsConflictingMemory(loc.Root, info, cs),
            OutlineLoad { Loc: OutlineElementLoc elem } =>
                SymMentionsConflictingMemory(elem.Array, info, cs)
                || elem.Indices.Any(idx => SymMentionsConflictingMemory(idx, info, cs)),
            OutlinePure { Footprint: var fp, Time: var time, Receiver: var recv, Args: var args } =>
                (time >= info.EffectsCountAtDeferral
                    && (fp.Contains(EverywhereIdentity)
                        || fp.Any(f => FieldConflicts(info.CandidateField, f)))
                    && (recv is null || !DistinctNonEscapedAllocations(info.CallerRoot, recv, cs)))
                || SymMentionsConflictingMemory(recv, info, cs)
                || args.Any(arg => SymMentionsConflictingMemory(arg, info, cs)),
            OutlineOp op => op.Args.Any(arg => SymMentionsConflictingMemory(arg, info, cs)),
            OutlineProject project => SymMentionsConflictingMemory(project.Value, info, cs),
            OutlineLength length => SymMentionsConflictingMemory(length.Array, info, cs),
            _ => false
        };
    }

    private static bool FieldConflicts(string a, string b) =>
        string.Equals(a, b, StringComparison.Ordinal)
        || b.StartsWith(a + "→", StringComparison.Ordinal)
        || a.StartsWith(b + "→", StringComparison.Ordinal);

    private static bool DistinctNonEscapedAllocations(OutlineSym a, OutlineSym b, OutlineState state)
    {
        if (a == b)
        {
            return false;
        }

        return (a is OutlineResult allocA && IsAllocation(allocA, state) && !Escaped(allocA, state))
            || (b is OutlineResult allocB && IsAllocation(allocB, state) && !Escaped(allocB, state));
    }

    /// <summary>
    /// 直线模板从 <paramref name="remainingStart"/> 到 <paramref name="templateEffects"/> 全是对同一根互不重叠字段的纯写（值不读内存）时，
    /// 调用方插入其中的「对同一非空根的不同字段、右值不读内存且无副作用的写」与它们完全可交换。
    /// </summary>
    private bool CanDeferInterleavedFieldStore(
        SemanticStatement statement,
        OutlineState ts,
        OutlineState cs,
        int remainingStart,
        int templateEffects,
        out DeferredStoreInfo? info)
    {
        info = null;
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var key },
                Value: var rhs
            }
            || receiver is not (SemanticExpression.Local or SemanticExpression.Parameter { Index: -1, Type: TypeConstraint.ManagedReference })
            || OutlineEvaluator.IsValueReceiver(receiver)
            || FieldStoreRun(ts.Effects, remainingStart, templateEffects) != templateEffects - remainingStart)
        {
            return false;
        }

        // 余下模板字段写的目标根须与已匹配的调用方首条副作用接收者同一根（保证对象已解引用 / 必非空）。
        var templateRoot = ((OutlineFieldLoc)ts.Effects[remainingStart].Loc!).Root;
        OutlineSym? callerRoot = null;
        for (var i = 0; i < remainingStart; i++)
        {
            var tEffect = ts.Effects[i];
            var cEffect = cs.Effects[BodyStart + i];
            if (tEffect.Kind == OutlineEffectKind.Call && tEffect.Receiver == templateRoot && cEffect.Kind == OutlineEffectKind.Call)
            {
                callerRoot = cEffect.Receiver;
                break;
            }

            if (tEffect.Kind == OutlineEffectKind.Store && tEffect.Loc is OutlineFieldLoc tLoc && tLoc.Root == templateRoot
                && cEffect.Kind == OutlineEffectKind.Store && cEffect.Loc is OutlineFieldLoc cLoc)
            {
                callerRoot = cLoc.Root;
                break;
            }
        }

        if (callerRoot is null)
        {
            return false;
        }

        // 右值不能读内存或有副作用（仅局部、形参、常量及纯运算），且接收者就是同一非空对象根。
        if (!IsPureNonMemoryExpression(rhs))
        {
            return false;
        }

        var evaluatedReceiver = _callerEval.Eval(receiver, cs);
        if (evaluatedReceiver != callerRoot)
        {
            return false;
        }

        var alreadyStoredInCaller = new HashSet<string>(StringComparer.Ordinal);
        for (var i = 0; i < remainingStart; i++)
        {
            if (cs.Effects[BodyStart + i] is { Kind: OutlineEffectKind.Store, Loc: OutlineFieldLoc cLoc }
                && cLoc.Root == callerRoot)
            {
                alreadyStoredInCaller.Add(cLoc.Field);
            }
        }

        var candidateField = _identities.Field(key);
        for (var i = 0; i < templateEffects; i++)
        {
            var tEffect = ts.Effects[i];
            if (i >= remainingStart && MentionsConflictingMemory(tEffect.Value, templateRoot, candidateField, ts))
            {
                return false;
            }

            if (tEffect is not { Kind: OutlineEffectKind.Store, Loc: OutlineFieldLoc tLoc })
            {
                continue;
            }

            if (tLoc.Root == templateRoot)
            {
                var templateField = tLoc.Field;
                if (i < remainingStart && alreadyStoredInCaller.Contains(templateField))
                {
                    continue;
                }

                if (FieldConflicts(candidateField, templateField))
                {
                    return false;
                }
            }
            else if (i >= remainingStart
                && !DistinctNonEscapedAllocations(templateRoot, tLoc.Root, ts)
                && FieldConflicts(candidateField, tLoc.Field))
            {
                return false;
            }
        }

        var readLocals = new HashSet<int>();
        if (receiver is SemanticExpression.Local receiverLocal) readLocals.Add(receiverLocal.Id);
        foreach (var expression in SemanticExpressionWalk.All(rhs))
        {
            if (expression is SemanticExpression.Local local)
            {
                readLocals.Add(local.Id);
            }
        }

        info = new DeferredStoreInfo(statement, callerRoot, candidateField, cs.Effects.Count, readLocals);
        return true;

        static bool MentionsConflictingMemory(OutlineSym? sym, OutlineSym targetRoot, string candidateField, OutlineState ts) =>
            sym switch
            {
                null => false,
                OutlineLoad { Loc: OutlineFieldLoc loc } =>
                    (FieldConflicts(candidateField, loc.Field) && !DistinctNonEscapedAllocations(targetRoot, loc.Root, ts))
                    || MentionsConflictingMemory(loc.Root, targetRoot, candidateField, ts),
                OutlineLoad { Loc: OutlineElementLoc element } =>
                    MentionsConflictingMemory(element.Array, targetRoot, candidateField, ts)
                    || element.Indices.Any(idx => MentionsConflictingMemory(idx, targetRoot, candidateField, ts)),
                OutlineOp op => op.Args.Any(arg => MentionsConflictingMemory(arg, targetRoot, candidateField, ts)),
                OutlinePure pure =>
                    ((pure.Footprint.Contains(EverywhereIdentity)
                            || pure.Footprint.Any(f => FieldConflicts(candidateField, f)))
                        && (pure.Receiver is null || !DistinctNonEscapedAllocations(targetRoot, pure.Receiver, ts)))
                    || MentionsConflictingMemory(pure.Receiver, targetRoot, candidateField, ts)
                    || pure.Args.Any(arg => MentionsConflictingMemory(arg, targetRoot, candidateField, ts)),
                OutlineProject project => MentionsConflictingMemory(project.Value, targetRoot, candidateField, ts),
                OutlineLength length => MentionsConflictingMemory(length.Array, targetRoot, candidateField, ts),
                _ => false
            };

        static bool IsPureNonMemoryExpression(SemanticExpression expr) => expr switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant => true,
            SemanticExpression.Unary { Operator: not ("&" or "ref" or "out"), Operand: var op } => IsPureNonMemoryExpression(op),
            SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u"), Left: var l, Right: var r } =>
                IsPureNonMemoryExpression(l) && IsPureNonMemoryExpression(r),
            _ => false
        };
    }

    public IReadOnlySet<int> AssignedLocals => _assigned;

    /// <summary>把绑定值写回成区域起点处可求值的 IR 表达式。</summary>
    private sealed class OutlineMaterializer(OutlineMatcher owner, OutlineState cs)
    {
        public int NextArgumentEffect { get; private set; } = owner._regionStart;

        public string Reason { get; private set; } = "";

    /// <summary>比对走到多远（对上的副作用 + 分支）：追踪时报告走得最远的那次失败。</summary>
    public int Progress { get; private set; }

        public SemanticExpression? Materialize(OutlineSym sym)
        {
            // 区域前缀里已经有局部装着这个值：直接用局部。
            if (sym is not (OutlineAtom or OutlineConst)
                && owner._entryLocals is { } locals)
            {
                foreach (var (id, value) in locals.OrderBy(pair => pair.Key))
                {
                    if (ReferenceEquals(value, sym) && LocalNode(id) is { } node)
                    {
                        return node;
                    }
                }
            }

            switch (sym)
            {
                case OutlineAtom { Origin: SemanticExpression.Local local } atom:
                    // 局部在调用点（区域起点）的值必须就是这个原子：块入口值要求前缀没改过它，
                    // 前缀里重新定义的值要求它就是起点上的最新定义。
                    return owner.HoldsAtRegionStart(atom, local.Id) ? atom.Origin : Fail("局部在区域起点已不是这个值");
                case OutlineAtom atom:
                    return atom.Origin;
                case OutlineConst constant:
                    return constant.Origin;
                case OutlineOp op:
                {
                    var args = op.Args.Select(Materialize).ToArray();
                    if (args.Any(arg => arg is null))
                    {
                        return null;
                    }

                    return op.Origin switch
                    {
                        SemanticExpression.Binary binary => binary with { Left = args[0]!, Right = args[1]! },
                        SemanticExpression.Unary unary => unary with { Operand = args[0]! },
                        SemanticExpression.NewObject created => created with { Arguments = [.. args!] },
                        SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with { Arguments = [.. args!] },
                        _ => Fail("运算形状")
                    };
                }

                case OutlineLoad load:
                {
                    if (!SameValueAtCallSite(load.Time, effect => MayAlias(effect, load.Loc)))
                    {
                        return Fail("读在写回点的值不同");
                    }

                    switch (load.Loc, load.Origin)
                    {
                        case (OutlineStaticLoc, _):
                            return load.Origin;
                        case (OutlineFieldLoc field, SemanticExpression.Field origin):
                        {
                            var root = Materialize(field.Root);
                            return root is null ? null : origin with { Receiver = root };
                        }

                        case (OutlineFieldLoc field, SemanticExpression.Call origin):
                        {
                            var root = Materialize(field.Root);
                            return root is null ? null : origin with { Receiver = root };
                        }

                        case (OutlineElementLoc element, SemanticExpression.ArrayElement origin):
                        {
                            var array = Materialize(element.Array);
                            if (array is null || element.Indices.Length == 0)
                            {
                                return null;
                            }

                            var indices = new SemanticExpression[element.Indices.Length];
                            for (var i = 0; i < element.Indices.Length; i++)
                            {
                                if (Materialize(element.Indices[i]) is not { } mat)
                                {
                                    return null;
                                }

                                indices[i] = mat;
                            }

                            return origin with
                            {
                                Array = array,
                                Index = indices[0],
                                Second = indices.Length > 1 ? indices[1] : null,
                                ExtraIndices = indices.Length > 2 ? [.. indices.Skip(2)] : []
                            };
                        }

                        default:
                            return Fail("读形状");
                    }
                }

                case OutlinePure pure:
                {
                    if (!SameValueAtCallSite(pure.Time, effect => MayAlias(effect, pure.Footprint, pure.Receiver)))
                    {
                        return Fail("纯读取在写回点的值不同");
                    }

                    var receiver = pure.Receiver is null ? null : Materialize(pure.Receiver);
                    if (pure.Receiver is not null && receiver is null)
                    {
                        return null;
                    }

                    var args = pure.Args.Select(Materialize).ToArray();
                    return args.Any(arg => arg is null)
                        ? null
                        : pure.Origin with { Receiver = receiver, Arguments = [.. args!] };
                }

                case OutlineProject project:
                {
                    var value = Materialize(project.Value);
                    return value is null
                        ? null
                        : project.Origin switch
                        {
                            SemanticExpression.Field origin => origin with { Receiver = value },
                            SemanticExpression.Call origin => origin with { Receiver = value },
                            _ => Fail("投影形状")
                        };
                }

                case OutlineLength length:
                {
                    var array = Materialize(length.Array);
                    return array is null || length.Origin is not SemanticExpression.Field origin
                        ? null
                        : origin with { Receiver = array };
                }

                case OutlineResult result when result.Effect >= owner._regionStart && result.Effect < owner.BodyStart:
                {
                    var effect = cs.Effects[result.Effect];
                    var receiver = effect.Receiver is null ? null : Materialize(effect.Receiver);
                    if (effect.Receiver is not null && receiver is null)
                    {
                        return null;
                    }

                    var args = effect.Args.Select(Materialize).ToArray();
                    if (args.Any(arg => arg is null))
                    {
                        return null;
                    }

                    // 前导调用按求值顺序一条条变成实参里的调用：顺序或次数不对就不是同一段代码。
                    if (result.Effect != NextArgumentEffect)
                    {
                        return Fail("前导调用的求值顺序不同");
                    }

                    NextArgumentEffect++;
                    return effect.Origin switch
                    {
                        SemanticExpression.Call call => call with { Receiver = receiver, Arguments = [.. args!] },
                        SemanticExpression.NewObject created => created with { Arguments = [.. args!] },
                        SemanticExpression.NewArray created when args.Length == 1 => created with { Length = args[0]! },
                        _ => Fail("前导副作用形状")
                    };
                }

                default:
                    return Fail("值依赖区域里的副作用");
            }
        }

        private SemanticExpression? Fail(string reason)
        {
            Reason = reason;
            return null;
        }

        /// <summary>原读发生在 <paramref name="time"/>，写回后在“区域起点 + 已物化的前导调用数”处求值：两点之间不能有别名写。</summary>
        private bool SameValueAtCallSite(int time, Func<OutlineEffect, bool> alias)
        {
            var site = NextArgumentEffect;
            var from = Math.Min(time, site);
            var to = Math.Max(time, site);
            for (var index = from; index < to && index < cs.Effects.Count; index++)
            {
                if (alias(cs.Effects[index]))
                {
                    return false;
                }
            }

            return true;
        }

        private SemanticExpression.Local? LocalNode(int id)
        {
            var entry = owner._callerBlocks[owner._entry];
            for (var index = owner._start - 1; index >= 0; index--)
            {
                if (entry.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local local }
                    && local.Id == id)
                {
                    return local;
                }
            }

            return null;
        }
    }

    internal static bool IsTerminator(SemanticStatement statement) =>
        statement is SemanticStatement.Branch
            or SemanticStatement.ConditionalBranch
            or SemanticStatement.Return
            or SemanticStatement.Throw
            or SemanticStatement.IndirectBranch;

    private string DescribeEffect(OutlineEffect effect, OutlineState ts, OutlineState cs, bool template)
    {
        string Sym(OutlineSym? value) => value is null ? "-" : template ? CanonTemplate(value, ts, cs) : CanonCaller(value, cs);
        var loc = effect.Loc switch
        {
            OutlineFieldLoc field => "F" + field.Field + "[" + Sym(field.Root) + "]",
            OutlineStaticLoc field => "S" + field.Field,
            OutlineElementLoc element => "E[" + Sym(element.Array) + "][" + string.Join(",", element.Indices.Select(Sym)) + "]",
            _ => "-"
        };
        return $"{effect.Kind} {effect.Method} {loc} = {Sym(effect.Value)} recv={Sym(effect.Receiver)} args=({string.Join(",", effect.Args.Select(Sym))})";
    }

    internal string Describe()
    {
        var builder = new StringBuilder();
        foreach (var (key, value) in _bindings.OrderBy(pair => pair.Key))
        {
            builder.Append(key.ToString(CultureInfo.InvariantCulture)).Append('=').Append(value.GetType().Name).Append(' ');
        }

        return builder.ToString();
    }
}
