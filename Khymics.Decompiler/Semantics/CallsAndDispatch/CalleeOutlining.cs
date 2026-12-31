using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record CalleeOutliningResult(SemanticMethod Method, int Folded);

/// <summary>
/// 由“不可访问”触发的反内联：clang 把小方法（AggressiveInlining = always_inline、-O2 下的小方法）
/// 内联进调用方后，调用方里会留下被调方法自己的私有实现（私有字段读写、私有方法调用）。
/// 源码从这个类型根本访问不到这些成员，所以它们一定来自某个被内联的方法。
///
/// 做法：对每个从当前方法的声明类型按 ECMA-335 不可访问的字段 / 方法引用，取成员声明类型
/// （及接收者静态类型链）上可访问的小方法当候选，用同一会话提升出的候选自己的函数体当模板，
/// 在触发点周围长出单入口、至多几块的区域，逐路径比对有序副作用、分支条件与读到的值
/// （<see cref="OutlineMatcher"/>）；完全等价才把区域换成一次调用。不按任何类型名 / 字段名判断。
/// </summary>
public static partial class CalleeOutliningFolding
{
    private const int MaxTemplateStatements = 128;
    private const int MaxTemplateBlocks = 32;
    private const int MaxBacktrack = 16;
    private const int MaxRewrites = 512;
    private const int MaxArgumentEffects = 4;

    private static readonly int TraceLevel =
        int.TryParse(Environment.GetEnvironmentVariable("IL2CPP_TRACE_OUTLINE"), out var level) ? level : 0;

    private static readonly ConditionalWeakTable<SemanticMethod, TemplateInfo> Templates = new();

    public static CalleeOutliningResult Apply(
        SemanticMethod method,
        ICalleeOutliningFacts? facts,
        CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (facts is null || method.Blocks.Count == 0)
        {
            return new CalleeOutliningResult(method, 0);
        }

        // IL2CPP_TRACE_OUTLINE=1 时报告本趟（含惰性提升模板）的耗时；嵌套提升里的那次不重复计。
        var depth = _depth.Value;
        var clock = TraceLevel >= 1 && depth == 0 ? System.Diagnostics.Stopwatch.StartNew() : null;
        _depth.Value = depth + 1;
        try
        {
            var identities = new OutlineIdentities(facts);
            var failed = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
            // 内联的无参构造体先按模板删：它们是对 this 的原始字段写，下面的写回会先把它们改成 setter 调用，就对不上模板了。
            method = DropInlinedParameterlessConstructors(method, facts, out var folded);
            for (var round = 0; round < MaxRewrites; round++)
            {
                cancellationToken.ThrowIfCancellationRequested();
                var next = RewriteOnce(method, facts, identities, failed);
                if (next is null)
                {
                    break;
                }

                method = next;
                folded++;
            }

            return folded == 0
                ? new CalleeOutliningResult(method, 0)
                : new CalleeOutliningResult(DeadLocalElimination.Apply(method).Method, folded);
        }
        finally
        {
            _depth.Value = depth;
            if (clock is not null)
            {
                Console.Error.WriteLine($"[outline-time] {clock.Elapsed.TotalMilliseconds:0.0} {method.Method}");
            }
        }
    }

    private static readonly AsyncLocal<int> _depth = new();

    /// <param name="Constructing">分配之后的写触发的内联构造：候选取这个类型的实例构造函数。</param>
    /// <param name="BaseConstructor">派生类构造里被内联的直接基类构造：候选取直接基类的实例构造函数，写回 <c>: base(args)</c>。</param>
    private sealed record Trigger(OutliningMember Member, SemanticExpression? Receiver, TypeKey? Constructing = null, TypeKey? BaseConstructor = null);

    private static SemanticMethod? RewriteOnce(
        SemanticMethod method,
        ICalleeOutliningFacts facts,
        OutlineIdentities identities,
        HashSet<SemanticStatement> failed)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        Dictionary<int, HashSet<int>>? predecessors = null;
        // 区域入口处必非空的局部（区域前已解引用过的对象）：空引用的位置对不对，对它们无从谈起。
        var nonNull = new Lazy<NonNullFlow>(() => NonNullFlow.Compute(method, new HashSet<int>(), dereferenced: true));
        var constructions = CtorlessAllocations(method);
        var definitions = SemanticDefinitions.Collect(method);
        var allocated = ArgumentlessNewObjects(method);
        foreach (var block in method.Blocks)
        {
            // 只会回看到当前块和它的唯一前驱。写回后整个 RewriteOnce 结束，旧前缀随之失效。
            OutlineMatcher.PrefixCache? prefixes = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (failed.Contains(statement))
                {
                    continue;
                }

                var triggers = Triggers(statement, method.Method, facts);
                triggers.AddRange(ConstructionTriggers(block, index, constructions, definitions, facts));
                triggers.AddRange(InaccessibleWritesToNewObject(statement, allocated, method.Method, facts));
                // 只在写这个构造本身时收 `: base(args)`。提升模板时不收：调用方里内联进来的构造体是基类构造的原样调用（`x..ctor[最上层的基类](name, null)`），
                // 模板写回成中间那层就对不上了（g3 `new DesignEvent(eventName, customFields)` 曾留成 CallUnknown(".ctor", …)）。
                if (_depth.Value <= 1)
                {
                    triggers.AddRange(BaseConstructorTriggers(statement, method, facts));
                }

                if (triggers.Count == 0)
                {
                    continue;
                }

                predecessors ??= Predecessors(method);
                prefixes ??= new OutlineMatcher.PrefixCache(identities, MaxBacktrack + 1, nonNull);
                foreach (var trigger in triggers)
                {
                    if (TryTrigger(method, blocks, predecessors, block, index, trigger, facts, identities, prefixes) is { } rewritten)
                    {
                        return rewritten;
                    }
                }

                foreach (var trigger in triggers)
                {
                    if (TryForwarder(method, block, index, trigger, facts) is { } forwarded)
                    {
                        return forwarded;
                    }
                }

                failed.Add(statement);
            }
        }

        return TryEmptyConstructors(method, constructions, facts);
    }

    private static SemanticMethod? TryTrigger(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, HashSet<int>> predecessors,
        SemanticBlock block,
        int index,
        Trigger trigger,
        ICalleeOutliningFacts facts,
        OutlineIdentities identities,
        OutlineMatcher.PrefixCache prefixes)
    {
        var candidates = (trigger.Constructing ?? trigger.BaseConstructor) is { } constructed
            ? facts.Constructors(method.Method, constructed)
            : facts.Candidates(method.Method, trigger.Member, trigger.Receiver);
        // 最大吞咽优先：在覆写方法体内联了 `base.M()` 时（如 `AbstractCompositeCollectible.Dispose` 内联 `base.Dispose()`），
        // 必须先尝试同名基类方法和非属性访问器的多语句方法，再尝试单字段 `set_*`/`get_*` 访问器；
        // 否则 `set_Prefab(null)` 会先啃掉 `base.Dispose()` 里的 `<Prefab>k__BackingField = null`，导致 `base.Dispose()` 匹配失败并留下不可访问的事件字段写（CS0070）。
        if (trigger.Constructing is null && trigger.BaseConstructor is null && candidates.Count > 1)
        {
            var isThisTrigger = trigger.Receiver is SemanticExpression.Parameter { Index: < 0 };
            var currentName = method.Method.Name;
            candidates = candidates
                .OrderBy(candidate =>
                {
                    if (isThisTrigger && !candidate.IsStatic && string.Equals(candidate.Method.Name, currentName, StringComparison.Ordinal))
                    {
                        return 0;
                    }

                    if (!candidate.Method.Name.StartsWith("set_", StringComparison.Ordinal)
                        && !candidate.Method.Name.StartsWith("get_", StringComparison.Ordinal))
                    {
                        return 1;
                    }

                    return 2;
                })
                .ToArray();
        }
        foreach (var candidate in candidates)
        {
            if (facts.Body(candidate) is not { } template)
            {
                continue;
            }

            var info = Templates.GetValue(template, body => TemplateInfo.Build(body, identities));
            // 虚调用按槽比：模板里叫基类的方法，触发点按接收者定成了覆写。
            if (!info.Valid
                || !info.Touched.Contains(trigger.Member.Identity)
                    && !(trigger.Member.VirtualIdentity is { } slot && info.Touched.Contains(slot)))
            {
                Trace(2, method, $"候选 {candidate.Method} 不可用：{(info.Valid ? "不触及触发成员" : info.Reason)}");
                continue;
            }

            string? last = null;
            var best = -1;
            // 先试没有前导实参求值的切法，再允许接收者 / 实参里带调用（最早的入口先试）。
            var entries = Entries(blocks, predecessors, block, index).ToArray();
            for (var argumentEffects = 0; argumentEffects <= MaxArgumentEffects; argumentEffects++)
            {
                foreach (var (entry, start) in entries)
                {
                    var matcher = new OutlineMatcher(
                        blocks,
                        template,
                        info.Blocks,
                        identities,
                        entry,
                        start,
                        argumentEffects,
                        prefixes);
                    if (matcher.Run() is not { } match)
                    {
                        var attempt = $"B{entry}[{start}] A={argumentEffects}: {matcher.Reason}";
                        if (matcher.Progress > best)
                        {
                            best = matcher.Progress;
                            last = attempt;
                        }

                        Trace(3, method, $"  {candidate.Method.Name} {attempt}");
                        continue;
                    }

                    if (Rewrite(method, blocks, predecessors, match, matcher, candidate, template, facts, out var reason, trigger.Constructing)
                        is { } rewritten)
                    {
                        Trace(1, method, $"写回 {candidate.Method} @B{entry}[{start}]（触发 {trigger.Member.Name}）");
                        return rewritten;
                    }

                    last = $"B{entry}[{start}] A={argumentEffects}: {reason}";
                    best = int.MaxValue;
                }
            }

            Trace(2, method, $"候选 {candidate.Method} 未匹配（触发 {trigger.Member.Name}）：{last}");
        }

        return null;
    }

    /// <summary>
    /// 只转发一次的包装（<c>static A GetAwaiter(this W w) =&gt; Impl(w);</c>）内联之后，调用方里只剩对不可访问的 <c>Impl</c> 的调用，
    /// 有返回值，按区域比对的 void 写回认不了。包装的体恰是一句 <c>return Impl(p0, …, pn-1)</c>（形参按位原样传）时，
    /// <c>Impl(a0, …)</c> 与 <c>Wrapper(a0, …)</c> 的实参求值、副作用与返回值完全一样，调用原地换成包装。
    /// 包装常有重载（每种 awaitable 一个 GetAwaiter）：实参静态类型要逐个等于包装的形参类型，C# 才绑得到它；
    /// 两个包装都对得上就不猜。
    /// </summary>
    private static SemanticMethod? TryForwarder(
        SemanticMethod method,
        SemanticBlock block,
        int index,
        Trigger trigger,
        ICalleeOutliningFacts facts)
    {
        if (!trigger.Member.IsMethod || trigger.Receiver is not null)
        {
            return null;
        }

        var statement = block.Statements[index];
        var sites = WithoutLambdaBodies(statement)
            .OfType<SemanticExpression.Call>()
            .Where(call => call is { Receiver: null, Dispatch: CallDispatch.Direct, Method: { } target }
                && facts.ResolveMethod(target)?.Identity == trigger.Member.Identity)
            .ToArray();
        if (sites is not [var site])
        {
            return null;
        }

        var definitions = SemanticDefinitions.Collect(method);
        SemanticExpression.Call? replacement = null;
        foreach (var candidate in facts.Forwarders(method.Method, trigger.Member))
        {
            if ((!candidate.ParameterTypes.IsDefault && candidate.ParameterTypes.Length != site.Arguments.Length)
                || !facts.IsMetadataReturnCompatible(candidate, site.Type)
                || facts.Body(candidate) is not { } template
                || !ForwardsTo(template, trigger.Member, facts)
                || !BindsByExactTypes(site.Arguments, template))
            {
                continue;
            }

            var orderedParameters = template.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
            if (!site.Arguments.Zip(orderedParameters).All(pair => IsOutlineArgumentCompatible(pair.First, pair.Second.Type, definitions)))
            {
                continue;
            }

            if (replacement is not null)
            {
                Trace(2, method, $"转发包装不唯一（触发 {trigger.Member.Name}）");
                return null;
            }

            replacement = new SemanticExpression.Call(
                candidate.Method,
                candidate.Method.Name,
                null,
                site.Arguments,
                CallDispatch.Direct,
                CallType(site.Type, candidate, template),
                site.Evidence,
                ParameterTypes(template, site.Arguments));
        }

        if (replacement is null)
        {
            return null;
        }

        Trace(1, method, $"转发写回 {replacement.Method}（触发 {trigger.Member.Name}）");
        var rewritten = SemanticExpressionRewrite.Statement(statement, node => ReferenceEquals(node, site) ? replacement : node);
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var existing in method.Blocks)
        {
            result.AddBlock(existing.Id == block.Id
                ? block with { Statements = block.Statements.SetItem(index, rewritten) }
                : existing);
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        return result;
    }

    /// <summary>包装的体只有一句 <c>return target(p0, …, pn-1)</c>：静态、直接调用、形参按位原样传。</summary>
    private static bool ForwardsTo(SemanticMethod template, OutliningMember target, ICalleeOutliningFacts facts)
    {
        var parameters = template.Parameters.Count(parameter => parameter.Index >= 0);
        return template.IsStatic
            && template.Blocks.Count == 1
            && template.Blocks[0] is { Statements: [SemanticStatement.Return { Value: SemanticExpression.Call call }] } entry
            && entry.ExceptionSuccessors.IsDefaultOrEmpty
            && call is { Receiver: null, Dispatch: CallDispatch.Direct, Method: { } method }
            && facts.ResolveMethod(method)?.Identity == target.Identity
            && call.Arguments.Length == parameters
            && call.Arguments.Select((argument, position) => argument is SemanticExpression.Parameter { Index: var index } && index == position).All(same => same);
    }

    /// <summary>每个实参的静态类型都与包装对应形参的类型相同（同一个类型键，含泛型实参）。</summary>
    internal static bool BindsByExactTypes(ImmutableArray<SemanticExpression> arguments, SemanticMethod template)
    {
        var parameters = template.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
        return arguments.Length == parameters.Length
            && arguments.Select((argument, position) =>
                (argument.Type is TypeConstraint.ManagedByRef { Type: { } actualByRef }
                 && parameters[position].Type is TypeConstraint.ManagedByRef { Type: { } declaredByRef }
                 && actualByRef.Equals(declaredByRef))
                || (StaticType(argument.Type) is { } actual
                    && StaticType(parameters[position].Type) is { } declared
                    && (argument.Type is TypeConstraint.Enum) == (parameters[position].Type is TypeConstraint.Enum)
                    && actual.Equals(declared)))
                .All(same => same);
    }

    private static TypeKey? StaticType(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } reference } => reference,
            TypeConstraint.ManagedValue value => value.Type,
            TypeConstraint.Enum { Type: { } enumType } => enumType,
            _ => null
        };

    /// <summary>
    /// 换成候选的调用之后这颗值的类型：调用的结果是签名上声明的返回类型（ECMA-335），不是被换掉的那一处的。
    /// 两者可以不同而机器码一样：同宽枚举 / 整数之间的转换、引用的向上转换在 IL 里都不产生指令（<c>unit =&gt; (LengthUnit)m_Unit</c> 读的是私有嵌套枚举
    /// Length.Unit，按字段定型判等的另一边就写成 <c>Length.Unit.Pixel</c>，CS0019）；接收这颗值的那一处要什么类型由它自己补转换。
    /// 声明说不清（见 <see cref="DeclaredReturn"/>）、或一边是引用一边不是（那就不是这样的转换）时留原来的。
    /// </summary>
    internal static TypeConstraint CallType(TypeConstraint replaced, OutliningCandidate candidate, SemanticMethod body) =>
        DeclaredReturn(candidate, body) is { } declared
        && ((replaced is TypeConstraint.ManagedReference) == (declared is TypeConstraint.ManagedReference)
            // 被替掉的式子若是未定型的 64 位寄存器汇合（如 `ssa.select(_token == 0, _value:JValue, _token:JContainer)` 的 `i64:Unknown`），
            // 已经与候选方法体统一成功，结果类型就是候选方法在 ECMA-335 元数据里声明的引用返回类型（如 `JToken`），不能退回 `i64:Unknown` 迫使发射 `FromPointer`。
            || declared is TypeConstraint.ManagedReference
                && replaced is TypeConstraint.Unknown or TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unknown })
            ? declared
            : replaced;

    /// <summary>候选体上签名声明的返回类型。泛型的返回类型在这份共享体里写的是 object（或共享形），那时说不清，交 null。</summary>
    internal static TypeConstraint? DeclaredReturn(OutliningCandidate candidate, SemanticMethod body) =>
        candidate.Method.GenericArity == 0
        && !candidate.Method.DeclaringType.Name.Contains('`')
        && !candidate.Method.DeclaringType.Namespace.Contains('`')
        && body.ReturnType is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.Enum or TypeConstraint.Integer or TypeConstraint.Float
            ? body.ReturnType
            : null;

    private static void Trace(int level, SemanticMethod method, string message)
    {
        if (TraceLevel >= level)
        {
            Console.Error.WriteLine($"[outline] {method.Method}: {message}");
        }
    }

    /// <summary>语句里所有从当前方法不可访问的字段 / 方法引用（含赋值目标）。</summary>
    private static List<Trigger> Triggers(
        SemanticStatement statement,
        MethodKey caller,
        ICalleeOutliningFacts facts)
    {
        var result = new List<Trigger>();
        var seen = new HashSet<string>(StringComparer.Ordinal);
        foreach (var expression in WithoutLambdaBodies(statement))
        {
            OutliningMember? member = null;
            SemanticExpression? receiver = null;
            switch (expression)
            {
                case SemanticExpression.Field field when !OutlineEvaluator.IsArrayLength(field):
                    member = facts.ResolveField(field.Key);
                    receiver = field.Receiver;
                    break;
                // 虚调用也算：从外面调不到的 protected 虚方法（`effect.OnDispose()`）一样只能来自内联进来的方法体。
                case SemanticExpression.Call { Method: { } target } call
                    when call.Dispatch is CallDispatch.Direct or CallDispatch.Base or CallDispatch.Virtual:
                    member = facts.ResolveMethod(target);
                    receiver = call.Receiver;
                    break;
            }

            if (member is null || !seen.Add(member.Identity))
            {
                continue;
            }

            if (facts.IsAccessible(caller, member) == false)
            {
                result.Add(new Trigger(member, receiver));
            }
        }

        return result;
    }

    /// <summary>语句里的表达式，不进 lambda 体（那是另一个方法的代码）。</summary>
    private static IEnumerable<SemanticExpression> WithoutLambdaBodies(SemanticStatement statement)
    {
        var pending = new Stack<SemanticExpression>(SemanticExpressionWalk.Roots(statement));
        while (pending.TryPop(out var expression))
        {
            yield return expression;
            if (expression is SemanticExpression.Lambda)
            {
                continue;
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                pending.Push(child);
            }
        }
    }

    /// <summary>
    /// 区域入口候选：触发语句所在块里往前至多 <see cref="MaxBacktrack"/> 条（最早的先试，
    /// 提前的读一起进区域），再试唯一前驱块的尾部（触发点落在被调方法的某一臂里时）。
    /// </summary>
    private static IEnumerable<(int Block, int Start)> Entries(
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, HashSet<int>> predecessors,
        SemanticBlock block,
        int index)
    {
        for (var start = Math.Max(0, index - MaxBacktrack); start <= index; start++)
        {
            yield return (block.Id, start);
        }

        if (predecessors.TryGetValue(block.Id, out var preds)
            && preds.Count == 1
            && preds.First() is var predecessor
            && predecessor != block.Id
            && blocks.TryGetValue(predecessor, out var previous)
            && previous.Statements.Length > 0)
        {
            var last = previous.Statements.Length - 1;
            for (var start = Math.Max(0, last - MaxBacktrack); start <= last; start++)
            {
                yield return (previous.Id, start);
            }
        }
    }

    private static Dictionary<int, HashSet<int>> Predecessors(SemanticMethod method)
    {
        var result = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!result.TryGetValue(successor, out var set))
                {
                    result[successor] = set = [];
                }

                set.Add(block.Id);
            }
        }

        return result;
    }


    /// <summary>
    /// 同一个静态类型：核心库的类型在不同来源里挂的程序集名不同（局部上的 <c>System.Private.CoreLib:System.String</c>、形参上的
    /// <c>mscorlib.dll:System.String</c>，g3 AnalyticsApi 的 <c>new VoodooWebProxy(proxyServer)</c> 曾因此认不出），按定义与类型实参比。
    /// </summary>
    private static bool SameStaticType(TypeConstraint argument, TypeConstraint parameter) =>
        TypeConstraintShape.Same(argument, parameter)
        || (argument, parameter) switch
        {
            (TypeConstraint.ManagedReference { Type: { } a }, TypeConstraint.ManagedReference { Type: { } b }) => SameKey(a, b),
            (TypeConstraint.ManagedValue { Type: var a }, TypeConstraint.ManagedValue { Type: var b }) => SameKey(a, b),
            _ => false
        };

    private static bool SameKey(TypeKey left, TypeKey right) =>
        TypeKey.SameDefinition(left, right)
        && left.Arguments.Length == right.Arguments.Length
        && left.Arguments.Zip(right.Arguments).All(pair => SameKey(pair.First, pair.Second));

    private static bool IsZeroLiteralFor(SemanticExpression argument, TypeConstraint parameter) =>
        parameter is TypeConstraint.Float { Width: var bits }
        && argument is SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: var width } } zero
        && width == bits
        && SemanticConstants.TryInt64(zero, out var value)
        && value == 0;

    private static SemanticMethod? Rewrite(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> blocks,
        Dictionary<int, HashSet<int>> predecessors,
        OutlineMatch match,
        OutlineMatcher matcher,
        OutliningCandidate candidate,
        SemanticMethod template,
        ICalleeOutliningFacts facts,
        out string reason,
        TypeKey? constructing = null)
    {
        reason = "";
        var entry = blocks[match.EntryBlock];
        // 间接分支（跳表）的边不在前驱表里，跨块区域的单入口判不了；区域全在入口块里时只能从第 Start 句顺序进入，与它无关。
        if (match.InnerBlocks.Count > 0
            && method.Blocks.Any(block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)))
        {
            reason = "方法里有间接分支";
            return null;
        }

        // 单入口：区域内部块的前驱都在区域里；try 区域也不能跨。
        foreach (var inner in match.InnerBlocks)
        {
            if (predecessors.TryGetValue(inner, out var preds)
                && preds.Any(pred => pred != entry.Id && !match.InnerBlocks.Contains(pred)))
            {
                reason = $"B{inner} 有区域外的前驱";
                return null;
            }

            // 没有调用的块（一次字段写）在 LSDA 里没有调用点，没有异常后继，不说明它在 try 外。
            if (!blocks[inner].ExceptionSuccessors.IsDefaultOrEmpty
                && !blocks[inner].ExceptionSuccessors.SequenceEqual(entry.ExceptionSuccessors))
            {
                reason = $"B{inner} 的异常后继与入口不同";
                return null;
            }
        }

        // 接收者与分发：可覆写的方法只能对 this 写成 base.M()。
        var dispatch = CallDispatch.Direct;
        if (!candidate.IsStatic)
        {
            if (match.Receiver is null)
            {
                reason = "实例方法缺接收者";
                return null;
            }

            if (candidate.IsOverridable)
            {
                if (match.Receiver is not SemanticExpression.Parameter { Index: -1 }
                    || method.IsStatic
                    || !facts.IsStrictSubclass(method.Method, candidate.Member.DeclaringType)
                    || !facts.IsNearestBaseImplementation(method.Method, candidate.Member))
                {
                    reason = "可覆写方法的内联副本不在派生类的 this 上";
                    return null;
                }

                dispatch = CallDispatch.Base;
            }
        }

        // 区域里定义的局部不能在区域外被读。
        var kept = new List<SemanticStatement>();
        kept.AddRange(entry.Statements.Take(match.Start));
        if (!match.Deferred.IsDefaultOrEmpty)
        {
            kept.AddRange(match.Deferred);
        }

        SemanticBlock? endBlock = null;
        if (match.StraightEnd is { } end)
        {
            endBlock = blocks[end.Block];
            kept.AddRange(endBlock.Statements.Skip(end.Index));
        }
        else if (!match.Tail.IsDefaultOrEmpty)
        {
            kept.AddRange(match.Tail);
        }

        var removedBlocks = match.InnerBlocks;
        var used = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (block.Id == entry.Id || removedBlocks.Contains(block.Id))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                CollectReads(statement, used);
            }
        }

        foreach (var statement in kept)
        {
            CollectReads(statement, used);
        }

        var evidence = entry.Statements[Math.Min(match.Start, entry.Statements.Length - 1)].Evidence;
        if (FillUnusedArguments(method, template, match, dispatch, evidence) is not { } arguments)
        {
            reason = "没用到的值类型形参写不出实参";
            return null;
        }

        // 外提后新建调用自己的接收者与实参（含实参里的 lambda 捕获局部）同样在区域外被读：
        // 若被删区域里定义了其中某个局部，删掉它就会留下「未定义局部值」（如 DefaultContractResolver 的闭包捕获）。
        if (match.Receiver is { } receiverExpression)
        {
            CollectExpressionReads(receiverExpression, used);
        }

        foreach (var argumentExpression in arguments)
        {
            CollectExpressionReads(argumentExpression, used);
        }

        foreach (var local in matcher.AssignedLocals)
        {
            if (used.Contains(local))
            {
                reason = $"区域里定义的局部 {local} 在区域外被读";
                return null;
            }
        }

        // 非同名重载的转发包装（如 BinaryPrefs.SetString(string, string) / SetInt(string, int) / SetBool / SetDouble
        // 同调一个 AddKey(string, object)）：即使没有同名同元数重载，实参与形参的类型大类也不能根本冲突（否则把 SetInt("k", 5) 误写成 SetString("k", 5)）。
        var definitions = SemanticDefinitions.Collect(method);
        var orderedParameters = template.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
        if (!arguments.Zip(orderedParameters).All(pair => IsOutlineArgumentCompatible(pair.First, pair.Second.Type, definitions)))
        {
            reason = "实参静态类型与候选形参类型大类冲突";
            return null;
        }

        // 同名同元数的重载（new DamageEntry(SkillData) / (BuffData) / (int)）：实参的静态类型和这一个的形参逐个相同，C# 决议就落到它；否则保守不写回。
        if (candidate.HasSameArityOverload
            && !arguments.Zip(orderedParameters)
                .All(pair => SameStaticType(pair.First.Type, pair.Second.Type)
                    // 字面量在寄存器里没有符号（`mov w1, wzr`）：写出来就是形参的类型，决议照样落到这一个。
                    || pair.First is SemanticExpression.Constant { Type: TypeConstraint.Integer { Width: var literal } } && pair.Second.Type is TypeConstraint.Integer { Width: var declared } && (literal == declared || declared == 1)
                    // 字符串字面量的静态类型就是 string（常量上的引用类型不带键）：g3 SimpleJSON 的 `new JSONData("")` 在 (string) / (int) / (float)… 里只落到 (string)。
                    || pair.First is SemanticExpression.Constant { Value: string } && pair.Second.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "String" } }
                    || IsZeroLiteralFor(pair.First, pair.Second.Type)))
        {
            reason = "有同元数的重载，实参的静态类型定不到这一个";
            return null;
        }

        // 浮点形参上的 0（`movi d0, #0` 在 IR 里还是整数 0）写成形参类型的字面量，重载决议才落得到这一个。
        arguments = [.. arguments.Zip(template.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index))
            .Select(pair => candidate.HasSameArityOverload && IsZeroLiteralFor(pair.First, pair.Second.Type)
                ? new SemanticExpression.Constant(pair.Second.Type is TypeConstraint.Float { Width: 64 } ? 0d : 0f, pair.Second.Type, pair.First.Evidence)
                : pair.First)];

        var call = new SemanticExpression.Call(
            candidate.Method,
            candidate.Method.Name,
            match.Receiver,
            arguments,
            dispatch,
            template.ReturnType,
            evidence,
            ParameterTypes(template, arguments));
        // 模板恰好是平凡 setter（一句把形参写进 this 的字段，自动属性的 set 就是）：二进制里这就是一次字段写，按内联 setter 标上，
        // 之后的数据流与结构化照字段写对待（sanandreas EscapeState 里夹在逐分量拷贝中间的 set_IsPanicButtonOn）。
        if (InlinedAccessorBodies.TrivialSetterField(template) is { } stored)
        {
            call = call with { InlinedAccessor = InlinedAccessorKind.Setter, InlinedField = stored };
        }

        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        statements.AddRange(entry.Statements.Take(match.Start));
        // 内联构造：写回在所有分配折叠之后，直接写成 `x = new T(args)`；到达 x 的那几次分配随之没人读，由收尾的死代码删除拿掉。
        if (constructing is { } created)
        {
            var constructed = match.Receiver is SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Local castReceiver }
                ? castReceiver
                : match.Receiver as SemanticExpression.Local;
            if (constructed is null)
            {
                reason = "构造的接收者不是局部";
                return null;
            }

            // 新对象上那次无参的 `.ctor()`（方法里没有 T 自己的构造调用，见 CtorlessAllocations）是 T 的构造链里的基类构造：
            // 被调方自己的体里把它消掉了，调用方这一侧还留着。`new T(args)` 本身就包含它（C# 的 `: base()`），一起收掉。
            for (var index = statements.Count - 1; index >= 0; index--)
            {
                if (statements[index] is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            Method.Name: ".ctor",
                            Receiver: SemanticExpression.Local { Id: var receiver },
                            Arguments.Length: 0
                        }
                    }
                    && receiver == constructed.Id)
                {
                    statements.RemoveAt(index);
                }
            }

            // 安全性守护：若在本次构造赋值之前，constructed 已经被其他语句读取/别名引用（例如 `alias = x` 或先写了未纳入本次构造的字段），
            // 把匹配区域重写成 `x = new T(args)` 会保留前面的 `object_new` 并分裂出两个不同对象（静默错码）。
            if (IsLocalReadBeforeDefinition(constructed.Id, entry.Id, statements, blocks, predecessors))
            {
                reason = $"构造前对象 {constructed.Id} 已被读取或别名引用";
                return null;
            }

            statements.Add(new SemanticStatement.Assign(
                constructed,
                new SemanticExpression.NewObject(
                    created,
                    arguments,
                    constructed.Type is TypeConstraint.ManagedValue
                        ? new TypeConstraint.ManagedValue(created, evidence)
                        : new TypeConstraint.ManagedReference(created, evidence),
                    evidence,
                    call.ParameterTypes),
                evidence));
        }
        else
        {
            statements.Add(new SemanticStatement.Expression(call, evidence));
        }
        if (!match.Deferred.IsDefaultOrEmpty)
        {
            statements.AddRange(match.Deferred);
        }

        if (endBlock is not null)
        {
            statements.AddRange(endBlock.Statements.Skip(match.StraightEnd!.Value.Index));
        }
        else if (!match.Tail.IsDefaultOrEmpty)
        {
            foreach (var statement in match.Tail)
            {
                statements.Add(statement.Evidence.Items.IsDefaultOrEmpty && statement is SemanticStatement.Branch jump
                    ? new SemanticStatement.Branch(jump.TargetBlock, evidence)
                    : statement);
            }
        }
        else
        {
            reason = "没有出口";
            return null;
        }

        // 原来可达、换掉区域之后不可达的块（出口前只做转发的空块）一并去掉；原本就不可达的块不动。
        var replaced = new SemanticBlock(entry.Id, statements.ToImmutable(), entry.ExceptionSuccessors);
        var reachableBefore = Reachable(method.EntryBlockId, blocks);
        var after = blocks
            .Where(pair => !removedBlocks.Contains(pair.Key))
            .ToDictionary(pair => pair.Key, pair => pair.Key == entry.Id ? replaced : pair.Value);
        var reachableAfter = Reachable(method.EntryBlockId, after);
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            if (!after.TryGetValue(block.Id, out var keptBlock)
                || (reachableBefore.Contains(block.Id) && !reachableAfter.Contains(block.Id)))
            {
                continue;
            }

            result.AddBlock(keptBlock);
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);

        return result;
    }

    /// <summary>
    /// 检查 <paramref name="localId"/> 在当前匹配点之前（从入口块前缀逆向追溯到其最近定义为止）是否已被任意语句读取。
    /// 若已被读取（例如先赋给了别名局部或先写了不属于本次构造的字段），把后续写替换成 <c>x = new T(args)</c> 会保留先前的分配并分裂对象身份。
    /// </summary>
    private static bool IsLocalReadBeforeDefinition(
        int localId,
        int entryBlockId,
        IReadOnlyList<SemanticStatement> entryPrefix,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, HashSet<int>> predecessors)
    {
        for (var i = entryPrefix.Count - 1; i >= 0; i--)
        {
            var statement = entryPrefix[i];
            if (StatementReadsLocal(statement, localId))
            {
                return true;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } && written == localId)
            {
                return false;
            }
        }

        if (!predecessors.TryGetValue(entryBlockId, out var entryPreds))
        {
            return false;
        }

        var visited = new HashSet<int>();
        var queue = new Queue<int>();
        foreach (var pred in entryPreds)
        {
            if (visited.Add(pred))
            {
                queue.Enqueue(pred);
            }
        }

        while (queue.Count > 0)
        {
            var current = queue.Dequeue();
            if (!blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            var killed = false;
            for (var i = block.Statements.Length - 1; i >= 0; i--)
            {
                var statement = block.Statements[i];
                if (StatementReadsLocal(statement, localId))
                {
                    return true;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } } && written == localId)
                {
                    killed = true;
                    break;
                }
            }

            if (!killed && predecessors.TryGetValue(current, out var prevs))
            {
                foreach (var pred in prevs)
                {
                    if (visited.Add(pred))
                    {
                        queue.Enqueue(pred);
                    }
                }
            }
        }

        return false;
    }

    private static bool StatementReadsLocal(SemanticStatement statement, int localId)
    {
        var reads = new HashSet<int>();
        CollectReads(statement, reads);
        return reads.Contains(localId);
    }

    /// <summary>
    /// 模板体里没用到的形参：值不影响语义。<c>base.M(...)</c> 时同位同型的调用方形参就是源码里
    /// 透传的那个；否则传类型的零值（引用 / 基元）。结构体零值写不成常量，不写回。
    /// </summary>
    private static ImmutableArray<SemanticExpression>? FillUnusedArguments(
        SemanticMethod method,
        SemanticMethod template,
        OutlineMatch match,
        CallDispatch dispatch,
        EvidenceSet evidence)
    {
        var parameters = template.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
        var result = ImmutableArray.CreateBuilder<SemanticExpression>(match.Arguments.Length);
        for (var index = 0; index < match.Arguments.Length; index++)
        {
            if (match.Arguments[index] is { } bound)
            {
                result.Add(bound);
                continue;
            }

            var declared = parameters[index];
            if (dispatch == CallDispatch.Base
                && method.Parameters.FirstOrDefault(parameter => parameter.Index == declared.Index) is { } own
                && string.Equals(
                    OutlineEvaluator.Kind(own.Type, precise: true),
                    OutlineEvaluator.Kind(declared.Type, precise: true),
                    StringComparison.Ordinal))
            {
                result.Add(own);
                continue;
            }

            object? zero = declared.Type switch
            {
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer => null,
                TypeConstraint.Integer or TypeConstraint.Enum => 0L,
                TypeConstraint.Float { Width: 32 } => 0f,
                TypeConstraint.Float => 0d,
                _ => Unrepresentable
            };
            if (ReferenceEquals(zero, Unrepresentable))
            {
                return null;
            }

            result.Add(new SemanticExpression.Constant(zero, declared.Type, evidence));
        }

        return result.ToImmutable();
    }

    private static readonly object Unrepresentable = new();

    /// <summary>
    /// 写回调用的形参类型：基元（bool / 整数 / 浮点 / 枚举）取模板自己声明的类型，发射端才会把寄存器里的
    /// 1 写成 true、补上窄化；引用 / 值类型（含共享泛型的 T）沿用实参自己的类型，不凭共享体加转换。
    /// 引用形参上的整数 0（<c>xzr</c>）是空引用：实参自己的类型只是那枚 64 位寄存器，取声明的引用类型，
    /// 发射端才写 null（ColorGradingComponent 的 <c>model.bakedLut = null</c> 曾写成 <c>bakedLut = 0L</c>）。
    /// </summary>
    private static ImmutableArray<TypeConstraint> ParameterTypes(
        SemanticMethod template,
        ImmutableArray<SemanticExpression> arguments)
    {
        var declared = template.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
        var result = ImmutableArray.CreateBuilder<TypeConstraint>(arguments.Length);
        for (var index = 0; index < arguments.Length; index++)
        {
            result.Add(index < declared.Length
                && (declared[index].Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
                    || declared[index].Type is TypeConstraint.ManagedReference && IsIntegerZero(arguments[index])
                    // 枚举形参（元数据里是值类型键）上的寄存器整数：按形参写才写得成成员名（`UnitType = UnitType.Wall`，不是编不过的 `UnitType = 3`）。
                    || declared[index].Type is TypeConstraint.ManagedValue && arguments[index].Type is TypeConstraint.Integer
                    // 实参是共享实现的实例（`new Nullable<Int32Enum>(1)`），形参是同一个定义的闭合实例（`DefaultValueHandling?`）：
                    // 占位只说这段代码是共用的，值在这里就是形参的那个实例。
                    || SharedGenericPlaceholders.IsSharedInstanceOf(arguments[index].Type, declared[index].Type))
                    ? declared[index].Type
                    : arguments[index].Type);
        }

        return result.ToImmutable();
    }

    private static bool IsIntegerZero(SemanticExpression argument) =>
        argument is SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Unknown, Value: 0 or 0L or 0UL or 0U };

    /// <summary>
    /// 写回候选调用时的最小类型大类相容性校验：防止把经装箱转发到同一私有方法（如 <c>AddKey(string, object)</c>）
    /// 的不同公开包装（<c>SetInt</c> / <c>SetBool</c> / <c>SetDouble</c> / <c>SetString</c>）张冠李戴。
    /// 仅拦截 C# 绝无可能隐式或无损匹配的跨大类冲突（string vs 非零数字/bool/浮点、浮点 vs 整数/bool/string、bool vs 浮点/string）。
    /// </summary>
    private static bool IsOutlineArgumentCompatible(
        SemanticExpression actual,
        TypeConstraint declared,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var resolved = SemanticDefinitions.Deref(actual, definitions);
        var isBoxedValue = IsBoxingOperation(resolved);
        var isActualString = !isBoxedValue
            && (resolved is SemanticExpression.Constant { Value: string }
                || actual.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "String" } }
                || resolved.Type is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "String" } });
        var isActualBool = resolved is SemanticExpression.Constant { Value: bool }
            || actual.Type is TypeConstraint.Integer { Width: 1 }
            || resolved.Type is TypeConstraint.Integer { Width: 1 };
        var isActualFloat = resolved is SemanticExpression.Constant { Value: float or double }
            || actual.Type is TypeConstraint.Float
            || resolved.Type is TypeConstraint.Float;
        var isActualNonZeroInt = resolved is SemanticExpression.Constant { Value: sbyte or byte or short or ushort or int or uint or long or ulong }
            && !IsIntegerZero(resolved);

        if (declared is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "String" } })
        {
            // 装箱产生的是值类型实例（il2cpp_value_box），绝不可能是 string（如 BinaryPrefs.AddKey(key, box(5)) 绝非 SetString(key, 5)）。
            return !isBoxedValue && !isActualBool && !isActualFloat && !isActualNonZeroInt;
        }

        if (declared is TypeConstraint.Float { Width: var declaredFloatWidth })
        {
            var isActualDouble = resolved is SemanticExpression.Constant { Value: double }
                || actual.Type is TypeConstraint.Float { Width: 64 }
                || resolved.Type is TypeConstraint.Float { Width: 64 };
            if (declaredFloatWidth == 32 && isActualDouble)
            {
                return false;
            }

            return !isBoxedValue && !isActualString && !isActualBool;
        }

        if (declared is TypeConstraint.Integer { Width: 1 })
        {
            return !isBoxedValue && !isActualString && !isActualFloat;
        }

        if (declared is TypeConstraint.Integer { Width: > 1 })
        {
            return !isBoxedValue && !isActualString && !isActualFloat && !(resolved is SemanticExpression.Constant { Value: bool });
        }

        return true;
    }

    private static bool IsBoxingOperation(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic intrinsic
        && (intrinsic.Operation == RuntimeOperation.Box
            || intrinsic.Name is "box" or "value.box"
            || intrinsic.Name.Contains("box", StringComparison.OrdinalIgnoreCase)
                && !intrinsic.Name.Contains("unbox", StringComparison.OrdinalIgnoreCase)
            || intrinsic.Evidence.Items.Any(item =>
                string.Equals(item.RuleId, "helper.value_box", StringComparison.Ordinal)
                || string.Equals(item.RuleId, "box", StringComparison.Ordinal)
                || (item.Note is { } note && note.Contains("value_box", StringComparison.OrdinalIgnoreCase))));

    private static HashSet<int> Reachable(int entry, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var reachable = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(entry);
        while (pending.TryPop(out var current))
        {
            if (!reachable.Add(current) || !blocks.TryGetValue(current, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                pending.Push(successor);
            }
        }

        return reachable;
    }

    /// <summary>语句读到的局部（赋值目标本身不算读）。</summary>
    private static void CollectReads(SemanticStatement statement, HashSet<int> used)
    {
        IEnumerable<SemanticExpression> roots = statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local } assign => [assign.Value],
            _ => SemanticExpressionWalk.Roots(statement)
        };
        foreach (var root in roots)
        {
            CollectExpressionReads(root, used);
        }
    }

    private static void CollectExpressionReads(SemanticExpression root, HashSet<int> used)
    {
        foreach (var expression in SemanticExpressionWalk.All(root))
        {
            if (expression is SemanticExpression.Local local)
            {
                used.Add(local.Id);
            }
        }
    }

    /// <summary>候选模板的静态检查结果（按函数体实例缓存）。</summary>
    private sealed class TemplateInfo
    {
        public bool Valid { get; private init; }

        public string Reason { get; private init; } = "";

        public IReadOnlyDictionary<int, SemanticBlock> Blocks { get; private init; } =
            new Dictionary<int, SemanticBlock>();

        public HashSet<string> Touched { get; } = new(StringComparer.Ordinal);

        public static TemplateInfo Build(SemanticMethod template, OutlineIdentities identities)
        {
            var blocks = template.Blocks.ToDictionary(block => block.Id);
            if (Invalid(template, blocks) is { } reason)
            {
                return new TemplateInfo { Reason = reason, Blocks = blocks };
            }

            var info = new TemplateInfo { Valid = true, Blocks = blocks };
            // 触及集合取自模板自己的摘要：读、写、调用到的成员。
            var summary = new MethodSummaryBuilder(requireFactEvidence: false).Build(template);
            foreach (var effect in summary.Reads.Concat(summary.Writes))
            {
                if (effect.Location.Field is { } field)
                {
                    info.Touched.Add(identities.Field(field));
                }
            }

            foreach (var call in summary.Calls)
            {
                info.Touched.Add(identities.Method(call.Target, call.DisplayName));
                if (call.Dispatch is CallDispatch.Virtual)
                {
                    info.Touched.Add(identities.VirtualMethod(call.Target, call.DisplayName, call.Arguments.Length));
                }
            }

            return info;
        }

        private static string? Invalid(SemanticMethod template, Dictionary<int, SemanticBlock> blocks)
        {
            if (template.Blocks.Count > MaxTemplateBlocks)
            {
                return "块太多";
            }

            if (template.Blocks.Sum(block => block.Statements.Length) > MaxTemplateStatements)
            {
                return "语句太多";
            }

            if (template.ReturnType is not TypeConstraint.ManagedValue { Type.Name: "Void" }
                && template.ReturnType is not TypeConstraint.Unknown)
            {
                return "有返回值";
            }

            var effects = 0;
            foreach (var block in template.Blocks)
            {
                if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    return "有异常落地点";
                }

                foreach (var statement in block.Statements)
                {
                    switch (statement)
                    {
                        case SemanticStatement.Assign assign:
                            if (assign.Target is SemanticExpression.Field or SemanticExpression.ArrayElement)
                            {
                                effects++;
                            }

                            break;
                        case SemanticStatement.Expression:
                        case SemanticStatement.Branch:
                        case SemanticStatement.ConditionalBranch:
                        case SemanticStatement.Return { Value: null }:
                            break;
                        case SemanticStatement.Throw thrown when SyntheticNoreturn.IsTerminator(thrown):
                            break;
                        default:
                            return "语句 " + statement.GetType().Name;
                    }

                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        switch (expression)
                        {
                            // 条件选择（ssa.select / cselect）是纯运算（比对器按 OutlineEvaluator.SelectKey 求值）。
                            case SemanticExpression.RuntimeIntrinsic intrinsic when SemanticSubstitution.IsSelect(intrinsic.Name):
                                break;
                            case SemanticExpression.Unknown:
                            case SemanticExpression.RuntimeIntrinsic:
                            case SemanticExpression.Lambda:
                            case SemanticExpression.Await:
                                return "含 " + expression.GetType().Name;
                            case SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray:
                                effects++;
                                break;
                        }
                    }
                }
            }

            if (effects == 0)
            {
                return "没有副作用（纯读取归 getter 映射）";
            }

            return HasCycle(template, blocks) ? "有环" : null;
        }

        private static bool HasCycle(SemanticMethod template, Dictionary<int, SemanticBlock> blocks)
        {
            var state = new Dictionary<int, int>();
            bool Visit(int id)
            {
                if (state.TryGetValue(id, out var mark))
                {
                    return mark == 1;
                }

                state[id] = 1;
                if (blocks.TryGetValue(id, out var block))
                {
                    foreach (var successor in SemanticReachability.StatementSuccessors(block))
                    {
                        if (Visit(successor))
                        {
                            return true;
                        }
                    }
                }

                state[id] = 2;
                return false;
            }

            return Visit(template.EntryBlockId);
        }
    }
}
