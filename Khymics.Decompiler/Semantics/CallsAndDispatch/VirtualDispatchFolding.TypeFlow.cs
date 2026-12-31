using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed partial class VirtualDispatchFolding
{
    private static readonly bool s_traceTypeFlow = Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEFLOW") == "1";

    /// <summary>IL2CPP_TRACE_TYPEFLOW_LOCAL=编号：这个局部每次出现时此处的事实。</summary>
    private static readonly int? s_traceTypeFlowLocal =
        int.TryParse(Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEFLOW_LOCAL"), out var traced) ? traced : null;

    /// <summary>
    /// 流敏感的类型：CFG 上的前向数据流，状态是「每个局部 / 形参此刻的值是哪种引用类型（或只可能是 null）」。
    /// <list type="bullet">
    /// <item>赋值杀掉旧事实、换成右值的类型（<c>new T</c>、<c>x as T</c>、<c>(T)x</c>、已定名调用的返回、字段、元素、拷贝）——
    /// 按到达定义取类型：同一个编号在别处装的别的值（寄存器复用、φ 合并）不会混进来；</item>
    /// <item>类型测试的成功边收窄操作数：<c>(x as T) != null</c>、内联 IsInstClass 的
    /// <c>klass(x)-&gt;typeHierarchy[T.depth - 1] == T</c>、以及 <c>t = x as T</c> 之后对 <c>t</c> 判空
    /// （成功时 t 就是 x，编译器在成功分支里常继续用 x 的寄存器）；<c>y = (T)x</c> 之后 x 也是 T（castclass 不成就抛）；</item>
    /// <item>汇合处取各前驱的最小公共超类型（一个前驱没有事实就没有），所以收窄只在测试成功边支配的范围里成立；
    /// 落地点的入口并上受保护块里每一点的状态。</item>
    /// </list>
    /// 只改「经类型测试得来」的事实（<c>as</c> / castclass / 内联 IsInst / 成功边收窄，及其拷贝）所在的局部出现，
    /// 且只碰引用类型的出现：没有键 / object / Array / 类型形参这类弱类型，或者是此处类型的严格基类，
    /// 换成此处的类型；层级上两者都证明不了时信数据流（类型测试是运行时事实）。已经更精确的不动。
    /// 普通定义的类型不在这里写到出现上（这趟在流水线前段就跑，提早定型会改后面解析 load 的路线）；
    /// 形参的出现也不改（发射端按出现类型判断要不要强转，形参的声明类型由签名定）。
    /// 取地址 / 按引用传 / 被 lambda 捕获的局部不跟踪：别处可能改它。
    /// 以前按局部编号整方法改型（测试之前的使用、同号别处的值都被改），这里换成按程序点。
    /// </summary>
    internal static SemanticMethod ApplyTypeFlow(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        (long Table, long Depth)? hierarchy = null,
        Dictionary<SemanticExpression.RuntimeIntrinsic, TypeKey>? receivers = null,
        bool readsOnly = false)
    {
        if (method.Blocks.Count == 0)
        {
            return method;
        }

        if (s_traceTypeFlow)
        {
            Console.Error.WriteLine($"[typeflow] 进入 {method.Method.DeclaringType.FullName}::{method.Method.Name}（{method.Blocks.Count} 块，层级={(lookup is null ? "无" : "有")}）");
        }

        // 旧路径可能被折叠、复制、改边或重定义。禁止把上一次读出的结论作为本次分析的前提。
        if (method.Blocks.Any(b => b.Statements.Any(s => SemanticExpressionWalk.All(s)
            .Any(e => e is SemanticExpression.Local { Refinement: not null }))))
        {
            method = SemanticExpressionMap.Map(method,
                e => e is SemanticExpression.Local local ? local.WithoutRefinement() : e, descendIntoLambdas: false);
        }
        var flow = new TypeFlow(method, lookup, hierarchy, receivers, readsOnly);
        if (!flow.HasTypeTests)
        {
            return method;
        }

        if (!flow.Solve())
        {
            if (s_traceTypeFlow)
            {
                Console.Error.WriteLine($"[typeflow] {method.Method.DeclaringType.FullName}::{method.Method.Name} 不收敛（{method.Blocks.Count} 块），不改");
            }

            return method;
        }

        return flow.Rewrite();
    }

    private readonly record struct FlowVar(bool IsParameter, int Id);

    /// <summary>当前生效的 C++ catch 处理器（<c>__cxa_begin_catch</c> / <c>caught.exception()</c>）的合成变量键。</summary>
    private static readonly FlowVar s_caughtExceptionVar = new(false, -1);

    /// <summary>
    /// 形参的出现不改型（发射端按出现类型决定强转，形参的声明类型由签名定），但类型测试成功边上对形参的虚调用要按收窄的
    /// 类型定槽：<c>if (node is XmlElement) node.GetAttribute(…)</c> 的槽只在 XmlElement 上。改写时按 <c>call.indirect</c>
    /// 结点记下它的形参接收者此刻经测试的类型，派发折叠按它定槽、接收者写成 <c>(T)node</c>。
    /// </summary>
    private readonly Dictionary<SemanticExpression.RuntimeIntrinsic, TypeKey> _narrowedReceivers =
        new(ReferenceEqualityComparer.Instance);

    private TypeKey? NarrowedReceiverOf(SemanticExpression.RuntimeIntrinsic call) =>
        _narrowedReceivers.TryGetValue(call, out var narrowed) ? narrowed : null;

    /// <summary>
    /// 一个变量此刻的值：<see cref="OnlyNull"/> 只可能是 null；否则是 <see cref="Type"/> 或它的派生类型（含 null）；
    /// <see cref="Type"/> 为空且不是 <see cref="OnlyNull"/>：赋过值、类型说不清（⊤）。
    /// 状态里没有这个变量：到这里的路径上它从没被赋值（⊥，合法代码不会在这条路上读它），汇合时不起作用。
    /// 形参在入口就赋过值，入口状态里就有（<see cref="TypeFlow.EntryState"/>）。
    /// <see cref="Tested"/>：这个类型来自类型测试（as / castclass / IsInst / 成功边），不是普通定义。
    /// <see cref="Also"/>：类型测试证明的另一个类型，与 <see cref="Type"/> 互不为子类型（接口 IPointerEvent 的局部经 <c>as EventBase</c> 测试成功：
    /// 对象两者都是）。出现不按它改型（别处把它当接口用），只给成功边上以它为接收者的虚调用定槽（<see cref="NarrowedReceiver"/>）。
    /// </summary>
    private readonly record struct FlowFact(TypeKey? Type, bool OnlyNull, bool Tested, TypeKey? Also = null)
    {
        public static FlowFact Null { get; } = new(null, true, false);

        public static FlowFact Unknown { get; } = new(null, false, false);

        public static FlowFact Of(TypeKey type, bool tested = false) => new(type, false, tested);
    }

    /// <summary><c>t = x as T</c>：t 非空时 x 就是 T。</summary>
    private readonly record struct FlowAlias(FlowVar Source, TypeKey Type);

    private sealed class FlowState
    {
        public Dictionary<FlowVar, FlowFact> Facts { get; } = [];

        public Dictionary<FlowVar, FlowAlias> Aliases { get; } = [];

        /// <summary>当前持有生效的 <c>__cxa_begin_catch</c> / <c>caught.wrapper()</c> / <c>caught.exception()</c> 对象的变量。</summary>
        public HashSet<FlowVar> CaughtVars { get; } = [];

        public FlowState Clone()
        {
            var copy = new FlowState();
            foreach (var (key, value) in Facts)
            {
                copy.Facts[key] = value;
            }

            foreach (var (key, value) in Aliases)
            {
                copy.Aliases[key] = value;
            }

            foreach (var variable in CaughtVars)
            {
                copy.CaughtVars.Add(variable);
            }

            return copy;
        }

        public bool SameAs(FlowState other) =>
            Facts.Count == other.Facts.Count
            && Aliases.Count == other.Aliases.Count
            && CaughtVars.Count == other.CaughtVars.Count
            && Facts.All(entry => other.Facts.TryGetValue(entry.Key, out var fact) && fact == entry.Value)
            && Aliases.All(entry => other.Aliases.TryGetValue(entry.Key, out var alias) && alias == entry.Value)
            && CaughtVars.SetEquals(other.CaughtVars);

        /// <summary>变量被重新赋值：以它为别名一端的事实全部作废。</summary>
        public void Kill(FlowVar variable)
        {
            Facts.Remove(variable);
            Aliases.Remove(variable);
            CaughtVars.Remove(variable);
            foreach (var key in Aliases.Where(entry => entry.Value.Source == variable).Select(entry => entry.Key).ToList())
            {
                Aliases.Remove(key);
            }
        }
    }

    private sealed class TypeFlow(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        (long Table, long Depth)? hierarchy,
        Dictionary<SemanticExpression.RuntimeIntrinsic, TypeKey>? receivers,
        bool readsOnly)
    {
        private const int MaxRounds = 64;

        private readonly Dictionary<int, SemanticBlock> _blocks = method.Blocks.ToDictionary(block => block.Id);

        /// <summary>
        /// 跳转表（<c>br xN</c>）的目标在这个边模型里没有前驱：入口以外没有已知前驱的块只能经某次间接分支到达，
        /// 把以间接分支结尾的块连到它们上面（同 <see cref="DefinitionCoverage"/>）。
        /// </summary>
        private readonly List<int> _orphans = Orphans(method);

        private readonly Dictionary<int, FlowState> _entry = [];

        private readonly IReadOnlyDictionary<int, SemanticExpression> _definitions = SingleAssignments(method);

        private readonly TypeKey _context = method.Method.DeclaringType;

        private readonly HashSet<int> _pinned = PinnedLocals(method);

        private HashSet<FlowVar>? _relevant;

        private HashSet<int>? _assignedParameters;

        private int _narrowed;

        /// <summary>方法里有类型测试（as / castclass / IsInst / 成功边）：否则没有经测试的事实可写，整趟不用解。</summary>
        public bool HasTypeTests => Relevant.Count > 0;

        /// <summary>
        /// 要跟踪的变量。只有经类型测试得来的事实会写回出现，所以只跟踪能拿到这种事实的变量：类型测试 / as / castclass /
        /// 内联 IsInst 涉及的变量（种子），再沿拷贝（<c>y = x</c>、select 的两臂）双向闭包——拷贝两端的事实互相决定。
        /// 别的变量的事实只来自它自己的定义，不影响这些变量，不进状态：几千次调用的大方法里每块克隆全部局部的状态，
        /// 解一次就是块数 × 局部数。
        /// </summary>
        private HashSet<FlowVar> Relevant => _relevant ??= RelevantVariables();

        private HashSet<FlowVar> RelevantVariables()
        {
            var seeds = new HashSet<FlowVar>();
            var copies = new Dictionary<FlowVar, List<FlowVar>>();
            void Link(FlowVar left, FlowVar right)
            {
                if (left == right)
                {
                    return;
                }

                if (!copies.TryGetValue(left, out var fromLeft))
                {
                    copies[left] = fromLeft = [];
                }

                if (!copies.TryGetValue(right, out var fromRight))
                {
                    copies[right] = fromRight = [];
                }

                fromLeft.Add(right);
                fromRight.Add(left);
            }

            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: var target, Value: var value } when VarOf(target) is { } assigned:
                        switch (value)
                        {
                            case SemanticExpression.Unary { Operator: "as" or "cast" } unary when TryAsTypeOperand(unary, out var source, out _):
                                seeds.Add(assigned);
                                if (VarOf(source) is { } operand)
                                {
                                    seeds.Add(operand);
                                }

                                break;
                            case var _ when TryTypeTest(value, out var boolSource, out _, out _, _definitions):
                                if (VarOf(boolSource) is { } boolOperand)
                                {
                                    seeds.Add(boolOperand);
                                }

                                break;
                            case SemanticExpression.Local or SemanticExpression.Parameter when VarOf(value) is { } copied:
                                Link(assigned, copied);
                                break;
                            case SemanticExpression.RuntimeIntrinsic when Structuring.StructuredCxxPersonality.IsBeginCatch(value)
                                || Structuring.StructuredCxxPersonality.IsCaughtWrapper(value)
                                || Structuring.StructuredCxxPersonality.IsCaughtException(value):
                                Link(assigned, s_caughtExceptionVar);
                                break;
                            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var test, var whenTrue, var whenFalse] }:
                                if (hierarchy is { } layout && IsZero(whenFalse) && TryHierarchyTest(test, _definitions, layout, out _, out _))
                                {
                                    seeds.Add(assigned);
                                }

                                if (VarOf(whenTrue) is { } trueArm)
                                {
                                    Link(assigned, trueArm);
                                }

                                if (VarOf(whenFalse) is { } falseArm)
                                {
                                    Link(assigned, falseArm);
                                }

                                break;
                        }

                        break;
                    case SemanticStatement.ConditionalBranch conditional:
                        if ((TryTypeTest(conditional.Condition, out var tested, out _, out _, _definitions)
                                || hierarchy is { } branchLayout
                                    && TryHierarchyBranch(conditional.Condition, _definitions, branchLayout, out tested, out _, out _)
                                || TryExactTypeBranch(conditional.Condition, out tested, out _, out _))
                            && VarOf(tested) is { } testedVar)
                        {
                            seeds.Add(testedVar);
                        }

                        break;
                }
            }

            var relevant = new HashSet<FlowVar>();
            var pending = new Stack<FlowVar>(seeds);
            while (pending.TryPop(out var variable))
            {
                if (relevant.Add(variable) && copies.TryGetValue(variable, out var linked))
                {
                    foreach (var next in linked)
                    {
                        pending.Push(next);
                    }
                }
            }

            return relevant;
        }

        public bool Solve()
        {
            _entry[method.EntryBlockId] = EntryState();
            var work = new Queue<int>();
            var queued = new HashSet<int>();
            work.Enqueue(method.EntryBlockId);
            queued.Add(method.EntryBlockId);
            var visits = 0;
            var limit = MaxRounds * Math.Max(1, _blocks.Count);
            while (work.Count > 0)
            {
                if (++visits > limit)
                {
                    return false;
                }

                var id = work.Dequeue();
                queued.Remove(id);
                if (!_blocks.TryGetValue(id, out var block) || !_entry.TryGetValue(id, out var entry))
                {
                    continue;
                }

                var state = entry.Clone();
                var handlers = !block.ExceptionSuccessors.IsDefaultOrEmpty;
                var exceptional = handlers ? entry.Clone() : null;
                foreach (var statement in block.Statements)
                {
                    Transfer(statement, state);
                    if (exceptional is not null)
                    {
                        JoinInto(exceptional, state);
                    }
                }

                foreach (var (target, edge) in Successors(block, state))
                {
                    if (Merge(target, edge) && queued.Add(target))
                    {
                        work.Enqueue(target);
                    }
                }

                foreach (var handler in handlers ? block.ExceptionSuccessors : [])
                {
                    if (Merge(handler, exceptional!) && queued.Add(handler))
                    {
                        work.Enqueue(handler);
                    }
                }
            }

            return true;
        }

        /// <summary>
        /// 入口状态：形参在入口就有值（调用方给的），是声明类型（弱类型就是 ⊤），不是「从没赋过值」的 ⊥。
        /// 以前入口是空状态，汇合时只在一路上测试过的形参把那一路的类型照抄过去：TryConvertInternal 里 initialValue
        /// 一路上 is DateTime、一路上 is Guid、第三路什么都没测，汇合成 ValueType，之后 <c>initialValue as string</c>
        /// 选出来的局部被定成 ValueType（<c>ValueType input = (ValueType)(object)(initialValue as string)</c>）。
        /// </summary>
        private FlowState EntryState()
        {
            var state = new FlowState();
            foreach (var variable in Relevant.Where(variable => variable.IsParameter))
            {
                state.Facts[variable] = method.Parameters.FirstOrDefault(parameter => parameter.Index == variable.Id) is { } declared
                    && ReferenceFact(declared.Type) is { } fact
                        ? fact
                        : FlowFact.Unknown;
            }

            return state;
        }

        public SemanticMethod Rewrite()
        {
            if (s_traceTypeFlow)
            {
                var facts = _entry.Values.SelectMany(state => state.Facts.Values).ToList();
                Console.Error.WriteLine(
                    $"[typeflow] 解出 {method.Method.Name}：{_entry.Count}/{_blocks.Count} 块有入口状态，入口事实 {facts.Count} 条（经测试 {facts.Count(fact => fact.Tested)}），间接分支目标 {_orphans.Count}");
            }

            var blocks = new Dictionary<int, SemanticBlock>();
            foreach (var block in method.Blocks)
            {
                if (!_entry.TryGetValue(block.Id, out var entry))
                {
                    continue;
                }

                var state = entry.Clone();
                var statements = block.Statements.ToBuilder();
                var changed = false;
                for (var index = 0; index < statements.Count; index++)
                {
                    var statement = statements[index];
                    var rewritten = RewriteUses(statement, state);
                    Transfer(statement, state);
                    if (!ReferenceEquals(rewritten, statement))
                    {
                        statements[index] = rewritten;
                        changed = true;
                    }
                }

                if (changed)
                {
                    blocks[block.Id] = block with { Statements = statements.ToImmutable() };
                }
            }

            if (s_traceTypeFlow && _narrowed > 0)
            {
                Console.Error.WriteLine($"[typeflow] {method.Method.DeclaringType.FullName}::{method.Method.Name} 改型 {_narrowed} 处");
            }

            return blocks.Count == 0
                ? method
                : ReplaceMethodBlocks(method, method.Blocks.Select(block => blocks.GetValueOrDefault(block.Id, block)));
        }

        private static SemanticMethod ReplaceMethodBlocks(SemanticMethod method, IEnumerable<SemanticBlock> updatedBlocks)
        {
            var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
            {
                EntryBlockId = method.EntryBlockId
            };
            foreach (var block in updatedBlocks)
            {
                result.AddBlock(block);
            }

            result.CopyMetadataFrom(method, copyDiagnostics: true);
            return result;
        }

        private bool Merge(int target, FlowState incoming)
        {
            if (!_entry.TryGetValue(target, out var existing))
            {
                _entry[target] = incoming.Clone();
                return true;
            }

            var joined = Join(existing, incoming);
            if (joined.SameAs(existing))
            {
                return false;
            }

            _entry[target] = joined;
            return true;
        }

        /// <summary>
        /// 汇合：两边都有事实的变量取最小公共超类型（求不出就是 ⊤）；只有一边有的照抄（另一边上它没被赋过值）。
        /// 别名在两边相同、或另一边上那个变量没被赋过值时才留。
        /// </summary>
        private FlowState Join(FlowState left, FlowState right)
        {
            var result = new FlowState();
            foreach (var (variable, fact) in left.Facts)
            {
                result.Facts[variable] = right.Facts.TryGetValue(variable, out var other)
                    ? JoinFacts(fact, other) ?? FlowFact.Unknown
                    : fact;
            }

            foreach (var (variable, fact) in right.Facts)
            {
                result.Facts.TryAdd(variable, fact);
            }

            foreach (var (variable, alias) in left.Aliases)
            {
                if (right.Aliases.TryGetValue(variable, out var other) ? other == alias : !right.Facts.ContainsKey(variable))
                {
                    result.Aliases[variable] = alias;
                }
            }

            foreach (var (variable, alias) in right.Aliases)
            {
                if (!left.Facts.ContainsKey(variable))
                {
                    result.Aliases.TryAdd(variable, alias);
                }
            }

            foreach (var variable in left.CaughtVars)
            {
                if (right.CaughtVars.Contains(variable) || !right.Facts.ContainsKey(variable))
                {
                    result.CaughtVars.Add(variable);
                }
            }

            foreach (var variable in right.CaughtVars)
            {
                if (!left.Facts.ContainsKey(variable))
                {
                    result.CaughtVars.Add(variable);
                }
            }

            return result;
        }

        /// <summary>异常边：受保护块里任一点都可能抛，落地点看到的是这些状态的并。</summary>
        private void JoinInto(FlowState accumulated, FlowState current)
        {
            var joined = Join(accumulated, current);
            accumulated.Facts.Clear();
            accumulated.Aliases.Clear();
            accumulated.CaughtVars.Clear();
            foreach (var (variable, fact) in joined.Facts)
            {
                accumulated.Facts[variable] = fact;
            }

            foreach (var (variable, alias) in joined.Aliases)
            {
                accumulated.Aliases[variable] = alias;
            }

            foreach (var variable in joined.CaughtVars)
            {
                accumulated.CaughtVars.Add(variable);
            }
        }

        private FlowFact? JoinFacts(FlowFact left, FlowFact right)
        {
            if (left.OnlyNull)
            {
                return right;
            }

            if (right.OnlyNull)
            {
                return left;
            }

            // 另一个测试过的类型只在各路都证明了同一个时留下。
            TypeKey? also = left.Also is { } leftAlso && leftAlso.Equals(right.Also) ? leftAlso : null;
            return JoinPrimary(left, right) is { } joined ? joined with { Also = also } : null;
        }

        private FlowFact? JoinPrimary(FlowFact left, FlowFact right)
        {
            if (left.Type is not { } a || right.Type is not { } b)
            {
                return FlowFact.Unknown;
            }

            var tested = left.Tested && right.Tested;
            if (a.Equals(b) || lookup?.IsAssignableTo(a, b, _context) is true)
            {
                return FlowFact.Of(b, tested);
            }

            if (lookup?.IsAssignableTo(b, a, _context) is true)
            {
                return FlowFact.Of(a, tested);
            }

            return lookup?.CommonSupertype([a, b], _context) is { } common ? FlowFact.Of(common, tested) : null;
        }

        /// <summary>类型测试成功：值同时是原来的类型与 T；T 更派生（或层级证明不了谁更派生）时取 T。</summary>
        private FlowFact Narrow(FlowFact? current, TypeKey tested)
        {
            if (current is not { OnlyNull: false, Type: { } known })
            {
                return FlowFact.Of(tested, tested: true);
            }

            if (Prefer(tested, known))
            {
                return FlowFact.Of(tested, tested: true);
            }

            // 原来的类型已经比测试的更派生（或就是它）：测试没带来新东西。否则两者互不为子类型：记下测试的类型，只给虚调用定槽用。
            return lookup?.IsAssignableTo(known, tested, _context) is true || TypeKey.SameDefinition(known, tested)
                ? current.Value
                : current.Value with { Also = tested };
        }

        /// <summary>
        /// <paramref name="candidate"/> 是否比 <paramref name="current"/> 更好：current 是弱类型、candidate 是它的派生，
        /// 或层级两头都证明不了（数据流事实比没有根据的静态标注可靠）。current 本身就是 candidate 的派生时不换。
        /// </summary>
        private bool Prefer(TypeKey candidate, TypeKey current)
        {
            if (TypeKey.SameDefinition(candidate, current) && (candidate.Arguments.Length <= current.Arguments.Length))
            {
                return false;
            }

            if (IsWeakKey(current))
            {
                return true;
            }

            var down = lookup?.IsAssignableTo(candidate, current, _context);
            if (down is true)
            {
                return true;
            }

            return down is null && lookup?.IsAssignableTo(current, candidate, _context) is null;
        }

        private void Transfer(SemanticStatement statement, FlowState state)
        {
            // 进入新的 C++ catch 处理器（__cxa_begin_catch）：作废外层捕获异常类型事实，避免内层 untyped catch 误承接外层类型。
            if (statement is SemanticStatement.Expression { Value: var exprValue }
                && Structuring.StructuredCxxPersonality.IsBeginCatch(exprValue))
            {
                state.Kill(s_caughtExceptionVar);
                state.CaughtVars.Clear();
                return;
            }

            if (statement is not SemanticStatement.Assign { Target: var target, Value: var value }
                || VarOf(target) is not { } assigned)
            {
                return;
            }

            var isBeginCatch = Structuring.StructuredCxxPersonality.IsBeginCatch(value);
            var isCaughtSource = isBeginCatch
                || Structuring.StructuredCxxPersonality.IsCaughtWrapper(value)
                || Structuring.StructuredCxxPersonality.IsCaughtException(value);
            if (isBeginCatch)
            {
                state.Kill(s_caughtExceptionVar);
                state.CaughtVars.Clear();
                if (Tracked(s_caughtExceptionVar))
                {
                    state.Facts[s_caughtExceptionVar] = FlowFact.Unknown;
                }
            }

            if (!Tracked(assigned))
            {
                return;
            }

            var fact = FactOf(value, state);
            if (s_traceTypeFlowLocal is { } watched && !assigned.IsParameter && assigned.Id == watched)
            {
                Console.Error.WriteLine(
                    $"[typeflow-local] 定义 #{watched} = {SemanticDump.Expression(value)} :{SemanticDump.Type(value.Type)} → "
                    + (fact is { } made ? $"{made.Type?.Name ?? "null"} tested={made.Tested}" : "无"));
            }

            var copiesCaught = isCaughtSource
                || (VarOf(value) is { } copiedVar && state.CaughtVars.Contains(copiedVar));

            var alias = value is SemanticExpression.Unary { Operator: "as" } asExpression
                && TryAsTypeOperand(asExpression, out var source, out var asType)
                && VarOf(source) is { } sourceVar
                && sourceVar != assigned
                && Tracked(sourceVar)
                    ? new FlowAlias(sourceVar, asType)
                    : (FlowAlias?)null;
            // castclass 成功（没抛）：操作数也是 T。
            var castOperand = value is SemanticExpression.Unary { Operator: "cast" } castExpression
                && TryAsTypeOperand(castExpression, out var castSource, out var castType)
                && VarOf(castSource) is { } castVar
                    ? (castVar, castType)
                    : ((FlowVar, TypeKey)?)null;

            state.Kill(assigned);
            state.Facts[assigned] = fact ?? FlowFact.Unknown;
            if (copiesCaught)
            {
                state.CaughtVars.Add(assigned);
            }

            if (alias is { } kept)
            {
                state.Aliases[assigned] = kept;
            }

            if (castOperand is var (operand, type) && operand != assigned && Tracked(operand))
            {
                state.Facts[operand] = Narrow(state.Facts.TryGetValue(operand, out var before) ? before : null, type);
                if (state.CaughtVars.Contains(operand) && Tracked(s_caughtExceptionVar))
                {
                    state.Facts[s_caughtExceptionVar] = Narrow(
                        state.Facts.TryGetValue(s_caughtExceptionVar, out var beforeCaught) ? beforeCaught : null,
                        type);
                }
            }
        }

        private IEnumerable<(int Target, FlowState State)> Successors(SemanticBlock block, FlowState state)
        {
            switch (block.Statements.LastOrDefault())
            {
                case SemanticStatement.Branch branch:
                    yield return (branch.TargetBlock, state);
                    break;
                case SemanticStatement.IndirectBranch:
                    foreach (var orphan in _orphans)
                    {
                        yield return (orphan, state);
                    }

                    break;
                case SemanticStatement.ConditionalBranch conditional:
                    if (conditional.TrueBlock == conditional.FalseBlock)
                    {
                        yield return (conditional.TrueBlock, state);
                        break;
                    }

                    var onTrue = state.Clone();
                    var onFalse = state.Clone();
                    foreach (var (variable, type, whenTrue) in Tests(conditional.Condition, state))
                    {
                        var side = whenTrue ? onTrue : onFalse;
                        side.Facts[variable] = Narrow(side.Facts.TryGetValue(variable, out var before) ? before : null, type);
                        if (side.CaughtVars.Contains(variable) && Tracked(s_caughtExceptionVar))
                        {
                            side.Facts[s_caughtExceptionVar] = Narrow(
                                side.Facts.TryGetValue(s_caughtExceptionVar, out var beforeCaught) ? beforeCaught : null,
                                type);
                        }
                    }

                    yield return (conditional.TrueBlock, onTrue);
                    yield return (conditional.FalseBlock, onFalse);
                    break;
            }
        }

        /// <summary>分支条件里的类型测试：(变量, 类型, 条件为真时成立)。</summary>
        private IEnumerable<(FlowVar Variable, TypeKey Type, bool WhenTrue)> Tests(SemanticExpression condition, FlowState state)
        {
            if (TryTypeTest(condition, out var operand, out var tested, out var successWhenTrue, _definitions)
                || hierarchy is { } layout
                    && TryHierarchyBranch(condition, _definitions, layout, out operand, out tested, out successWhenTrue)
                || TryExactTypeBranch(condition, out operand, out tested, out successWhenTrue))
            {
                if (VarOf(operand) is { } variable && Tracked(variable))
                {
                    yield return (variable, tested, successWhenTrue);
                }

                yield break;
            }

            // t = x as T; if (t != null)：成功边上 x 也是 T。
            var inverted = false;
            var current = condition;
            while (current is SemanticExpression.Unary { Operator: "!" } negated)
            {
                inverted = !inverted;
                current = negated.Operand;
            }

            if (current is SemanticExpression.Binary { Operator: "==" or "!=" } compare
                && (IsZero(compare.Left) || IsZero(compare.Right))
                && VarOf(IsZero(compare.Left) ? compare.Right : compare.Left) is { } checkedVar
                && state.Aliases.TryGetValue(checkedVar, out var alias))
            {
                var nonNullWhenTrue = (compare.Operator == "!=") != inverted;
                yield return (alias.Source, alias.Type, nonNullWhenTrue);
            }
        }

        /// <summary>
        /// 精确类型测试：<c>x.GetType() == typeof(X)</c>（<see cref="RuntimeHelperCallFolding.FoldExactTypeTests"/> 之后的写法）或它的原形
        /// <c>x-&gt;klass == X</c>（对象头：无位移、指针宽的读，x 是引用类型的对象）。klass 与运行时类型一一对应：成立时 x 非空、
        /// 运行时类型正是 X，所以 x 是 X；不成立时 x 仍可以是 X 的派生，什么也不知道。
        /// 只认 IsInst / as 时 <c>if (args.GetType() != typeof(PopupSwimRewardArgs)) return;</c> 之后对 <c>args</c>（共享体里声明成 T）
        /// 的字段读按 T 解不出布局，留成 <c>load.unknown(args, 32)</c>。
        /// klass 经局部读出来（<c>k = x-&gt;klass; if (k != X)</c>）时，比较处的 x 要与读的时候是同一个值：只写一次、没被取址的局部，或从没被写的形参。
        /// </summary>
        private bool TryExactTypeBranch(
            SemanticExpression condition,
            out SemanticExpression operand,
            out TypeKey type,
            out bool successWhenTrue)
        {
            operand = condition;
            type = default;
            successWhenTrue = false;
            var inverted = false;
            var current = condition;
            while (current is SemanticExpression.Unary { Operator: "!" } negated)
            {
                inverted = !inverted;
                current = negated.Operand;
            }

            SemanticExpression left;
            SemanticExpression right;
            bool equalOperator;
            if (current is SemanticExpression.Binary { Operator: "==" or "!=" } compare)
            {
                left = compare.Left;
                right = compare.Right;
                equalOperator = compare.Operator == "==";
            }
            else if (current is SemanticExpression.Call
                {
                    Method: { DeclaringType: { Namespace: "System", Name: "Type", Arguments.Length: 0 }, Name: "op_Equality" or "op_Inequality" } eqMethod,
                    Receiver: null,
                    Arguments: [var eqLeft, var eqRight]
                })
            {
                left = eqLeft;
                right = eqRight;
                equalOperator = eqMethod.Name == "op_Equality";
            }
            else
            {
                return false;
            }

            foreach (var (header, literal) in new[] { (left, right), (right, left) })
            {
                // 被测类型要确知是引用类型：x 是装箱的值类型时，「x 是 D」说的是箱子里装着 D，对象的布局（头 + 载荷）不是 D 的布局。
                // 按 D 收窄基址会把读对象头的 `load(x)` 重新解释成 D 的首字段（jigsaw Newtonsoft TryConvertInternal：
                // `klass(initialValue)` 成了 `((Guid)initialValue)._a`）。
                if (ExactTypeOwner(header) is { } owner
                    && ExactTypeLiteral(literal) is { } literalType
                    && lookup?.IsValueType(literalType, _context) == false)
                {
                    operand = owner;
                    type = literalType;
                    successWhenTrue = equalOperator != inverted;
                    return true;
                }
            }

            return false;
        }

        /// <summary>比较的一边是谁的运行时类型：<c>x.GetType()</c> 或 x 的对象头（见 <see cref="TryExactTypeBranch"/>）；都不是为 null。</summary>
        private SemanticExpression? ExactTypeOwner(SemanticExpression expression)
        {
            expression = PeelPointerConversions(expression);
            var throughLocal = false;
            if (expression is SemanticExpression.Local local && _definitions.TryGetValue(local.Id, out var definition))
            {
                expression = PeelPointerConversions(definition);
                throughLocal = true;
            }

            if (expression is SemanticExpression.Call
                {
                    Method: { Name: "GetType", DeclaringType: { Namespace: "System", Name: "Object", Arguments.Length: 0 } },
                    Receiver: { } receiver,
                    Arguments.Length: 0
                })
            {
                return !throughLocal || UnchangedSinceRead(receiver) ? receiver : null;
            }

            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", AccessWidth: 0 or 8 } header)
            {
                return null;
            }

            var owner = header.Arguments switch
            {
                [var only] => only,
                [var based, var displacement] when SemanticConstants.TryInt64(displacement, out var offset) && offset == 0 => based,
                _ => null
            };
            return owner is { Type: TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key } }
                && lookup?.IsValueType(key, _context) is not true
                && (!throughLocal || UnchangedSinceRead(owner))
                    ? owner
                    : null;
        }

        /// <summary>比较的另一边是哪个类型的 klass / Type：<c>metadata.type:X</c>、<c>typeof:X</c> 或 <c>Type.GetTypeFromHandle(typeof:X)</c>。</summary>
        private TypeKey? ExactTypeLiteral(SemanticExpression expression)
        {
            expression = PeelPointerConversions(expression);
            if (expression is SemanticExpression.Local local && _definitions.TryGetValue(local.Id, out var definition))
            {
                expression = PeelPointerConversions(definition);
            }

            if (expression is SemanticExpression.Call { Method: { Name: "GetTypeFromHandle" }, Arguments: [var handle] })
            {
                expression = PeelPointerConversions(handle);
                if (expression is SemanticExpression.Local handleLocal && _definitions.TryGetValue(handleLocal.Id, out var handleDef))
                {
                    expression = PeelPointerConversions(handleDef);
                }
            }

            if (expression is not SemanticExpression.RuntimeIntrinsic { Name: var name } usage
                || (!name.StartsWith("metadata.type:", StringComparison.Ordinal) && !name.StartsWith("typeof:", StringComparison.Ordinal)))
            {
                return null;
            }

            if (usage.Type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } key }
                && !(key.Namespace == "System" && key.Name == "Type" && key.Arguments.Length == 0))
            {
                return key;
            }

            return Metadata.FactDbVirtualDispatchResolver.TryParseTypeUsageName(name, out var assembly, out var fullName)
                ? Metadata.FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName)
                : null;
        }

        /// <summary>比较两边常被包上 <c>(object)</c> / 宽度转换：指针比较与它们无关。</summary>
        private static SemanticExpression PeelPointerConversions(SemanticExpression expression)
        {
            while (expression is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" } unary)
            {
                expression = unary.Operand;
            }

            return expression;
        }

        /// <summary>读对象头时的 x 与比较处的 x 是同一个值：只写一次、没被取址的局部，或方法里从没被写过的形参。</summary>
        private bool UnchangedSinceRead(SemanticExpression owner) => owner switch
        {
            SemanticExpression.Local local => _definitions.ContainsKey(local.Id) && !_pinned.Contains(local.Id),
            SemanticExpression.Parameter parameter => !AssignedParameters.Contains(parameter.Index),
            _ => false
        };

        private HashSet<int> AssignedParameters => _assignedParameters ??= method.Blocks
            .SelectMany(block => block.Statements)
            .Select(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter parameter } ? parameter.Index : -1)
            .Where(index => index >= 0)
            .ToHashSet();

        private FlowFact? FactOf(SemanticExpression value, FlowState state)
        {
            switch (value)
            {
                case SemanticExpression.Local or SemanticExpression.Parameter when VarOf(value) is { } source
                    && state.Facts.TryGetValue(source, out var copied):
                    return copied;
                case SemanticExpression.Parameter parameter:
                    return ReferenceFact(parameter.Type);
                case SemanticExpression.Constant { Value: null }:
                    return FlowFact.Null;
                case SemanticExpression.Constant constant when IsZero(constant):
                    return FlowFact.Null;
                case SemanticExpression.Unary { Operator: "as" or "cast" } unary
                    when TryAsTypeOperand(unary, out _, out var asType):
                    return FlowFact.Of(asType, tested: true);
                case SemanticExpression.NewObject created:
                    return lookup?.IsValueType(created.ObjectType, _context) is true ? null : FlowFact.Of(created.ObjectType);
                case SemanticExpression.Call or SemanticExpression.Field or SemanticExpression.ArrayElement
                    or SemanticExpression.NewArray or SemanticExpression.Constant:
                    return ReferenceFact(value.Type);
                case SemanticExpression.RuntimeIntrinsic when Structuring.StructuredCxxPersonality.IsCaughtException(value):
                    if (state.Facts.TryGetValue(s_caughtExceptionVar, out var caughtFact)
                        && caughtFact is { OnlyNull: false, Tested: true, Type: { } })
                    {
                        return caughtFact;
                    }

                    return ReferenceFact(value.Type);
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var test, var whenTrue, var whenFalse] }:
                    // 内联 IsInstClass 的 select 形：select(klass(x) 是 T 的后代, x, null) 就是 x as T。
                    if (hierarchy is { } layout
                        && IsZero(whenFalse)
                        && TryHierarchyTest(test, _definitions, layout, out var instance, out var instanceType)
                        && SameReceiver(whenTrue, instance, _definitions))
                    {
                        return FlowFact.Of(instanceType, tested: true);
                    }

                    return FactOf(whenTrue, state) is { } left && FactOf(whenFalse, state) is { } right
                        ? JoinFacts(left, right)
                        : null;
                default:
                    return null;
            }
        }

        /// <summary>出现上的硬引用类型（不是值类型、不是 object 这种弱类型）。</summary>
        private FlowFact? ReferenceFact(TypeConstraint type) =>
            type is TypeConstraint.ManagedReference { Type: { } key }
            && !IsWeakKey(key)
            && lookup?.IsValueType(key, _context) is not true
                ? FlowFact.Of(key)
                : null;

        private SemanticStatement RewriteUses(SemanticStatement statement, FlowState state)
        {
            SemanticExpression RecordReceiver(SemanticExpression.RuntimeIntrinsic call, TypeKey type)
            {
                if (receivers is null) return call;
                // 一个表达式节点可能被不同程序点复用。只给当前出现附上证明。
                var occurrence = call with { };
                receivers.Add(occurrence, type);
                return occurrence;
            }

            SemanticExpression Retype(SemanticExpression expression)
            {
                if (readsOnly && expression is not SemanticExpression.Local) return expression;
                if (s_traceTypeFlowLocal is { } watched && expression is SemanticExpression.Local { Id: var seen } watchedLocal && seen == watched)
                {
                    Console.Error.WriteLine(
                        $"[typeflow-local] #{seen}:{SemanticDump.Type(watchedLocal.Type)} 钉住={_pinned.Contains(seen)} 事实="
                        + (state.Facts.TryGetValue(new FlowVar(false, seen), out var current) ? $"{current.Type?.Name ?? "null"} tested={current.Tested}" : "无"));
                }

                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "call.indirect", Arguments: [SemanticExpression.Parameter receiver, ..] } call
                    && state.Facts.TryGetValue(new FlowVar(true, receiver.Index), out var receiverFact)
                    && receiverFact is { OnlyNull: false, Tested: true, Type: { } receiverType }
                    && Retypable(receiver.Type, receiverType))
                {
                    return RecordReceiver(call, receiverType);
                }

                // 接收者（形参或局部）此刻还经测试证明是另一个类型（与静态类型互不为子类型）：虚调用按它定槽。
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "call.indirect", Arguments: [var tested, ..] } alsoCall
                    && VarOf(tested) is { } testedVariable
                    && state.Facts.TryGetValue(testedVariable, out var testedFact)
                    && testedFact is { OnlyNull: false, Also: { } also })
                {
                    return RecordReceiver(alsoCall, also);
                }

                // 以形参或局部为基址的原始访存：类型测试证明此刻它是更窄的 D 时，基址显式写成 `(D)base`，
                // 避免仅按 `.Type`（忽略 `.Refinement`）查表的下游访存趟退回抽象基类或误猜兄弟派生类。
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var loadBase, ..] } load
                    && NarrowedMemoryBase(loadBase, state) is { } narrowedBase)
                {
                    return load with { Arguments = load.Arguments.SetItem(0, narrowedBase) };
                }

                if (!readsOnly
                    && expression is SemanticExpression.Field fieldExpr
                    && TryReprojectIncompatibleSiblingField(fieldExpr, state) is { } reprojected)
                {
                    return reprojected;
                }

                if (expression is SemanticExpression.RuntimeIntrinsic caughtExpr
                    && Structuring.StructuredCxxPersonality.IsCaughtException(caughtExpr)
                    && state.Facts.TryGetValue(s_caughtExceptionVar, out var activeCaughtFact)
                    && activeCaughtFact is { OnlyNull: false, Tested: true, Type: { } activeCaughtType }
                    && Retypable(caughtExpr.Type, activeCaughtType))
                {
                    _narrowed++;
                    return caughtExpr with { Type = new TypeConstraint.ManagedReference(activeCaughtType, caughtExpr.Evidence) };
                }

                if (expression is not SemanticExpression.Local local
                    || !state.Facts.TryGetValue(new FlowVar(false, local.Id), out var fact)
                    || fact is not { OnlyNull: false, Tested: true, Type: { } type }
                    || !Retypable(local.Type, type))
                {
                    return expression;
                }

                _narrowed++;
                return local.AtRead(new TypeConstraint.ManagedReference(type, local.Evidence));
            }

            if (readsOnly) return SemanticExpressionRewrite.StatementReads(statement, Retype);

            if (statement is SemanticStatement.Assign { Target: var target } assign && VarOf(target) is { } assigned)
            {
                var value = SemanticExpressionRewrite.Expression(assign.Value, Retype);
                // 分支事实可收窄该路径上的读取。多定义局部的声明类型由所有来源共同决定。
                if (target is SemanticExpression.Local local
                    && _definitions.ContainsKey(local.Id)
                    && Tracked(assigned)
                    && FactOf(assign.Value, state) is { OnlyNull: false, Tested: true, Type: { } type }
                    && Retypable(local.Type, type))
                {
                    _narrowed++;
                    target = local with { Type = new TypeConstraint.ManagedReference(type, local.Evidence) };
                }

                return ReferenceEquals(value, assign.Value) && ReferenceEquals(target, assign.Target)
                    ? statement
                    : assign with { Target = target, Value = value };
            }

            // 以形参或局部为基址的写：同上，基址写成 `(D)base`。
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: [_, var storeBase, ..] } store
                && NarrowedMemoryBase(storeBase, state) is { } narrowedStoreBase)
            {
                statement = store with { Arguments = store.Arguments.SetItem(1, narrowedStoreBase) };
            }

            return SemanticExpressionRewrite.Statement(statement, Retype);
        }

        /// <summary>形参或局部此刻经类型测试证明是比声明更窄（或纠正误猜兄弟类）的引用类型 D：<c>(D)base</c>；否则 null。</summary>
        private SemanticExpression? NarrowedMemoryBase(SemanticExpression baseExpr, FlowState state)
        {
            var peeled = baseExpr;
            TypeKey? incompatibleCast = null;
            if (peeled is SemanticExpression.Unary { Operator: "cast", Type: TypeConstraint.ManagedReference { Type: { } castTarget }, Operand: var inner })
            {
                incompatibleCast = castTarget;
                peeled = inner;
            }

            if (VarOf(peeled) is not { } flowVar
                || !state.Facts.TryGetValue(flowVar, out var fact)
                || fact is not { OnlyNull: false, Tested: true, Type: { } narrowed })
            {
                return null;
            }

            if (incompatibleCast is { } castKey)
            {
                if (!AreDisjointSiblingClasses(narrowed, castKey))
                {
                    return null;
                }
            }
            else if (!Retypable(peeled.Type, narrowed))
            {
                return null;
            }

            _narrowed++;
            return new SemanticExpression.Unary(
                "cast",
                peeled is SemanticExpression.Local loc ? loc.WithoutRefinement() : peeled,
                new TypeConstraint.ManagedReference(narrowed, baseExpr.Evidence),
                baseExpr.Evidence);
        }

        private SemanticExpression? TryReprojectIncompatibleSiblingField(SemanticExpression.Field fieldExpr, FlowState state)
        {
            if (lookup is null || fieldExpr.IsStatic || fieldExpr.Receiver is null)
            {
                return null;
            }

            // Bottom-up fold: `new V(a0, a1, ...).fi` -> `ai` when inner aggregate field was just reprojected.
            if (fieldExpr.Receiver is SemanticExpression.NewObject { ObjectType: var ctorType, Arguments: var ctorArgs }
                && TypeKey.SameDefinition(ctorType, fieldExpr.Key.DeclaringType)
                && lookup.ValueTypeInstanceFields(ctorType, _context) is { IsDefaultOrEmpty: false } ctorFields
                && ctorFields.Length == ctorArgs.Length)
            {
                for (var i = 0; i < ctorFields.Length; i++)
                {
                    if (string.Equals(ctorFields[i].Key.Name, fieldExpr.Key.Name, StringComparison.Ordinal))
                    {
                        return ctorArgs[i];
                    }
                }
            }

            var recv = fieldExpr.Receiver;
            if (recv is SemanticExpression.Unary { Operator: "cast", Operand: var unwrapped })
            {
                recv = unwrapped;
            }

            if (VarOf(recv) is not { } flowVar
                || !state.Facts.TryGetValue(flowVar, out var fact)
                || fact is not { OnlyNull: false, Tested: true, Type: { } narrowed })
            {
                return null;
            }

            var declaring = fieldExpr.Key.DeclaringType;
            if (!AreDisjointSiblingClasses(narrowed, declaring)
                || lookup.InstanceFieldOffset(fieldExpr.Key) is not { } baseOffset)
            {
                return null;
            }

            var castRecv = new SemanticExpression.Unary(
                "cast",
                recv is SemanticExpression.Local loc ? loc.WithoutRefinement() : recv,
                new TypeConstraint.ManagedReference(narrowed, fieldExpr.Evidence),
                fieldExpr.Evidence);

            if (ResolveLeafFieldAtOffset(castRecv, narrowed, baseOffset, fieldExpr.Type, fieldExpr.Evidence) is { } directMatch)
            {
                _narrowed++;
                return directMatch;
            }

            if (fieldExpr.Type is TypeConstraint.ManagedValue { Type: var aggType }
                && lookup.ValueTypeInstanceFields(aggType, _context) is { IsDefaultOrEmpty: false } subFields)
            {
                var args = ImmutableArray.CreateBuilder<SemanticExpression>(subFields.Length);
                var paramTypes = ImmutableArray.CreateBuilder<TypeConstraint>(subFields.Length);
                foreach (var sf in subFields)
                {
                    if (ResolveLeafFieldAtOffset(castRecv, narrowed, baseOffset + sf.Offset, sf.Type, fieldExpr.Evidence) is not { } resolvedPart)
                    {
                        return null;
                    }

                    args.Add(resolvedPart);
                    paramTypes.Add(sf.Type);
                }

                _narrowed++;
                return new SemanticExpression.NewObject(
                    aggType,
                    args.MoveToImmutable(),
                    fieldExpr.Type,
                    fieldExpr.Evidence,
                    paramTypes.MoveToImmutable());
            }

            return null;
        }

        private bool AreDisjointSiblingClasses(TypeKey a, TypeKey b)
        {
            if (lookup is null
                || TypeKey.SameDefinition(a, b)
                || lookup.IsInterface(a, _context) == true
                || lookup.IsInterface(b, _context) == true
                || lookup.IsValueType(a, _context) == true
                || lookup.IsValueType(b, _context) == true
                || lookup.IsAssignableTo(a, b, _context) == true
                || lookup.IsAssignableTo(b, a, _context) == true)
            {
                return false;
            }

            if (lookup.IsAssignableTo(a, b, _context) == false
                && lookup.IsAssignableTo(b, a, _context) == false)
            {
                return true;
            }

            // Single-assembly FactDb may lack external base definitions (e.g., ScriptableObject),
            // causing IsAssignableTo to return null at the external ancestor boundary even though
            // intra-assembly single-inheritance parent links are complete.
            return !string.IsNullOrEmpty(a.Assembly)
                && string.Equals(a.Assembly, b.Assembly, StringComparison.Ordinal);
        }

        private SemanticExpression? ResolveLeafFieldAtOffset(
            SemanticExpression receiver,
            TypeKey ownerType,
            long byteOffset,
            TypeConstraint expectedType,
            Evidence.EvidenceSet evidence)
        {
            if (lookup is null)
            {
                return null;
            }

            if (lookup.FindInstanceField(ownerType, byteOffset, _context) is { } exact
                && SameProjectedSlotType(exact.Type, expectedType))
            {
                return new SemanticExpression.Field(exact.Key, receiver, false, exact.Type, evidence);
            }

            if (lookup.CompleteUnboxedInstanceFields(ownerType, _context) is { } allFields)
            {
                foreach (var (fOff, fBind) in allFields)
                {
                    if (byteOffset < fOff)
                    {
                        continue;
                    }

                    if (byteOffset == fOff && SameProjectedSlotType(fBind.Type, expectedType))
                    {
                        return new SemanticExpression.Field(fBind.Key, receiver, false, fBind.Type, evidence);
                    }

                    if (fBind.Type is TypeConstraint.ManagedValue { Type: var vt }
                        && lookup.UnboxedInstanceSize(vt, _context) is { } vtSize
                        && byteOffset < fOff + vtSize
                        && lookup.ValueTypeInstanceFields(vt, _context) is { IsDefaultOrEmpty: false } vtFields)
                    {
                        var rel = byteOffset - fOff;
                        foreach (var sub in vtFields)
                        {
                            if (sub.Offset == rel && SameProjectedSlotType(sub.Type, expectedType))
                            {
                                var parentField = new SemanticExpression.Field(fBind.Key, receiver, false, fBind.Type, evidence);
                                return new SemanticExpression.Field(sub.Key, parentField, false, sub.Type, evidence);
                            }
                        }
                    }
                }
            }

            return null;
        }

        private static bool SameProjectedSlotType(TypeConstraint candidate, TypeConstraint expected) =>
            (candidate, expected) switch
            {
                (TypeConstraint.Float { Width: var a }, TypeConstraint.Float { Width: var b }) => a == b,
                (TypeConstraint.Integer { Width: var a }, TypeConstraint.Integer { Width: var b }) => a == b,
                (TypeConstraint.ManagedValue { Type: var a }, TypeConstraint.ManagedValue { Type: var b }) => TypeKey.SameDefinition(a, b),
                (TypeConstraint.ManagedReference { Type: { } a }, TypeConstraint.ManagedReference { Type: { } b }) => TypeKey.SameDefinition(a, b),
                _ => false
            };

        /// <summary>只改引用类型的出现：弱的，或者是此处类型的严格基类 / 层级说不清的。</summary>
        private bool Retypable(TypeConstraint current, TypeKey type) => current switch
        {
            TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null } => true,
            TypeConstraint.ManagedReference { Type: { } key } => Prefer(type, key),
            // 从帧上读回来的对象还标着寄存器的整数类型（foreach 的 Current 溢出后 `ldr x20, [sp, #24]`）：类型测试已经说明它是个对象。
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unknown } => true,
            _ => false
        };

        private static bool IsWeakKey(TypeKey key) =>
            key.Namespace == "System" && key.Name is "Object" or "Array" && key.Arguments.Length == 0
            || IsGenericParameter(key)
            || key.Name.Contains('`', StringComparison.Ordinal) && key.Arguments.Length == 0;

        private static List<int> Orphans(SemanticMethod method)
        {
            var reached = new HashSet<int>();
            foreach (var block in method.Blocks)
            {
                switch (block.Statements.LastOrDefault())
                {
                    case SemanticStatement.Branch branch:
                        reached.Add(branch.TargetBlock);
                        break;
                    case SemanticStatement.ConditionalBranch conditional:
                        reached.Add(conditional.TrueBlock);
                        reached.Add(conditional.FalseBlock);
                        break;
                }

                reached.UnionWith(block.ExceptionSuccessors);
            }

            return [.. method.Blocks.Where(block => block.Id != method.EntryBlockId && !reached.Contains(block.Id)).Select(block => block.Id)];
        }

        private bool Tracked(FlowVar variable) => (variable.IsParameter || !_pinned.Contains(variable.Id)) && Relevant.Contains(variable);

        /// <summary>取地址、按引用传、被 lambda 捕获的局部：别处可能改它，不跟踪。</summary>
        private static HashSet<int> PinnedLocals(SemanticMethod method)
        {
            var pinned = new HashSet<int>();
            foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
            {
                switch (node)
                {
                    case SemanticExpression.Lambda lambda:
                        pinned.UnionWith(SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>().Select(local => local.Id));
                        if (lambda.Graph is { } graph)
                        {
                            pinned.UnionWith(graph.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>().Select(local => local.Id));
                        }

                        break;
                    case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressTarget }:
                        pinned.Add(addressTarget.Id);
                        break;
                    case SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                        when unary.Operator.Contains("addr", StringComparison.OrdinalIgnoreCase)
                            || unary.Operator is "&" or "ref" or "out":
                        pinned.Add(operand.Id);
                        break;
                    case SemanticExpression.NewObject created:
                        for (var index = 0; index < created.Arguments.Length; index++)
                        {
                            if (created.Arguments[index] is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } local)
                            {
                                pinned.Add(local.Id);
                            }
                        }

                        break;
                    case SemanticExpression.Call call:
                        if (call.StructureReturn is SemanticExpression.Local sret)
                        {
                            pinned.Add(sret.Id);
                        }

                        for (var index = 0; index < call.Arguments.Length; index++)
                        {
                            if (call.Arguments[index] is SemanticExpression.Local argument
                                && (!call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length
                                    ? call.ParameterTypes[index] is TypeConstraint.ManagedByRef
                                    : argument.Type is TypeConstraint.ManagedByRef))
                            {
                                pinned.Add(argument.Id);
                            }
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic intrinsic:
                        foreach (var argument in intrinsic.Arguments)
                        {
                            if (argument is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } local)
                            {
                                pinned.Add(local.Id);
                            }
                        }

                        break;
                }
            }

            return pinned;
        }

        private static FlowVar? VarOf(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local local => new FlowVar(false, local.Id),
            SemanticExpression.Parameter parameter => new FlowVar(true, parameter.Index),
            _ => null
        };
    }
}
