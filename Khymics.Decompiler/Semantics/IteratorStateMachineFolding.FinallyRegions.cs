using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 迭代器里带 yield 的 <c>try { … } finally { F }</c>（<c>foreach</c> / <c>using</c> / <c>lock</c> 都是它）在 MoveNext 里不是 IL 的 try。
/// Roslyn 给每个这样的 try 一个负的 finalize 状态（-3、-4 …，嵌套的各有一个）：进 try 写 <c>state = 那个状态</c>，
/// try 里的 yield 恢复之后再写一次；finally 体搬进 <c>&lt;&gt;m__FinallyN()</c>（先 <c>state = 外层的状态</c>，再是 F），
/// 正常离开 try 的每个出口各调一次。异常路在 MoveNext 最外面那层 <c>try / fault { Dispose(); }</c> 上，<c>Dispose()</c> 按当时的
/// state 挑要跑的 finally。一句语句在哪层 try 里，就看执行到它时 state 是几。
///
/// 折回 yield 时状态写全删；以前连 <c>&lt;&gt;m__FinallyN()</c> 调用也当残渣删掉——F（枚举器 / 资源的 Dispose、解锁、用户写的
/// finally 体）整段丢失，迭代器里的 foreach 只能写成手工的 GetEnumerator / MoveNext 循环。这里在折之前把它们还原成 il2cpp 给
/// 普通方法的 try/finally 编出来的形状，后面认 finally / foreach / using / lock 的各趟照常工作：
/// <list type="bullet">
/// <item>正常路：调用点换成 <c>&lt;&gt;m__FinallyN</c> 的体（每个出口一份 F，和 clang 把 finally 抄到各出口一样）；</item>
/// <item>沿控制流传播 state 得到每句所在的 try（下面叫帧）；yield 不换帧，恢复点接着 yield 时的帧走；</item>
/// <item>每个帧一个处理器 <c>begin_catch; e = 异常; end_catch; F; throw e</c>，帧里的块把它挂成异常后继；
/// 处理器里的 F 与再抛属于外层帧。</item>
/// </list>
/// 对不上（F 的体取不到、帧的父子关系不唯一、离开帧的写不在 finally 体里）时只做第一步，按原样折。
/// </summary>
public static partial class IteratorStateMachineFolding
{
    /// <summary>不在任何带 yield 的 try 里（state 是 -1 / 0）。</summary>
    private const int RootFrame = -1;

    private static bool TraceFinallyRegions =>
        Environment.GetEnvironmentVariable("IL2CPP_TRACE_ITERATOR") is "1" or "2";

    private sealed record FinallyFrames(
        Dictionary<int, int> Parent,
        Dictionary<int, string> Finally,
        Dictionary<int, int[]> Statements);

    private static SemanticMethod RestoreFinallyRegions(
        SemanticMethod moveNext,
        IClosureMethodResolver closures,
        Structuring.ISwitchStructureProvider? switches)
    {
        var machine = moveNext.Method.DeclaringType;
        var bodies = new Dictionary<string, SemanticMethod?>(StringComparer.Ordinal);
        SemanticMethod? Body(string name)
        {
            if (!bodies.TryGetValue(name, out var body))
            {
                body = closures.ResolveClosure(FinallyUsage(machine, name), machine);
                bodies[name] = body = body is not null && IsInlinableFinally(body, switches) ? body : null;
                if (body is null && TraceFinallyRegions)
                {
                    Console.Error.WriteLine($"[iterator finally] {moveNext.Method}: 取不到 {name} 的体");
                }
            }

            return body;
        }

        var copies = new Dictionary<int, string>();
        var inlined = InlineFinallyCalls(moveNext, Body, switches, copies);
        if (!inlined.Blocks.SelectMany(block => block.Statements).Any(statement =>
                TryFrameStateWrite(statement, out var state) && state <= -3))
        {
            return inlined;
        }

        // 还有没换进来的 finally 调用（体取不到）：哪里离开帧说不全，不凭剩下的那些拼 try。
        if (inlined.Blocks.SelectMany(block => block.Statements).Any(IsFinallyCall))
        {
            if (TraceFinallyRegions)
            {
                Console.Error.WriteLine($"[iterator finally] {moveNext.Method}: 不还原 try 区域：还有没换进来的 finally 调用");
            }

            return inlined;
        }

        var yieldStates = MapYieldStates(inlined);
        var resumes = MapStateResumes(inlined, StateLocals(inlined), yieldStates.Values, switches);
        var disposeMap = ExtractDisposeFinallyMap(machine, inlined, yieldStates.Values, closures, switches);
        if (AnalyzeFinallyFrames(inlined, yieldStates, resumes, copies, Body, disposeMap, out var reason) is not { } frames)
        {
            if (TraceFinallyRegions)
            {
                Console.Error.WriteLine($"[iterator finally] {moveNext.Method}: 不还原 try 区域：{reason}");
            }

            return inlined;
        }

        if (TraceFinallyRegions)
        {
            Console.Error.WriteLine(
                $"[iterator finally] {moveNext.Method}: 帧 {string.Join(", ", frames.Parent.OrderByDescending(pair => pair.Key).Select(pair => $"{pair.Key}(外层 {pair.Value}, {frames.Finally[pair.Key]})"))}");
        }

        return GuardFinallyFrames(inlined, frames, Body, switches);
    }

    private static string FinallyUsage(TypeKey machine, string name)
    {
        var type = machine.Name.Replace('+', '.').Replace('/', '.');
        var fullName = string.IsNullOrEmpty(machine.Namespace) ? type : machine.Namespace + "." + type;
        return string.IsNullOrEmpty(machine.Assembly)
            ? $"metadata.method::{fullName}::{name}"
            : $"metadata.method:{machine.Assembly}:{fullName}::{name}";
    }

    /// <summary>
    /// finally 体抄进 MoveNext 的块图：放宽上限至 2048 块以覆盖大型游戏里的复杂清理逻辑；
    /// 若体含 jump-table <c>IndirectBranch</c>，只要 <paramref name="switches"/> 能解析出完整分派表，
    /// 即可在克隆时降层为显式 <c>ConditionalBranch</c> 链，不再整段放弃 finally。
    /// </summary>
    private static bool IsInlinableFinally(
        SemanticMethod body,
        Structuring.ISwitchStructureProvider? switches = null)
    {
        if (body.Blocks.Count is <= 0 or > 2048
            || !body.Blocks.Any(block => block.Id == body.EntryBlockId))
        {
            return false;
        }

        foreach (var block in body.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Return { Value: not null } || IsYield(statement))
                {
                    return false;
                }

                if (statement is SemanticStatement.IndirectBranch
                    && switches?.GetSwitch(body, block) is null)
                {
                    return false;
                }
            }
        }

        return true;
    }

    /// <summary>
    /// 只认字段写的形态、接收者是 MoveNext 的 this：别的状态机对象的 <c>&lt;&gt;1__state</c>（内联进来的启动方法 <c>d.&lt;&gt;1__state = 0</c>）
    /// 不是这台机器的状态；没收成字段的 <c>store.unknown</c> 说不清写的是哪一格。
    /// </summary>
    private static bool TryFrameStateWrite(SemanticStatement statement, out int state)
    {
        state = 0;
        return statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Key.Name: { } name, Receiver: SemanticExpression.Parameter { Index: -1 } },
                Value: SemanticExpression.Constant { Value: { } value }
            }
            && name.Contains("1__state", StringComparison.Ordinal)
            && TryInt(value, out state);
    }

    private static int OuterLocalBase(SemanticMethod method) =>
        method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .Where(id => id < SemanticLocalRenumbering.NestedBase)
            .DefaultIfEmpty(-1)
            .Max() + 1;

    /// <summary>
    /// <c>this.&lt;&gt;m__FinallyN();</c>（接收者也可能是寄存器里的 this 副本）换成那个方法的体。<paramref name="copies"/> 记下抄进来的块
    /// 各是哪个 finally 方法的：体里那句 <c>state = 外层</c> 是离开帧，不是进入。
    /// </summary>
    private static SemanticMethod InlineFinallyCalls(
        SemanticMethod moveNext,
        Func<string, SemanticMethod?> body,
        Structuring.ISwitchStructureProvider? switches,
        Dictionary<int, string> copies)
    {
        var current = moveNext;
        // 每抄一份重新找：块被拆开了，下标都变了。封顶只防意外。
        for (var round = 0; round < 512; round++)
        {
            if (!TryFindFinallyCall(current, body, out var site, out var index, out var name))
            {
                break;
            }

            var nextBlock = current.Blocks.Max(block => block.Id) + 1;
            var nextLocal = OuterLocalBase(current);
            var continuation = nextBlock++;
            var copied = CopyFinallyBody(body(name)!, continuation, [], switches, ref nextBlock, ref nextLocal, out var entry);
            foreach (var block in copied)
            {
                copies[block.Id] = name;
            }

            var evidence = site.Statements[index].Evidence;
            var head = site with { Statements = [.. site.Statements.Take(index), new SemanticStatement.Branch(entry, evidence)] };
            var tail = new SemanticBlock(continuation, [.. site.Statements.Skip(index + 1)], site.ExceptionSuccessors);
            // 调用点本身若在一份抄进来的体里（finally 里再调 finally 不会有，只为记账一致）。
            if (copies.TryGetValue(site.Id, out var owner))
            {
                copies[continuation] = owner;
            }

            current = AccessPathFolding.WithBlocks(
                current,
                [.. current.Blocks.Select(block => block.Id == site.Id ? head : block), tail, .. copied]);
        }

        return current;
    }

    private static bool TryFindFinallyCall(
        SemanticMethod method,
        Func<string, SemanticMethod?> body,
        out SemanticBlock site,
        out int index,
        out string name)
    {
        // 接收者不用另证：<>m__FinallyN 是这台状态机自己的私有方法，编译器只在它自己的 MoveNext / Dispose 里对 this 调
        // （this 常是从帧上读回来的一份，定不出类型）。按被调方法的声明类型认。
        var machine = method.Method.DeclaringType;
        foreach (var block in method.Blocks)
        {
            for (var position = 0; position < block.Statements.Length; position++)
            {
                if (block.Statements[position] is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call { Method: { Name: { } called, DeclaringType: var owner }, Arguments.IsDefaultOrEmpty: true }
                    }
                    && CompilerGeneratedNames.IsIteratorFinallyMethod(called)
                    && TypeKey.SameDefinition(owner, machine)
                    && body(called) is not null)
                {
                    site = block;
                    index = position;
                    name = called;
                    return true;
                }
            }
        }

        site = null!;
        index = 0;
        name = "";
        return false;
    }

    /// <summary>
    /// finally 方法体的一份拷贝：块和局部都换新号，<c>return</c> 改成跳到 <paramref name="exit"/>。体里的 this 就是 MoveNext 的 this
    /// （同一个状态机对象），不用换。体自己的异常边（finally 里又有 try）跟着换号；没有的块挂 <paramref name="guard"/>。
    /// </summary>
    private static List<SemanticBlock> CopyFinallyBody(
        SemanticMethod body,
        int exit,
        ImmutableArray<int> guard,
        Structuring.ISwitchStructureProvider? switches,
        ref int nextBlock,
        ref int nextLocal,
        out int entry)
    {
        var blockMap = new Dictionary<int, int>();
        foreach (var block in body.Blocks)
        {
            blockMap[block.Id] = nextBlock++;
        }

        var localBase = nextLocal;
        nextLocal += OuterLocalBase(body);
        SemanticExpression Renumber(SemanticExpression expression) =>
            expression is SemanticExpression.Local { Id: < SemanticLocalRenumbering.NestedBase } local
                ? local with { Id = local.Id + localBase }
                : expression;

        var copied = new List<SemanticBlock>(body.Blocks.Count);
        foreach (var block in body.Blocks)
        {
            var own = block.ExceptionSuccessors.Where(blockMap.ContainsKey).Select(handler => blockMap[handler]).ToImmutableArray();
            var blockGuard = own.IsEmpty ? guard : own;
            if (block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch indirect
                && switches?.GetSwitch(body, block) is { } switchInfo)
            {
                // 把 jump-table IndirectBranch 展开为自包含的 ConditionalBranch 链，
                // 避免依赖仅绑定在原 finally 方法上的外部跳转表。
                var prefix = block.Statements.Take(block.Statements.Length - 1)
                    .Select(statement => SemanticExpressionMap.Map(statement, Renumber))
                    .ToList();
                var selector = SemanticExpressionMap.Map(switchInfo.Selector, Renumber);
                var defaultTarget = blockMap.GetValueOrDefault(switchInfo.DefaultBlock, exit);
                var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, indirect.Evidence);
                if (switchInfo.Cases.IsDefaultOrEmpty)
                {
                    prefix.Add(new SemanticStatement.Branch(defaultTarget, indirect.Evidence));
                    copied.Add(new SemanticBlock(blockMap[block.Id], [.. prefix], blockGuard));
                }
                else
                {
                    var currentId = blockMap[block.Id];
                    for (var c = 0; c < switchInfo.Cases.Length; c++)
                    {
                        var swCase = switchInfo.Cases[c];
                        var caseTarget = blockMap.GetValueOrDefault(swCase.TargetBlock, exit);
                        var nextTest = c + 1 < switchInfo.Cases.Length ? nextBlock++ : defaultTarget;
                        var matchExpr = SemanticExpressionMap.Map(swCase.Match, Renumber);
                        var cmp = new SemanticExpression.Binary("==", selector, matchExpr, boolType, swCase.Evidence);
                        var branchStmt = new SemanticStatement.ConditionalBranch(cmp, caseTarget, nextTest, swCase.Evidence);
                        if (c == 0)
                        {
                            prefix.Add(branchStmt);
                            copied.Add(new SemanticBlock(currentId, [.. prefix], blockGuard));
                        }
                        else
                        {
                            copied.Add(new SemanticBlock(currentId, [branchStmt], blockGuard));
                        }

                        currentId = nextTest;
                    }
                }

                continue;
            }

            var statements = block.Statements
                .Select(statement => statement switch
                {
                    SemanticStatement.Return returned => new SemanticStatement.Branch(exit, returned.Evidence),
                    SemanticStatement.Branch branch => branch with { TargetBlock = blockMap.GetValueOrDefault(branch.TargetBlock, exit) },
                    SemanticStatement.ConditionalBranch conditional => conditional with
                    {
                        Condition = SemanticExpressionMap.Map(conditional.Condition, Renumber),
                        TrueBlock = blockMap.GetValueOrDefault(conditional.TrueBlock, exit),
                        FalseBlock = blockMap.GetValueOrDefault(conditional.FalseBlock, exit)
                    },
                    _ => SemanticExpressionMap.Map(statement, Renumber)
                })
                .ToImmutableArray();
            copied.Add(new SemanticBlock(blockMap[block.Id], statements, blockGuard));
        }

        entry = blockMap[body.EntryBlockId];
        return copied;
    }

    /// <summary>
    /// 解析状态机的 <c>IDisposable.Dispose()</c> 方法，提取 Roslyn 写入的权威状态 → 活动 <c>&lt;&gt;m__FinallyN()</c> 清理栈映射：
    /// 每个负帧状态（-3, -4, ...）与正 yield 状态（1, 2, ...）精确对应一条按由内而外顺序排列的 finally 调用链。
    /// </summary>
    private static Dictionary<int, List<string>> ExtractDisposeFinallyMap(
        TypeKey machine,
        SemanticMethod moveNext,
        IEnumerable<int> yieldStates,
        IClosureMethodResolver closures,
        Structuring.ISwitchStructureProvider? switches)
    {
        var map = new Dictionary<int, List<string>>();
        var disposeMethod = closures.ResolveClosure(FinallyUsage(machine, "System.IDisposable.Dispose"), machine)
            ?? closures.ResolveClosure(FinallyUsage(machine, "Dispose"), machine);
        if (disposeMethod is null || disposeMethod.Blocks.Count == 0)
        {
            return map;
        }

        var candidateStates = new HashSet<int>(yieldStates.Where(s => s >= 1));
        foreach (var stmt in moveNext.Blocks.SelectMany(b => b.Statements))
        {
            if (TryFrameStateWrite(stmt, out var st) && st <= -3)
            {
                candidateStates.Add(st);
            }
        }

        if (candidateStates.Count == 0)
        {
            return map;
        }

        var disposeBlocks = disposeMethod.Blocks.ToDictionary(b => b.Id);
        foreach (var state in candidateStates)
        {
            if (TraceDisposeFinalliesForState(disposeMethod, disposeBlocks, switches, state) is { Count: > 0 } chain)
            {
                map[state] = chain;
            }
        }

        return map;
    }

    private static List<string>? TraceDisposeFinalliesForState(
        SemanticMethod disposeMethod,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        Structuring.ISwitchStructureProvider? switches,
        int state)
    {
        var stateLocals = new HashSet<int>();
        var current = disposeMethod.EntryBlockId;
        var visited = new HashSet<int>();
        var finallies = new List<string>();
        var currentState = state;
        while (visited.Add(current) && blocks.TryGetValue(current, out var block))
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (ReadsDisposeState(value, stateLocals))
                    {
                        stateLocals.Add(target.Id);
                    }
                    else
                    {
                        stateLocals.Remove(target.Id);
                    }
                }
                else if (TryFrameStateWrite(stmt, out var written))
                {
                    currentState = written;
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    if (expr is SemanticExpression.Call { Method.Name: { } called }
                        && CompilerGeneratedNames.IsIteratorFinallyMethod(called)
                        && !finallies.Contains(called, StringComparer.Ordinal))
                    {
                        finallies.Add(called);
                    }
                }
            }

            switch (block.Statements.LastOrDefault())
            {
                case SemanticStatement.Branch jump:
                    current = jump.TargetBlock;
                    break;
                case SemanticStatement.ConditionalBranch cond:
                    if (EvaluateDisposeStateCondition(cond.Condition, stateLocals, currentState) is { } taken)
                    {
                        current = taken ? cond.TrueBlock : cond.FalseBlock;
                        break;
                    }

                    return null;
                case SemanticStatement.IndirectBranch:
                    if (switches?.GetSwitch(disposeMethod, block) is { } table
                        && ReadsDisposeState(table.Selector, stateLocals))
                    {
                        var matched = table.Cases.FirstOrDefault(c =>
                            SemanticConstants.TryInt64(c.Match, out var v) && unchecked((int)v) == currentState);
                        current = matched is not null ? matched.TargetBlock : table.DefaultBlock;
                        break;
                    }

                    return null;
                case SemanticStatement.Return or SemanticStatement.Throw:
                    return finallies;
                default:
                    return finallies;
            }
        }

        return finallies;
    }

    private static bool ReadsDisposeState(SemanticExpression expression, IReadOnlySet<int> stateLocals) =>
        SemanticExpressionWalk.All(expression).Any(node =>
            (node is SemanticExpression.Field { Key.Name: { } name } && name.Contains("1__state", StringComparison.Ordinal))
            || (node is SemanticExpression.Local local && stateLocals.Contains(local.Id)));

    private static bool? EvaluateDisposeStateCondition(SemanticExpression condition, IReadOnlySet<int> stateLocals, int state)
    {
        if (condition is SemanticExpression.Unary { Operator: "!", Operand: var inner })
        {
            return EvaluateDisposeStateCondition(inner, stateLocals, state) is { } v ? !v : null;
        }

        if (condition is SemanticExpression.Binary { Operator: "&&", Left: var al, Right: var ar })
        {
            return EvaluateDisposeStateCondition(al, stateLocals, state) is { } lv
                && EvaluateDisposeStateCondition(ar, stateLocals, state) is { } rv
                ? lv && rv
                : null;
        }

        if (condition is SemanticExpression.Binary { Operator: "||", Left: var ol, Right: var or })
        {
            return EvaluateDisposeStateCondition(ol, stateLocals, state) is { } lv
                && EvaluateDisposeStateCondition(or, stateLocals, state) is { } rv
                ? lv || rv
                : null;
        }

        if (condition is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u", Left: var left, Right: var right } bin)
        {
            if (TryEvalDisposeStateExpr(left, stateLocals, state, out var lv)
                && TryEvalDisposeStateExpr(right, stateLocals, state, out var rv))
            {
                return bin.Operator switch
                {
                    "==" => lv == rv,
                    "!=" => lv != rv,
                    "<" => lv < rv,
                    "<=" => lv <= rv,
                    ">" => lv > rv,
                    ">=" => lv >= rv,
                    "<u" => unchecked((uint)lv) < unchecked((uint)rv),
                    "<=u" => unchecked((uint)lv) <= unchecked((uint)rv),
                    ">u" => unchecked((uint)lv) > unchecked((uint)rv),
                    ">=u" => unchecked((uint)lv) >= unchecked((uint)rv),
                    _ => null
                };
            }
        }

        if (TryEvalDisposeStateExpr(condition, stateLocals, state, out var single))
        {
            return single != 0;
        }

        return null;
    }

    private static bool TryEvalDisposeStateExpr(SemanticExpression expression, IReadOnlySet<int> stateLocals, int state, out long value)
    {
        switch (expression)
        {
            case SemanticExpression.Constant c when SemanticConstants.TryInt64(c, out value):
                return true;
            case SemanticExpression.Field { Key.Name: { } name } when name.Contains("1__state", StringComparison.Ordinal):
                value = state;
                return true;
            case SemanticExpression.Local loc when stateLocals.Contains(loc.Id):
                value = state;
                return true;
            case SemanticExpression.Unary { Operator: "copy" or "cast" or "sign_extend" or "zero_extend" or "truncate", Operand: var inner }:
                return TryEvalDisposeStateExpr(inner, stateLocals, state, out value);
            case SemanticExpression.Binary { Operator: "+" or "add", Left: var l, Right: var r }
                when TryEvalDisposeStateExpr(l, stateLocals, state, out var lv) && TryEvalDisposeStateExpr(r, stateLocals, state, out var rv):
                value = unchecked((int)(lv + rv));
                return true;
            case SemanticExpression.Binary { Operator: "-" or "sub", Left: var l, Right: var r }
                when TryEvalDisposeStateExpr(l, stateLocals, state, out var lv) && TryEvalDisposeStateExpr(r, stateLocals, state, out var rv):
                value = unchecked((int)(lv - rv));
                return true;
            default:
                value = 0;
                return false;
        }
    }

    /// <summary>
    /// 每句执行前 state 可能是哪几个帧。从 state==0 的入口（根帧）出发沿语句后继传播：<c>state = k</c>（k ≤ -3）换到帧 k，
    /// 写 -1 / 0 / -2 回到根，yield 状态（≥ 1）不换帧，yield 处的帧流到它的恢复点。状态开关本身不在任何路径上（没有种子流过去）。
    /// </summary>
    private static FinallyFrames? AnalyzeFinallyFrames(
        SemanticMethod method,
        IReadOnlyDictionary<int, int> yieldStates,
        IReadOnlyDictionary<int, int> resumes,
        IReadOnlyDictionary<int, string> copies,
        Func<string, SemanticMethod?> body,
        IReadOnlyDictionary<int, List<string>> disposeMap,
        out string reason)
    {
        reason = "";
        if (!resumes.TryGetValue(0, out var start))
        {
            reason = "找不到 state==0 的入口";
            return null;
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var methodThisCopies = MethodThisCopies(method);
        var indirect = SemanticReachability.IndirectTargets(method);
        var entering = new Dictionary<int, HashSet<int>>();
        var pending = new Queue<int>();
        void Flow(int target, IEnumerable<int> frames)
        {
            if (!blocks.ContainsKey(target))
            {
                return;
            }

            var known = entering.TryGetValue(target, out var set);
            set ??= entering[target] = [];
            var before = set.Count;
            set.UnionWith(frames);
            if (!known || set.Count != before)
            {
                pending.Enqueue(target);
            }
        }

        // visit(下标, 语句, 这句之前的帧集合, 这句写的状态)；返回块尾的帧集合。
        HashSet<int> Walk(SemanticBlock block, IEnumerable<int> frames, Action<int, SemanticStatement, HashSet<int>, int?> visit)
        {
            var current = new HashSet<int>(frames);
            var thisCopies = new Dictionary<int, SemanticExpression>(methodThisCopies);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var original = block.Statements[index];
                var statement = thisCopies.Count == 0 ? original : ThroughThisCopies(original, thisCopies);
                TrackThisCopy(original, thisCopies);
                int? written = TryFrameStateWrite(statement, out var state) ? state : null;
                visit(index, statement, current, written);
                if (written is { } value && value < 1)
                {
                    current = [value <= -3 ? value : RootFrame];
                }
            }

            return current;
        }

        // 先从 Dispose() 的权威映射给每个已知帧与 yield 恢复点补充帧信息（当 MoveNext 内缺少显式调用点或嵌套多层 try 时依然准确）。
        var frameByChain = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var (st, chain) in disposeMap)
        {
            if (st <= -3 && chain.Count > 0)
            {
                frameByChain.TryAdd(string.Join("->", chain), st);
            }
        }

        Flow(start, [RootFrame]);
        foreach (var (yieldState, resumeBlock) in resumes)
        {
            if (yieldState >= 1
                && disposeMap.TryGetValue(yieldState, out var yieldChain)
                && yieldChain.Count > 0
                && frameByChain.TryGetValue(string.Join("->", yieldChain), out var authoritativeFrame))
            {
                Flow(resumeBlock, [authoritativeFrame]);
            }
        }
        while (pending.TryDequeue(out var id))
        {
            var block = blocks[id];
            var yields = false;
            var leaving = Walk(block, entering[id], (_, statement, current, _) =>
            {
                if (IsCompilerBookkeeping(statement, out var yielded)
                    && yielded is not null
                    && yieldStates.TryGetValue(id, out var yieldState)
                    && resumes.TryGetValue(yieldState, out var resume))
                {
                    Flow(resume, current);
                    yields = true;
                }
            });
            // yield 块后面是协议尾巴（写状态、return true，常与结尾的 return false 共用一个返回块）：折回之后这块直接接到恢复点，
            // 尾巴不在任何用户路径上，帧不往那边流——否则共用的返回块被算进 yield 所在的帧。
            if (yields)
            {
                continue;
            }

            var successors = SemanticReachability.StatementSuccessors(block);
            if (indirect.Count > 0 && block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch))
            {
                successors = successors.Concat(indirect);
            }

            foreach (var successor in successors)
            {
                Flow(successor, leaving);
            }

            // 留下来的异常边是用户的 try/catch（不含 yield，体里不换帧）：处理器接着抛出那一刻的帧走——块头或块尾的。
            foreach (var handler in block.ExceptionSuccessors)
            {
                Flow(handler, [.. entering[id], .. leaving]);
            }
        }

        var sets = new Dictionary<int, HashSet<int>[]>();
        var candidates = new Dictionary<int, HashSet<int>>();
        void Candidate(int frame, int parent)
        {
            if (!candidates.TryGetValue(frame, out var set))
            {
                candidates[frame] = set = [];
            }

            set.Add(parent);
        }

        var finallyOf = new Dictionary<int, string>();
        string? broken = null;
        foreach (var (id, frames) in entering)
        {
            var perStatement = new HashSet<int>[blocks[id].Statements.Length];
            Walk(blocks[id], frames, (index, _, current, written) =>
            {
                perStatement[index] = [.. current];
                if (written is not { } value || value >= 1)
                {
                    return;
                }

                var target = value <= -3 ? value : RootFrame;
                if (copies.TryGetValue(id, out var name))
                {
                    // finally 体里的写：离开当前帧，回到外层。
                    var left = current.Count == 1 ? current.First() : RootFrame;
                    if (left == RootFrame)
                    {
                        broken ??= $"B{id} 的 {name} 体不在唯一的帧里（{string.Join("/", current.Order())}）";
                    }
                    else if (finallyOf.TryGetValue(left, out var other) && other != name)
                    {
                        broken ??= $"帧 {left} 有两个 finally：{other}、{name}";
                    }
                    else
                    {
                        finallyOf[left] = name;
                        Candidate(left, target);
                    }
                }
                else if (current.Count == 1
                    && current.First() is var inlinedLeft and <= -3
                    && target != inlinedLeft
                    && TryMatchInlinedFinallyLeave(inlinedLeft, target, body, out var inlinedFinallyName))
                {
                    // Clang -O2 将短小的 `<>m__FinallyN()` 直接内联进了 MoveNext，导致显式调用点消失：
                    // 通过元数据中的真实 `<>m__Finally(-left-2)` 方法体核实其入口状态写正好等于 target，
                    // 精确还原该帧的 finally 归属与异常保护边，不再静默丢失 try-finally！
                    if (finallyOf.TryGetValue(inlinedLeft, out var other) && other != inlinedFinallyName)
                    {
                        broken ??= $"帧 {inlinedLeft} 有两个 finally：{other}、{inlinedFinallyName}";
                    }
                    else
                    {
                        finallyOf[inlinedLeft] = inlinedFinallyName;
                        Candidate(inlinedLeft, target);
                    }
                }
                else if (target != RootFrame)
                {
                    // 进入帧（或帧里的 yield 恢复后重写一次）。
                    foreach (var from in current.Where(frame => frame != target))
                    {
                        Candidate(target, from);
                    }
                }
                else if (current.Any(frame => frame != RootFrame))
                {
                    broken ??= $"B{id} 在帧 {string.Join("/", current.Order())} 里不经 finally 把 state 写成 {value}";
                }
            });
            sets[id] = perStatement;
        }

        var seen = sets.Values.SelectMany(perStatement => perStatement).SelectMany(set => set).Where(frame => frame != RootFrame).ToHashSet();
        seen.UnionWith(candidates.Keys);
        if (broken is null && seen.Count == 0)
        {
            broken = "没有走得到的帧";
        }

        var parent = new Dictionary<int, int>();
        foreach (var frame in seen)
        {
            if (broken is not null)
            {
                break;
            }

            if (candidates.TryGetValue(frame, out var parents) && parents.Count == 1)
            {
                parent[frame] = parents.First();
                continue;
            }

            // 回退至 Dispose() 提取的权威嵌套栈：disposeMap[frame] 按由内而外排列，tail 对应其直接父帧（空则根帧）。
            if (disposeMap.TryGetValue(frame, out var chain) && chain.Count > 0)
            {
                if (chain.Count == 1)
                {
                    parent[frame] = RootFrame;
                    continue;
                }

                var parentKey = string.Join("->", chain.Skip(1));
                if (frameByChain.TryGetValue(parentKey, out var disposeParent))
                {
                    parent[frame] = disposeParent;
                    continue;
                }
            }

            broken = $"帧 {frame} 的外层不唯一（{(parents is null ? "无" : string.Join("/", parents.Order()))}）";
            break;
        }

        // 外层链必须收在根上（不成环、不指向没见过的帧）。
        List<int>? Chain(int frame)
        {
            var chain = new List<int>();
            while (frame != RootFrame)
            {
                if (chain.Contains(frame) || !parent.ContainsKey(frame))
                {
                    return null;
                }

                chain.Add(frame);
                frame = parent[frame];
            }

            chain.Add(RootFrame);
            return chain;
        }

        foreach (var frame in parent.Keys)
        {
            if (broken is null && Chain(frame) is null)
            {
                broken = $"帧 {frame} 的外层链不收在根上";
            }
        }

        // 没有正常出口或被内联的 try：优先用 Dispose() 的权威最内层 finally 名称，再按 Roslyn 的编号 `<>m__Finally(-s-2)` 核实。
        foreach (var frame in parent.Keys)
        {
            if (broken is not null || finallyOf.ContainsKey(frame))
            {
                continue;
            }

            if (disposeMap.TryGetValue(frame, out var disposeChain)
                && disposeChain.Count > 0
                && body(disposeChain[0]) is { } fromDispose
                && FinallyLeaveTarget(fromDispose) == parent[frame])
            {
                finallyOf[frame] = disposeChain[0];
                if (TraceFinallyRegions)
                {
                    Console.Error.WriteLine($"[iterator finally] {method.Method}: 帧 {frame} 经 Dispose() 权威映射取 {disposeChain[0]}");
                }

                continue;
            }

            var name = "<>m__Finally" + (-frame - 2).ToString(System.Globalization.CultureInfo.InvariantCulture);
            if (body(name) is { } source && FinallyLeaveTarget(source) == parent[frame])
            {
                finallyOf[frame] = name;
                if (TraceFinallyRegions)
                {
                    Console.Error.WriteLine($"[iterator finally] {method.Method}: 帧 {frame} 没有正常出口，按编号取 {name}");
                }
            }
            else
            {
                broken = $"帧 {frame} 没有 finally 调用点，{name} 也对不上";
            }
        }

        if (broken is not null)
        {
            reason = broken;
            return null;
        }

        int FrameOf(HashSet<int> frames)
        {
            if (frames.Count <= 1)
            {
                return frames.Count == 0 ? RootFrame : frames.First();
            }

            // 几条路带着不同的帧汇到这句。都在一条外层链上（进入帧的那句写之前：一条从外层来、一条从帧里的 yield 恢复来——
            // clang 把恢复点和首次进入并成一块，循环头就是这样）：算最里面那个帧的，它在恢复那条路上本来就在 try 里，
            // 首次进入那条路上紧接着就进；算成外层的话循环头落在 try 外面，try 被拆进循环体。
            var deepest = frames.FirstOrDefault(frame => frames.All(Chain(frame)!.Contains), RootFrame);
            if (deepest != RootFrame)
            {
                return deepest;
            }

            // 不在一条链上（并列的两个 try 汇到一处）：最近的公共外层。
            IEnumerable<int> common = Chain(frames.First())!;
            foreach (var frame in frames.Skip(1))
            {
                var chain = Chain(frame)!;
                common = common.Where(chain.Contains).ToList();
            }

            return common.First();
        }

        return new FinallyFrames(
            parent,
            finallyOf,
            sets.ToDictionary(pair => pair.Key, pair => pair.Value.Select(FrameOf).ToArray()));
    }

    /// <summary>
    /// 核实 Roslyn 为 finalize 状态 <paramref name="frame"/> 生成的 <c>&lt;&gt;m__Finally(-frame-2)</c> 是否存在
    /// 且其入口状态写正好将状态恢复为 <paramref name="target"/>（Clang 内联该 finally 时用于恢复异常路径）。
    /// </summary>
    private static bool TryMatchInlinedFinallyLeave(
        int frame,
        int target,
        Func<string, SemanticMethod?> body,
        out string name)
    {
        name = "<>m__Finally" + (-frame - 2).ToString(System.Globalization.CultureInfo.InvariantCulture);
        return body(name) is { } source && FinallyLeaveTarget(source) == target;
    }

    /// <summary>finally 方法体开头那句 <c>state = 外层</c> 写回的帧；找不到是 null。</summary>
    private static int? FinallyLeaveTarget(SemanticMethod body)
    {
        var blocks = body.Blocks.ToDictionary(block => block.Id);
        var methodThisCopies = MethodThisCopies(body);
        var visited = new HashSet<int>();
        var current = body.EntryBlockId;
        // 状态写在入口那条直线上（前面最多是几句寄存器拷贝）。
        while (visited.Add(current) && blocks.TryGetValue(current, out var block))
        {
            var thisCopies = new Dictionary<int, SemanticExpression>(methodThisCopies);
            foreach (var original in block.Statements)
            {
                var statement = thisCopies.Count == 0 ? original : ThroughThisCopies(original, thisCopies);
                TrackThisCopy(original, thisCopies);
                if (TryFrameStateWrite(statement, out var state))
                {
                    return state <= -3 ? state : state < 1 ? RootFrame : null;
                }
            }

            if (block.Statements.LastOrDefault() is not SemanticStatement.Branch next)
            {
                return null;
            }

            current = next.TargetBlock;
        }

        return null;
    }

    /// <summary>
    /// 按帧挂异常后继。一个块里跨着两个帧（<c>e = GetEnumerator(); state = -3; …</c>）时在换帧的那句写后面拆开；
    /// 每个帧补一个处理器，处理器里是 finally 体的又一份拷贝。编译器包的 try/fault 的异常边调用前已经摘掉（<see cref="DropFaultEdges"/>）。
    /// </summary>
    private static SemanticMethod GuardFinallyFrames(
        SemanticMethod method,
        FinallyFrames frames,
        Func<string, SemanticMethod?> body,
        Structuring.ISwitchStructureProvider? switches)
    {
        var nextBlock = method.Blocks.Max(block => block.Id) + 1;
        var nextLocal = OuterLocalBase(method);
        var handlers = new Dictionary<int, int>();
        foreach (var frame in frames.Parent.Keys.OrderByDescending(frame => frame))
        {
            handlers[frame] = nextBlock++;
        }

        ImmutableArray<int> Guard(int frame) => frame == RootFrame ? [] : [handlers[frame]];
        var result = new List<SemanticBlock>(method.Blocks.Count + handlers.Count * 4);
        // 块自己带着用户处理器的（用户 try 体里的块）先落到那里；处理器那一臂的块按它所在的帧挂。
        ImmutableArray<int> Guarded(SemanticBlock block, int frame) =>
            block.ExceptionSuccessors.IsDefaultOrEmpty ? Guard(frame) : block.ExceptionSuccessors;
        foreach (var block in method.Blocks)
        {
            if (!frames.Statements.TryGetValue(block.Id, out var perStatement) || perStatement.Length == 0)
            {
                result.Add(block);
                continue;
            }

            var id = block.Id;
            var from = 0;
            for (var index = 1; index <= perStatement.Length; index++)
            {
                if (index < perStatement.Length && perStatement[index] == perStatement[from])
                {
                    continue;
                }

                var statements = block.Statements.Skip(from).Take(index - from);
                if (index < perStatement.Length)
                {
                    var next = nextBlock++;
                    result.Add(new SemanticBlock(
                        id,
                        [.. statements, new SemanticStatement.Branch(next, block.Statements[index - 1].Evidence)],
                        Guarded(block, perStatement[from])));
                    id = next;
                }
                else
                {
                    result.Add(new SemanticBlock(id, [.. statements], Guarded(block, perStatement[from])));
                }

                from = index;
            }
        }

        foreach (var (frame, entry) in handlers)
        {
            var source = body(frames.Finally[frame])!;
            var outer = Guard(frames.Parent[frame]);
            var evidence = source.Blocks.SelectMany(block => block.Statements).Select(statement => statement.Evidence).FirstOrDefault()
                ?? EvidenceSet.Empty;
            // 和 clang 给普通方法的 finally 编出来的落地点一个样：接住、取出托管异常、end_catch，跑 F，再抛。
            var wrapper = new SemanticExpression.Local(nextLocal++, null, new TypeConstraint.Unknown(evidence), evidence);
            var caught = new SemanticExpression.Local(nextLocal++, null, new TypeConstraint.Integer(64, Signedness.Unknown, evidence), evidence);
            var rethrow = nextBlock++;
            var extract = nextBlock++;
            var release = nextBlock++;
            var copied = CopyFinallyBody(source, rethrow, outer, switches, ref nextBlock, ref nextLocal, out var first);
            // 三句各占一块（clang 的落地点里它们被调用隔开）：并在一块、后面紧跟 F 的判空时，结构化会把它认成
            // 「几份落地点共用的序言 + 类型分派」折掉，接住的异常就没有定义了。
            result.Add(new SemanticBlock(
                entry,
                [
                    new SemanticStatement.Assign(
                        wrapper,
                        new SemanticExpression.RuntimeIntrinsic("call.__cxa_begin_catch", [], wrapper.Type, evidence),
                        evidence),
                    new SemanticStatement.Branch(extract, evidence)
                ]));
            result.Add(new SemanticBlock(
                extract,
                [
                    new SemanticStatement.Assign(
                        caught,
                        new SemanticExpression.RuntimeIntrinsic("load.unknown", [wrapper], caught.Type, evidence),
                        evidence),
                    new SemanticStatement.Branch(release, evidence)
                ]));
            result.Add(new SemanticBlock(
                release,
                [
                    new SemanticStatement.Expression(
                        new SemanticExpression.RuntimeIntrinsic("call.__cxa_end_catch", [wrapper], new TypeConstraint.Unknown(evidence), evidence),
                        evidence),
                    new SemanticStatement.Branch(first, evidence)
                ]));
            result.AddRange(copied);
            result.Add(new SemanticBlock(rethrow, [new SemanticStatement.Throw(caught, evidence)], outer));
        }

        return AccessPathFolding.WithBlocks(method, result);
    }

    /// <summary>
    /// 还没折过的 MoveNext 上的异常边有两种。编译器包在整个体外面的 <c>try / fault { Dispose(); }</c> 不是源码里的 try：
    /// 留着它，状态开关和收尾块一直可达，结构化必失败——摘掉。源码里不含 yield 的 <c>try / catch</c>、<c>try / finally</c>
    /// 是 MoveNext 里普通的 IL try，处理器里是用户代码：留着（以前一起摘掉，catch 体被静默丢弃）。
    /// 区分看处理器那一臂：碰状态机自己的 <c>Dispose</c> / <c>&lt;&gt;m__FinallyN</c> / <c>&lt;&gt;1__state</c> 的是 fault；
    /// 除 personality 残渣外什么都没有的（没内联的 Fault 辅助对象，析构里才调 Dispose）也是。
    /// </summary>
    private static SemanticMethod DropFaultEdges(SemanticMethod moveNext)
    {
        var handlers = moveNext.Blocks
            .SelectMany(block => block.ExceptionSuccessors.IsDefaultOrEmpty ? [] : block.ExceptionSuccessors)
            .Distinct()
            .ToList();
        if (handlers.Count == 0)
        {
            return moveNext;
        }

        var blocks = moveNext.Blocks.ToDictionary(block => block.Id);
        var normal = SemanticReachability.StatementReachable(moveNext);
        var cookies = new HashSet<int>();
        var user = handlers.Where(handler => IsUserHandler(handler, blocks, normal, cookies)).ToHashSet();
        if (TraceFinallyRegions)
        {
            Console.Error.WriteLine(
                $"[iterator handlers] {moveNext.Method}: 用户处理器 [{string.Join(",", user.Order().Select(id => $"B{id}"))}]，摘掉 [{string.Join(",", handlers.Where(id => !user.Contains(id)).Order().Select(id => $"B{id}"))}]");
        }

        var dropped = AccessPathFolding.WithBlocks(
            moveNext,
            moveNext.Blocks.Select(block => block.ExceptionSuccessors.IsDefaultOrEmpty || block.ExceptionSuccessors.All(user.Contains)
                ? block
                : block with { ExceptionSuccessors = [.. block.ExceptionSuccessors.Where(user.Contains)] }));
        return ClearFaultCookies(dropped, cookies);
    }

    /// <summary>
    /// 摘掉的处理器把接住的异常存进一颗局部（FinallyHelper 的 <c>m_Exception</c>；老版本的 <c>__last_unhandled_exception</c>），
    /// 正常路的出口上读它判要不要再抛。处理器没了，这颗局部剩下的定义全是清零时它恒为 null：读它的地方换成 null，
    /// 出口那句「不为空就再抛」随后按常量条件折掉。还有别的定义（和别的变量共用一格）的不动。
    /// </summary>
    private static SemanticMethod ClearFaultCookies(SemanticMethod method, HashSet<int> cookies)
    {
        if (cookies.Count == 0)
        {
            return method;
        }

        // 摘掉异常边之后还走得到的块（留下的用户处理器也算）。
        var all = method.Blocks.ToDictionary(block => block.Id);
        var reachable = SemanticReachability.StatementReachable(method);
        var pending = new Stack<int>(reachable);
        while (pending.TryPop(out var id))
        {
            if (!all.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var next in SemanticReachability.Successors(block))
            {
                if (reachable.Add(next))
                {
                    pending.Push(next);
                }
            }
        }

        var blocks = method.Blocks.Where(block => reachable.Contains(block.Id)).ToList();
        var cleared = cookies
            .Where(cookie => blocks
                .SelectMany(block => block.Statements)
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign.Target is SemanticExpression.Local target && target.Id == cookie)
                .All(assign => SemanticConstants.TryInt64(assign.Value, out var bits) && bits == 0))
            .ToHashSet();
        if (cleared.Count == 0)
        {
            return method;
        }

        SemanticExpression Read(SemanticExpression expression) =>
            expression is SemanticExpression.Local local && cleared.Contains(local.Id)
                ? new SemanticExpression.Constant(0L, local.Type, local.Evidence)
                : expression;
        return AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => !reachable.Contains(block.Id)
            ? block
            : block with
            {
                Statements =
                [
                    .. block.Statements.Select(statement => statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                        ? assign with { Value = SemanticExpressionMap.Map(assign.Value, Read) }
                        : SemanticExpressionMap.Map(statement, Read))
                ]
            }));
    }

    /// <summary>
    /// 处理器那一臂（只经异常边到得了的块；汇回正常流之后的不算）里有用户代码——调用、构造、对局部以外的写——又不碰状态机协议。
    /// </summary>
    private static bool IsUserHandler(int handler, IReadOnlyDictionary<int, SemanticBlock> blocks, HashSet<int> normal, HashSet<int> cookies)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(handler);
        var substantive = false;
        var spilled = new List<int>();
        // 接住的异常对象和它的拷贝：落地点把它溢出到帧上（LLVM 按生存期复用栈格，那一格常和某个结构体局部共用，
        // 帧恢复之后写成 `enumerator._dictionary = e`）不是用户的写。
        var caught = new HashSet<int>();
        bool IsCaught(SemanticExpression value)
        {
            while (value is SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var inner })
            {
                value = inner;
            }

            return Structuring.StructuredCxxPersonality.IsCaughtException(value)
                || Structuring.StructuredCxxPersonality.IsBeginCatch(value)
                || value is SemanticExpression.Local local && caught.Contains(local.Id)
                || value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Local wrapper] } && caught.Contains(wrapper.Id);
        }
        var normalReadLocals = new HashSet<int>();
        foreach (var normalId in normal)
        {
            if (blocks.TryGetValue(normalId, out var normalBlock))
            {
                foreach (var stmt in normalBlock.Statements)
                {
                    foreach (var expr in SemanticExpressionWalk.All(stmt))
                    {
                        if (expr is SemanticExpression.Local loc)
                        {
                            normalReadLocals.Add(loc.Id);
                        }
                    }
                }
            }
        }

        var sawRethrowOrUnwind = false;
        var reachesNormalOrReturn = false;
        var readsStateField = false;
        while (pending.TryPop(out var id))
        {
            if (normal.Contains(id))
            {
                // Clang 常把编译器外层 fault 的异常尾汇进某块（可能经另一条 fault/清理路径在 normal 中可达）：
                // 形态 A：`if (exception == null) return false; switch (this.<>1__state) { ... } throw exception;`
                // 形态 B：直接进入状态清理并重抛 `switch (this.<>1__state) { ... } throw exception;`（全路径必重抛且无用户副作用）。
                if (caught.Count > 0 && IsSharedFaultEpilogue(id, caught, blocks, out var epilogueReadsState))
                {
                    sawRethrowOrUnwind = true;
                    readsStateField |= epilogueReadsState;
                }
                else
                {
                    // 处理器跳回正常流（例如空 `catch { }` 或 `catch { yield break; }` 跳到正常返回块）：
                    // 必然是吞并异常的用户 catch，绝不是只做清理并重抛的编译器 fault！
                    reachesNormalOrReturn = true;
                }

                continue;
            }

            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            // 臂太大：保守当作用户处理器，绝不可静默删掉大型用户 catch/finally！
            if (seen.Count > 1024)
            {
                return true;
            }

            foreach (var statement in block.Statements)
            {
                if (SyntheticNoreturn.IsTerminator(statement) || statement is SemanticStatement.Throw { RuntimeRaised: true })
                {
                    sawRethrowOrUnwind = true;
                    continue;
                }

                if (statement is SemanticStatement.Throw { Value: var thrown }
                    && (thrown is null || IsCaught(thrown)))
                {
                    sawRethrowOrUnwind = true;
                    continue;
                }

                if (statement is SemanticStatement.Assign { Value: var stored } spill && IsCaught(stored))
                {
                    if (spill.Target is SemanticExpression.Local holder)
                    {
                        caught.Add(holder.Id);
                        spilled.Add(holder.Id);
                    }

                    continue;
                }

                if (statement is SemanticStatement.Return)
                {
                    reachesNormalOrReturn = true;
                    if (statement is SemanticStatement.Return { Value: not null })
                    {
                        substantive = true;
                    }

                    continue;
                }

                var isStateFieldWrite = statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { Key.Name: { } stateField }
                    }
                    && stateField.Contains("1__state", StringComparison.Ordinal);

                // 用户代码只能通过 `yield break` 写 `<>1__state`，绝不可能读取 `<>1__state`：
                // 异常处理器内读取 `<>1__state` 分派清理（如 Clang 内联 `IDisposable.Dispose()` 的 `switch (__1__state)`）
                // 是编译器外层 `try/fault { Dispose(); }` 的决定性特征。
                IEnumerable<SemanticExpression> readExprs = isStateFieldWrite && statement is SemanticStatement.Assign stateAssign
                    ? SemanticExpressionWalk.All(stateAssign.Value)
                    : SemanticExpressionWalk.All(statement);
                foreach (var expr in readExprs)
                {
                    if (expr is SemanticExpression.Field { Key.Name: { } readStateName }
                        && readStateName.Contains("1__state", StringComparison.Ordinal))
                    {
                        readsStateField = true;
                    }
                }

                foreach (var expression in SemanticExpressionWalk.All(statement))
                {
                    switch (expression)
                    {
                        case SemanticExpression.Call { Method.Name: { } called, Receiver: var receiver }
                            when (called.EndsWith("IDisposable.Dispose", StringComparison.Ordinal) && IsMoveNextReceiver(receiver))
                                || CompilerGeneratedNames.IsIteratorFinallyMethod(called):
                            // 协议清理调用本身不是用户副作用，但绝不可因此立即 return false：
                            // 用户 `catch (Exception ex) { Log(ex); yield break; }` 同样会调 `<>m__FinallyN()` 和写 `<>1__state`！
                            break;
                        case SemanticExpression.Call { DisplayName: { } disp }
                            when disp.Contains("__cxa_", StringComparison.Ordinal)
                                || disp.Contains("_Unwind_", StringComparison.Ordinal)
                                || disp.Contains("il2cpp_codegen_rethrow", StringComparison.Ordinal):
                            if (disp.Contains("rethrow", StringComparison.Ordinal)
                                || disp.Contains("_Unwind_", StringComparison.Ordinal))
                            {
                                sawRethrowOrUnwind = true;
                            }

                            break;
                        case SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Lambda or SemanticExpression.Await:
                            substantive = true;
                            break;
                    }
                }

                substantive |= (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } && !isStateFieldWrite)
                    || (statement is SemanticStatement.Assign { Target: SemanticExpression.Local writtenLocal } && normalReadLocals.Contains(writtenLocal.Id))
                    || statement is SemanticStatement.StoreIntrinsic
                    || statement is SemanticStatement.Throw
                    || IsYield(statement);
            }

            // Clang 内联 `FinallyHelper` 析构尾时，异常块内常先判 `if (caught == null) return false; else { switch (this.<>1__state) ... throw caught; }`：
            // 经 `__cxa_begin_catch` 进入异常处理器时 `caught` 必非空，`null` 臂只是共享尾的死分支，若该臂仅无副作用返回则只沿非空臂继续分析。
            if (caught.Count > 0
                && block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch caughtCond
                && TryCaughtNullCheck(caughtCond, caught, out var nonNullSuccessor))
            {
                var nullSuccessor = nonNullSuccessor == caughtCond.TrueBlock
                    ? caughtCond.FalseBlock
                    : caughtCond.TrueBlock;
                if (IsTrivialReturnArm(nullSuccessor, blocks))
                {
                    pending.Push(nonNullSuccessor);
                    continue;
                }
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                pending.Push(successor);
            }
        }

        // 仅当处理器不落回正常流/return、以重抛/展开结束，且（无用户副作用，或属于内联 IDisposable.Dispose 的 `<>1__state` 分派清理）时，
        // 才是编译器的 `try/fault { Dispose(); }`！
        var isCompilerFault = !reachesNormalOrReturn && sawRethrowOrUnwind && (!substantive || readsStateField);
        if (isCompilerFault)
        {
            cookies.UnionWith(spilled);
            return false;
        }

        return true;

        static bool IsTrivialReturnArm(int startId, IReadOnlyDictionary<int, SemanticBlock> blockMap)
        {
            var seenArm = new HashSet<int>();
            var cur = startId;
            for (var hop = 0; hop < 8 && seenArm.Add(cur) && blockMap.TryGetValue(cur, out var blk); hop++)
            {
                foreach (var stmt in blk.Statements)
                {
                    switch (stmt)
                    {
                        case SemanticStatement.Return:
                            return true;
                        case SemanticStatement.Branch jump:
                            cur = jump.TargetBlock;
                            break;
                        case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Constant or SemanticExpression.Local }:
                            break;
                        default:
                            return false;
                    }
                }

                if (blk.Statements.LastOrDefault() is not SemanticStatement.Branch)
                {
                    return false;
                }
            }

            return false;
        }

        static bool IsSharedFaultEpilogue(
            int startId,
            HashSet<int> caughtIds,
            IReadOnlyDictionary<int, SemanticBlock> blockMap,
            out bool epilogueReadsState)
        {
            epilogueReadsState = false;
            // 形态 A：沿 `if (caught == null) goto normalExit else goto rethrowArm` 走进非空臂；
            // 形态 B：本身就是无返回、全路径以重抛 caught/unwind 结束且仅含状态分派清理（或无用户副作用）的共享 fault 尾。
            var visited = new HashSet<int>();
            var current = startId;
            var armStart = startId;
            for (var hop = 0; hop < 8 && visited.Add(current) && blockMap.TryGetValue(current, out var blk); hop++)
            {
                if (blk.Statements.Length == 1 && blk.Statements[0] is SemanticStatement.Branch jump)
                {
                    current = jump.TargetBlock;
                    continue;
                }

                if (blk.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch cond
                    && TryCaughtNullCheck(cond, caughtIds, out var nonNullArm))
                {
                    armStart = nonNullArm;
                }
                else
                {
                    armStart = current;
                }

                break;
            }

            var armSeen = new HashSet<int>();
            var armWork = new Stack<int>();
            armWork.Push(armStart);
            var sawThrow = false;
            var armSubstantive = false;
            var armReadsState = false;
            while (armWork.TryPop(out var bid))
            {
                if (!armSeen.Add(bid))
                {
                    continue;
                }

                if (armSeen.Count > 64 || !blockMap.TryGetValue(bid, out var armBlk))
                {
                    return false;
                }

                var hasExit = false;
                foreach (var stmt in armBlk.Statements)
                {
                    if (stmt is SemanticStatement.Return)
                    {
                        return false;
                    }

                    if (SyntheticNoreturn.IsTerminator(stmt) || stmt is SemanticStatement.Throw { RuntimeRaised: true })
                    {
                        sawThrow = true;
                        hasExit = true;
                        continue;
                    }

                    if (stmt is SemanticStatement.Throw { Value: var thrown })
                    {
                        if (thrown is null
                            || thrown is SemanticExpression.Local loc && caughtIds.Contains(loc.Id)
                            || Structuring.StructuredCxxPersonality.IsCaughtException(thrown))
                        {
                            sawThrow = true;
                            hasExit = true;
                            continue;
                        }

                        // 抛出非 caught 的全新异常是用户逻辑，不是 fault 重抛。
                        return false;
                    }

                    var isStateWrite = stmt is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field { Key.Name: { } sf }
                        }
                        && sf.Contains("1__state", StringComparison.Ordinal);
                    IEnumerable<SemanticExpression> readExprs = isStateWrite && stmt is SemanticStatement.Assign sa
                        ? SemanticExpressionWalk.All(sa.Value)
                        : SemanticExpressionWalk.All(stmt);
                    foreach (var expr in readExprs)
                    {
                        if (expr is SemanticExpression.Field { Key.Name: { } rsf }
                            && rsf.Contains("1__state", StringComparison.Ordinal))
                        {
                            armReadsState = true;
                        }
                    }

                    foreach (var expr in SemanticExpressionWalk.All(stmt))
                    {
                        switch (expr)
                        {
                            case SemanticExpression.Call { Method.Name: { } called, Receiver: var receiver }
                                when (called.EndsWith("IDisposable.Dispose", StringComparison.Ordinal) && IsMoveNextReceiver(receiver))
                                    || CompilerGeneratedNames.IsIteratorFinallyMethod(called):
                                break;
                            case SemanticExpression.Call { DisplayName: { } disp }
                                when disp.Contains("__cxa_", StringComparison.Ordinal)
                                    || disp.Contains("_Unwind_", StringComparison.Ordinal)
                                    || disp.Contains("il2cpp_codegen_rethrow", StringComparison.Ordinal):
                                if (disp.Contains("rethrow", StringComparison.Ordinal)
                                    || disp.Contains("_Unwind_", StringComparison.Ordinal))
                                {
                                    sawThrow = true;
                                }

                                break;
                            case SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Lambda or SemanticExpression.Await:
                                armSubstantive = true;
                                break;
                        }
                    }

                    if ((stmt is SemanticStatement.Assign { Target: not SemanticExpression.Local } && !isStateWrite)
                        || stmt is SemanticStatement.StoreIntrinsic
                        || IsYield(stmt))
                    {
                        armSubstantive = true;
                    }
                }

                var succs = SemanticReachability.StatementSuccessors(armBlk).ToList();
                if (succs.Count == 0 && !hasExit)
                {
                    return false;
                }

                foreach (var succ in succs)
                {
                    armWork.Push(succ);
                }
            }

            epilogueReadsState = armReadsState;
            return sawThrow && (!armSubstantive || armReadsState);
        }

        static bool TryCaughtNullCheck(
            SemanticStatement.ConditionalBranch cond,
            HashSet<int> caughtIds,
            out int nonNullArm)
        {
            nonNullArm = 0;
            var c = cond.Condition;
            while (c is SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var inner })
            {
                c = inner;
            }

            if (c is SemanticExpression.Local loc && caughtIds.Contains(loc.Id))
            {
                nonNullArm = cond.TrueBlock;
                return true;
            }

            if (c is SemanticExpression.Unary { Operator: "!", Operand: var neg })
            {
                while (neg is SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var ni })
                {
                    neg = ni;
                }

                if (neg is SemanticExpression.Local nloc && caughtIds.Contains(nloc.Id))
                {
                    nonNullArm = cond.FalseBlock;
                    return true;
                }
            }

            if (c is SemanticExpression.Binary { Operator: ("==" or "!=") and var op, Left: var left, Right: var right })
            {
                var leftCaught = left is SemanticExpression.Local ll && caughtIds.Contains(ll.Id);
                var rightCaught = right is SemanticExpression.Local rl && caughtIds.Contains(rl.Id);
                var leftNull = left is SemanticExpression.Constant { Value: null } || (SemanticConstants.TryInt64(left, out var lb) && lb == 0);
                var rightNull = right is SemanticExpression.Constant { Value: null } || (SemanticConstants.TryInt64(right, out var rb) && rb == 0);
                if ((leftCaught && rightNull) || (rightCaught && leftNull))
                {
                    nonNullArm = op == "==" ? cond.FalseBlock : cond.TrueBlock;
                    return true;
                }
            }

            return false;
        }
    }
}
