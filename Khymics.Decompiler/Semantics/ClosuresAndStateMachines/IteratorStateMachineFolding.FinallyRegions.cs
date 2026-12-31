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
/// 对不上时保留原始状态机。仅复制正常路径的清理代码会丢掉异常退出时的清理。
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

    private static SemanticMethod? RestoreFinallyRegions(
        SemanticMethod moveNext,
        IClosureMethodResolver closures,
        Structuring.ISwitchStructureProvider? switches,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        var machine = machineType ?? moveNext.Method.DeclaringType;
        var bodies = new Dictionary<string, SemanticMethod?>(StringComparer.Ordinal);
        SemanticMethod? Body(string name)
        {
            if (!bodies.TryGetValue(name, out var body))
            {
                body = closures.ResolveClosure(FinallyUsage(machine, name), machine);
                if (body is not null)
                {
                    body = JointSolver.UnifiedStateMachineReducer.NormalizeFgsFieldData(body, fields);
                }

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
        // 还有没换进来的 finally 调用（体取不到）：哪里离开帧说不全，不凭剩下的那些拼 try。
        if (inlined.Blocks.SelectMany(block => block.Statements).Any(IsFinallyCall))
        {
            if (TraceFinallyRegions)
            {
                Console.Error.WriteLine($"[iterator finally] {moveNext.Method}: 不还原 try 区域：还有没换进来的 finally 调用");
            }

            return null;
        }

        if (!inlined.Blocks.SelectMany(block => block.Statements).Any(statement =>
                TryFrameStateWrite(statement, out var state) && state <= -3))
        {
            return copies.Count == 0 ? inlined : null;
        }

        var yieldStates = MapYieldStates(inlined, machine, fields);
        var resumes = MapStateResumes(inlined, StateLocals(inlined), yieldStates.Values, switches, machine, fields);
        var disposeMap = ExtractDisposeFinallyMap(machine, inlined, yieldStates.Values, closures, switches, fields);
        if (AnalyzeFinallyFrames(inlined, yieldStates, resumes, copies, Body, disposeMap, out var reason) is not { } frames)
        {
            if (TraceFinallyRegions)
            {
                Console.Error.WriteLine($"[iterator finally] {moveNext.Method}: 不还原 try 区域：{reason}");
            }

            return null;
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

            current = SemanticReachability.WithBlocks(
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
                        Value: SemanticExpression.Call { Method: { Name: { } called } target, Arguments.IsDefaultOrEmpty: true } call
                    }
                    && CompilerGeneratedNames.IsIteratorFinallyMethod(called)
                    && body(called) is { } resolved
                    && MatchesFinallyBody(machine, call.Receiver, target, resolved.Method))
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

    internal static bool MatchesFinallyBody(
        TypeKey machine,
        SemanticExpression? receiver,
        MethodKey target,
        MethodKey resolved)
    {
        if (!string.Equals(target.Name, resolved.Name, StringComparison.Ordinal)
            || !string.Equals(machine.Assembly, target.DeclaringType.Assembly, StringComparison.OrdinalIgnoreCase)
            || !string.Equals(machine.Assembly, resolved.DeclaringType.Assembly, StringComparison.OrdinalIgnoreCase))
        {
            return false;
        }

        if (target.Token is { } token && resolved.Token is { } bodyToken)
        {
            // 泛型共享的调用点和方法体可能用不同的类型键。MethodDef 只在所属模块内唯一。
            return token is > 0x06000000 and < 0x07000000
                && token == bodyToken
                && !string.IsNullOrWhiteSpace(machine.Assembly)
                && (TypeKey.SameDefinition(target.DeclaringType, machine)
                    || receiver is SemanticExpression.Parameter { Index: -1 });
        }

        return TypeKey.SameDefinition(target.DeclaringType, machine)
            && TypeKey.SameDefinition(resolved.DeclaringType, machine);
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
        Structuring.ISwitchStructureProvider? switches,
        IInstanceFieldLookup? fields = null)
    {
        var map = new Dictionary<int, List<string>>();
        var disposeMethod = closures.ResolveClosure(FinallyUsage(machine, "System.IDisposable.Dispose"), machine)
            ?? closures.ResolveClosure(FinallyUsage(machine, "Dispose"), machine);
        if (disposeMethod is null || disposeMethod.Blocks.Count == 0)
        {
            return map;
        }

        disposeMethod = JointSolver.UnifiedStateMachineReducer.NormalizeFgsFieldData(disposeMethod, fields);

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
        var localExprs = new Dictionary<int, SemanticExpression>();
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
                    localExprs[target.Id] = value;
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
                    if (EvaluateDisposeStateCondition(cond.Condition, stateLocals, localExprs, currentState) is { } taken)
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

    private static bool? EvaluateDisposeStateCondition(
        SemanticExpression condition,
        IReadOnlySet<int> stateLocals,
        IReadOnlyDictionary<int, SemanticExpression> localExprs,
        int state)
    {
        if (condition is SemanticExpression.Unary { Operator: "!", Operand: var inner })
        {
            return EvaluateDisposeStateCondition(inner, stateLocals, localExprs, state) is { } v ? !v : null;
        }

        if (condition is SemanticExpression.Binary { Operator: "&&", Left: var al, Right: var ar })
        {
            return EvaluateDisposeStateCondition(al, stateLocals, localExprs, state) is { } lv
                && EvaluateDisposeStateCondition(ar, stateLocals, localExprs, state) is { } rv
                ? lv && rv
                : null;
        }

        if (condition is SemanticExpression.Binary { Operator: "||", Left: var ol, Right: var or })
        {
            return EvaluateDisposeStateCondition(ol, stateLocals, localExprs, state) is { } lv
                && EvaluateDisposeStateCondition(or, stateLocals, localExprs, state) is { } rv
                ? lv || rv
                : null;
        }

        if (condition is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u", Left: var left, Right: var right } bin)
        {
            if (SemanticConstants.TryInt64(right, out var zeroR)
                && zeroR == 0
                && UnwrapDisposeCompare(left, localExprs) is var (cmpL, cmpR)
                && TryEvalDisposeStateExpr(cmpL, stateLocals, localExprs, state, out var clv)
                && TryEvalDisposeStateExpr(cmpR, stateLocals, localExprs, state, out var crv))
            {
                return EvalDisposeRelOp(bin.Operator, clv, crv);
            }

            if (TryEvalDisposeStateExpr(left, stateLocals, localExprs, state, out var lv)
                && TryEvalDisposeStateExpr(right, stateLocals, localExprs, state, out var rv))
            {
                return EvalDisposeRelOp(bin.Operator, lv, rv);
            }
        }

        if (condition is SemanticExpression.RuntimeIntrinsic
            {
                Name: var condIntrinsic,
                Arguments: [var condFlags]
            }
            && condIntrinsic.StartsWith("arm64.condition.", StringComparison.Ordinal))
        {
            var mappedOp = condIntrinsic["arm64.condition.".Length..] switch
            {
                "eq" => "==",
                "ne" => "!=",
                "lt" => "<",
                "le" => "<=",
                "gt" => ">",
                "ge" => ">=",
                "hi" => ">u",
                "ls" => "<=u",
                "hs" or "cs" => ">=u",
                "lo" or "cc" => "<u",
                "mi" => "<",
                "pl" => ">=",
                _ => null
            };
            if (mappedOp is not null
                && UnwrapDisposeCompare(condFlags, localExprs) is var (acmpL, acmpR)
                && TryEvalDisposeStateExpr(acmpL, stateLocals, localExprs, state, out var aclv)
                && TryEvalDisposeStateExpr(acmpR, stateLocals, localExprs, state, out var acrv))
            {
                return EvalDisposeRelOp(mappedOp, aclv, acrv);
            }
        }

        if (TryEvalDisposeStateExpr(condition, stateLocals, localExprs, state, out var single))
        {
            return single != 0;
        }

        return null;
    }

    private static (SemanticExpression Left, SemanticExpression Right)? UnwrapDisposeCompare(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> localExprs)
    {
        var cur = expr;
        for (var d = 0; d < 4 && cur is SemanticExpression.Local loc && localExprs.TryGetValue(loc.Id, out var next); d++)
        {
            cur = next;
        }

        return cur switch
        {
            SemanticExpression.Binary { Operator: "compare" or "arm64.cmp" or "arm64.nzcv.compare" or "arm64.nzcv.subtract", Left: var l, Right: var r } => (l, r),
            SemanticExpression.RuntimeIntrinsic { Name: "compare" or "arm64.cmp" or "arm64.nzcv.compare" or "arm64.nzcv.subtract", Arguments: [var al, var ar] } => (al, ar),
            _ => null
        };
    }

    private static bool? EvalDisposeRelOp(string op, long lv, long rv) =>
        op switch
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

    private static bool TryEvalDisposeStateExpr(
        SemanticExpression expression,
        IReadOnlySet<int> stateLocals,
        IReadOnlyDictionary<int, SemanticExpression> localExprs,
        int state,
        out long value,
        int depth = 0)
    {
        if (depth > 8)
        {
            value = 0;
            return false;
        }

        switch (expression)
        {
            case SemanticExpression.Constant c when SemanticConstants.TryInt64(c, out value):
                return true;
            case SemanticExpression.Field { Key.Name: { } name } when name.Contains("1__state", StringComparison.Ordinal):
                value = state;
                return true;
            case SemanticExpression.Local loc when localExprs.TryGetValue(loc.Id, out var def)
                && !(def is SemanticExpression.Field { Key.Name: var fn } && fn.Contains("1__state", StringComparison.Ordinal))
                && TryEvalDisposeStateExpr(def, stateLocals, localExprs, state, out value, depth + 1):
                return true;
            case SemanticExpression.Local loc when stateLocals.Contains(loc.Id):
                value = state;
                return true;
            case SemanticExpression.Unary { Operator: "copy" or "cast" or "sign_extend" or "zero_extend" or "truncate", Operand: var inner }:
                return TryEvalDisposeStateExpr(inner, stateLocals, localExprs, state, out value, depth + 1);
            case SemanticExpression.Binary { Operator: "+" or "add", Left: var l, Right: var r }
                when TryEvalDisposeStateExpr(l, stateLocals, localExprs, state, out var lv, depth + 1)
                    && TryEvalDisposeStateExpr(r, stateLocals, localExprs, state, out var rv, depth + 1):
                value = unchecked((int)(lv + rv));
                return true;
            case SemanticExpression.Binary { Operator: "-" or "sub", Left: var l, Right: var r }
                when TryEvalDisposeStateExpr(l, stateLocals, localExprs, state, out var lv, depth + 1)
                    && TryEvalDisposeStateExpr(r, stateLocals, localExprs, state, out var rv, depth + 1):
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
            var pointerBits = TargetAbiDescriptor.For(method.Abi ?? source.Abi).PointerBits;
            var wrapper = new SemanticExpression.Local(nextLocal++, null, new TypeConstraint.Unknown(evidence), evidence);
            var caught = new SemanticExpression.Local(nextLocal++, null, new TypeConstraint.Integer(pointerBits, Signedness.Unknown, evidence), evidence);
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

        return SemanticReachability.WithBlocks(method, result);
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

        var dropped = SemanticReachability.WithBlocks(
            moveNext,
            moveNext.Blocks.Select(block => block.ExceptionSuccessors.IsDefaultOrEmpty || block.ExceptionSuccessors.All(user.Contains)
                ? block
                : block with { ExceptionSuccessors = [.. block.ExceptionSuccessors.Where(user.Contains)] }));
        return ClearFaultCookies(SemanticReachability.KeepReachable(dropped, new Dictionary<int, SemanticBlock>()), cookies);
    }

    /// <summary>
    /// 摘掉的处理器把接住的异常存进一颗局部（FinallyHelper 的 <c>m_Exception</c>；老版本的 <c>__last_unhandled_exception</c>），
    /// 正常路与重抛共享出口时，先在检查点证明局部只可能为零，再收窄控制流。
    /// 必须在传播 finally 帧之前更新后继，否则会把正常返回也算作一次异常清理。
    /// </summary>
    internal static SemanticMethod ClearFaultCookies(SemanticMethod method, IReadOnlySet<int> cookies)
    {
        if (cookies.Count == 0)
        {
            return method;
        }

        var flow = new ReachingDefinitions(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            var index = block.Statements.Length - 1;
            bool IsCleared(int local) =>
                cookies.Contains(local)
                && flow.TryResolve(local, (block.Id, index), out var value)
                && (value is SemanticExpression.Constant { Value: null }
                    || SemanticConstants.TryInt64(value, out var bits) && bits == 0);
            if (TryCaughtNullCheck(branch, IsCleared, out var nonNull))
            {
                var target = branch.TrueBlock == nonNull ? branch.FalseBlock : branch.TrueBlock;
                rewritten[block.Id] = block with
                {
                    Statements = block.Statements.SetItem(index, new SemanticStatement.Branch(target, branch.Evidence))
                };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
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

                if (statement is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown" or "store.compound",
                        Arguments: [var spilledCaught, ..]
                    }
                    && IsCaught(spilledCaught))
                {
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
                        case SemanticExpression.Call { Method: { Name: { } called, DeclaringType: var declType }, Receiver: var receiver }
                            when (called.EndsWith("IDisposable.Dispose", StringComparison.Ordinal)
                                    && (IsMoveNextReceiver(receiver) || DisplayClassLambdaFolding.IsStateMachineName(declType.Name)))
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
                && TryCaughtNullCheck(caughtCond, caught.Contains, out var nonNullSuccessor))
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
                    && TryCaughtNullCheck(cond, caughtIds.Contains, out var nonNullArm))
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
                            case SemanticExpression.Call { Method: { Name: { } called, DeclaringType: var declType }, Receiver: var receiver }
                                when (called.EndsWith("IDisposable.Dispose", StringComparison.Ordinal)
                                        && (IsMoveNextReceiver(receiver) || DisplayClassLambdaFolding.IsStateMachineName(declType.Name)))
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

                    var isCaughtSpill = stmt is SemanticStatement.StoreIntrinsic
                        {
                            Name: "store.unknown" or "store.compound",
                            Arguments: [var spilledCaught, ..]
                        }
                        && (spilledCaught is SemanticExpression.Local cl && caughtIds.Contains(cl.Id)
                            || Structuring.StructuredCxxPersonality.IsCaughtException(spilledCaught)
                            || Structuring.StructuredCxxPersonality.IsBeginCatch(spilledCaught));
                    if ((stmt is SemanticStatement.Assign { Target: not SemanticExpression.Local } && !isStateWrite)
                        || (stmt is SemanticStatement.StoreIntrinsic && !isCaughtSpill)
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

    }

    private static bool TryCaughtNullCheck(
        SemanticStatement.ConditionalBranch cond,
        Func<int, bool> isCookie,
        out int nonNullArm)
    {
        static bool IsNull(SemanticExpression value) =>
            value is SemanticExpression.Constant { Value: null }
            || SemanticConstants.TryInt64(value, out var bits) && bits == 0;

        var condition = cond.Condition;
        var positive = true;
        while (condition is SemanticExpression.Unary { Operator: "copy" or "cast" or "!" } unary)
        {
            if (unary.Operator == "!")
            {
                positive = !positive;
            }

            condition = unary.Operand;
        }

        if (condition is SemanticExpression.Binary { Operator: "==" or "!=" } comparison)
        {
            positive ^= comparison.Operator == "==";
            condition = IsNull(comparison.Left) ? comparison.Right
                : IsNull(comparison.Right) ? comparison.Left
                : condition;
        }

        nonNullArm = positive ? cond.TrueBlock : cond.FalseBlock;
        return condition is SemanticExpression.Local local && isCookie(local.Id);
    }

    /// <summary>
    /// 消除 Clang SimplifyCFG 为合并多条 <c>yield return</c> 出口与正常顺落路径而插入的纯常量布尔路由块
    /// （如 <c>B_route: if (!flag2) goto B_body; else goto B_yieldTail;</c>，其中每条前驱入边上的 <c>flag2</c> 均为确定常量 <c>0</c> 或 <c>1</c>）。
    /// 将各前驱直接重定向至其对应目标块，使下游 <see cref="SplitMergedYieldsOnce"/> 能无阻碍地拆分各 <c>yield</c> 状态臂。
    /// </summary>
    private static SemanticMethod ThreadConstantBooleanRouters(SemanticMethod method)
    {
        if (method.Blocks.Count < 3)
        {
            return method;
        }

        var current = method;
        for (var round = 0; round < 4; round++)
        {
            var blocks = current.Blocks.ToDictionary(b => b.Id);
            var predecessors = StatementPredecessors(current);
            var replaced = new Dictionary<int, SemanticBlock>();
            foreach (var block in current.Blocks)
            {
                if (block.Id == current.EntryBlockId
                    || !block.ExceptionSuccessors.IsEmpty
                    || block.Statements.Length == 0
                    || block.Statements[^1] is not SemanticStatement.ConditionalBranch cond
                    || cond.TrueBlock == block.Id
                    || cond.FalseBlock == block.Id
                    || cond.TrueBlock == cond.FalseBlock)
                {
                    continue;
                }

                var pureCopiesOnly = true;
                for (var i = 0; i < block.Statements.Length - 1; i++)
                {
                    if (block.Statements[i] is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local,
                            Value: SemanticExpression.Local
                        })
                    {
                        pureCopiesOnly = false;
                        break;
                    }
                }

                if (!pureCopiesOnly
                    || !TryExtractBooleanRouterLocal(cond, block.Statements.AsSpan(0, block.Statements.Length - 1), out var flagLocalId, out var nonZeroTarget, out var zeroTarget))
                {
                    continue;
                }

                if (!predecessors.TryGetValue(block.Id, out var rawPreds))
                {
                    continue;
                }

                var distinctPreds = rawPreds.Distinct().ToList();
                if (distinctPreds.Count < 2
                    || distinctPreds.Any(p => p == block.Id || replaced.ContainsKey(p) || !blocks.ContainsKey(p)))
                {
                    continue;
                }

                var targetsByPred = new Dictionary<int, int>(distinctPreds.Count);
                var allResolved = true;
                foreach (var predId in distinctPreds)
                {
                    var budget = 128;
                    var vals = EvalRouterLocalAtBlockEnd(predId, flagLocalId, blocks, predecessors, [], ref budget);
                    if (vals is null || vals.Count == 0)
                    {
                        allResolved = false;
                        break;
                    }

                    var anyZero = vals.Contains(0);
                    var anyNonZero = vals.Any(v => v != 0);
                    if (anyZero && anyNonZero)
                    {
                        allResolved = false;
                        break;
                    }

                    targetsByPred[predId] = anyNonZero ? nonZeroTarget : zeroTarget;
                }

                if (!allResolved)
                {
                    continue;
                }

                foreach (var (predId, targetId) in targetsByPred)
                {
                    var predBlock = replaced.GetValueOrDefault(predId) ?? blocks[predId];
                    replaced[predId] = Retarget(predBlock, block.Id, targetId);
                }

                break;
            }

            if (replaced.Count == 0)
            {
                break;
            }

            current = SemanticReachability.KeepReachable(current, replaced);
        }

        return current;

        static bool TryExtractBooleanRouterLocal(
            SemanticStatement.ConditionalBranch cond,
            ReadOnlySpan<SemanticStatement> prefixCopies,
            out int localId,
            out int nonZeroTarget,
            out int zeroTarget)
        {
            localId = -1;
            nonZeroTarget = cond.TrueBlock;
            zeroTarget = cond.FalseBlock;

            var expr = cond.Condition;
            var positive = true;
            while (expr is SemanticExpression.Unary
                {
                    Operator: "!" or "copy" or "cast" or "zero_extend" or "sign_extend" or "truncate",
                    Operand: var inner
                } u)
            {
                if (u.Operator == "!")
                {
                    positive = !positive;
                }

                expr = inner;
            }

            if (expr is SemanticExpression.Binary { Operator: "==" or "!=", Left: var bl, Right: var br } cmp)
            {
                if (IsZeroOrFalse(br))
                {
                    positive ^= cmp.Operator == "==";
                    expr = bl;
                }
                else if (IsZeroOrFalse(bl))
                {
                    positive ^= cmp.Operator == "==";
                    expr = br;
                }
                else if (IsOneOrTrue(br) && bl.Type is TypeConstraint.Integer { Width: 1 })
                {
                    positive ^= cmp.Operator == "!=";
                    expr = bl;
                }
                else if (IsOneOrTrue(bl) && br.Type is TypeConstraint.Integer { Width: 1 })
                {
                    positive ^= cmp.Operator == "!=";
                    expr = br;
                }
            }

            while (expr is SemanticExpression.Unary
                {
                    Operator: "copy" or "cast" or "zero_extend" or "sign_extend" or "truncate",
                    Operand: var inner2
                })
            {
                expr = inner2;
            }

            if (expr is not SemanticExpression.Local loc)
            {
                return false;
            }

            var traced = loc.Id;
            for (var i = prefixCopies.Length - 1; i >= 0; i--)
            {
                if (prefixCopies[i] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local dst,
                        Value: SemanticExpression.Local src
                    } && dst.Id == traced)
                {
                    traced = src.Id;
                }
            }

            localId = traced;
            nonZeroTarget = positive ? cond.TrueBlock : cond.FalseBlock;
            zeroTarget = positive ? cond.FalseBlock : cond.TrueBlock;
            return true;

            static bool IsZeroOrFalse(SemanticExpression e) =>
                e is SemanticExpression.Constant { Value: false }
                || (SemanticConstants.TryInt64(e, out var v) && v == 0);

            static bool IsOneOrTrue(SemanticExpression e) =>
                e is SemanticExpression.Constant { Value: true }
                || (SemanticConstants.TryInt64(e, out var v) && v == 1);
        }

        static HashSet<long>? EvalRouterLocalAtBlockEnd(
            int blockId,
            int local,
            IReadOnlyDictionary<int, SemanticBlock> blocks,
            IReadOnlyDictionary<int, List<int>> predecessors,
            HashSet<(int Block, int Local)> visiting,
            ref int budget)
        {
            if (--budget < 0
                || !blocks.TryGetValue(blockId, out var block)
                || !visiting.Add((blockId, local)))
            {
                return null;
            }

            var traced = local;
            HashSet<long>? result = null;
            var foundInBlock = false;
            for (var i = block.Statements.Length - 1; i >= 0; i--)
            {
                if (block.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: var val }
                    || dst.Id != traced)
                {
                    continue;
                }

                var unwrapped = val;
                while (unwrapped is SemanticExpression.Unary
                    {
                        Operator: "copy" or "cast" or "zero_extend" or "sign_extend" or "truncate",
                        Operand: var inner
                    })
                {
                    unwrapped = inner;
                }

                if (unwrapped is SemanticExpression.Local nextLoc)
                {
                    traced = nextLoc.Id;
                    continue;
                }

                if (unwrapped is SemanticExpression.Constant { Value: bool b })
                {
                    result = [b ? 1L : 0L];
                }
                else if (SemanticConstants.TryInt64(unwrapped, out var lit))
                {
                    result = [lit];
                }
                else if (unwrapped is SemanticExpression.RuntimeIntrinsic { Name: "Default" })
                {
                    result = [0L];
                }

                foundInBlock = true;
                break;
            }

            if (!foundInBlock && predecessors.TryGetValue(blockId, out var preds) && preds.Count > 0)
            {
                var merged = new HashSet<long>();
                var ok = true;
                foreach (var pred in preds.Distinct())
                {
                    var sub = EvalRouterLocalAtBlockEnd(pred, traced, blocks, predecessors, visiting, ref budget);
                    if (sub is null || sub.Count == 0)
                    {
                        ok = false;
                        break;
                    }

                    merged.UnionWith(sub);
                }

                if (ok)
                {
                    result = merged;
                }
            }

            visiting.Remove((blockId, local));
            return result;
        }
    }

    private sealed record MachineStructSlot(
        long Offset,
        int Size,
        TypeKey StructType,
        SemanticExpression.Field Field);

    /// <summary>
    /// 规范化状态机实例（<paramref name="machineType"/>）上值类型字段的字节偏移访存与多层级/块拷贝 <c>&lt;&gt;2__current</c> 构造：
    /// <list type="number">
    /// <item>将指向已提升局部结构体字段（<c>&lt;x&gt;5__N</c>、<c>&lt;&gt;7__wrapN</c>）或捕获值类型形参（如 <c>edge</c>）的
    /// <c>ptr.add(off, this)</c>、<c>load/store.compound</c> 与 <c>CopyBlockUnaligned</c> 归位到对应状态机字段表达式上，杜绝状态机 <c>this</c> 泄漏进宿主；</item>
    /// <item>将分片写入值类型 <c>this.&lt;&gt;2__current</c>（多层级子字段写、<c>store.compound</c>、<c>CopyBlockUnaligned</c>）
    /// 归约为整颗源结构体拷贝或局部结构体临时量构造后的一次 <c>this.&lt;&gt;2__current = tmp</c>，确保在 <see cref="SplitMergedYields"/> 前即具备标准单点 <c>current</c> 写。</item>
    /// </list>
    /// </summary>
    private static SemanticMethod NormalizeStateMachineStructAccesses(
        SemanticMethod moveNext,
        TypeKey? machineType,
        TypeKey irMachineType,
        IInstanceFieldLookup? fields,
        IReadOnlyDictionary<string, SemanticExpression> captures)
    {
        if (machineType is not { Name.Length: > 0 } machine
            || !(DisplayClassLambdaFolding.IsStateMachineName(machine.Name)
                || DisplayClassLambdaFolding.IsStateMachineName(CompilerGeneratedNames.NestedSimpleName(machine.Name))
                || (fields as IStateMachineAttributeLookup)?.IsCompilerStateMachineType(machine, out _) == true))
        {
            return moveNext;
        }

        var effectiveIrOwner = string.IsNullOrEmpty(irMachineType.Name) ? machine : irMachineType;
        var ev = moveNext.Blocks.SelectMany(b => b.Statements).Select(s => s.Evidence).FirstOrDefault() ?? EvidenceSet.Empty;
        var smSelf = moveNext.Parameters.FirstOrDefault(p => p.Index == -1)
            ?? new SemanticExpression.Parameter(-1, "this", new TypeConstraint.ManagedReference(effectiveIrOwner, ev), ev);

        var currentAfterZeroSplit = SplitMergedMachineFieldZeroStores(moveNext, machine, effectiveIrOwner, smSelf, fields);

        SemanticExpression.Field? currentField = null;
        TypeKey currentStructType = default;
        long? currentOffset = null;
        int? currentSize = null;
        var otherSlotsByName = new Dictionary<string, MachineStructSlot>(StringComparer.Ordinal);

        void RegisterCandidateField(FieldKey key, TypeConstraint type, long? explicitOffset = null)
        {
            if (type is not TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } st }
                || FactDbSemanticAdapters.IsPrimitiveValueType(st)
                || (st.Namespace == "System" && st.Name is "Void" or "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16"
                    or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr" or "Single" or "Double" or "Char"))
            {
                return;
            }

            var lookupKey = TypeKey.SameDefinition(key.DeclaringType, machine) ? key : key with { DeclaringType = machine };
            var irKey = TypeKey.SameDefinition(key.DeclaringType, effectiveIrOwner) ? key : key with { DeclaringType = effectiveIrOwner };
            var fieldExpr = new SemanticExpression.Field(irKey, smSelf, false, type, ev);
            var off = explicitOffset
                ?? fields?.InstanceFieldOffset(machine, lookupKey, machine)
                ?? fields?.InstanceFieldOffset(lookupKey);
            var size = fields?.UnboxedInstanceSize(st, machine);

            if (CompilerGeneratedNames.IsIteratorCurrentField(irKey.Name))
            {
                currentField ??= fieldExpr;
                currentStructType = st;
                currentOffset ??= off;
                currentSize ??= size;
                return;
            }

            if (CompilerGeneratedNames.IsIteratorStateField(irKey.Name)
                || CompilerGeneratedNames.IsStateMachineField(irKey.Name)
                || CompilerGeneratedNames.IsOuterThisField(irKey.Name))
            {
                return;
            }

            var norm = CompilerGeneratedNames.Normalize(irKey.Name);
            var isHoistedOrCaptured = StartsZeroed(norm)
                || captures.ContainsKey(irKey.Name)
                || captures.ContainsKey(norm)
                || fields is IStateMachineAttributeLookup;
            if (isHoistedOrCaptured && off is >= 0 && size is > 0)
            {
                otherSlotsByName.TryAdd(irKey.Name, new MachineStructSlot(off.Value, size.Value, st, fieldExpr));
            }
        }

        if (fields?.CompleteUnboxedInstanceFields(machine, machine) is { Count: > 0 } declaredFields)
        {
            foreach (var (declOff, binding) in declaredFields)
            {
                RegisterCandidateField(binding.Key, binding.Type, declOff);
            }
        }

        if (currentField is null && fields is not null)
        {
            var curBind = fields.FindInstanceFieldByName(machine, "<>2__current", machine)
                ?? fields.FindInstanceFieldByName(machine, "$current", machine)
                ?? fields.FindInstanceFieldByName(machine, "__2__current", machine);
            if (curBind is not null)
            {
                RegisterCandidateField(curBind.Key, curBind.Type);
            }
        }

        foreach (var expr in currentAfterZeroSplit.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expr is SemanticExpression.Field fld && IsOwnStateMachineField(fld))
            {
                RegisterCandidateField(fld.Key, fld.Type);
            }
        }

        var otherSlots = otherSlotsByName.Values.OrderBy(s => s.Offset).ToList();
        var currentMethod = currentAfterZeroSplit;
        if (otherSlots.Count > 0)
        {
            currentMethod = RebaseMachineStructFieldOffsets(currentMethod, otherSlots, machine, fields);
        }

        if (currentField is not null)
        {
            currentMethod = NormalizeStructCurrentWrites(
                currentMethod,
                currentField,
                currentStructType,
                currentOffset,
                currentSize);
        }

        return currentMethod;
    }

    private static SemanticMethod SplitMergedMachineFieldZeroStores(
        SemanticMethod method,
        TypeKey metadataMachine,
        TypeKey irMachine,
        SemanticExpression.Parameter smSelf,
        IInstanceFieldLookup? fields)
    {
        if (fields is null)
        {
            return method;
        }

        var singleDefs = SemanticDefinitions.Collect(method);
        var allAssignsByLocal = new Dictionary<int, List<SemanticExpression>>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs })
            {
                if (!allAssignsByLocal.TryGetValue(target.Id, out var list))
                {
                    allAssignsByLocal[target.Id] = list = [];
                }

                list.Add(rhs);
            }
        }

        bool TryResolveDirectFieldBinding(SemanticExpression rhs, out InstanceFieldBinding binding)
        {
            binding = null!;
            if (TryResolveMachineThisByteOffset(rhs, singleDefs, out var off)
                && off > 0
                && fields.FindInstanceField(metadataMachine, off, metadataMachine) is { Key.Name: { Length: > 0 } fname } found
                && !CompilerGeneratedNames.IsIteratorCurrentField(fname)
                && !CompilerGeneratedNames.IsIteratorStateField(fname)
                && (StartsZeroed(CompilerGeneratedNames.Normalize(fname)) || fields is IStateMachineAttributeLookup)
                && !CompilerGeneratedNames.IsOuterThisField(fname))
            {
                binding = found;
                return true;
            }

            return false;
        }

        var candidateLocals = allAssignsByLocal.Keys.ToHashSet();
        var changedClosure = true;
        while (changedClosure)
        {
            changedClosure = false;
            foreach (var locId in candidateLocals.ToList())
            {
                var ok = true;
                foreach (var rhs in allAssignsByLocal[locId])
                {
                    if (TryResolveDirectFieldBinding(rhs, out _))
                    {
                        continue;
                    }

                    if (UnwrapProtocolReturnOrCast(rhs) is SemanticExpression.Local copiedLoc
                        && candidateLocals.Contains(copiedLoc.Id))
                    {
                        continue;
                    }

                    ok = false;
                    break;
                }

                if (!ok)
                {
                    candidateLocals.Remove(locId);
                    changedClosure = true;
                }
            }
        }

        if (candidateLocals.Count == 0)
        {
            return method;
        }

        static bool IsZeroOrNullConst(SemanticExpression e)
        {
            var u = UnwrapProtocolReturnOrCast(e);
            return u is SemanticExpression.Constant { Value: null }
                || (SemanticConstants.TryInt64(u, out var v) && v == 0);
        }

        var disqualified = new HashSet<int>();
        var hasZeroStore = new HashSet<int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t } assignStmt
                && candidateLocals.Contains(t.Id))
            {
                if (UnwrapProtocolReturnOrCast(assignStmt.Value) is SemanticExpression.Local copiedSrc
                    && candidateLocals.Contains(copiedSrc.Id))
                {
                    continue;
                }

                foreach (var node in SemanticExpressionWalk.All(assignStmt.Value).OfType<SemanticExpression.Local>())
                {
                    if (candidateLocals.Contains(node.Id))
                    {
                        disqualified.Add(node.Id);
                    }
                }

                continue;
            }

            if (stmt is SemanticStatement.StoreIntrinsic
                {
                    Name: "store.unknown",
                    Arguments: var sArgs
                }
                && ((sArgs.Length == 2 && IsZeroOrNullConst(sArgs[0]) && UnwrapProtocolReturnOrCast(sArgs[1]) is SemanticExpression.Local zLoc1 && candidateLocals.Contains(zLoc1.Id))
                    || (sArgs.Length == 3 && IsZeroOrNullConst(sArgs[0]) && TryUnwrappedInt64(sArgs[2], out var zOff) && zOff == 0 && UnwrapProtocolReturnOrCast(sArgs[1]) is SemanticExpression.Local zLoc2 && candidateLocals.Contains(zLoc2.Id))))
            {
                var matchedId = ((SemanticExpression.Local)UnwrapProtocolReturnOrCast(sArgs[1])).Id;
                hasZeroStore.Add(matchedId);
                continue;
            }

            if (stmt is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "il2cpp.write_barrier" or "il2cpp.memory_barrier",
                        Arguments: [var bArg, ..]
                    }
                } && UnwrapProtocolReturnOrCast(bArg) is SemanticExpression.Local bLoc && candidateLocals.Contains(bLoc.Id))
            {
                continue;
            }

            foreach (var node in SemanticExpressionWalk.All(stmt).OfType<SemanticExpression.Local>())
            {
                if (candidateLocals.Contains(node.Id))
                {
                    disqualified.Add(node.Id);
                }
            }
        }

        if (disqualified.Count > 0)
        {
            candidateLocals.ExceptWith(disqualified);
            var shrink = true;
            while (shrink)
            {
                shrink = false;
                foreach (var locId in candidateLocals.ToList())
                {
                    if (allAssignsByLocal[locId].Any(rhs =>
                            !TryResolveDirectFieldBinding(rhs, out _)
                            && !(UnwrapProtocolReturnOrCast(rhs) is SemanticExpression.Local c && candidateLocals.Contains(c.Id))))
                    {
                        candidateLocals.Remove(locId);
                        shrink = true;
                    }
                }
            }
        }

        if (candidateLocals.Count == 0 || !candidateLocals.Any(hasZeroStore.Contains))
        {
            return method;
        }

        var eligible = candidateLocals;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var rhs }
                    && eligible.Contains(tLoc.Id))
                {
                    if (TryResolveDirectFieldBinding(rhs, out var bind))
                    {
                        var fKey = bind.Key with { DeclaringType = irMachine };
                        var fExpr = new SemanticExpression.Field(fKey, smSelf, false, bind.Type, stmt.Evidence);
                        SemanticExpression zeroVal = bind.Type is TypeConstraint.ManagedReference
                            ? new SemanticExpression.Constant(null, bind.Type, stmt.Evidence)
                            : new SemanticExpression.RuntimeIntrinsic("Default", [], bind.Type, stmt.Evidence);
                        stmts.Add(new SemanticStatement.Assign(fExpr, zeroVal, stmt.Evidence));
                    }

                    changed = true;
                    continue;
                }

                if (stmt is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments: var sArgs }
                    && sArgs.Length is 2 or 3
                    && UnwrapProtocolReturnOrCast(sArgs[1]) is SemanticExpression.Local zLoc
                    && eligible.Contains(zLoc.Id))
                {
                    changed = true;
                    continue;
                }

                if (stmt is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "il2cpp.write_barrier" or "il2cpp.memory_barrier",
                            Arguments: [var bArg, ..]
                        }
                    } && UnwrapProtocolReturnOrCast(bArg) is SemanticExpression.Local bLoc && eligible.Contains(bLoc.Id))
                {
                    changed = true;
                    continue;
                }

                stmts.Add(stmt);
            }

            if (changed)
            {
                rewritten[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool TryResolveMachineThisByteOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out long byteOffset,
        int depth = 0)
    {
        byteOffset = 0;
        if (depth > 6)
        {
            return false;
        }

        var peeled = UnwrapProtocolReturnOrCast(expression);
        if (IsMoveNextReceiver(peeled) && peeled is SemanticExpression.Parameter { Index: -1 })
        {
            return true;
        }

        if (peeled is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def))
        {
            return TryResolveMachineThisByteOffset(def, definitions, out byteOffset, depth + 1);
        }

        if (peeled is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var p0, var p1] })
        {
            if (TryUnwrappedInt64(p0, out var c0)
                && TryResolveMachineThisByteOffset(p1, definitions, out var base1, depth + 1))
            {
                byteOffset = base1 + c0;
                return true;
            }

            if (TryUnwrappedInt64(p1, out var c1)
                && TryResolveMachineThisByteOffset(p0, definitions, out var base0, depth + 1))
            {
                byteOffset = base0 + c1;
                return true;
            }
        }
        else if (peeled is SemanticExpression.Binary { Operator: "+" or "add", Left: var b0, Right: var b1 })
        {
            if (TryUnwrappedInt64(b0, out var bc0)
                && TryResolveMachineThisByteOffset(b1, definitions, out var bbase1, depth + 1))
            {
                byteOffset = bbase1 + bc0;
                return true;
            }

            if (TryUnwrappedInt64(b1, out var bc1)
                && TryResolveMachineThisByteOffset(b0, definitions, out var bbase0, depth + 1))
            {
                byteOffset = bbase0 + bc1;
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression MakeBasePlusSubOffset(SemanticExpression baseExpr, long subOffset, SemanticExpression originalWrapper)
    {
        var addr = subOffset == 0
            ? baseExpr
            : new SemanticExpression.RuntimeIntrinsic(
                "ptr.add",
                [new SemanticExpression.Constant(subOffset, new TypeConstraint.Integer(64, Signedness.Signed, baseExpr.Evidence), baseExpr.Evidence), baseExpr],
                originalWrapper.Type,
                baseExpr.Evidence);
        return originalWrapper is SemanticExpression.Unary { Operator: "cast" } castUnary
            ? castUnary with { Operand = addr }
            : addr;
    }

    private static SemanticMethod RebaseMachineStructFieldOffsets(
        SemanticMethod method,
        IReadOnlyList<MachineStructSlot> slots,
        TypeKey machineType,
        IInstanceFieldLookup? fields)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var ptrCandidateLocals = new HashSet<int>();
        foreach (var (locId, rhs) in definitions)
        {
            if (TryResolveMachineThisByteOffset(rhs, definitions, out var off)
                && slots.Any(s => off >= s.Offset && off < s.Offset + s.Size))
            {
                ptrCandidateLocals.Add(locId);
            }
        }

        MachineStructSlot? FindContainingSlot(long offset, long width) =>
            slots.FirstOrDefault(s => offset >= s.Offset && offset + Math.Max(1L, width) <= s.Offset + s.Size);

        SemanticExpression RewriteExpr(SemanticExpression expr)
        {
            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.unknown",
                    Arguments: [var loadBase, var loadOffExpr]
                } loadInt
                && SemanticConstants.TryInt64(loadOffExpr, out var loadDisp)
                && TryResolveMachineThisByteOffset(loadBase, definitions, out var baseOff))
            {
                var totalOff = baseOff + loadDisp;
                var reqWidth = loadInt.AccessWidth > 0 ? loadInt.AccessWidth : 1;
                if (FindContainingSlot(totalOff, reqWidth) is { } slot)
                {
                    var rel = totalOff - slot.Offset;
                    var relConst = new SemanticExpression.Constant(rel, loadOffExpr.Type, loadOffExpr.Evidence);
                    return loadInt with { Arguments = [slot.Field, relConst] };
                }
            }

            if (expr is SemanticExpression.Call
                {
                    Method.Name: "CopyBlockUnaligned" or "CopyBlock",
                    Arguments: [var dst, var src, var len]
                } copyCall
                && TryUnwrappedInt64(len, out var copyBytes)
                && copyBytes > 0)
            {
                var newDst = dst;
                var newSrc = src;
                var callChanged = false;
                if (TryResolveMachineThisByteOffset(dst, definitions, out var dstOff)
                    && FindContainingSlot(dstOff, copyBytes) is { } dstSlot)
                {
                    newDst = MakeBasePlusSubOffset(dstSlot.Field, dstOff - dstSlot.Offset, dst);
                    callChanged = true;
                }

                if (TryResolveMachineThisByteOffset(src, definitions, out var srcOff)
                    && FindContainingSlot(srcOff, copyBytes) is { } srcSlot)
                {
                    newSrc = MakeBasePlusSubOffset(srcSlot.Field, srcOff - srcSlot.Offset, src);
                    callChanged = true;
                }

                if (callChanged)
                {
                    return copyCall with { Arguments = [newDst, newSrc, len] };
                }
            }

            return expr;
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            Method.Name: "CopyBlockUnaligned" or "InitBlock" or "InitBlockUnaligned",
                            Arguments: [var zDst, var zVal, var zLen]
                        } zCall
                    } zStmt
                    && TryUnwrappedInt64(zVal, out var zeroConst)
                    && zeroConst == 0
                    && TryUnwrappedInt64(zLen, out var zBytes)
                    && zBytes > 0
                    && TryResolveMachineThisByteOffset(zDst, definitions, out var zOff)
                    && FindContainingSlot(zOff, zBytes) is { } zSlot)
                {
                    var rel = zOff - zSlot.Offset;
                    if (rel == 0 && zBytes == zSlot.Size)
                    {
                        stmts.Add(new SemanticStatement.Assign(
                            zSlot.Field,
                            new SemanticExpression.RuntimeIntrinsic("Default", [], zSlot.Field.Type, zStmt.Evidence),
                            zStmt.Evidence));
                        blockChanged = true;
                        continue;
                    }

                    if (fields?.FindInstanceField(zSlot.StructType, rel, machineType) is { Type: TypeConstraint.ManagedValue { Type: var subSt } } subBind
                        && fields.UnboxedInstanceSize(subSt, machineType) == zBytes)
                    {
                        var subFieldExpr = new SemanticExpression.Field(subBind.Key, zSlot.Field, false, subBind.Type, zStmt.Evidence);
                        stmts.Add(new SemanticStatement.Assign(
                            subFieldExpr,
                            new SemanticExpression.RuntimeIntrinsic("Default", [], subBind.Type, zStmt.Evidence),
                            zStmt.Evidence));
                        blockChanged = true;
                        continue;
                    }

                    var rebasedDst = MakeBasePlusSubOffset(zSlot.Field, rel, zDst);
                    stmts.Add(zStmt with { Value = zCall with { Arguments = [rebasedDst, zVal, zLen] } });
                    blockChanged = true;
                    continue;
                }

                if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound" or "store.unknown",
                        Arguments: var sArgs
                    } storeStmt
                    && sArgs.Length >= 3
                    && SemanticConstants.TryInt64(sArgs[^1], out var storeDisp)
                    && TryResolveMachineThisByteOffset(sArgs[^2], definitions, out var storeBaseOff))
                {
                    var totalStoreOff = storeBaseOff + storeDisp;
                    var reqWidth = storeStmt.AccessWidth > 0 ? storeStmt.AccessWidth : 1;
                    if (FindContainingSlot(totalStoreOff, reqWidth) is { } sSlot)
                    {
                        var rel = totalStoreOff - sSlot.Offset;
                        var newArgs = sArgs.ToBuilder();
                        for (var i = 0; i < sArgs.Length - 2; i++)
                        {
                            newArgs[i] = SemanticExpressionMap.Map(sArgs[i], RewriteExpr);
                        }

                        newArgs[^2] = sSlot.Field;
                        newArgs[^1] = new SemanticExpression.Constant(rel, sArgs[^1].Type, sArgs[^1].Evidence);
                        stmts.Add(storeStmt with { Arguments = newArgs.ToImmutable() });
                        blockChanged = true;
                        continue;
                    }
                }

                var mapped = SemanticExpressionMap.Map(stmt, RewriteExpr);
                blockChanged |= !ReferenceEquals(mapped, stmt);
                stmts.Add(mapped);
            }

            if (blockChanged)
            {
                rewrittenBlocks[block.Id] = block with { Statements = stmts.ToImmutable() };
            }
        }

        if (rewrittenBlocks.Count == 0)
        {
            return method;
        }

        var updated = SemanticReachability.KeepReachable(method, rewrittenBlocks);
        return PruneDeadPointerLocals(updated, ptrCandidateLocals);
    }

    private static SemanticMethod NormalizeStructCurrentWrites(
        SemanticMethod method,
        SemanticExpression.Field currentField,
        TypeKey currentStructType,
        long? currentOffset,
        int? currentSize)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var nextLocal = NextLocalId(method);
        var ptrCandidateLocals = new HashSet<int>();
        if (currentOffset is { } cOff && currentSize is > 0 and var cSize)
        {
            foreach (var (locId, rhs) in definitions)
            {
                if (TryResolveMachineThisByteOffset(rhs, definitions, out var off)
                    && off >= cOff
                    && off < cOff + cSize)
                {
                    ptrCandidateLocals.Add(locId);
                }
            }
        }

        bool IsCurrentByteRange(long offset, long width, out long relOffset)
        {
            relOffset = 0;
            if (currentOffset is not { } baseOff || currentSize is not (> 0 and var size))
            {
                return false;
            }

            if (offset >= baseOff && offset + Math.Max(1L, width) <= baseOff + size)
            {
                relOffset = offset - baseOff;
                return true;
            }

            return false;
        }

        bool TryResolveCurrentRelativeOffset(SemanticExpression expr, long width, out long relOffset, int depth = 0)
        {
            relOffset = 0;
            if (depth > 8)
            {
                return false;
            }

            var peeled = UnwrapProtocolReturnOrCast(expr);
            if (peeled is SemanticExpression.Field fld
                && CompilerGeneratedNames.IsIteratorCurrentField(fld.Key.Name)
                && IsOwnStateMachineField(fld))
            {
                return currentSize is not (> 0 and var sz) || Math.Max(1L, width) <= sz;
            }

            if (peeled is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def))
            {
                return TryResolveCurrentRelativeOffset(def, width, out relOffset, depth + 1);
            }

            if (peeled is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var p0, var p1] })
            {
                if (TryUnwrappedInt64(p0, out var c0)
                    && TryResolveCurrentRelativeOffset(p1, 1, out var base1, depth + 1))
                {
                    var cand = base1 + c0;
                    if (cand >= 0 && (currentSize is not (> 0 and var sz) || cand + Math.Max(1L, width) <= sz))
                    {
                        relOffset = cand;
                        return true;
                    }
                }

                if (TryUnwrappedInt64(p1, out var c1)
                    && TryResolveCurrentRelativeOffset(p0, 1, out var base0, depth + 1))
                {
                    var cand = base0 + c1;
                    if (cand >= 0 && (currentSize is not (> 0 and var sz) || cand + Math.Max(1L, width) <= sz))
                    {
                        relOffset = cand;
                        return true;
                    }
                }
            }
            else if (peeled is SemanticExpression.Binary { Operator: "+" or "add", Left: var b0, Right: var b1 })
            {
                if (TryUnwrappedInt64(b0, out var bc0)
                    && TryResolveCurrentRelativeOffset(b1, 1, out var bbase1, depth + 1))
                {
                    var cand = bbase1 + bc0;
                    if (cand >= 0 && (currentSize is not (> 0 and var sz) || cand + Math.Max(1L, width) <= sz))
                    {
                        relOffset = cand;
                        return true;
                    }
                }

                if (TryUnwrappedInt64(b1, out var bc1)
                    && TryResolveCurrentRelativeOffset(b0, 1, out var bbase0, depth + 1))
                {
                    var cand = bbase0 + bc1;
                    if (cand >= 0 && (currentSize is not (> 0 and var sz) || cand + Math.Max(1L, width) <= sz))
                    {
                        relOffset = cand;
                        return true;
                    }
                }
            }

            return TryResolveMachineThisByteOffset(expr, definitions, out var machineOff)
                && IsCurrentByteRange(machineOff, width, out relOffset);
        }

        static bool TryExtractCurrentSubFieldChain(
            SemanticExpression target,
            out List<FieldKey> reversedPath)
        {
            reversedPath = [];
            for (var cur = target; cur is SemanticExpression.Field { IsStatic: false } fld; cur = fld.Receiver!)
            {
                if (CompilerGeneratedNames.IsIteratorCurrentField(fld.Key.Name) && IsOwnStateMachineField(fld))
                {
                    return reversedPath.Count > 0;
                }

                reversedPath.Add(fld.Key);
                if (fld.Receiver is null)
                {
                    break;
                }
            }

            reversedPath.Clear();
            return false;
        }

        static SemanticExpression? TryStripMatchingFieldChain(
            SemanticExpression expr,
            List<FieldKey> reversedPath)
        {
            var cur = expr;
            for (var i = 0; i < reversedPath.Count; i++)
            {
                if (cur is not SemanticExpression.Field { IsStatic: false, Receiver: { } recv } fld
                    || !FieldKey.TokenCompatibleEquals(fld.Key, reversedPath[i]))
                {
                    return null;
                }

                cur = recv;
            }

            return cur;
        }

        static bool IsPureStructSource(SemanticExpression expr) => expr switch
        {
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } recv } => IsPureStructSource(recv),
            SemanticExpression.Field { IsStatic: true } => true,
            _ => false
        };

        static bool SamePureStructSource(SemanticExpression a, SemanticExpression b) => (a, b) switch
        {
            (SemanticExpression.Local la, SemanticExpression.Local lb) => la.Id == lb.Id,
            (SemanticExpression.Parameter pa, SemanticExpression.Parameter pb) => pa.Index == pb.Index,
            (SemanticExpression.Field fa, SemanticExpression.Field fb)
                when fa.IsStatic == fb.IsStatic && FieldKey.TokenCompatibleEquals(fa.Key, fb.Key) =>
                (fa.Receiver is null && fb.Receiver is null)
                || (fa.Receiver is not null && fb.Receiver is not null && SamePureStructSource(fa.Receiver, fb.Receiver)),
            _ => false
        };

        static SemanticExpression? RootReceiverOfFieldChain(SemanticExpression expr)
        {
            var cur = expr;
            while (cur is SemanticExpression.Field { IsStatic: false, Receiver: { } r })
            {
                cur = r;
            }

            return cur;
        }

        bool StatementTouchesCurrent(SemanticStatement stmt)
        {
            if (IsCompilerBookkeeping(stmt, out var bkCur) && bkCur is not null)
            {
                return true;
            }

            if (stmt is SemanticStatement.Assign { Target: var assignTarget }
                && TryExtractCurrentSubFieldChain(assignTarget, out _))
            {
                return true;
            }

            if (stmt is SemanticStatement.StoreIntrinsic
                {
                    Name: "store.compound" or "store.unknown",
                    Arguments: var stArgs
                } stStmt)
            {
                var reqWidth = stStmt.AccessWidth > 0 ? stStmt.AccessWidth : 1;
                if (stArgs.Length >= 3 && SemanticConstants.TryInt64(stArgs[^1], out var disp))
                {
                    if (TryResolveCurrentRelativeOffset(stArgs[^2], 1, out var baseRel))
                    {
                        var totalRel = baseRel + disp;
                        return totalRel >= 0 && (currentSize is not (> 0 and var sz) || totalRel + reqWidth <= sz);
                    }

                    return TryResolveMachineThisByteOffset(stArgs[^2], definitions, out var machineBase)
                        && IsCurrentByteRange(machineBase + disp, reqWidth, out _);
                }

                if (stArgs.Length == 2)
                {
                    return TryResolveCurrentRelativeOffset(stArgs[1], reqWidth, out _);
                }
            }

            if (stmt is SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        Method.Name: "CopyBlockUnaligned" or "CopyBlock" or "InitBlock" or "InitBlockUnaligned",
                        Arguments: [var cpDst, _, var cpLen]
                    }
                }
                && TryUnwrappedInt64(cpLen, out var cpBytes)
                && cpBytes > 0
                && TryResolveCurrentRelativeOffset(cpDst, cpBytes, out _))
            {
                return true;
            }

            return false;
        }

        // SplitMergedYields 拆分共享尾巴后，前驱臂 P（写前半颗 <>2__current）通过无条件 Branch(S) 跳入唯一前驱的后缀块 S（写后半颗 <>2__current + state）：
        // 先将满足单前驱同异常域的 P -> S 直线拼接，使整颗 <>2__current 的两半写入汇聚于同一基本块内统一归并，绝不跨块截断为零。
        while (true)
        {
            var blockMap = method.Blocks.ToDictionary(b => b.Id);
            var inDegree = new Dictionary<int, int>();
            foreach (var blk in method.Blocks)
            {
                if (!blk.ExceptionSuccessors.IsDefaultOrEmpty)
                {
                    foreach (var eh in blk.ExceptionSuccessors)
                    {
                        inDegree[eh] = inDegree.GetValueOrDefault(eh) + 2;
                    }
                }

                if (blk.Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
                {
                    var resolvedTargets = SemanticReachability.StatementSuccessors(blk).Distinct().ToList();
                    if (resolvedTargets.Count > 0)
                    {
                        foreach (var rt in resolvedTargets)
                        {
                            inDegree[rt] = inDegree.GetValueOrDefault(rt) + 1;
                        }
                    }
                    else
                    {
                        foreach (var other in method.Blocks)
                        {
                            inDegree[other.Id] = inDegree.GetValueOrDefault(other.Id) + 2;
                        }
                    }
                }
                else
                {
                    foreach (var succ in SemanticReachability.StatementSuccessors(blk).Distinct())
                    {
                        inDegree[succ] = inDegree.GetValueOrDefault(succ) + 1;
                    }
                }
            }

            var mergedAny = false;
            var mergedUpdates = new Dictionary<int, SemanticBlock>();
            var absorbedSuccs = new HashSet<int>();
            foreach (var blk in method.Blocks)
            {
                if (absorbedSuccs.Contains(blk.Id)
                    || blk.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var succId }
                    || succId == blk.Id
                    || succId == method.EntryBlockId
                    || inDegree.GetValueOrDefault(succId) != 1
                    || !blockMap.TryGetValue(succId, out var succBlk)
                    || !blk.ExceptionSuccessors.AsSpan().SequenceEqual(succBlk.ExceptionSuccessors.AsSpan())
                    || !blk.Statements.Any(StatementTouchesCurrent)
                    || !succBlk.Statements.Any(StatementTouchesCurrent))
                {
                    continue;
                }

                var combined = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length - 1 + succBlk.Statements.Length);
                for (var k = 0; k < blk.Statements.Length - 1; k++)
                {
                    combined.Add(blk.Statements[k]);
                }

                combined.AddRange(succBlk.Statements);
                mergedUpdates[blk.Id] = blk with { Statements = combined.ToImmutable() };
                absorbedSuccs.Add(succId);
                mergedAny = true;
                break;
            }

            if (!mergedAny)
            {
                break;
            }

            method = SemanticReachability.KeepReachable(method, mergedUpdates);
            definitions = SemanticDefinitions.Collect(method);
        }

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var wholeWriteIndices = new List<int>();
            var partialWriteIndices = new List<int>();
            for (var idx = 0; idx < block.Statements.Length; idx++)
            {
                var stmt = block.Statements[idx];
                if (IsCompilerBookkeeping(stmt, out var bkCur) && bkCur is not null)
                {
                    wholeWriteIndices.Add(idx);
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: var assignTarget }
                    && TryExtractCurrentSubFieldChain(assignTarget, out _))
                {
                    partialWriteIndices.Add(idx);
                    continue;
                }

                if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound" or "store.unknown",
                        Arguments: var stArgs
                    } stStmt)
                {
                    var reqWidth = stStmt.AccessWidth > 0 ? stStmt.AccessWidth : 1;
                    var hasCurrentRel = false;
                    if (stArgs.Length >= 3
                        && SemanticConstants.TryInt64(stArgs[^1], out var disp))
                    {
                        if (TryResolveCurrentRelativeOffset(stArgs[^2], 1, out var baseRel))
                        {
                            var totalRel = baseRel + disp;
                            hasCurrentRel = totalRel >= 0
                                && (currentSize is not (> 0 and var sz) || totalRel + reqWidth <= sz);
                        }
                        else if (TryResolveMachineThisByteOffset(stArgs[^2], definitions, out var machineBase)
                                 && IsCurrentByteRange(machineBase + disp, reqWidth, out _))
                        {
                            hasCurrentRel = true;
                        }
                    }
                    else if (stArgs.Length == 2
                        && TryResolveCurrentRelativeOffset(stArgs[1], reqWidth, out _))
                    {
                        hasCurrentRel = true;
                    }

                    if (hasCurrentRel)
                    {
                        partialWriteIndices.Add(idx);
                        continue;
                    }
                }

                if (stmt is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call
                        {
                            Method.Name: "CopyBlockUnaligned" or "CopyBlock" or "InitBlock" or "InitBlockUnaligned",
                            Arguments: [var cpDst, _, var cpLen]
                        }
                    }
                    && TryUnwrappedInt64(cpLen, out var cpBytes)
                    && cpBytes > 0
                    && TryResolveCurrentRelativeOffset(cpDst, cpBytes, out _))
                {
                    partialWriteIndices.Add(idx);
                }
            }

            if (partialWriteIndices.Count == 0 && wholeWriteIndices.Count <= 1)
            {
                continue;
            }

            var writeIndices = new List<int>(wholeWriteIndices.Count + partialWriteIndices.Count);
            writeIndices.AddRange(wholeWriteIndices);
            writeIndices.AddRange(partialWriteIndices);
            writeIndices.Sort();

            // 识别块内由前置访存折叠局部生成的 `t = Default(); t.Sub = ...; this.<>2__current = t;` 半成品构建器：
            // 若直接生成 `currentTmp = t;` 会用 `Default()` 的零覆盖掉前面已写入 `currentTmp` 的另一半字段！将其子字段写原位重放至 `currentTmp` 并消去冗余 `Default()`。
            var builderDefaultIndices = new HashSet<int>();
            var builderSubfieldIndices = new Dictionary<int, int>(); // stmtIdx -> builderLocalId
            var builderCommitIndices = new HashSet<int>();
            foreach (var wIdx in wholeWriteIndices)
            {
                if (block.Statements[wIdx] is not SemanticStatement.Assign { Value: SemanticExpression.Local builderLoc })
                {
                    continue;
                }

                var defIdx = -1;
                var subIndices = new List<int>();
                var validBuilder = true;
                for (var s = 0; s < block.Statements.Length; s++)
                {
                    if (s == wIdx)
                    {
                        continue;
                    }

                    var st = block.Statements[s];
                    if (s < wIdx
                        && st is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local dLoc,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                        }
                        && dLoc.Id == builderLoc.Id
                        && defIdx < 0)
                    {
                        defIdx = s;
                        continue;
                    }

                    if (s < wIdx
                        && defIdx >= 0
                        && st is SemanticStatement.Assign { Target: SemanticExpression.Field subTarget, Value: var subRhs }
                        && RootReceiverOfFieldChain(subTarget) is SemanticExpression.Local rootLoc
                        && rootLoc.Id == builderLoc.Id
                        && !SemanticExpressionWalk.All(subRhs).Any(e => e is SemanticExpression.Local l && l.Id == builderLoc.Id))
                    {
                        subIndices.Add(s);
                        continue;
                    }

                    if (SemanticExpressionWalk.All(st).Any(e => e is SemanticExpression.Local l && l.Id == builderLoc.Id))
                    {
                        validBuilder = false;
                        break;
                    }
                }

                if (validBuilder && defIdx >= 0)
                {
                    foreach (var otherBlk in method.Blocks)
                    {
                        if (otherBlk.Id != block.Id
                            && otherBlk.Statements.SelectMany(SemanticExpressionWalk.All).Any(e => e is SemanticExpression.Local l && l.Id == builderLoc.Id))
                        {
                            validBuilder = false;
                            break;
                        }
                    }
                }

                if (validBuilder && defIdx >= 0)
                {
                    builderDefaultIndices.Add(defIdx);
                    builderCommitIndices.Add(wIdx);
                    writeIndices.Add(defIdx);
                    foreach (var subIdx in subIndices)
                    {
                        builderSubfieldIndices[subIdx] = builderLoc.Id;
                        writeIndices.Add(subIdx);
                    }
                }
            }

            writeIndices.Sort();
            var firstWrite = writeIndices[0];
            var lastWrite = writeIndices[^1];
            var writeSet = writeIndices.ToHashSet();

            // 快速路径：块内无 whole 写，且所有对 <>2__current 的子字段写与 load.compound 块写均源自同一颗纯净 TStruct 实例（如 `yield return this.A;` / `yield return t;`）。
            SemanticExpression? unifiedSource = null;
            var allMatchUnified = wholeWriteIndices.Count == 0;
            var helperLoadLocals = new HashSet<int>();
            foreach (var wIdx in writeIndices)
            {
                var wStmt = block.Statements[wIdx];
                SemanticExpression? candidate = null;
                if (wStmt is SemanticStatement.Assign { Target: var wTarget, Value: var wVal }
                    && TryExtractCurrentSubFieldChain(wTarget, out var revPath))
                {
                    var effectiveVal = wVal;
                    if (wVal is SemanticExpression.Local wLoc && definitions.TryGetValue(wLoc.Id, out var wDef))
                    {
                        effectiveVal = wDef;
                        helperLoadLocals.Add(wLoc.Id);
                    }

                    candidate = TryStripMatchingFieldChain(effectiveVal, revPath);
                }
                else if (wStmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.compound",
                        Arguments: [var compVal, var compTarget, var compOffExpr]
                    }
                    && SemanticConstants.TryInt64(compOffExpr, out var compDisp)
                    && ((TryResolveCurrentRelativeOffset(compTarget, 1, out var compBaseRel)
                         && (compBaseRel + compDisp) is >= 0 and var compRel)
                        || (TryResolveMachineThisByteOffset(compTarget, definitions, out var compMachineBase)
                            && IsCurrentByteRange(compMachineBase + compDisp, 1, out compRel))))
                {
                    var unwrappedVal = compVal;
                    if (compVal is SemanticExpression.Local vLoc && definitions.TryGetValue(vLoc.Id, out var vDef))
                    {
                        unwrappedVal = vDef;
                        helperLoadLocals.Add(vLoc.Id);
                    }

                    if (unwrappedVal is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.compound",
                            Arguments: [var srcStruct, var srcOffExpr]
                        }
                        && SemanticConstants.TryInt64(srcOffExpr, out var srcOff)
                        && srcOff == compRel)
                    {
                        candidate = srcStruct;
                    }
                }

                if (candidate is null
                    || !IsPureStructSource(candidate)
                    || candidate.Type is not TypeConstraint.ManagedValue { Type: var candSt }
                    || !TypeKey.SameDefinition(candSt, currentStructType))
                {
                    allMatchUnified = false;
                    break;
                }

                if (unifiedSource is null)
                {
                    unifiedSource = candidate;
                }
                else if (!SamePureStructSource(unifiedSource, candidate))
                {
                    allMatchUnified = false;
                    break;
                }
            }

            if (allMatchUnified && unifiedSource is not null)
            {
                var mutatedBetween = false;
                if (unifiedSource is SemanticExpression.Local srcLoc)
                {
                    for (var i = firstWrite; i <= lastWrite; i++)
                    {
                        if (!writeSet.Contains(i)
                            && block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local t }
                            && t.Id == srcLoc.Id)
                        {
                            mutatedBetween = true;
                            break;
                        }
                    }
                }

                if (!mutatedBetween)
                {
                    var collapsed = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length - writeIndices.Count + 1);
                    for (var i = 0; i < block.Statements.Length; i++)
                    {
                        if (i == lastWrite)
                        {
                            collapsed.Add(new SemanticStatement.Assign(currentField, unifiedSource, currentField.Evidence));
                            continue;
                        }

                        if (writeSet.Contains(i))
                        {
                            continue;
                        }

                        collapsed.Add(block.Statements[i]);
                    }

                    rewrittenBlocks[block.Id] = block with { Statements = collapsed.ToImmutable() };
                    foreach (var hl in helperLoadLocals)
                    {
                        ptrCandidateLocals.Add(hl);
                    }

                    continue;
                }
            }

            // 通用路径：分配新鲜 `TStruct` 局部临时量，承载所有嵌套子字段写、`store.compound/unknown` 与 `CopyBlockUnaligned`，末尾合成唯一一句 `this.<>2__current = currentTmp`。
            var currentTmp = new SemanticExpression.Local(nextLocal++, null, currentField.Type, currentField.Evidence);
            SemanticExpression ReplaceCurrentRoot(SemanticExpression expr) =>
                expr is SemanticExpression.Field fld
                && CompilerGeneratedNames.IsIteratorCurrentField(fld.Key.Name)
                && IsOwnStateMachineField(fld)
                    ? currentTmp
                    : expr;

            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 2);
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (i == firstWrite)
                {
                    builder.Add(new SemanticStatement.Assign(
                        currentTmp,
                        new SemanticExpression.RuntimeIntrinsic("Default", [], currentField.Type, currentField.Evidence),
                        currentField.Evidence));
                }

                var stmt = block.Statements[i];
                if (writeSet.Contains(i))
                {
                    if (builderDefaultIndices.Contains(i) || builderCommitIndices.Contains(i))
                    {
                        // 已合并至顶部 `currentTmp = Default()` 与末尾 `this.<>2__current = currentTmp`。
                    }
                    else if (builderSubfieldIndices.TryGetValue(i, out var bLocId)
                             && stmt is SemanticStatement.Assign bSubAssign)
                    {
                        var rebasedTarget = SemanticExpressionMap.Map(
                            bSubAssign.Target,
                            e => e is SemanticExpression.Local l && l.Id == bLocId ? currentTmp : e);
                        builder.Add(bSubAssign with { Target = rebasedTarget });
                    }
                    else if (IsCompilerBookkeeping(stmt, out var wholeVal) && wholeVal is not null)
                    {
                        builder.Add(new SemanticStatement.Assign(currentTmp, wholeVal, stmt.Evidence));
                    }
                    else if (stmt is SemanticStatement.Assign fieldAssign && TryExtractCurrentSubFieldChain(fieldAssign.Target, out _))
                    {
                        var newTarget = SemanticExpressionMap.Map(fieldAssign.Target, ReplaceCurrentRoot);
                        builder.Add(fieldAssign with { Target = newTarget });
                    }
                    else if (stmt is SemanticStatement.StoreIntrinsic
                        {
                            Name: "store.compound" or "store.unknown",
                            Arguments: var stArgs
                        } stStmt)
                    {
                        long relOff = 0;
                        if (stArgs.Length >= 3
                            && SemanticConstants.TryInt64(stArgs[^1], out var disp))
                        {
                            if (TryResolveCurrentRelativeOffset(stArgs[^2], 1, out var bRel))
                            {
                                relOff = bRel + disp;
                            }
                            else if (TryResolveMachineThisByteOffset(stArgs[^2], definitions, out var bMachine))
                            {
                                IsCurrentByteRange(bMachine + disp, 1, out relOff);
                            }
                        }
                        else if (stArgs.Length == 2)
                        {
                            TryResolveCurrentRelativeOffset(stArgs[1], 1, out relOff);
                        }

                        var relConst = new SemanticExpression.Constant(
                            relOff,
                            new TypeConstraint.Integer(64, Signedness.Signed, stStmt.Evidence),
                            stStmt.Evidence);
                        if (stArgs.Length >= 3)
                        {
                            var newArgs = stArgs.ToBuilder();
                            newArgs[^2] = currentTmp;
                            newArgs[^1] = relConst;
                            builder.Add(stStmt with { Arguments = newArgs.ToImmutable() });
                        }
                        else
                        {
                            builder.Add(stStmt with { Arguments = [stArgs[0], currentTmp, relConst] });
                        }
                    }
                    else if (stmt is SemanticStatement.Expression
                        {
                            Value: SemanticExpression.Call
                            {
                                Method.Name: "CopyBlockUnaligned" or "CopyBlock" or "InitBlock" or "InitBlockUnaligned",
                                Arguments: [var cpDst, var cpSecond, var cpLen]
                            } cpCall
                        } cpStmt
                        && TryUnwrappedInt64(cpLen, out var cpBytes)
                        && TryResolveCurrentRelativeOffset(cpDst, cpBytes, out var cpRel))
                    {
                        var newDst = MakeBasePlusSubOffset(currentTmp, cpRel, cpDst);
                        builder.Add(cpStmt with { Value = cpCall with { Arguments = [newDst, cpSecond, cpLen] } });
                    }
                    else
                    {
                        builder.Add(stmt);
                    }
                }
                else
                {
                    builder.Add(stmt);
                }

                if (i == lastWrite)
                {
                    builder.Add(new SemanticStatement.Assign(currentField, currentTmp, currentField.Evidence));
                }
            }

            rewrittenBlocks[block.Id] = block with { Statements = builder.ToImmutable() };
        }

        if (rewrittenBlocks.Count == 0)
        {
            return method;
        }

        var updated = SemanticReachability.KeepReachable(method, rewrittenBlocks);
        return PruneDeadPointerLocals(updated, ptrCandidateLocals);
    }

    private static SemanticMethod PruneDeadPointerLocals(SemanticMethod method, HashSet<int> candidateLocalIds)
    {
        if (candidateLocalIds.Count == 0)
        {
            return method;
        }

        var readIds = new HashSet<int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            var roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local t } a
                && candidateLocalIds.Contains(t.Id)
                ? [a.Value]
                : SemanticExpressionWalk.Roots(stmt);
            foreach (var root in roots)
            {
                foreach (var node in SemanticExpressionWalk.All(root))
                {
                    if (node is SemanticExpression.Local l)
                    {
                        readIds.Add(l.Id);
                    }
                    else if (node is SemanticExpression.Call { StructureReturn: SemanticExpression.Local sretLoc })
                    {
                        readIds.Add(sretLoc.Id);
                    }
                }
            }
        }

        var deadIds = candidateLocalIds.Where(id => !readIds.Contains(id)).ToHashSet();
        if (deadIds.Count == 0)
        {
            return method;
        }

        var pruned = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(s => !(s is SemanticStatement.Assign { Target: SemanticExpression.Local t } && deadIds.Contains(t.Id)))
                .ToImmutableArray();
            if (kept.Length != block.Statements.Length)
            {
                pruned[block.Id] = block with { Statements = kept };
            }
        }

        return pruned.Count == 0 ? method : SemanticReachability.KeepReachable(method, pruned);
    }
}
