using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record IteratorStateMachineFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 C# 迭代器状态机折回 <c>yield return</c> / <c>yield break</c>。
///
/// 启动方法只是 <c>new d__N(state); d.__4__this = this; return d;</c>。真正的语句在
/// <c>MoveNext</c> 里，被拆成 state switch 和 <c>&lt;&gt;2__current</c>。这些都是编译器
/// 约定，任意 Unity IL2CPP 游戏都一样。对不上就原样保留。
/// </summary>
public static partial class IteratorStateMachineFolding
{
    private static bool HasLoweredAwait(SemanticMethod method)
    {
        // 只检查当前方法体顶层的 await，不深入内嵌 async lambda / 局部函数体，
        // 避免迭代器内含 `Func<Task> f = async () => await ...` 时被误判成 async 方法而阻断 yield 折叠。
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (HasTopLevelAwait(statement))
            {
                return true;
            }
        }

        return false;
    }

    private static bool HasTopLevelAwait(SemanticStatement statement) =>
        SemanticExpressionWalk.Roots(statement).Any(HasTopLevelAwaitExpr);

    private static bool HasTopLevelAwaitExpr(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Await => true,
            SemanticExpression.Lambda => false,
            SemanticExpression.Binary binary => HasTopLevelAwaitExpr(binary.Left) || HasTopLevelAwaitExpr(binary.Right),
            SemanticExpression.Unary unary => HasTopLevelAwaitExpr(unary.Operand),
            SemanticExpression.Call call =>
                (call.Receiver is not null && HasTopLevelAwaitExpr(call.Receiver))
                || (!call.Arguments.IsDefaultOrEmpty && call.Arguments.Any(HasTopLevelAwaitExpr)),
            SemanticExpression.Field { Receiver: { } receiver } => HasTopLevelAwaitExpr(receiver),
            SemanticExpression.ArrayElement elem =>
                HasTopLevelAwaitExpr(elem.Array)
                || HasTopLevelAwaitExpr(elem.Index)
                || (elem.Second is not null && HasTopLevelAwaitExpr(elem.Second))
                || (!elem.ExtraIndices.IsDefaultOrEmpty && elem.ExtraIndices.Any(HasTopLevelAwaitExpr)),
            SemanticExpression.NewObject created => !created.Arguments.IsDefaultOrEmpty && created.Arguments.Any(HasTopLevelAwaitExpr),
            SemanticExpression.NewArray array => array.Operands.Any(HasTopLevelAwaitExpr),
            SemanticExpression.RuntimeIntrinsic intrinsic => !intrinsic.Arguments.IsDefaultOrEmpty && intrinsic.Arguments.Any(HasTopLevelAwaitExpr),
            SemanticExpression.Dereference deref => HasTopLevelAwaitExpr(deref.Pointer),
            SemanticExpression.AddressOf addr => HasTopLevelAwaitExpr(addr.Target),
            SemanticExpression.StackAlloc alloc => HasTopLevelAwaitExpr(alloc.Count),
            _ => false
        };

    /// <param name="switches">
    /// 跳转表事实（与结构化层同一份）：三个以上恢复点时 clang 把 <c>switch (state)</c> 编成 <c>br</c> 表，
    /// 状态开关要照着表走。
    /// </param>
    public static IteratorStateMachineFoldingResult Apply(
        SemanticMethod method,
        IClosureMethodResolver? closures,
        Structuring.ISwitchStructureProvider? switches = null,
        IInstanceFieldLookup? fields = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var attrLookup = fields as IStateMachineAttributeLookup;
        StateMachineAttributeKind attrKind = default;
        TypeKey attrMachine = default;
        var hasAttr = attrLookup is not null && attrLookup.TryGetStateMachine(method.Method, out attrKind, out attrMachine);
        if (hasAttr && attrKind is StateMachineAttributeKind.Async or StateMachineAttributeKind.AsyncIterator)
        {
            return new IteratorStateMachineFoldingResult(method, 0);
        }

        // A successful async graph fold is already host-shaped and can contain
        // explicit Await expressions but no builder.Start marker.  Treat that
        // result as terminal; otherwise the iterator resolver may rediscover a
        // stale d__ machine from a nested type and return the original kickoff.
        if (AsyncStateMachineFolding.LooksAsync(method)
            || AsyncStateMachineFolding.IsFolded(method.Diagnostics.Items)
            || HasLoweredAwait(method))
        {
            return new IteratorStateMachineFoldingResult(method, 0);
        }

        if (IsIteratorMoveNext(method))
        {
            var enclosingThis = EnclosingThis(method);
            var inPlace = RewriteMoveNext(
                method,
                new Dictionary<string, SemanticExpression>(StringComparer.Ordinal),
                enclosingThis,
                switches,
                closures);
            return Finish(method, inPlace);
        }

        if (closures is null)
        {
            return new IteratorStateMachineFoldingResult(method, 0);
        }

        var foundInKickoff = TryFindStateMachine(method, out var allocated, out var captures);
        if (hasAttr && attrKind == StateMachineAttributeKind.Iterator)
        {
            if (!foundInKickoff || !TypeKey.SameDefinition(allocated, attrMachine))
            {
                allocated = attrMachine;
            }
        }
        else if (!foundInKickoff)
        {
            return new IteratorStateMachineFoldingResult(method, 0);
        }

        if (closures.ResolveClosure(MoveNextUsage(allocated), method.Method.DeclaringType)
                is not { } moveNext)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ITERATOR") is "1" or "2")
            {
                Console.Error.WriteLine($"[iterator] {method.Method}: 找不到 {MoveNextUsage(allocated)} 的 MoveNext");
            }

            return new IteratorStateMachineFoldingResult(method, 0);
        }

        var hostThis = EnclosingThis(method);
        var rewrittenMoveNext = RewriteMoveNext(moveNext, captures, hostThis, switches, closures);
        return Finish(method, rewrittenMoveNext);
    }

    /// <summary>
    /// 直接反编译 <c>MoveNext</c> 时没有启动方法可抄。状态开关和
    /// <c>&lt;&gt;2__current</c> 仍是同一套编译器约定，就地折回 yield。
    /// </summary>
    private static bool IsIteratorMoveNext(SemanticMethod method) =>
        DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name)
        && (string.Equals(method.Method.Name, "MoveNext", StringComparison.Ordinal)
            || method.Method.Name.EndsWith(".MoveNext", StringComparison.Ordinal));

    private static IteratorStateMachineFoldingResult Finish(
        SemanticMethod method,
        SemanticMethod rewrittenMoveNext)
    {
        if (!rewrittenMoveNext.Blocks.SelectMany(block => block.Statements).Any(IsYield))
        {
            return new IteratorStateMachineFoldingResult(method, 0);
        }

        var rewritten = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = rewrittenMoveNext.EntryBlockId
        };
        foreach (var block in rewrittenMoveNext.Blocks)
        {
            rewritten.AddBlock(block);
        }

        rewritten = Refine(rewritten);
        return new IteratorStateMachineFoldingResult(rewritten, 1);
    }

    /// <summary>
    /// 折回之后、以及晚一趟 store/load 又收成字段之后：丢掉协议残渣，并把
    /// 状态机字段读折回宿主形参。对不上就原样保留。
    /// </summary>
    public static SemanticMethod Refine(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        // 没折成 yield 的启动方法还顶着 new d__ / 字段抄写，不能剥 store。
        var current = HasYield(method) ? StripResidue(method) : method;
        current = RebindHostParameters(current);
        current = RebindAlreadyHoistedLocals(current);
        return RebindEnclosingThis(current);
    }

    /// <summary>
    /// 状态机体已折回之后（包括独立 MoveNext 自身），晚一拍的访存折叠（例如成对读拆分）可能新露出
    /// 已被抬成局部的 <c>this.&lt;x&gt;5__N</c> / <c>&lt;&gt;8__N</c> 读；此时该字段已无写语句，
    /// 照 <see cref="SeedAlreadyHoistedLocals"/> 回绑到唯一对应的同名局部，杜绝 CS0103。
    /// </summary>
    private static SemanticMethod RebindAlreadyHoistedLocals(SemanticMethod method)
    {
        if (!HasYield(method))
        {
            return method;
        }

        var hoisted = new Dictionary<string, SemanticExpression.Local>(StringComparer.Ordinal);
        SeedAlreadyHoistedLocals(method, new Dictionary<string, SemanticExpression>(StringComparer.Ordinal), hoisted);
        if (hoisted.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = SemanticExpressionMap.Map(
                    statement,
                    expr => expr is SemanticExpression.Field { Key.Name: { } name, Receiver: { } receiver }
                        && IsMoveNextReceiver(receiver)
                        && hoisted.TryGetValue(CompilerGeneratedNames.Normalize(name), out var local)
                            ? local
                            : expr);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 启动方法折回宿主之后，残留的 <c>&lt;&gt;4__this</c> 就是源码里的
    /// <c>this</c>。就地折 MoveNext 时声明类型还是 d__，不动。
    /// </summary>
    private static SemanticMethod RebindEnclosingThis(SemanticMethod method)
    {
        if (!HasYield(method)
            || DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name)
            || DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.FullName)
            || EnclosingThis(method) is not { } self
            || IsStateMachineTyped(self.Type))
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = ReplaceThisCapture(statement, self);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement ReplaceThisCapture(
        SemanticStatement statement,
        SemanticExpression.Parameter self) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = assign.Target is SemanticExpression.Field
                {
                    Key.Name: { } name
                } && name.Contains("4__this", StringComparison.Ordinal)
                    ? assign.Target
                    : ReplaceThisCapture(assign.Target, self),
                Value = ReplaceThisCapture(assign.Value, self)
            },
            SemanticStatement.Expression expression =>
                expression with { Value = ReplaceThisCapture(expression.Value, self) },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = ReplaceThisCapture(value, self) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = ReplaceThisCapture(thrown.Value, self) },
            SemanticStatement.ConditionalBranch branch =>
                branch with { Condition = ReplaceThisCapture(branch.Condition, self) },
            SemanticStatement.StoreIntrinsic store =>
                store with
                {
                    Arguments = ReplaceThisCaptureAll(store.Arguments, self)
                },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> ReplaceThisCaptureAll(
        ImmutableArray<SemanticExpression> expressions,
        SemanticExpression.Parameter self)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = ReplaceThisCapture(builder[index], self);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression ReplaceThisCapture(
        SemanticExpression expression,
        SemanticExpression.Parameter self)
    {
        // 只换状态机自己的 <>4__this。显示类里的 iterator 局部函数是两层：`this.<>4__this`（显示类实例）再 `.<>4__this`
        // （外层对象），外层那一层是显示类的字段，留下来递归换里层，否则两层塌成一层。
        if (expression is SemanticExpression.Field { Key.Name: { } name } capture
            && name.Contains("4__this", StringComparison.Ordinal)
            && IsStateMachineOwnCapture(capture))
        {
            return self;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? ReplaceThisCapture(receiver, self)
                    : null,
                Arguments = ReplaceThisCaptureAll(call.Arguments, self)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? ReplaceThisCapture(receiver, self)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = ReplaceThisCapture(binary.Left, self),
                Right = ReplaceThisCapture(binary.Right, self)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = ReplaceThisCapture(unary.Operand, self) },
            SemanticExpression.NewObject created =>
                created with { Arguments = ReplaceThisCaptureAll(created.Arguments, self) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = ReplaceThisCaptureAll(intrinsic.Arguments, self) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = ReplaceThisCapture(element.Array, self),
                Index = ReplaceThisCapture(element.Index, self),
                Second = element.Second is { } trailing ? ReplaceThisCapture(trailing, self) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = lambda.Body.IsDefaultOrEmpty ? lambda.Body : [.. lambda.Body.Select(item => ReplaceThisCapture(item, self))],
                Graph = lambda.Graph is { } graph ? MapGraph(graph, item => ReplaceThisCapture(item, self)) : null,
                StructuredBody = lambda.StructuredBody is { } structured
                    ? Structuring.StructuredExpressionMap.Map(
                        structured,
                        expr => ReplaceThisCapture(expr, self),
                        stmt => ReplaceThisCapture(stmt, self))
                    : null
            },
            _ => expression
        };
    }

    private static SemanticMethod MapGraph(
        SemanticMethod graph,
        Func<SemanticStatement, SemanticStatement> map)
    {
        var rebuilt = new SemanticMethod(graph.Method, graph.IsStatic, graph.ReturnType, graph.Parameters)
        {
            EntryBlockId = graph.EntryBlockId
        };
        foreach (var block in graph.Blocks)
        {
            rebuilt.AddBlock(new SemanticBlock(
                block.Id,
                [.. block.Statements.Select(map)],
                block.ExceptionSuccessors));
        }

        foreach (var diagnostic in graph.Diagnostics.Items)
        {
            rebuilt.Diagnostics.Add(diagnostic);
        }

        return rebuilt;
    }

    public static SemanticMethod StripResidue(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var changed = false;
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(statement => !IsLeftoverResidue(statement))
                .ToImmutableArray();
            if (kept.Length == block.Statements.Length)
            {
                continue;
            }

            changed = true;
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                kept,
                block.ExceptionSuccessors);
        }

        return changed ? SemanticReachability.KeepReachable(method, rewritten) : method;
    }

    private static string MoveNextUsage(TypeKey type)
    {
        var simple = CompilerGeneratedNames.NestedSimpleName(type.Name);
        var assembly = string.IsNullOrEmpty(type.Assembly) ? "" : type.Assembly;
        var fullName = string.IsNullOrEmpty(type.Namespace) ? simple : type.Namespace + "." + simple;
        return string.IsNullOrEmpty(assembly)
            ? $"metadata.method::{fullName}::MoveNext"
            : $"metadata.method:{assembly}:{fullName}::MoveNext";
    }

    private static bool TryFindStateMachine(
        SemanticMethod method,
        out TypeKey type,
        out Dictionary<string, SemanticExpression> captures)
    {
        type = default;
        captures = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        int? localId = null;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.NewObject created
                }
                && DisplayClassLambdaFolding.IsStateMachineName(created.ObjectType.Name))
            {
                type = created.ObjectType;
                localId = local.Id;
                break;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local allocated,
                    Value: var value
                }
                && TryStateMachineType(allocated, value, method, out var found))
            {
                type = found;
                localId = allocated.Id;
                break;
            }
        }

        if (string.IsNullOrEmpty(type.Name))
        {
            return false;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: SemanticExpression.Local receiver,
                        Key.Name: { } field
                    },
                    Value: { } captured
                }
                && localId is { } id
                && receiver.Id == id)
            {
                captures[field] = captured;
                captures[CompilerGeneratedNames.Normalize(field)] = captured;
                // IEnumerable<T> 迭代器在启动方法里写 `sm.<>3__param = param`，而 MoveNext 读取工作字段 `sm.param`：
                // 剥离 `3__` 前缀同时登记裸形参名，确保 SeedHoistedParameters 与字段替换完整命中。
                var paramMarker = field.IndexOf("3__", StringComparison.Ordinal);
                if (paramMarker >= 0 && paramMarker + 3 < field.Length)
                {
                    var bareParam = field[(paramMarker + 3)..];
                    captures.TryAdd(bareParam, captured);
                    captures.TryAdd(CompilerGeneratedNames.Normalize(bareParam), captured);
                }
            }
        }

        return true;
    }

    private static bool TryStateMachineType(
        SemanticExpression.Local allocated,
        SemanticExpression value,
        SemanticMethod method,
        out TypeKey type)
    {
        type = default;
        var name = TypeNameOf(value);
        if (string.IsNullOrEmpty(name)
            && allocated.Type is TypeConstraint.ManagedReference { Type.Name: { } typed })
        {
            name = typed;
        }

        if (string.IsNullOrEmpty(name)
            || !DisplayClassLambdaFolding.IsStateMachineName(name))
        {
            return false;
        }

        type = new TypeKey(
            method.Method.DeclaringType.Assembly,
            method.Method.DeclaringType.Namespace,
            CompilerGeneratedNames.NestedSimpleName(name));
        return true;
    }

    private static SemanticExpression.Parameter? EnclosingThis(SemanticMethod method)
    {
        var existing = method.Parameters.FirstOrDefault(parameter => parameter.Index == -1);
        if (existing is not null)
        {
            return existing;
        }

        if (method.IsStatic)
        {
            return null;
        }

        var evidence = method.Blocks
            .SelectMany(block => block.Statements)
            .Select(statement => statement.Evidence)
            .FirstOrDefault()
            ?? EvidenceSet.Empty;
        return new SemanticExpression.Parameter(
            -1,
            "this",
            new TypeConstraint.ManagedReference(method.Method.DeclaringType, evidence),
            evidence);
    }

    private static string? TypeNameOf(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic
                when FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                    intrinsic.Name,
                    out _,
                    out var fullName) => CompilerGeneratedNames.NestedSimpleName(fullName),
            SemanticExpression.NewObject created => created.ObjectType.Name,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments.Length: >= 1
            } call => TypeNameOf(call.Arguments[0]),
            { Type: TypeConstraint.ManagedReference { Type: { } type } } => type.Name,
            _ => null
        };

    /// <summary>
    /// 把 MoveNext 的 CFG 抄进启动方法：<c>&lt;&gt;2__current = x</c> 变成
    /// <c>yield return x</c>，状态开关拆掉，yield 之后接到恢复块。真 if 留着。
    /// 源码里没有 d__ / __4__this，所以不能把复杂机留给外壳去印嵌套类型。
    /// </summary>
    private static SemanticMethod RewriteMoveNext(
        SemanticMethod moveNext,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        Structuring.ISwitchStructureProvider? switches,
        IClosureMethodResolver? closures)
    {
        moveNext = SplitMergedYields(moveNext);
        // 已经折过的体（宿主拿到的是 MoveNext 自己那一趟折好的结果）上的异常边是还原出来的 try 区域，原样带着走。
        var fresh = !HasYield(moveNext);
        if (fresh)
        {
            moveNext = ForwardCurrentAddress(moveNext);
            moveNext = CoalesceCurrentStructWrites(moveNext);
            moveNext = DropFaultEdges(moveNext);
            if (closures is not null)
            {
                moveNext = RestoreFinallyRegions(moveNext, closures, switches);
            }
        }

        var stateLocals = StateLocals(moveNext);
        var yieldStates = MapYieldStates(moveNext);
        var resumes = MapStateResumes(moveNext, stateLocals, yieldStates.Values, switches);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ITERATOR") == "2")
        {
            Console.Error.WriteLine(SemanticDump.Render(moveNext));
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ITERATOR") is "1" or "2")
        {
            Console.Error.WriteLine(
                $"[iterator] {moveNext.Method} resumes={string.Join(",", resumes.OrderBy(pair => pair.Key).Select(pair => $"{pair.Key}->B{pair.Value}"))}"
                + $" yields={string.Join(",", yieldStates.OrderBy(pair => pair.Key).Select(pair => $"B{pair.Key}:{pair.Value}"))}"
                + $" unresolved={string.Join(",", yieldStates.Values.Where(state => !resumes.ContainsKey(state)).Distinct().Order())}");
        }

        // 状态开关里从 1 起连着的恢复状态（Roslyn 按 yield 的先后编号）每个都得有一处认出来的 yield 写它。少一个就是有 yield
        // 没认出来（current 的写还是裸访存）：那个恢复点后面的代码折回之后没有入口，会被静默丢掉。这种机器不折。
        if (MissingYieldState(resumes, yieldStates) is { } missing)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ITERATOR") is "1" or "2")
            {
                Console.Error.WriteLine($"[iterator] {moveNext.Method} 不折：恢复状态 {missing} 没有认出对应的 yield");
            }

            return moveNext;
        }

        var hoisted = new Dictionary<string, SemanticExpression.Local>(StringComparer.Ordinal);
        if (!fresh)
        {
            SeedAlreadyHoistedLocals(moveNext, captures, hoisted);
        }

        var nextLocal = NextLocalId(moveNext);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var unresolved = false;
        var methodThisCopies = MethodThisCopies(moveNext);
        // 跨 yield 的字段在哪个块先被写、哪个块先被读，与块的排列顺序无关（恢复态的块常排在初始态前面）。
        // 第一遍登记所有被写过的字段，第二遍再统一改写，读和写才落到同一个局部上。
        for (var pass = 0; pass < 2; pass++)
        {
            var registered = hoisted.Count;
            unresolved = false;
            var moveNextDefinitions = SemanticDefinitions.Collect(moveNext);
            foreach (var block in moveNext.Blocks)
            {
                rewritten[block.Id] = RewriteBlock(
                    block,
                    captures,
                    enclosingThis,
                    resumes,
                    yieldStates,
                    hoisted,
                    methodThisCopies,
                    moveNextDefinitions,
                    ref nextLocal,
                    ref unresolved);
            }

            if (hoisted.Count == registered)
            {
                break;
            }
        }

        // 起点或某个 yield 的恢复点求不出来时不折：那样只能在 yield 后补 yield break、
        // 或把读状态字段的开关留在宿主里，两样都改了程序的行为。
        // 若 moveNext 之前已就地折过（!fresh），state==0 开关已不存在，入口直接沿用 moveNext.EntryBlockId，
        // 仍必须保留本趟对宿主 captures / enclosingThis / hoisted 局部的改写。
        int entry;
        if (fresh)
        {
            // 无状态开关的极简单块 MoveNext（未读 `<>1__state`，仅有一块直接 yield 后返回）：无需解析恢复分发，入口即首块。
            if (stateLocals.Count == 0 && resumes.Count == 0 && moveNext.Blocks.Count == 1 && yieldStates.Count == 1)
            {
                entry = moveNext.EntryBlockId;
            }
            else if (unresolved || !resumes.TryGetValue(0, out entry))
            {
                return moveNext;
            }
        }
        else
        {
            if (unresolved)
            {
                return moveNext;
            }

            entry = moveNext.EntryBlockId;
        }

        // 只从 state==0 的用户入口开始。-1 是“正在跑”，跟过去常落到 yield break。
        var method = new SemanticMethod(
            moveNext.Method,
            moveNext.IsStatic,
            moveNext.ReturnType,
            moveNext.Parameters)
        {
            EntryBlockId = entry
        };
        foreach (var block in moveNext.Blocks)
        {
            method.AddBlock(rewritten[block.Id]);
        }

        var folded =
            ZeroHoistedValueFields(
                RestoreSkippedPrologue(
                    ApplyHoistedNames(
                        MergeHoistedCopies(
                            SemanticReachability.KeepReachable(method, rewritten),
                            hoisted),
                        hoisted),
                    rewritten),
                hoisted);
        folded = SeedHoistedParameters(folded, hoisted, captures, moveNext);
        // 状态写删掉之后只剩跳转 / 拷贝的块抛不出异常，不挂异常边（与降层按调用点挂边的约定一致）。
        return fresh ? ThrowFreeBlockEdges.Apply(folded) : folded;
    }

    /// <summary>
    /// MoveNext 在宿主折回之前已经就地折过一趟（<see cref="Refine"/>），把 <c>this.&lt;x&gt;5__N = …</c> 抬成了同名局部 <c>x#id</c>；
    /// 随后晚一拍的访存折叠（例如成对读拆分或剩余 lane 解读）可能又露出残余的 <c>this.&lt;x&gt;5__N</c> 读，此时该字段已无写语句，
    /// 直接另起新局部会造出无定义的「未定义局部值」。按编译器提升字段的用户原名回绑到 MoveNext 里已唯一定义的同名局部。
    /// </summary>
    private static void SeedAlreadyHoistedLocals(
        SemanticMethod moveNext,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        Dictionary<string, SemanticExpression.Local> hoisted)
    {
        var writtenFields = new HashSet<string>(StringComparer.Ordinal);
        var definedByName = new Dictionary<string, Dictionary<int, SemanticExpression.Local>>(StringComparer.Ordinal);
        foreach (var statement in moveNext.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: var target, Value: var value })
            {
                if (TryHoistUserField(target, out var writtenKey))
                {
                    writtenFields.Add(writtenKey);
                }
                else if (target is SemanticExpression.Local { PreferredName: { Length: > 0 } preferred } local
                    && !(value is SemanticExpression.Field { Receiver: { } rhsReceiver } && IsMoveNextReceiver(rhsReceiver)))
                {
                    if (!definedByName.TryGetValue(preferred, out var locals))
                    {
                        definedByName[preferred] = locals = [];
                    }

                    locals.TryAdd(local.Id, local);
                }
            }
        }

        if (definedByName.Count == 0)
        {
            return;
        }

        foreach (var statement in moveNext.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is not SemanticExpression.Field { Key.Name: { } name, Receiver: { } receiver } read
                    || !IsMoveNextReceiver(receiver)
                    || CompilerGeneratedNames.IsStateMachineField(name)
                    || name.Contains("2__current", StringComparison.Ordinal)
                    || name.Contains("1__state", StringComparison.Ordinal)
                    || name.Contains("4__this", StringComparison.Ordinal)
                    || captures.ContainsKey(name))
                {
                    continue;
                }

                var key = CompilerGeneratedNames.Normalize(name);
                // 只回绑编译器提升的局部字段（<x>5__N / <>8__N / <>7__wrapN）：与宿主形参同名的捕获字段留给宿主形参重绑，
                // 避免把 `source = this.source` 误绑成自赋值后被删掉。
                if (!StartsZeroed(key)
                    || captures.ContainsKey(key)
                    || writtenFields.Contains(key)
                    || hoisted.ContainsKey(key)
                    || CompilerGeneratedNames.UserCaptureName(name) is not { } userName
                    || !definedByName.TryGetValue(userName, out var candidates))
                {
                    continue;
                }

                SemanticExpression.Local? match = null;
                if (candidates.Count == 1)
                {
                    match = candidates.Values.First();
                }
                else
                {
                    var typed = candidates.Values
                        .Where(candidate => TypeConstraintShape.Same(candidate.Type, read.Type))
                        .ToList();
                    if (typed.Count == 1)
                    {
                        match = typed[0];
                    }
                }

                if (match is not null)
                {
                    hoisted[key] = match;
                }
            }
        }
    }

    /// <summary>
    /// 与形参同名的字段是启动方法从实参抄进来的（Roslyn 把迭代器的形参提升成同名字段，局部才是 <c>&lt;x&gt;5__N</c>）。MoveNext 里又写它，
    /// 是源码给形参重新赋了值（<c>if (…) speed = 10;</c>、<c>obj = obj.transform.Find(…).gameObject;</c>）。抬成局部之后，写之前的读没有定义——
    /// 以前发射时补的 <c>= null</c> / <c>= 0f</c> 把它盖住了（<c>GameObject obj2 = null; obj2.transform…</c>，静默错码），不补之后是一片「未定义局部值」。
    /// 进入时它的值就是那个字段：有路径在写之前读到它的，在新入口前补一句 <c>局部 = 字段</c>——宿主折回时这次字段读换成启动方法抄进去的实参，
    /// 就地折 MoveNext 时留成对状态机字段的读。每条路都先写的、从没写过的（那些照旧按字段读 / 接回形参）不补。
    /// </summary>
    private static SemanticMethod SeedHoistedParameters(
        SemanticMethod method,
        Dictionary<string, SemanticExpression.Local> hoisted,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticMethod moveNext)
    {
        var parameters = hoisted
            .Where(pair => !StartsZeroed(pair.Key) && !pair.Key.StartsWith("__", StringComparison.Ordinal))
            .GroupBy(pair => pair.Value.Id)
            .ToDictionary(group => group.Key, group => group.First());
        if (parameters.Count == 0)
        {
            return method;
        }

        var assigned = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var machine = EnclosingThis(moveNext);
        var seeds = new List<SemanticStatement>();
        foreach (var id in SemanticDefUse.ReadBeforeDefinition(method, parameters.Keys.Where(assigned.Contains).ToHashSet()).Order())
        {
            var (key, local) = parameters[id];
            SemanticExpression? source = captures.TryGetValue(key, out var captured)
                ? captured
                : machine is not null && IsMoveNextReceiver(machine)
                    ? new SemanticExpression.Field(new FieldKey(moveNext.Method.DeclaringType, key), machine, false, local.Type, local.Evidence)
                    : null;
            if (source is not null)
            {
                seeds.Add(new SemanticStatement.Assign(local, source, local.Evidence));
            }
        }

        if (seeds.Count == 0)
        {
            return method;
        }

        var entryId = method.Blocks.Max(block => block.Id) + 1;
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = entryId
        };
        result.AddBlock(new SemanticBlock(entryId, [.. seeds, new SemanticStatement.Branch(method.EntryBlockId, seeds[0].Evidence)]));
        foreach (var block in method.Blocks)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    /// <summary>
    /// 开关认得的恢复状态里，从 1 起连续的那一段（落点不是「无效状态」那条路）中第一个没有 yield 写它的；都有就是 null。
    /// 无效状态的落点按 -1（正在运行时再进来）取，开关解不出它时不判。
    /// </summary>
    private static int? MissingYieldState(IReadOnlyDictionary<int, int> resumes, IReadOnlyDictionary<int, int> yieldStates)
    {
        if (!resumes.TryGetValue(-1, out var invalid))
        {
            return null;
        }

        var written = yieldStates.Values.ToHashSet();
        for (var state = 1; resumes.TryGetValue(state, out var target) && target != invalid; state++)
        {
            if (!written.Contains(state))
            {
                return state;
            }
        }

        return null;
    }

    /// <summary>
    /// 状态机对象分配时字段全是零：抬成局部、却从没被整颗赋值的值类型字段（局部函数按引用捕获的结构体闭包 <c>&lt;&gt;8__1</c>，
    /// MoveNext 里只按字段写 <c>this.&lt;&gt;8__1.from = from</c>）从 <c>default</c> 开始，在新入口前补上这一句。
    /// 没有它这颗局部只有字段写、没有定义，发射成「未定义局部值」（g2 MultiplyCoinsScreen.HandleUpdateText 的五处）。
    /// </summary>
    private static SemanticMethod ZeroHoistedValueFields(
        SemanticMethod method,
        Dictionary<string, SemanticExpression.Local> hoisted)
    {
        var assigned = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var used = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var zeroed = hoisted
            .Where(pair => StartsZeroed(pair.Key))
            .Select(pair => pair.Value)
            .Where(local => local.Type is TypeConstraint.ManagedValue && used.Contains(local.Id) && !assigned.Contains(local.Id))
            .DistinctBy(local => local.Id)
            .ToList();
        if (zeroed.Count == 0)
        {
            return method;
        }

        var entryId = method.Blocks.Max(block => block.Id) + 1;
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = entryId
        };
        result.AddBlock(new SemanticBlock(
            entryId,
            [
                .. zeroed.Select(local => (SemanticStatement)new SemanticStatement.Assign(
                    local,
                    new SemanticExpression.RuntimeIntrinsic("Default", [], local.Type, local.Evidence),
                    local.Evidence)),
                new SemanticStatement.Branch(method.EntryBlockId, zeroed[0].Evidence)
            ]));
        foreach (var block in method.Blocks)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    /// <summary>
    /// 编译器自己起名的提升槽（<c>&lt;x&gt;5__N</c> 用户局部、<c>&lt;&gt;8__N</c> 闭包、<c>&lt;&gt;7__wrapN</c>）启动方法不写，从零开始；
    /// 与形参同名的字段（以及 <c>&lt;&gt;3__x</c>）由启动方法从实参写入，这里没有定义是因为定义在启动方法里，
    /// 后面 RebindHostParameters 把它接回形参——补 <c>default</c> 会挡住那一步（g1 AudioManager.ClearSource 的 lambda 读成 <c>default(SoundType)</c>）。
    /// </summary>
    private static bool StartsZeroed(string key) =>
        System.Text.RegularExpressions.Regex.IsMatch(key, @"^(_.+_5__\d+|__8__\d+)$") || CompilerGeneratedNames.IsWrapField(key);

    /// <summary>
    /// 新入口是 state==0 的用户块，前面的派发块被跳过；派发块里常有用户值的定义（<c>x = this.&lt;&gt;4__this</c>、
    /// <c>y = x._target</c> 这类序言，clang 把它们提到状态开关之前）。被保留下来的块读到、却只在跳过的块里定义的局部，
    /// 若定义是纯值（字段读、形参、常量、别的这类局部）且唯一，就补在新入口前面——每次进入 MoveNext 都会先执行它们，
    /// 补在入口与原来等价。
    /// </summary>
    private static SemanticMethod RestoreSkippedPrologue(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> rewritten)
    {
        var undefined = SemanticDefUse.UndefinedReads(method);
        var kept = method.Blocks.Select(block => block.Id).ToHashSet();
        // 分发块里的局部函数声明随分发块一起被跳过了：体里还调它，得在新入口重新声明。
        var declarations = rewritten
            .Where(pair => !kept.Contains(pair.Key))
            .OrderBy(pair => pair.Key)
            .SelectMany(pair => pair.Value.Statements)
            .Where(IsLocalFunctionDeclaration)
            .Where(declaration => !method.Blocks.SelectMany(block => block.Statements).Any(statement =>
                Structuring.StructuralEquality.Equal(statement, declaration)))
            .ToList();
        // 分发块里给值类型帧局部的字段做的初始化（见 IsFrameValueInitialization）：那颗局部在留下来的块里还用，就挪到新入口。
        var mentioned = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var initializations = rewritten
            .Where(pair => !kept.Contains(pair.Key))
            .OrderBy(pair => pair.Key)
            .SelectMany(pair => pair.Value.Statements)
            .Where(statement => IsFrameValueInitialization(statement)
                && FrameValueRoot(((SemanticExpression.Field)((SemanticStatement.Assign)statement).Target).Receiver) is { } root
                && mentioned.Contains(root.Id))
            .ToList();
        if (undefined.Count == 0 && declarations.Count == 0 && initializations.Count == 0)
        {
            return method;
        }
        var definitions = new Dictionary<int, List<SemanticStatement.Assign>>();
        foreach (var (id, block) in rewritten.OrderBy(pair => pair.Key))
        {
            if (kept.Contains(id))
            {
                continue;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (!definitions.TryGetValue(target.Id, out var list))
                    {
                        list = [];
                        definitions[target.Id] = list;
                    }

                    list.Add(assign);
                }
            }
        }

        // 补进来的定义里用到的局部也只能来自这段序言：保留下来的块里有定义的局部挪到入口会读到未定义的值，那一条不补。
        var keptDefinitions = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var chosen = new Dictionary<int, SemanticStatement.Assign>();
        var pending = new Queue<int>(undefined);
        while (pending.TryDequeue(out var id))
        {
            if (chosen.ContainsKey(id)
                || !definitions.TryGetValue(id, out var list)
                || list.Count != 1
                || !IsPurePrologueValue(list[0].Value))
            {
                continue;
            }

            chosen[id] = list[0];
            foreach (var local in SemanticExpressionWalk.All(list[0].Value).OfType<SemanticExpression.Local>())
            {
                pending.Enqueue(local.Id);
            }
        }

        bool Complete(SemanticStatement.Assign assign, HashSet<int> visiting) =>
            SemanticExpressionWalk.All(assign.Value).OfType<SemanticExpression.Local>().All(local =>
                !keptDefinitions.Contains(local.Id)
                && chosen.TryGetValue(local.Id, out var inner)
                && (visiting.Contains(local.Id) || visiting.Add(local.Id) && Complete(inner, visiting)));
        var restored = chosen.Values.Where(assign => Complete(assign, [])).ToList();
        if (restored.Count == 0 && declarations.Count == 0 && initializations.Count == 0)
        {
            return method;
        }

        // 依赖在前：按派发块里原来的先后。
        var order = rewritten.OrderBy(pair => pair.Key)
            .SelectMany(pair => pair.Value.Statements)
            .Select((statement, index) => (statement, index))
            .ToDictionary(pair => pair.statement, pair => pair.index, ReferenceEqualityComparer.Instance);
        var prologueId = method.Blocks.Max(block => block.Id) + 1;
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = prologueId
        };
        result.AddBlock(new SemanticBlock(
            prologueId,
            [
                .. declarations,
                .. restored.OrderBy(assign => order.GetValueOrDefault(assign, int.MaxValue)).Select(InitialState),
                .. initializations,
                new SemanticStatement.Branch(
                    method.EntryBlockId,
                    restored.Count > 0 ? restored[0].Evidence : declarations.Count > 0 ? declarations[0].Evidence : initializations[0].Evidence)
            ]));
        foreach (var block in method.Blocks)
        {
            result.AddBlock(block);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(diagnostic);
        }

        return result;
    }

    /// <summary>
    /// 折回之后的体从第一次进入（状态 0）开始走：序言里读 <c>&lt;&gt;1__state</c> 得到的就是 0。clang 常在
    /// <c>cbnz state</c> 落空的那条路上直接拿装状态的寄存器当 0 用（<c>for (i = 0 …)</c> 的初值），
    /// 补回字段读会把循环变量写成 <c>this.&lt;&gt;1__state</c>。
    /// </summary>
    private static SemanticStatement.Assign InitialState(SemanticStatement.Assign assign) =>
        assign.Value is SemanticExpression.Field { Key.Name: "<>1__state" } state
            ? assign with { Value = new SemanticExpression.Constant(0, state.Type, state.Evidence) }
            : assign;

    private static bool IsLocalFunctionDeclaration(SemanticStatement statement) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.RuntimeIntrinsic { Name: var name }
        }
        && name.StartsWith(Emit.CSharpStatementEmitter.LocalFunctionPrefix, StringComparison.Ordinal);

    private static bool IsPurePrologueValue(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(expression => expression is
            SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Field
            or SemanticExpression.Unary { Operator: "cast" or "int_convert" or "truncate" or "zero_extend" or "sign_extend" });

    private static SemanticBlock RewriteBlock(
        SemanticBlock block,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        IReadOnlyDictionary<int, int> resumes,
        IReadOnlyDictionary<int, int> yieldStates,
        Dictionary<string, SemanticExpression.Local> hoisted,
        IReadOnlyDictionary<int, SemanticExpression> methodThisCopies,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int nextLocal,
        ref bool unresolved)
    {
        var protocolLocals = ProtocolLocals(block);
        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        int? assignedState = null;
        var yielded = false;
        // yield return 在 statements 里的下标，和 yield 时就定下的恢复块。clang 常把与用户语句无关的 current 写提前
        // （源码 `visibleCount += 1; yield return null;` 编成 current = null 在前、自增在后）：current 写之后、
        // return true 之前的用户语句仍在这次 MoveNext 里执行，插回 yield return 前面；块尾跳转由恢复跳转代替。
        int? yieldAt = null;
        int? resumeAt = null;
        var yieldCaptured = false;
        // 块里寄存器上的 this 副本：`x8 = this; x8.<>7__wrap1 = null`（出 foreach 作用域时清提升局部）。
        // 副本此刻就是状态机 this，经它的字段访问按 this 的字段认，才和别处的 this.<>7__wrap1 落到同一个提升局部上。
        // 全方法只被赋过 this 的局部（callee-saved 寄存器在循环外存一份 this、循环里经它读写 <>7__wrap1 / <>1__state）在每块开头就是副本。
        var thisCopies = new Dictionary<int, SemanticExpression>(methodThisCopies);
        foreach (var original in block.Statements)
        {
            var statement = thisCopies.Count == 0 ? original : ThroughThisCopies(original, thisCopies);
            TrackThisCopy(original, thisCopies);
            if (TryStateWrite(statement, out var state, definitions))
            {
                if (TraceFinallyRegions && statement is SemanticStatement.StoreIntrinsic)
                {
                    Console.Error.WriteLine($"[iterator raw-state] B{block.Id}\t{SemanticDump.Statement(statement)}");
                }

                assignedState = state;
                continue;
            }

            if (IsIteratorProtocolResidue(statement))
            {
                if (TraceFinallyRegions)
                {
                    Console.Error.WriteLine($"[iterator raw-residue] B{block.Id}\t{SemanticDump.Statement(statement)}");
                }

                continue;
            }

            if (IsCompilerBookkeeping(statement, out var yieldedValue, out var currentFieldType))
            {
                if (yieldedValue is not null)
                {
                    var value = Substitute(
                        yieldedValue,
                        captures,
                        enclosingThis,
                        hoisted,
                        ref nextLocal);
                    if (PreferYieldedObject(value, statements, block) is { } created)
                    {
                        value = created;
                    }

                    if (yieldAt is { } earlier)
                    {
                        // 同一块里 current 又写了一次（il2cpp 的写和写屏障各落一句、同一个值）：调用方在 return true 时
                        // 只看得到最后那个值，换掉前面那份，不是又一个 yield。
                        statements[earlier] = YieldReturn(value, statement.Evidence, currentFieldType);
                        yieldCaptured = false;
                    }
                    else
                    {
                        yieldAt = statements.Count;
                        statements.Add(YieldReturn(value, statement.Evidence, currentFieldType));
                    }

                    yielded = true;
                    if (TryResumeTarget(block.Id, assignedState, yieldStates, resumes, out var resume))
                    {
                        resumeAt = resume;
                    }
                }

                continue;
            }

            if (IsProtocolResultAssign(statement, protocolLocals))
            {
                continue;
            }

            if (statement is SemanticStatement.Return && resumeAt is not null)
            {
                continue;
            }

            if (statement is SemanticStatement.Return returned)
            {
                if (yielded
                    && TryResumeTarget(block.Id, assignedState, yieldStates, resumes, out var resume))
                {
                    statements.Add(new SemanticStatement.Branch(resume, returned.Evidence));
                }
                else
                {
                    unresolved |= yielded;
                    // yield.break 必须是 Return，否则 IEnumerator 方法会被判成块尾掉落，
                    // 整份 CFG 直接摊成 switch (__block)。
                    statements.Add(YieldBreak(returned.Evidence));
                }

                continue;
            }

            var next = Substitute(statement, captures, enclosingThis, hoisted, ref nextLocal);
            if (next is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: SemanticExpression.Local copied
                }
                && assigned.Id == copied.Id)
            {
                continue;
            }

            var transfer = next is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch;
            if (yieldAt is { } at && !transfer)
            {
                // 这句若写到 yield 的值读的东西，值先存进临时量（它在 current 写那一刻就已经算好）。
                if (!yieldCaptured && MayAffect(next, ((SemanticStatement.Expression)statements[at]).Value))
                {
                    var yieldedNow = ((SemanticStatement.Expression)statements[at]).Value;
                    var payload = ((SemanticExpression.RuntimeIntrinsic)yieldedNow).Arguments[0];
                    var temporary = new SemanticExpression.Local(nextLocal++, null, payload.Type, payload.Evidence);
                    statements.Insert(at, new SemanticStatement.Assign(temporary, payload, payload.Evidence));
                    statements[at + 1] = YieldReturn(temporary, statements[at + 1].Evidence);
                    at++;
                    yieldCaptured = true;
                }

                statements.Insert(at, next);
                yieldAt = at + 1;
                continue;
            }

            if (transfer && resumeAt is not null)
            {
                continue;
            }

            statements.Add(next);
        }

        if (resumeAt is { } resumed)
        {
            statements.Add(new SemanticStatement.Branch(resumed, statements[^1].Evidence));
            return new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
        }

        if (yielded
            && statements.LastOrDefault() is not SemanticStatement.Branch
            && TryResumeTarget(block.Id, assignedState, yieldStates, resumes, out var target))
        {
            statements.Add(
                new SemanticStatement.Branch(
                    target,
                    statements.LastOrDefault()?.Evidence ?? EvidenceSet.Empty));
        }
        else if (yielded && statements.LastOrDefault() is SemanticStatement.Branch)
        {
            // yield 之后接进协议尾巴（状态写 / return true）却没认出恢复点：尾巴上的
            // return true 只能落成 yield break。
            unresolved = true;
        }
        else if (yielded
            && statements.LastOrDefault() is not SemanticStatement.Return)
        {
            unresolved = true;
            statements.Add(
                YieldBreak(statements.LastOrDefault()?.Evidence ?? EvidenceSet.Empty));
        }

        // 编译器给 MoveNext 包的 try/fault（Dispose）不是源码里的 try，进来之前已经摘掉（DropFaultEdges）；
        // 这里带着的异常边是按 finalize 状态还原出来的 try 区域。
        return new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
    }

    /// <summary>
    /// 整个 MoveNext 里只被赋过状态机 this（或另一个这样的副本）、从没取过地址也没按引用传出去的局部：每个定义都是 this，
    /// 读到的就一定是 this。clang 常把 this 存进 callee-saved 寄存器跨块用（<c>x19 = this</c> 在 foreach 前，
    /// 循环里 <c>x19.&lt;&gt;1__state = -3; x19.&lt;&gt;7__wrap1.MoveNext()</c>），块内的副本登记看不到它，那些访问就留成别的对象的字段
    /// （Extensions.MoveToPositionSequentiallyCoroutine 因此折出一串 <c>Unknown("未声明参数索引 -1")</c>）。
    /// </summary>
    private static Dictionary<int, SemanticExpression> MethodThisCopies(SemanticMethod method)
    {
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        var escaped = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!definitions.TryGetValue(target.Id, out var values))
                {
                    definitions[target.Id] = values = [];
                }

                values.Add(value);
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local taken })
                {
                    escaped.Add(taken.Id);
                }

                if (expression is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
                {
                    foreach (var (argument, type) in call.Arguments.Zip(call.ParameterTypes))
                    {
                        if (argument is SemanticExpression.Local passed && type is TypeConstraint.ManagedByRef)
                        {
                            escaped.Add(passed.Id);
                        }
                    }
                }
            }
        }

        var copies = new Dictionary<int, SemanticExpression>();
        bool changed;
        do
        {
            changed = false;
            foreach (var (id, values) in definitions)
            {
                if (copies.ContainsKey(id) || escaped.Contains(id))
                {
                    continue;
                }

                SemanticExpression? self = null;
                foreach (var value in values)
                {
                    var current = IsMoveNextReceiver(value)
                        ? value
                        : value is SemanticExpression.Local source && copies.TryGetValue(source.Id, out var copied) ? copied : null;
                    if (current is null)
                    {
                        self = null;
                        break;
                    }

                    self ??= current;
                }

                if (self is not null)
                {
                    copies[id] = self;
                    changed = true;
                }
            }
        }
        while (changed);

        return copies;
    }

    /// <summary>接收者是块内 this 副本的字段访问换回 this 的字段。</summary>
    private static SemanticStatement ThroughThisCopies(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> thisCopies) =>
        SemanticExpressionRewrite.Statement(statement, node =>
            node is SemanticExpression.Field { Receiver: SemanticExpression.Local receiver } field
            && thisCopies.TryGetValue(receiver.Id, out var self)
                ? field with { Receiver = self }
                : node);

    /// <summary>
    /// <c>r = this</c> 登记副本；再写 r 或取 r 的地址（之后可能被调用改写）就作废。
    /// </summary>
    private static void TrackThisCopy(SemanticStatement statement, Dictionary<int, SemanticExpression> thisCopies)
    {
        if (thisCopies.Count > 0)
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Unary { Operator: "&" or "ref" or "out", Operand: SemanticExpression.Local escaped })
                {
                    thisCopies.Remove(escaped.Id);
                }
            }
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local copy, Value: var value })
        {
            if (IsMoveNextReceiver(value))
            {
                thisCopies[copy.Id] = value;
            }
            else if (value is SemanticExpression.Local source && thisCopies.TryGetValue(source.Id, out var self))
            {
                thisCopies[copy.Id] = self;
            }
            else
            {
                thisCopies.Remove(copy.Id);
            }
        }
    }

    private static bool TryResumeTarget(
        int blockId,
        int? assignedState,
        IReadOnlyDictionary<int, int> yieldStates,
        IReadOnlyDictionary<int, int> resumes,
        out int target)
    {
        target = 0;
        var state = yieldStates.GetValueOrDefault(blockId, assignedState ?? int.MinValue);
        return state != int.MinValue && resumes.TryGetValue(state, out target);
    }

    private static HashSet<int> StateLocals(SemanticMethod method)
    {
        var locals = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign)
                {
                    continue;
                }

                if (locals.Contains(local.Id))
                {
                    continue;
                }

                if (MentionsState(assign.Value, locals))
                {
                    locals.Add(local.Id);
                    changed = true;
                }
            }
        }

        return locals;
    }

    /// <param name="yieldStates">
    /// 各 yield 经协议链写下的状态。几个 yield 共用一个 <c>state = r</c> 存储块时，
    /// 写进去的常量只在各自的尾巴上，按语句找常量状态写找不到它们。
    /// </param>
    private static Dictionary<int, int> MapStateResumes(
        SemanticMethod method,
        IReadOnlySet<int> stateLocals,
        IEnumerable<int> yieldStates,
        Structuring.ISwitchStructureProvider? switches)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var states = new HashSet<int>(yieldStates) { 0, -1 };
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (TryStateWrite(statement, out var written, definitions))
            {
                states.Add(written);
            }

            if (statement is SemanticStatement.ConditionalBranch branch)
            {
                foreach (var expression in SemanticExpressionWalk.All(branch.Condition))
                {
                    if (expression is SemanticExpression.Constant { Value: { } value }
                        && TryInt(value, out var compared))
                    {
                        states.Add(compared);
                    }
                }
            }
        }

        var resumes = new Dictionary<int, int>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var start = DispatcherStart(method, blocks, stateLocals);
        foreach (var state in states)
        {
            if (TryFollowDispatcher(method, blocks, definitions, start, state, stateLocals, switches, out var user))
            {
                resumes[state] = user;
            }
        }

        return resumes;
    }

    /// <summary>
    /// IL2CPP 常把 <c>2__current = x</c>、<c>1__state = N</c>、<c>return true</c>
    /// 拆到相邻块，中间还夹 <c>store_writeback</c>。只看 yield 所在块会缝不上，
    /// 后面的用户语句就只从状态开关可达，开关不敢删。
    /// </summary>
    private static Dictionary<int, int> MapYieldStates(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = StatementPredecessors(method);
        var definitions = SemanticDefinitions.Collect(method);
        var yields = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            if (!WritesCurrent(block)
                || !TryProtocolResumeState(block, blocks, predecessors, definitions, out var state))
            {
                continue;
            }

            yields[block.Id] = state;
        }

        return yields;
    }

    private static bool WritesCurrent(SemanticBlock block)
    {
        foreach (var statement in block.Statements)
        {
            if (IsCompilerBookkeeping(statement, out var current) && current is not null)
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryProtocolResumeState(
        SemanticBlock start,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int state)
    {
        var chain = ProtocolChain(start, blocks);
        if (TryChainStateValue(chain, blocks, predecessors, out state) && IsResumeState(state))
        {
            return true;
        }

        state = 0;
        var returnLocals = new HashSet<int>();
        foreach (var block in chain)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.Return
                {
                    Value: { } returned
                })
            {
                continue;
            }

            foreach (var id in ResultLocals(returned))
            {
                returnLocals.Add(id);
            }
        }

        int? found = null;
        foreach (var statement in chain.SelectMany(block => block.Statements))
        {
            if (TryStateWrite(statement, out var written, definitions) && IsResumeState(written))
            {
                found = written;
                continue;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.Constant { Value: { } raw }
                }
                && !returnLocals.Contains(local.Id)
                && TryInt(raw, out written)
                && IsResumeState(written)
                && !(written == 1 && found is not null))
            {
                found = written;
            }
        }

        if (found is not { } resume)
        {
            return false;
        }

        state = resume;
        return true;
    }

    /// <summary>
    /// <c>return abi.return_cast(x21)</c> 里的 <c>x21 = 1</c> 是 MoveNext 的「还有下一截」，
    /// 不是 <c>1__state</c>。不剥这层的话，后面那次 yield 写的 state=2 会被 1 盖掉，
    /// 恢复点全缝到第一次 yield 后面，CFG 变成假循环。
    /// </summary>
    private static IEnumerable<int> ResultLocals(SemanticExpression expression)
    {
        switch (expression)
        {
            case SemanticExpression.Local local:
                yield return local.Id;
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "abi.return_cast",
                Arguments: { Length: > 0 } arguments
            }:
                foreach (var id in ResultLocals(arguments[0]))
                {
                    yield return id;
                }

                break;
        }
    }

    /// <summary>yield 块及其后只做协议收尾（状态写、writeback、return）的块，按跳转顺序排成一串。</summary>
    private static List<SemanticBlock> ProtocolChain(
        SemanticBlock start,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var chain = new List<SemanticBlock>();
        var current = start.Id;
        var seen = new HashSet<int>();
        while (seen.Add(current) && blocks.TryGetValue(current, out var block) && chain.Count < 16)
        {
            if (chain.Count > 0 && !IsProtocolBlock(block))
            {
                break;
            }

            chain.Add(block);
            current = block.Statements.LastOrDefault() is SemanticStatement.Branch jump ? jump.TargetBlock : -1;
        }

        return chain;
    }

    /// <summary>
    /// 协议串上最后一次 <c>1__state</c> 写进去的值。写的是寄存器时往回找它的值：先在串里，
    /// 再沿 yield 块的前驱往上——各前驱给的常量一致才算数（不一致的得先按前驱拆开，见 <see cref="SplitMergedYields"/>）。
    /// </summary>
    private static bool TryChainStateValue(
        IReadOnlyList<SemanticBlock> chain,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        out int state)
    {
        state = 0;
        if (!TryChainStateRegister(chain, out var position, out var value))
        {
            return false;
        }

        if (value is SemanticExpression.Constant constant)
        {
            return TryInt(constant.Value!, out state);
        }

        if (value is not SemanticExpression.Local register
            || ResolveInChain(chain, position, register.Id, blocks, predecessors) is not { } resolved)
        {
            return false;
        }

        state = unchecked((int)resolved);
        return true;
    }

    /// <summary>协议串上最后一次字段形式的 <c>1__state</c> 写：位置（串内块序号、语句序号）与写入的值。</summary>
    private static bool TryChainStateRegister(
        IReadOnlyList<SemanticBlock> chain,
        out (int Block, int Index) position,
        out SemanticExpression value)
    {
        for (var block = chain.Count - 1; block >= 0; block--)
        {
            var statements = chain[block].Statements;
            for (var index = statements.Length - 1; index >= 0; index--)
            {
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { Key.Name: { } name },
                        Value: var written
                    }
                    && name.Contains("1__state", StringComparison.Ordinal)
                    && written is SemanticExpression.Constant { Value: not null } or SemanticExpression.Local)
                {
                    position = (block, index);
                    value = written;
                    return true;
                }
            }
        }

        position = default;
        value = null!;
        return false;
    }

    private static long? ResolveInChain(
        IReadOnlyList<SemanticBlock> chain,
        (int Block, int Index) position,
        int register,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors)
    {
        var local = register;
        for (var block = position.Block; block >= 0; block--)
        {
            var statements = chain[block].Statements;
            var end = block == position.Block ? position.Index : statements.Length;
            switch (ResolveInBlock(statements, end, ref local))
            {
                case Resolution.Found found:
                    return found.Value;
                case Resolution.Unknown:
                    return null;
            }
        }

        var budget = 256;
        return ResolveFromPredecessors(chain[0].Id, local, blocks, predecessors, [], ref budget);
    }

    private abstract record Resolution
    {
        public sealed record Found(long Value) : Resolution;

        public sealed record Unknown : Resolution;

        public sealed record NotHere : Resolution;
    }

    /// <summary>从 <paramref name="end"/> 往前找 <paramref name="local"/> 的赋值；拷贝 <c>r = q</c> 改追 q。</summary>
    private static Resolution ResolveInBlock(ImmutableArray<SemanticStatement> statements, int end, ref int local)
    {
        for (var index = end - 1; index >= 0; index--)
        {
            if (statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                }
                || target.Id != local)
            {
                continue;
            }

            if (value is SemanticExpression.Local copied)
            {
                local = copied.Id;
                continue;
            }

            return SemanticConstants.TryInt64(value, out var constant)
                ? new Resolution.Found(constant)
                : new Resolution.Unknown();
        }

        return new Resolution.NotHere();
    }

    private static long? ResolveFromPredecessors(
        int block,
        int local,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        HashSet<int> visiting,
        ref int budget)
    {
        if (--budget < 0
            || !visiting.Add(block)
            || !predecessors.TryGetValue(block, out var sources)
            || sources.Count == 0)
        {
            return null;
        }

        long? agreed = null;
        foreach (var source in sources.Distinct())
        {
            if (!blocks.TryGetValue(source, out var predecessor))
            {
                return null;
            }

            var traced = local;
            long? value = ResolveInBlock(predecessor.Statements, predecessor.Statements.Length, ref traced) switch
            {
                Resolution.Found found => found.Value,
                Resolution.NotHere => ResolveFromPredecessors(source, traced, blocks, predecessors, visiting, ref budget),
                _ => null
            };
            if (value is null || (agreed is not null && agreed != value))
            {
                return null;
            }

            agreed = value;
        }

        visiting.Remove(block);
        return agreed;
    }

    private static Dictionary<int, List<int>> StatementPredecessors(SemanticMethod method)
    {
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block.Id);
            }
        }

        return predecessors;
    }

    /// <summary>
    /// clang 会把几处相同的 <c>yield return x</c> 收成一个块，状态值经寄存器从各前驱带进来：
    /// <c>r = 1; goto Y</c> / <c>r = 2; goto Y</c>，<c>Y: current = x; state = r; return true</c>。
    /// 一个块对应不了两个恢复点：前驱给的常量不一致时，按前驱把 Y 抄成几份，每份的状态值由唯一前驱定下来。
    /// </summary>
    private static SemanticMethod SplitMergedYields(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = StatementPredecessors(method);
        var nextId = method.Blocks.Count == 0 ? 0 : method.Blocks.Max(block => block.Id) + 1;
        var replaced = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();
        foreach (var yieldBlock in method.Blocks)
        {
            if (!WritesCurrent(yieldBlock)
                || !predecessors.TryGetValue(yieldBlock.Id, out var sources)
                || sources.Distinct().Count() < 2)
            {
                continue;
            }

            var chain = ProtocolChain(yieldBlock, blocks);
            if (!TryChainStateRegister(chain, out var position, out var value)
                || value is not SemanticExpression.Local register)
            {
                continue;
            }

            // 寄存器在串里就定下来了：各前驱给什么都一样，不用拆。
            var local = register.Id;
            var inChain = false;
            for (var block = position.Block; block >= 0 && !inChain; block--)
            {
                var statements = chain[block].Statements;
                var end = block == position.Block ? position.Index : statements.Length;
                inChain = ResolveInBlock(statements, end, ref local) is not Resolution.NotHere;
            }

            if (inChain)
            {
                continue;
            }

            var distinct = sources.Distinct().ToList();
            var values = new List<long?>();
            foreach (var source in distinct)
            {
                var traced = local;
                var budget = 256;
                values.Add(ResolveInBlock(blocks[source].Statements, blocks[source].Statements.Length, ref traced) switch
                {
                    Resolution.Found found => found.Value,
                    Resolution.NotHere => ResolveFromPredecessors(source, traced, blocks, predecessors, [], ref budget),
                    _ => null
                });
            }

            if (values.Any(item => item is null) || values.Distinct().Count() < 2)
            {
                continue;
            }

            foreach (var source in distinct.Skip(1))
            {
                var copy = new SemanticBlock(nextId++, yieldBlock.Statements, yieldBlock.ExceptionSuccessors);
                added.Add(copy);
                var origin = replaced.GetValueOrDefault(source) ?? blocks[source];
                replaced[source] = Retarget(origin, yieldBlock.Id, copy.Id);
            }
        }

        if (added.Count == 0)
        {
            return method;
        }

        var split = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            split.AddBlock(replaced.GetValueOrDefault(block.Id) ?? block);
        }

        foreach (var block in added)
        {
            split.AddBlock(block);
        }

        return split;
    }

    private static SemanticBlock Retarget(SemanticBlock block, int from, int to) =>
        block with
        {
            Statements = [.. block.Statements.Select(statement => statement switch
            {
                SemanticStatement.Branch branch when branch.TargetBlock == from => branch with { TargetBlock = to },
                SemanticStatement.ConditionalBranch branch when branch.TrueBlock == from || branch.FalseBlock == from =>
                    branch with
                    {
                        TrueBlock = branch.TrueBlock == from ? to : branch.TrueBlock,
                        FalseBlock = branch.FalseBlock == from ? to : branch.FalseBlock
                    },
                _ => statement
            })]
        };

    private static bool IsResumeState(int state) => state is >= 1 and <= 64;

    private static bool IsProtocolBlock(SemanticBlock block)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Branch or SemanticStatement.Return)
            {
                continue;
            }

            if (IsIteratorProtocolResidue(statement)
                || statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" }
                || IsCompilerBookkeeping(statement, out _)
                || TryStateWrite(statement, out _))
            {
                continue;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.Constant or SemanticExpression.Unknown
                        or SemanticExpression.Field or SemanticExpression.Local
                        or SemanticExpression.Parameter
                        or SemanticExpression.RuntimeIntrinsic
                })
            {
                continue;
            }

            return false;
        }

        return true;
    }

    /// <summary>
    /// current 是带引用的值类型时（<c>IEnumerable&lt;KeyValuePair&lt;K, V&gt;&gt;</c>），写完字段还对着它的地址补一次 GC 写屏障。
    /// 地址先算进寄存器（<c>str …, [x19, #24]!</c> 带回写），IR 里记成 <c>x8 = this.&lt;&gt;2__current</c>，屏障拿的是这个局部：
    /// 局部只被屏障用时，它就是那个字段的地址——屏障的实参换回字段、这句赋值删掉，屏障才认得出是协议的一部分
    /// （<see cref="IsIteratorProtocolResidue"/>）。不换的话 current 写和状态写之间隔着两句「源码语句」，yield 接不上。
    /// </summary>
    private static SemanticMethod ForwardCurrentAddress(SemanticMethod method)
    {
        static bool IsBarrier(SemanticStatement statement, out SemanticExpression.RuntimeIntrinsic barrier)
        {
            barrier = null!;
            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier" or "il2cpp.memory_barrier", Arguments.Length: > 0 } found
                })
            {
                barrier = found;
                return true;
            }

            return false;
        }

        var addresses = new Dictionary<int, SemanticExpression.Field>();
        var assigned = new Dictionary<int, int>();
        var reads = new Dictionary<int, int>();
        var barrierReads = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                assigned[target.Id] = assigned.GetValueOrDefault(target.Id) + 1;
                if (value is SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: -1 }, IsStatic: false } field
                    && field.Key.Name.Contains("2__current", StringComparison.Ordinal))
                {
                    addresses[target.Id] = field;
                }
            }

            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? [assign.Value]
                : SemanticExpressionWalk.Roots(statement);
            foreach (var local in roots.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
            }

            if (IsBarrier(statement, out var barrier) && barrier.Arguments[0] is SemanticExpression.Local address)
            {
                barrierReads[address.Id] = barrierReads.GetValueOrDefault(address.Id) + 1;
            }
        }

        var forwarded = addresses.Keys
            .Where(id => assigned[id] == 1 && barrierReads.GetValueOrDefault(id) is > 0 and var uses && reads.GetValueOrDefault(id) == uses)
            .ToHashSet();
        if (forwarded.Count == 0)
        {
            return method;
        }

        var rewritten = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } && forwarded.Contains(target.Id))
                {
                    continue;
                }

                statements.Add(IsBarrier(statement, out var barrier)
                    && barrier.Arguments[0] is SemanticExpression.Local address
                    && forwarded.Contains(address.Id)
                        ? ((SemanticStatement.Expression)statement) with
                        {
                            Value = barrier with { Arguments = barrier.Arguments.SetItem(0, addresses[address.Id]) }
                        }
                        : statement);
            }

            rewritten.AddBlock(block with { Statements = statements.ToImmutable() });
        }

        return rewritten;
    }

    /// <summary>
    /// 值类型元素迭代器（<c>IEnumerable&lt;TStruct&gt;</c>）的 <c>this.&lt;&gt;2__current</c> 常被 clang 拆成多条连续子字段写
    /// （如 <c>this.&lt;&gt;2__current.m_Map = map; this.&lt;&gt;2__current.m_Weight = w;</c>）。
    /// 当同一块里只有对 <c>this.&lt;&gt;2__current</c> 互异直接子字段的连续写、没有整颗写也没有中途读取时，
    /// 合成整颗对象初始化器写 <c>this.&lt;&gt;2__current = new TStruct { f1 = v1, f2 = v2 }</c>，
    /// 交由下游统一的 yield 映射与协议剥离处理。
    /// </summary>
    private static SemanticMethod CoalesceCurrentStructWrites(SemanticMethod method)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            SemanticExpression.Field? currentRoot = null;
            var writes = new List<(int Index, SemanticExpression.Field Subfield, SemanticExpression Value)>();
            var hasWholeWrite = false;
            var aborted = false;

            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Key.Name: { } wholeName,
                            Receiver: SemanticExpression.Parameter { Index: -1 }
                        }
                    } && wholeName.Contains("2__current", StringComparison.Ordinal))
                {
                    hasWholeWrite = true;
                    break;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Field
                            {
                                IsStatic: false,
                                Key.Name: { } rootName,
                                Receiver: SemanticExpression.Parameter { Index: -1 },
                                Type: TypeConstraint.ManagedValue
                            } root
                        } subField,
                        Value: var subValue
                    } && rootName.Contains("2__current", StringComparison.Ordinal))
                {
                    if (currentRoot is null)
                    {
                        currentRoot = root;
                    }
                    else if (currentRoot.Key != root.Key)
                    {
                        aborted = true;
                        break;
                    }

                    if (writes.Any(existing => existing.Subfield.Key == subField.Key))
                    {
                        aborted = true;
                        break;
                    }

                    writes.Add((index, subField, subValue));
                }
            }

            if (hasWholeWrite || aborted || currentRoot is null || writes.Count == 0
                || currentRoot.Type is not TypeConstraint.ManagedValue { Type: var structType } structConstraint)
            {
                continue;
            }

            // 确认块里没有在首尾子字段写之间读取 <>2__current（避免重排观察顺序）。
            var firstIndex = writes[0].Index;
            var lastIndex = writes[^1].Index;
            var writeIndices = writes.Select(w => w.Index).ToHashSet();
            var unsafeMiddle = false;
            for (var index = firstIndex; index <= lastIndex; index++)
            {
                if (writeIndices.Contains(index))
                {
                    continue;
                }

                var stmt = block.Statements[index];
                if (SemanticExpressionWalk.All(stmt).Any(node =>
                    node is SemanticExpression.Field { Key.Name: { } n } && n.Contains("2__current", StringComparison.Ordinal)))
                {
                    unsafeMiddle = true;
                    break;
                }
            }

            if (unsafeMiddle)
            {
                continue;
            }

            var initializer = new SemanticExpression.NewObject(
                structType,
                [.. writes.Select(w => w.Value)],
                structConstraint,
                currentRoot.Evidence,
                [.. writes.Select(w => w.Subfield.Type)])
            {
                Members = [.. writes.Select(w => w.Subfield.Key)]
            };
            var wholeAssign = new SemanticStatement.Assign(currentRoot, initializer, currentRoot.Evidence);
            var nextStatements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length - writes.Count + 1);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (index == lastIndex)
                {
                    nextStatements.Add(wholeAssign);
                    continue;
                }

                if (writeIndices.Contains(index))
                {
                    continue;
                }

                nextStatements.Add(block.Statements[index]);
            }

            rewritten[block.Id] = block with { Statements = nextStatements.ToImmutable() };
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool IsIteratorProtocolResidue(SemanticStatement statement)
    {
        if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
            && store.Arguments.Length >= 1
            && TryConstantInt(store.Arguments[0], out var stored)
            && stored is >= -2 and <= 64)
        {
            return true;
        }

        // current 是带引用的值类型（`IEnumerable<PlayableBinding>`）时，写完字段还对着它补一次 GC 写屏障
        // （`il2cpp.write_barrier(this.<>2__current, 0)`）：协议的一部分，不是源码里的语句。夹在 current 写与状态写之间，
        // 不认它 yield 的状态就接不上，整台状态机折不回去（TimelineAsset.get_outputs）。
        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "il2cpp.write_barrier" or "il2cpp.memory_barrier",
                    Arguments: [SemanticExpression.Field { Key.Name: { } barrierTarget }, ..]
                }
            }
            && barrierTarget.Contains("2__current", StringComparison.Ordinal))
        {
            return true;
        }

        return statement is SemanticStatement.Assign
        {
            Value: SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback }
        };
    }

    /// <summary>
    /// MoveNext 入口常是一条栈帧算术再跳进状态开关。从真正的 <c>1__state</c> 块开始跟，
    /// 才能把开关整段丢掉，宿主方法才不是 <c>switch (__block)</c>。
    ///
    /// 开关前面还常有一颗运行期初始化钻石：<c>Class::InitFromCodegen</c> 测
    /// <c>initialized_and_no_error</c>，或 <c>il2cpp_codegen_initialize_runtime_metadata</c>
    /// 测静态标志。形状都是「读常量地址上的字节，测最低位」，一侧薄 goto，另一侧
    /// <c>call.unknown</c>。入口停在这颗钻石上时，<c>state==1</c> 的恢复点会错缝回方法
    /// 入口，yield 之后变成假 do-while，结构化必失败。
    /// </summary>
    private static int DispatcherStart(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> stateLocals)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var current = method.EntryBlockId;
        var seen = new HashSet<int>();
        while (seen.Add(current) && blocks.TryGetValue(current, out var block))
        {
            if (IsDispatcherBlock(block, stateLocals)
                || block.Statements.Any(statement =>
                    statement is SemanticStatement.ConditionalBranch branch
                    && MentionsState(branch.Condition, stateLocals)))
            {
                return current;
            }

            if (TrySkipRuntimeInitDiamond(
                    block,
                    blocks,
                    definitions,
                    current,
                    out var join)
                && join != current
                && !seen.Contains(join))
            {
                current = join;
                continue;
            }

            if (!IsThinPrologue(block))
            {
                return method.EntryBlockId;
            }

            if (block.Statements.LastOrDefault() is not SemanticStatement.Branch jump)
            {
                return method.EntryBlockId;
            }

            current = jump.TargetBlock;
        }

        return method.EntryBlockId;
    }

    /// <summary>
    /// 入口处「常量地址取位」的初始化钻石。不要求未就绪那侧的调用实参是被测指针：
    /// 编译器常在这里调 <c>&lt;&gt;c</c> 的 cctor，跟 <c>Class::Init(klass)</c> 不是同一个形状。
    /// </summary>
    private static bool TrySkipRuntimeInitDiamond(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int entry,
        out int join)
    {
        join = -1;
        if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
            || !IsConstantAddressBitTest(branch.Condition, block, definitions)
            || !TryMeet(
                branch.TrueBlock,
                branch.FalseBlock,
                blocks,
                entry,
                out join)
            || join == entry)
        {
            return false;
        }

        return IsThinPath(branch.TrueBlock, join, blocks, entry)
            || IsThinPath(branch.FalseBlock, join, blocks, entry);
    }

    /// <summary>
    /// 读完全由常量算出的地址，再跟 0 比最低位。这是
    /// <c>klass-&gt;initialized_and_no_error</c> / 方法级 <c>s_Il2CppMethodInitialized</c>
    /// 的共同形状；源码里的 <c>if</c> 不会对一个立即数地址取位。
    /// </summary>
    private static bool IsConstantAddressBitTest(
        SemanticExpression condition,
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression test;
        if (condition is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.tbnz" or "arm64.tbz",
                Arguments: [var tested, var bit]
            }
            && TryConstantInt(bit, out var bitIndex)
            && bitIndex == 0)
        {
            test = tested;
        }
        else if (condition is SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison)
        {
            if (TryConstantInt(comparison.Right, out var right) && right == 0)
            {
                test = comparison.Left;
            }
            else if (TryConstantInt(comparison.Left, out var left) && left == 0)
            {
                test = comparison.Right;
            }
            else
            {
                return false;
            }
        }
        else
        {
            return false;
        }

        var value = ResolveLocal(test, block, definitions);
        if (value is SemanticExpression.Binary { Operator: "&" } masked
            && TryConstantInt(masked.Right, out var mask)
            && mask == 1)
        {
            value = ResolveLocal(masked.Left, block, definitions);
        }

        return value is SemanticExpression.RuntimeIntrinsic intrinsic
            && intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
            && intrinsic.Arguments.Length > 0
            && intrinsic.Arguments.All(argument => IsConstantTree(argument, definitions));
    }

    /// <summary>
    /// ARM64 上同一个物理寄存器会先装着 <c>initialized_and_no_error</c>，后面又拿去写
    /// <c>1__state</c>。整方法的定义表会把这个局部标成歧义；入口块里那次赋值才是位测。
    /// </summary>
    private static SemanticExpression ResolveLocal(
        SemanticExpression expression,
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is SemanticExpression.Local local)
        {
            for (var index = block.Statements.Length - 1; index >= 0; index--)
            {
                if (block.Statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    }
                    && target.Id == local.Id)
                {
                    return value;
                }
            }
        }

        return SemanticDefinitions.Deref(expression, definitions);
    }

    private static bool IsConstantTree(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var value = SemanticDefinitions.Deref(expression, definitions);
        return value switch
        {
            SemanticExpression.Constant => true,
            SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary =>
                IsConstantTree(binary.Left, definitions)
                && IsConstantTree(binary.Right, definitions),
            _ => false
        };
    }

    /// <summary>
    /// 两侧同步往前走，先被两边都碰到的块就是汇合点。不跟异常边，也不绕回钻石入口
    /// （yield 的回边会把整份 CFG 连成环）。
    /// </summary>
    private static bool TryMeet(
        int left,
        int right,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int forbidden,
        out int join)
    {
        join = -1;
        if (left == right)
        {
            join = left;
            return left != forbidden;
        }

        var leftSeen = new HashSet<int> { left };
        var rightSeen = new HashSet<int> { right };
        var leftQueue = new Queue<int>();
        var rightQueue = new Queue<int>();
        leftQueue.Enqueue(left);
        rightQueue.Enqueue(right);
        var steps = 0;
        while ((leftQueue.Count > 0 || rightQueue.Count > 0) && steps < 48)
        {
            if (ExpandMeet(leftQueue, leftSeen, rightSeen, blocks, forbidden, out join))
            {
                return true;
            }

            if (ExpandMeet(rightQueue, rightSeen, leftSeen, blocks, forbidden, out join))
            {
                return true;
            }

            steps++;
        }

        return false;
    }

    private static bool ExpandMeet(
        Queue<int> pending,
        HashSet<int> seen,
        HashSet<int> other,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int forbidden,
        out int join)
    {
        join = -1;
        if (pending.Count == 0)
        {
            return false;
        }

        var current = pending.Dequeue();
        if (!blocks.TryGetValue(current, out var block))
        {
            return false;
        }

        foreach (var successor in BranchSuccessors(block))
        {
            if (successor == forbidden || !seen.Add(successor))
            {
                continue;
            }

            if (other.Contains(successor))
            {
                join = successor;
                return true;
            }

            pending.Enqueue(successor);
        }

        return false;
    }

    private static bool IsThinPath(
        int start,
        int join,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int forbidden)
    {
        if (start == join)
        {
            return true;
        }

        var current = start;
        var seen = new HashSet<int>();
        var hops = 0;
        while (seen.Add(current) && current != join && current != forbidden && hops++ < 8)
        {
            if (!blocks.TryGetValue(current, out var block)
                || !IsThinPrologue(block)
                || block.Statements.LastOrDefault() is not SemanticStatement.Branch jump)
            {
                return false;
            }

            current = jump.TargetBlock;
        }

        return current == join;
    }

    private static IEnumerable<int> BranchSuccessors(SemanticBlock block)
    {
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Branch jump:
                    yield return jump.TargetBlock;
                    break;
                case SemanticStatement.ConditionalBranch branch:
                    yield return branch.TrueBlock;
                    yield return branch.FalseBlock;
                    break;
            }
        }
    }

    private static bool IsThinPrologue(SemanticBlock block)
    {
        if (block.Statements.Length == 0
            || block.Statements.Last() is not SemanticStatement.Branch)
        {
            return false;
        }

        foreach (var statement in block.Statements[..^1])
        {
            if (IsLocalFunctionDeclaration(statement))
            {
                continue;
            }

            // this 溢出到帧上（FinallyHelper 要按引用捕获它）：还在分发之前，不是用户语句。
            if (statement is SemanticStatement.StoreIntrinsic { Arguments: [SemanticExpression.Parameter { Index: -1 }, ..] })
            {
                continue;
            }

            if (statement is not SemanticStatement.Assign assign)
            {
                return false;
            }

            foreach (var expression in SemanticExpressionWalk.All(assign.Value))
            {
                if (expression is SemanticExpression.Call
                    or SemanticExpression.NewObject
                    or SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "call.unknown" or "call.indirect" or "object_new"
                    })
                {
                    return false;
                }
            }
        }

        return true;
    }

    private static bool TryFollowDispatcher(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int entry,
        int state,
        IReadOnlySet<int> stateLocals,
        Structuring.ISwitchStructureProvider? switches,
        out int user)
    {
        user = entry;
        var current = entry;
        var dispatched = false;
        var seen = new HashSet<int>();
        var values = new DispatchEvaluation(state, definitions);
        while (seen.Add(current) && blocks.TryGetValue(current, out var block))
        {
            // 跳转表分发：只有一条 br 的块，按表的选择子取 case 目标（表外走守卫给的 default）。
            if (switches is not null
                && block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch
                && block.Statements.SkipLast(1).All(statement => IsDispatcherPayload(statement, stateLocals))
                && switches.GetSwitch(method, block) is { } table)
            {
                foreach (var statement in block.Statements.SkipLast(1))
                {
                    values.Step(statement);
                }

                if (values.Evaluate(table.Selector) is not { } selected)
                {
                    return false;
                }

                dispatched = true;
                current = table.Cases.FirstOrDefault(item =>
                        SemanticConstants.TryInt64(item.Match, out var match) && match == selected)
                    ?.TargetBlock ?? table.DefaultBlock;
                continue;
            }

            // 走到解不出的 br：落点不知道，不能把分发块自己当成恢复点。
            if (block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch)
            {
                return false;
            }

            if (!IsDispatcherBlock(block, stateLocals))
            {
                // 若入口本身不是状态分发块（例如尚有未化简的运行时初始化钻石或完全共享帧准备），
                // 一步状态分支都没走过绝不能把入口块自己当作所有状态的恢复点（否则会把 yield 改写成 goto 入口并永久毁掉状态机）。
                if (!dispatched)
                {
                    return false;
                }

                user = current;
                return true;
            }

            foreach (var statement in block.Statements)
            {
                values.Step(statement);
            }

            switch (block.Statements.LastOrDefault())
            {
                case SemanticStatement.Branch jump:
                    dispatched = true;
                    current = jump.TargetBlock;
                    continue;
                case SemanticStatement.ConditionalBranch branch
                    when values.TryCondition(branch.Condition, out var taken):
                    dispatched = true;
                    current = taken ? branch.TrueBlock : branch.FalseBlock;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    /// <summary>分发块里除了分支以外允许的句子：抄状态 / this 捕获 / 形参 / 栈帧算术、协议存储。</summary>
    private static bool IsDispatcherPayload(SemanticStatement statement, IReadOnlySet<int> stateLocals) =>
        statement switch
        {
            // 局部函数的声明（闭包折叠放在入口）：没有运行时效果，折回时挪到新入口。
            _ when IsLocalFunctionDeclaration(statement) => true,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } =>
                MentionsState(value, stateLocals) || MentionsThisCapture(value) || IsThisParameter(value) || IsPrologueValue(value),
            _ when IsFrameValueInitialization(statement) => true,
            SemanticStatement.StoreIntrinsic => true,
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: var store } } =>
                store.StartsWith("store.", StringComparison.Ordinal),
            _ => false
        };

    private static bool IsDispatcherBlock(SemanticBlock block, IReadOnlySet<int> stateLocals)
    {
        if (block.Statements.Length == 0)
        {
            return false;
        }

        var sawState = false;
        foreach (var statement in block.Statements)
        {
            if (IsLocalFunctionDeclaration(statement))
            {
                continue;
            }

            switch (statement)
            {
                case SemanticStatement.Branch:
                    continue;
                case SemanticStatement.ConditionalBranch branch
                    when MentionsState(branch.Condition, stateLocals):
                    sawState = true;
                    continue;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: var value
                } when MentionsState(value, stateLocals):
                    sawState = true;
                    continue;
                case SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: var value
                } when MentionsThisCapture(value)
                    || IsThisParameter(value)
                    || IsPrologueValue(value):
                    continue;
                case SemanticStatement.Assign when IsFrameValueInitialization(statement):
                    continue;
                case SemanticStatement.StoreIntrinsic:
                    continue;
                case SemanticStatement.Expression
                {
                    Value: SemanticExpression.RuntimeIntrinsic { Name: var store }
                } when store.StartsWith("store.", StringComparison.Ordinal):
                    continue;
                default:
                    return false;
            }
        }

        return sawState;
    }

    private static bool IsThisParameter(SemanticExpression expression) =>
        expression is SemanticExpression.Parameter { Index: -1 };

    /// <summary>
    /// 入口处给值类型帧局部的字段清零 / 置常量（<c>position.z = 0</c>：clang 把栈槽的初始化放在状态开关之前，只初始化到的那几格
    /// 帧恢复之后写成字段赋值）。和 <c>t = Default()</c> 一样是每次进 MoveNext 都先做的初始化，不是用户语句；折回时挪到新入口
    /// （见 <see cref="RestoreSkippedPrologue"/>）。不认它的话装着状态读的那块就不算分发块，每个状态的恢复点都落在它自己身上。
    /// </summary>
    private static bool IsFrameValueInitialization(SemanticStatement statement) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Field { IsStatic: false, Receiver: var receiver },
            Value: var value
        }
        && FrameValueRoot(receiver) is not null
        && IsPrologueValue(value)
        && !SemanticExpressionWalk.All(value).Any(node => node is SemanticExpression.Local or SemanticExpression.Parameter);

    private static SemanticExpression.Local? FrameValueRoot(SemanticExpression? receiver)
    {
        while (receiver is SemanticExpression.Field { IsStatic: false, Receiver: var outer, Type: TypeConstraint.ManagedValue })
        {
            receiver = outer;
        }

        return receiver as SemanticExpression.Local is { Type: TypeConstraint.ManagedValue } root ? root : null;
    }

    /// <summary>
    /// 入口块里可以挪到新入口的值：不调用、不分配、不读内存。一颗默认值上的字段（<c>Default().center</c>：clang 在入口把
    /// 值类型的栈槽清零，降层成了取整颗默认值的一个分量）是常量，不是内存读。
    /// </summary>
    private static bool IsPrologueValue(SemanticExpression expression)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect" or "object_new"
                }
                || item is SemanticExpression.Field field && !OfDefaultValue(field))
            {
                return false;
            }
        }

        return true;
    }

    private static bool OfDefaultValue(SemanticExpression.Field field)
    {
        var receiver = field.Receiver;
        while (receiver is SemanticExpression.Field outer)
        {
            receiver = outer.Receiver;
        }

        return receiver is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" };
    }

    private static bool MentionsState(
        SemanticExpression expression,
        IReadOnlySet<int> stateLocals)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.Field { Key.Name: { } name }
                && name.Contains("1__state", StringComparison.Ordinal))
            {
                return true;
            }

            if (item is SemanticExpression.Local local && stateLocals.Contains(local.Id))
            {
                return true;
            }
        }

        return false;
    }

    private static bool MentionsThisCapture(SemanticExpression expression)
    {
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            if (item is SemanticExpression.Field { Key.Name: { } name }
                && name.Contains("4__this", StringComparison.Ordinal))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 沿状态开关走一条路径时各量的值。开关上的条件是对状态值做过算术的比较
    /// （clang 把 <c>state == 1 || state == 2</c> 收成 <c>(state - 1) &lt;u 2</c>，差值常先落进一个局部），
    /// 所以整棵表达式按值求：路径上的局部赋值逐句记下；读状态字段得当前状态（路径上写过就是写入的值）；
    /// 不在路径上赋值的局部按全方法唯一定义、以入口状态求。常量、加减乘、位运算、移位、比较、逻辑运算照算，
    /// 按类型宽度截断，比较按操作数的符号性（任一侧无符号就按无符号）。碰到别的东西就求不出，不猜。
    /// </summary>
    private sealed class DispatchEvaluation(
        int entryState,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        private const int MaximumDepth = 16;
        private readonly Dictionary<int, long?> _locals = [];
        private long? _state = entryState;

        public void Step(SemanticStatement statement)
        {
            if (TryStateWrite(statement, out var written, definitions))
            {
                _state = written;
                return;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                _locals[target.Id] = Value(assign.Value, onPath: true, depth: 0);
            }
        }

        public long? Evaluate(SemanticExpression expression) => Value(expression, onPath: true, depth: 0);

        public bool TryCondition(SemanticExpression condition, out bool taken)
        {
            var value = Value(condition, onPath: true, depth: 0);
            taken = value is { } known && known != 0;
            return value is not null;
        }

        private long? Value(SemanticExpression expression, bool onPath, int depth)
        {
            if (depth > MaximumDepth)
            {
                return null;
            }

            switch (expression)
            {
                case SemanticExpression.Field { Key.Name: { } name } when name.Contains("1__state", StringComparison.Ordinal):
                    return onPath ? _state : entryState;
                case SemanticExpression.Local local when onPath && _locals.TryGetValue(local.Id, out var known):
                    return known;
                case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var definition):
                    return Value(definition, onPath: false, depth + 1);
                case SemanticExpression.Constant { Value: bool flag }:
                    return flag ? 1 : 0;
                case SemanticExpression.Constant when SemanticConstants.TryInt64(expression, out var constant):
                    return constant;
                case SemanticExpression.Unary unary when Value(unary.Operand, onPath, depth + 1) is { } operand:
                    return unary.Operator switch
                    {
                        "!" => operand == 0 ? 1 : 0,
                        "-" => Truncate(-operand, expression.Type),
                        "~" => Truncate(~operand, expression.Type),
                        "cast" or "conv" => Truncate(operand, expression.Type),
                        _ => null
                    };
                case SemanticExpression.Binary binary
                    when Value(binary.Left, onPath, depth + 1) is { } left
                        && Value(binary.Right, onPath, depth + 1) is { } right:
                    return Combine(binary, left, right);
                default:
                    return null;
            }
        }

        private static long? Combine(SemanticExpression.Binary binary, long left, long right)
        {
            if (Compare(binary, left, right) is { } relation)
            {
                return relation ? 1 : 0;
            }

            long? value = binary.Operator switch
            {
                "+" => left + right,
                "-" => left - right,
                "*" => left * right,
                "&" => left & right,
                "|" => left | right,
                "^" => left ^ right,
                "<<" when right is >= 0 and < 64 => left << (int)right,
                ">>" when right is >= 0 and < 64 => left >> (int)right,
                "&&" => left != 0 && right != 0 ? 1 : 0,
                "||" => left != 0 || right != 0 ? 1 : 0,
                _ => null
            };
            return value is { } computed ? Truncate(computed, binary.Type) : null;
        }

        private static bool? Compare(SemanticExpression.Binary binary, long left, long right)
        {
            if (binary.Operator is not ("==" or "!=" or "<" or ">" or "<=" or ">=" or "eq" or "ne" or "lt" or "gt"
                or "le" or "ge" or "ceq" or "cne" or "clt" or "cgt" or "cle" or "cge"))
            {
                return null;
            }

            var width = Math.Max(ValueWidth(binary.Left.Type), ValueWidth(binary.Right.Type));
            var mask = width >= 64 ? ulong.MaxValue : (1UL << width) - 1;
            var compare = IsUnsignedType(binary.Left.Type) || IsUnsignedType(binary.Right.Type)
                ? ((ulong)left & mask).CompareTo((ulong)right & mask)
                : SignExtend(left, width).CompareTo(SignExtend(right, width));
            return binary.Operator switch
            {
                "==" or "eq" or "ceq" => compare == 0,
                "!=" or "ne" or "cne" => compare != 0,
                "<" or "lt" or "clt" => compare < 0,
                ">" or "gt" or "cgt" => compare > 0,
                "<=" or "le" or "cle" => compare <= 0,
                _ => compare >= 0
            };
        }
    }

    /// <summary>按表达式类型的宽度截断（按符号性扩回 64 位）；宽度未知时按 32 位（状态是 int）。</summary>
    private static long Truncate(long value, TypeConstraint type)
    {
        var width = ValueWidth(type);
        return IsUnsignedType(type)
            ? width >= 64 ? value : (long)((ulong)value & ((1UL << width) - 1))
            : SignExtend(value, width);
    }

    private static int ValueWidth(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: > 0 and <= 64 } integer ? integer.Width : 32;

    private static bool IsUnsignedType(TypeConstraint type) =>
        type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };

    private static long SignExtend(long value, int width) =>
        width >= 64 ? value : (value << (64 - width)) >> (64 - width);

    private static bool TryStateWrite(
        SemanticStatement statement,
        out int state,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        state = 0;
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Key.Name: { } name, Receiver: var receiver },
                Value: SemanticExpression.Constant { Value: { } value }
            }
            && name.Contains("1__state", StringComparison.Ordinal)
            && (receiver is null || IsThisStateAddress(receiver, definitions))
            && TryInt(value, out state))
        {
            return true;
        }

        // ARM64 上 1__state 常被降成 store_writeback(this, off) + store.unknown(N, ptr, -8)；
        // 必须校验目标地址明确源自当前状态机 `this`，绝不误删任意堆/数组/结构体的 -2..64 常量写！
        return statement is SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: { Length: >= 2 } arguments
            }
            && TryConstantInt(arguments[0], out state)
            && state is >= -2 and <= 64
            && IsThisStateAddress(arguments[1], definitions);
    }

    private static bool IsThisStateAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        int depth = 0)
    {
        if (depth > 8)
        {
            return false;
        }

        return address switch
        {
            SemanticExpression.Parameter { Index: -1 } => true,
            SemanticExpression.Local local when definitions is not null && definitions.TryGetValue(local.Id, out var defined) =>
                IsThisStateAddress(defined, definitions, depth + 1),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.store_writeback" or "ptr.add" or "arm64.add",
                Arguments: [var inner, ..]
            } => IsThisStateAddress(inner, definitions, depth + 1),
            SemanticExpression.Binary { Operator: "+" or "-", Left: var inner } =>
                IsThisStateAddress(inner, definitions, depth + 1),
            _ => false
        };
    }

    private static bool IsProtocolResultAssign(
        SemanticStatement statement,
        IReadOnlySet<int> protocolLocals) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local local,
            Value: SemanticExpression.Constant { Value: { } value }
        }
        && protocolLocals.Contains(local.Id)
        && TryInt(value, out var number)
        && number is 0 or 1;

    private static HashSet<int> ProtocolLocals(SemanticBlock block)
    {
        var locals = new HashSet<int>();
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Return
                {
                    Value: SemanticExpression.Local local
                })
            {
                locals.Add(local.Id);
            }
        }

        return locals;
    }

    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local && local.Id > max)
            {
                max = local.Id;
            }
        }

        return max + 1;
    }

    private static bool TryConstantInt(SemanticExpression expression, out int value)
    {
        value = 0;
        return expression is SemanticExpression.Constant { Value: { } raw } && TryInt(raw, out value);
    }

    private static bool TryInt(object value, out int number)
    {
        switch (value)
        {
            case int integer:
                number = integer;
                return true;
            case long longInteger when longInteger is >= int.MinValue and <= int.MaxValue:
                number = (int)longInteger;
                return true;
            case uint unsigned:
                number = unchecked((int)unsigned);
                return true;
            case ulong unsigned when unsigned <= uint.MaxValue:
                // IL2CPP 比较立即数几乎都是 UInt64。4294967295UL 是 state=-1。
                number = unchecked((int)(uint)unsigned);
                return true;
            case short small:
                number = small;
                return true;
            case ushort smallUnsigned:
                number = smallUnsigned;
                return true;
            case byte tiny:
                number = tiny;
                return true;
            case sbyte signedTiny:
                number = signedTiny;
                return true;
            case bool flag:
                number = flag ? 1 : 0;
                return true;
            default:
                number = 0;
                return false;
        }
    }

    private static bool IsCompilerBookkeeping(
        SemanticStatement statement,
        out SemanticExpression? current) =>
        IsCompilerBookkeeping(statement, out current, out _);

    private static bool IsCompilerBookkeeping(
        SemanticStatement statement,
        out SemanticExpression? current,
        out TypeConstraint? currentFieldType)
    {
        current = null;
        currentFieldType = null;
        // 显示类自己的 `<>4__this`（lambda 捕获的外层 this：`d.<>4__this = this.<>4__this`）是用户捕获，不是状态机簿记；
        // 删掉它，闭包折叠就只能给 lambda 体里的外层 this 补一个未赋值的局部。
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Key.Name: { } name } target,
                Value: { } value
            }
            && !DisplayClassLambdaFolding.IsDisplayClassName(target.Key.DeclaringType.Name))
        {
            if (name.Contains("2__current", StringComparison.Ordinal))
            {
                current = value;
                currentFieldType = target.Type;
                return true;
            }

            return CompilerGeneratedNames.IsStateMachineField(name)
                || name.Contains("1__state", StringComparison.Ordinal);
        }

        return false;
    }

    /// <summary>
    /// 同一块里已经收成 <c>new WaitForSeconds(x)</c>，<c>2__current</c> 却还是
    /// <c>call.unknown(typeof(WaitForSeconds), x)</c>。源码是 <c>yield return new …</c>。
    /// </summary>
    private static SemanticExpression? PreferYieldedObject(
        SemanticExpression yielded,
        ImmutableArray<SemanticStatement>.Builder statements,
        SemanticBlock block)
    {
        if (yielded is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown",
                Arguments.Length: >= 1
            })
        {
            return null;
        }

        foreach (var statement in statements.Concat(block.Statements))
        {
            if (statement is not SemanticStatement.Assign assign
                || assign.Value is not SemanticExpression.NewObject created
                || !SameYieldedType(yielded, created))
            {
                continue;
            }

            return assign.Target is SemanticExpression.Local local ? local : created;
        }

        return null;
    }

    private static bool IsYield(SemanticStatement statement) =>
        statement is SemanticStatement.Expression
        {
            Value: SemanticExpression.RuntimeIntrinsic { Name: "yield.return" or "yield.break" }
        }
        || statement is SemanticStatement.Return
        {
            Value: SemanticExpression.RuntimeIntrinsic { Name: "yield.return" or "yield.break" }
        };

    private static SemanticStatement YieldReturn(
        SemanticExpression value,
        EvidenceSet evidence,
        TypeConstraint? currentFieldType = null)
    {
        if (IsNullYield(value, currentFieldType))
        {
            value = new SemanticExpression.Constant(
                null,
                new TypeConstraint.ManagedReference(
                    new TypeKey("mscorlib.dll", "System", "Object"),
                    evidence),
                evidence);
        }

        return new SemanticStatement.Expression(
            new SemanticExpression.RuntimeIntrinsic(
                "yield.return",
                [value],
                value.Type,
                evidence),
            evidence);
    }

    /// <summary>
    /// <c>IEnumerator.Current = 0</c> 在引用类型迭代器上是空引用（<c>yield return null</c>）；
    /// 值类型迭代器（<c>IEnumerator&lt;int&gt;</c>/<c>bool</c>/枚举/结构体）的 <c>0</c> 是真实数值，绝不可改写成 <c>null</c>！
    /// </summary>
    private static bool IsNullYield(SemanticExpression value, TypeConstraint? currentFieldType = null)
    {
        if (value is SemanticExpression.Constant { Value: null })
        {
            return true;
        }

        if (currentFieldType is TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
        {
            return false;
        }

        if (value.Type is TypeConstraint.ManagedValue or TypeConstraint.Float or TypeConstraint.Enum)
        {
            return false;
        }

        return SemanticConstants.TryInt64(value, out var number) && number == 0;
    }

    /// <summary>
    /// 把 <paramref name="statement"/> 挪到 yield 之前会不会改了 yield 出去的值：值里读的局部被它提到，
    /// 或者值要读内存而它写内存 / 调用；值里本身有调用、分配这类有副作用的求值也算（先后次序会变）。
    /// current 的写在 lowering 之后通常是 <c>current = xN</c> / 常量，只看局部。
    /// </summary>
    private static bool MayAffect(SemanticStatement statement, SemanticExpression yielded)
    {
        var value = yielded is SemanticExpression.RuntimeIntrinsic { Name: "yield.return", Arguments: [var payload] } ? payload : yielded;
        var mentioned = SemanticExpressionWalk.All(statement)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var touchesMemory = statement is SemanticStatement.StoreIntrinsic or SemanticStatement.Assign { Target: not SemanticExpression.Local }
            || SemanticExpressionWalk.All(statement).Any(node =>
                node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.RuntimeIntrinsic);
        return SemanticExpressionWalk.All(value).Any(node => node switch
        {
            SemanticExpression.Local local => mentioned.Contains(local.Id),
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Binary or SemanticExpression.Unary => false,
            SemanticExpression.Field or SemanticExpression.ArrayElement => touchesMemory,
            _ => true
        });
    }

    private static SemanticStatement YieldBreak(EvidenceSet evidence) =>
        new SemanticStatement.Return(
            new SemanticExpression.RuntimeIntrinsic(
                "yield.break",
                [],
                new TypeConstraint.Unknown(evidence),
                evidence),
            evidence);

    /// <summary>
    /// 跨 yield 的字段写 <c>this.&lt;x&gt;5__2 = v</c> 抬成一个局部的赋值。右边已经是局部时也另起一个、写成拷贝
    /// <c>x = v</c>：两个变量能不能并成一个要看活跃范围是否相交，交给后面按干扰图的拷贝合并判。直接沿用右边的编号
    /// 等于不判就合并——g2 StaticShadowMap.BakeRoutine 的 <c>t = index + 1</c> 在分支前算好、只在不 yield 的那条路上
    /// 写回 <c>&lt;index&gt;5__6</c>，合并后 yield 那条路也带着加过一的值，恢复时再加一，每轮加了两次。
    /// </summary>
    private static SemanticStatement RewriteAssign(
        SemanticStatement.Assign assign,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        Dictionary<string, SemanticExpression.Local> hoisted,
        ref int nextLocal)
    {
        var value = Substitute(
            assign.Value,
            captures,
            enclosingThis,
            hoisted,
            ref nextLocal);
        if (!TryHoistUserField(assign.Target, out var key))
        {
            // 跨 yield 的值类型局部常按子字段写入（`this.<obj>5__2.m_InternalOp = ...`）：
            // 沿字段接收者链向上找到根状态机用户字段并提前登记为提升局部，使后续 Substitute 统一将其替换。
            if (TryFindRootHoistableField(assign.Target, captures, out var rootField, out var rootKey)
                && !hoisted.ContainsKey(rootKey))
            {
                hoisted[rootKey] = new SemanticExpression.Local(
                    nextLocal++,
                    CompilerGeneratedNames.UserCaptureName(rootKey) ?? (CompilerGeneratedNames.IsWrapField(rootKey) ? null : rootKey),
                    rootField.Type,
                    rootField.Evidence);
            }

            return assign with
            {
                Target = Substitute(
                    assign.Target,
                    captures,
                    enclosingThis,
                    hoisted,
                    ref nextLocal),
                Value = value
            };
        }

        if (!hoisted.TryGetValue(key, out var local))
        {
            // <>7__wrapN（foreach 枚举器 / using 资源）没有用户名：留空，发射时按类型起名。
            local = new SemanticExpression.Local(
                nextLocal++,
                CompilerGeneratedNames.UserCaptureName(key) ?? (CompilerGeneratedNames.IsWrapField(key) ? null : key),
                value.Type,
                value.Evidence);
            hoisted[key] = local;
        }

        return assign with { Target = local, Value = value };
    }

    /// <summary>
    /// 跨 yield 的用户局部在状态机上是 <c>&lt;x&gt;5__N</c>。就地折 MoveNext
    /// 时 this 也是状态机，仍要把<strong>有右值的字段写</strong>抬成局部，
    /// 否则 <c>x = Call(); this.&lt;x&gt;5__2 = Call();</c> 合并不了。
    /// 只读、没有写过的字段仍留在字段上，避免抬出未赋值局部。
    /// </summary>
    private static bool TryHoistUserField(SemanticExpression target, out string key)
    {
        key = "";
        if (target is not SemanticExpression.Field { Key.Name: { } name, Receiver: var receiver }
            || !IsMoveNextReceiver(receiver)
            || CompilerGeneratedNames.IsStateMachineField(name)
            || name.Contains("2__current", StringComparison.Ordinal)
            || name.Contains("1__state", StringComparison.Ordinal)
            || name.Contains("4__this", StringComparison.Ordinal))
        {
            return false;
        }

        key = CompilerGeneratedNames.Normalize(name);
        return true;
    }

    private static bool TryFindRootHoistableField(
        SemanticExpression target,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        out SemanticExpression.Field rootField,
        out string rootKey)
    {
        rootField = null!;
        rootKey = "";
        var current = target;
        while (current is SemanticExpression.Field field)
        {
            if (TryHoistUserField(field, out var key)
                && !captures.ContainsKey(field.Key.Name)
                && !captures.ContainsKey(key))
            {
                rootField = field;
                rootKey = key;
                return true;
            }

            current = field.Receiver!;
        }

        return false;
    }

    /// <summary>
    /// 跨 yield 字段常和一个普通局部装着同一个值：<c>k = this.a.b; this.&lt;x&gt;5__2 = this.a.b;</c>。
    /// 同一块里、两次赋值之间没有写内存 / 调用 / 改到式中局部的语句，且式子本身不含调用和分配时，
    /// 后一次读到的就是同一个值，改写成拷贝 <c>h = k</c>。只改这一句：两个变量能不能合成一个
    /// 要看活跃范围是否相交（循环里旧值 / 新值同时活着的不能合），交给后面的拷贝合并按干扰图判。
    /// 式子文本相同不等于值相同——字段在两次读之间可能被改（协程恢复之间外部改过字段），调用每次都是新的一次。
    /// </summary>
    private static SemanticMethod MergeHoistedCopies(
        SemanticMethod method,
        Dictionary<string, SemanticExpression.Local> hoisted)
    {
        var hoistedIds = hoisted.Values.Select(local => local.Id).ToHashSet();
        if (hoistedIds.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            SemanticStatement[]? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local hoistedLocal,
                        Value: var value
                    } assign
                    || !hoistedIds.Contains(hoistedLocal.Id)
                    || value is SemanticExpression.Local
                    || !IsSideEffectFree(value)
                    || EarlierTwin(block, index, value, hoistedIds) is not { } twin)
                {
                    continue;
                }

                statements ??= [.. block.Statements];
                statements[index] = assign with { Value = twin };
            }

            if (statements is not null)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, [.. statements], block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 往前找装着同一个式子的局部；中间的语句只能是不碰内存的局部赋值，且不改那个局部、不改式中的局部。
    /// </summary>
    private static SemanticExpression.Local? EarlierTwin(
        SemanticBlock block,
        int index,
        SemanticExpression value,
        IReadOnlySet<int> hoistedIds)
    {
        var mentioned = SemanticExpressionWalk.All(value)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        for (var earlier = index - 1; earlier >= 0; earlier--)
        {
            if (block.Statements[earlier] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var assigned
                }
                || !IsSideEffectFree(assigned))
            {
                return null;
            }

            if (!hoistedIds.Contains(target.Id) && SameValue(assigned, value))
            {
                return target;
            }

            if (mentioned.Contains(target.Id))
            {
                return null;
            }
        }

        return null;
    }

    /// <summary>只读：局部、形参、常量、字段 / 元素读、运算。调用、分配、运行期内建都不算。</summary>
    private static bool IsSideEffectFree(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).All(item => item is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Field
            or SemanticExpression.ArrayElement
            or SemanticExpression.Unary
            or SemanticExpression.Binary);

    private static bool SameValue(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                Equals(first.Value, second.Value),
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key == second.Key
                && first.IsStatic == second.IsStatic
                && SameNullable(first.Receiver, second.Receiver),
            (SemanticExpression.Call first, SemanticExpression.Call second) =>
                first.DisplayName == second.DisplayName
                && (first.Method is null
                    || second.Method is null
                    || Equals(first.Method, second.Method))
                && SameNullable(first.Receiver, second.Receiver)
                && first.Arguments.Length == second.Arguments.Length
                && first.Arguments
                    .Zip(second.Arguments, SameValue)
                    .All(equal => equal),
            (SemanticExpression.NewObject first, SemanticExpression.NewObject second) =>
                first.ObjectType == second.ObjectType
                && first.SameInitializerForm(second)
                && first.Arguments.Length == second.Arguments.Length
                && first.Arguments
                    .Zip(second.Arguments, SameValue)
                    .All(equal => equal),
            _ => false
        };

    private static bool SameNullable(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            ({ } first, { } second) => SameValue(first, second),
            _ => false
        };

    private static SemanticMethod ApplyHoistedNames(
        SemanticMethod method,
        Dictionary<string, SemanticExpression.Local> hoisted)
    {
        var replacements = new Dictionary<int, SemanticExpression.Local>();
        foreach (var local in hoisted.Values)
        {
            if (!string.IsNullOrEmpty(local.PreferredName))
            {
                replacements[local.Id] = local;
            }
        }

        return replacements.Count == 0
            ? method
            : RewriteLocals(method, replacements, []);
    }

    private static SemanticMethod RewriteLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression.Local> replacements,
        HashSet<int> dropAssigns)
    {
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements
                .Where(statement => statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    }
                    || !dropAssigns.Contains(local.Id))
                .Select(statement => RenameLocals(statement, replacements))
                .ToImmutableArray();
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements,
                block.ExceptionSuccessors);
        }

        return SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement RenameLocals(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression.Local> names) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = RenameLocals(assign.Target, names),
                Value = RenameLocals(assign.Value, names)
            },
            SemanticStatement.Expression expression =>
                expression with { Value = RenameLocals(expression.Value, names) },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = RenameLocals(value, names) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = RenameLocals(thrown.Value, names) },
            SemanticStatement.ConditionalBranch branch =>
                branch with { Condition = RenameLocals(branch.Condition, names) },
            SemanticStatement.StoreIntrinsic store =>
                store with
                {
                    Arguments = store.Arguments
                        .Select(item => RenameLocals(item, names))
                        .ToImmutableArray()
                },
            _ => statement
        };

    private static SemanticExpression RenameLocals(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression.Local> names)
    {
        if (expression is SemanticExpression.Local local
            && names.TryGetValue(local.Id, out var named))
        {
            expression = named;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? RenameLocals(nested, names)
                    : null,
                Arguments = call.Arguments
                    .Select(item => RenameLocals(item, names))
                    .ToImmutableArray()
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? RenameLocals(nested, names)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RenameLocals(binary.Left, names),
                Right = RenameLocals(binary.Right, names)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RenameLocals(unary.Operand, names)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments
                    .Select(item => RenameLocals(item, names))
                    .ToImmutableArray()
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RenameLocals(element.Array, names),
                Index = RenameLocals(element.Index, names),
                Second = element.Second is { } trailing ? RenameLocals(trailing, names) : null
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments
                    .Select(item => RenameLocals(item, names))
                    .ToImmutableArray()
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = lambda.Body.IsDefaultOrEmpty ? lambda.Body : [.. lambda.Body.Select(item => RenameLocals(item, names))],
                Graph = lambda.Graph is { } graph ? MapGraph(graph, item => RenameLocals(item, names)) : null,
                StructuredBody = lambda.StructuredBody is { } structured
                    ? Structuring.StructuredExpressionMap.Map(
                        structured,
                        expr => RenameLocals(expr, names),
                        stmt => RenameLocals(stmt, names))
                    : null
            },
            _ => expression
        };
    }

    private static SemanticStatement Substitute(
        SemanticStatement statement,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        Dictionary<string, SemanticExpression.Local> hoisted,
        ref int nextLocal) =>
        statement switch
        {
            SemanticStatement.Assign assign => RewriteAssign(
                assign,
                captures,
                enclosingThis,
                hoisted,
                ref nextLocal),
            SemanticStatement.Expression expression =>
                expression with
                {
                    Value = Substitute(
                        expression.Value,
                        captures,
                        enclosingThis,
                        hoisted,
                        ref nextLocal)
                },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = Substitute(
                        value,
                        captures,
                        enclosingThis,
                        hoisted,
                        ref nextLocal)
                },
            SemanticStatement.Throw thrown =>
                thrown with
                {
                    Value = Substitute(
                        thrown.Value,
                        captures,
                        enclosingThis,
                        hoisted,
                        ref nextLocal)
                },
            SemanticStatement.ConditionalBranch branch =>
                branch with
                {
                    Condition = Substitute(
                        branch.Condition,
                        captures,
                        enclosingThis,
                        hoisted,
                        ref nextLocal)
                },
            SemanticStatement.StoreIntrinsic store =>
                store with
                {
                    Arguments = SubstituteAll(
                        store.Arguments,
                        captures,
                        enclosingThis,
                        hoisted,
                        ref nextLocal)
                },
            _ => statement
        };

    private static SemanticExpression Substitute(
        SemanticExpression expression,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        Dictionary<string, SemanticExpression.Local> hoisted,
        ref int nextLocal)
    {
        // 状态机的 this 被当成值抄进了寄存器（`x19 = this`，之后 `[x19, #0x20]` 读 <>4__this）：折回宿主之后源码里没有这个对象，
        // 留着它就得把状态机类型印出来（MoveNext 只剩桩）。宿主是实例方法时，这份值后面只用来读 <>4__this，就是宿主的 this。
        if (expression is SemanticExpression.Parameter { Index: -1 } && IsMoveNextReceiver(expression)
            && enclosingThis is { } host && !IsStateMachineTyped(host.Type))
        {
            return host;
        }

        if (expression is SemanticExpression.Field { Key.Name: { } name, Receiver: var receiver } read)
        {
            // 只认状态机自己的 <>4__this（接收者是 MoveNext 的 this）。显示类里的 iterator 局部函数是两层：
            // `this.<>4__this`（显示类实例）再 `.<>4__this`（外层对象）——外层那一层的接收者是个字段读，不是 this，
            // 得递归进去先换里层，否则两层塌成一层，`display.transform` 这种就出来了。
            if (name.Contains("4__this", StringComparison.Ordinal) && IsStateMachineOwnCapture(read))
            {
                // 就地折 MoveNext 时 this 就是状态机：源码读的是 <>4__this 字段。
                // 换成状态机 this 会把 LoadingScreen 收成 default(d__)。
                if (enclosingThis is { } machineThis && IsStateMachineTyped(machineThis.Type))
                {
                    return read with { Receiver = machineThis };
                }

                if (enclosingThis is { } self)
                {
                    return self;
                }
            }

            if (IsMoveNextReceiver(receiver)
                && (captures.TryGetValue(name, out var captured)
                    || captures.TryGetValue(CompilerGeneratedNames.Normalize(name), out captured)))
            {
                return captured;
            }

            if (IsMoveNextReceiver(receiver)
                && !CompilerGeneratedNames.IsStateMachineField(name)
                && !name.Contains("2__current", StringComparison.Ordinal)
                && !name.Contains("1__state", StringComparison.Ordinal))
            {
                var key = CompilerGeneratedNames.Normalize(name);
                if (hoisted.TryGetValue(key, out var hoistedLocal))
                {
                    return hoistedLocal;
                }

                // 就地折 MoveNext 时 this 就是状态机：源码读的是字段，
                // 没有对应的写就不要抬成未赋值局部。
                if (enclosingThis is { } machineThis && IsStateMachineTyped(machineThis.Type))
                {
                    return read with { Receiver = machineThis };
                }

                var local = new SemanticExpression.Local(
                    nextLocal++,
                    CompilerGeneratedNames.UserCaptureName(name) ?? key,
                    expression.Type,
                    expression.Evidence);
                hoisted[key] = local;
                return local;
            }
        }

        // 子表达式与 SemanticExpressionWalk.Children 一一对应：漏一种，提升字段出现在那里就留成字段读
        // （FlagPole 协程的 `new Vector3[this.<totalCoins>5__2]`：别处都换成了局部，数组长度里那三处没换，字段的写又已删掉）。
        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Substitute(nested, captures, enclosingThis, hoisted, ref nextLocal)
                    : null,
                Arguments = SubstituteAll(
                    call.Arguments,
                    captures,
                    enclosingThis,
                    hoisted,
                    ref nextLocal),
                StructureReturn = call.StructureReturn is { } slot
                    ? Substitute(slot, captures, enclosingThis, hoisted, ref nextLocal)
                    : null
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? Substitute(nested, captures, enclosingThis, hoisted, ref nextLocal)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Substitute(binary.Left, captures, enclosingThis, hoisted, ref nextLocal),
                Right = Substitute(binary.Right, captures, enclosingThis, hoisted, ref nextLocal)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = SubstituteAll(
                    created.Arguments,
                    captures,
                    enclosingThis,
                    hoisted,
                    ref nextLocal)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = SubstituteAll(
                    intrinsic.Arguments,
                    captures,
                    enclosingThis,
                    hoisted,
                    ref nextLocal),
                StructureReturn = intrinsic.StructureReturn is { } slot
                    ? Substitute(slot, captures, enclosingThis, hoisted, ref nextLocal)
                    : null,
                FloatRegisters = SubstituteAll(intrinsic.FloatRegisters, captures, enclosingThis, hoisted, ref nextLocal)
            },
            SemanticExpression.NewArray allocation => allocation with
            {
                Length = Substitute(allocation.Length, captures, enclosingThis, hoisted, ref nextLocal),
                ExtraLengths = SubstituteAll(allocation.ExtraLengths, captures, enclosingThis, hoisted, ref nextLocal),
                Elements = SubstituteAll(allocation.Elements, captures, enclosingThis, hoisted, ref nextLocal)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Substitute(element.Array, captures, enclosingThis, hoisted, ref nextLocal),
                Index = Substitute(element.Index, captures, enclosingThis, hoisted, ref nextLocal),
                Second = element.Second is { } second
                    ? Substitute(second, captures, enclosingThis, hoisted, ref nextLocal)
                    : null
            },
            SemanticExpression.Await awaited => awaited with
            {
                Expression = Substitute(awaited.Expression, captures, enclosingThis, hoisted, ref nextLocal)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Substitute(
                    unary.Operand,
                    captures,
                    enclosingThis,
                    hoisted,
                    ref nextLocal)
            },
            SemanticExpression.Lambda lambda => SubstituteLambdaExpression(
                lambda,
                captures,
                enclosingThis,
                hoisted,
                ref nextLocal),
            _ => expression
        };
    }

    private static SemanticExpression.Lambda SubstituteLambdaExpression(
        SemanticExpression.Lambda lambda,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        Dictionary<string, SemanticExpression.Local> hoisted,
        ref int nextLocal)
    {
        var next = nextLocal;
        var body = SubstituteLambda(lambda.Body, captures, enclosingThis, hoisted, ref next);
        SemanticMethod? graph = null;
        if (lambda.Graph is { } existingGraph)
        {
            var rebuilt = new SemanticMethod(existingGraph.Method, existingGraph.IsStatic, existingGraph.ReturnType, existingGraph.Parameters)
            {
                EntryBlockId = existingGraph.EntryBlockId
            };
            foreach (var block in existingGraph.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                foreach (var item in block.Statements)
                {
                    statements.Add(Substitute(item, captures, enclosingThis, hoisted, ref next));
                }

                rebuilt.AddBlock(new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors));
            }

            foreach (var diagnostic in existingGraph.Diagnostics.Items)
            {
                rebuilt.Diagnostics.Add(diagnostic);
            }

            graph = rebuilt;
        }

        Structuring.StructuredStatement.Block? structured = null;
        if (lambda.StructuredBody is { } existingStructured)
        {
            var counter = new[] { next };
            structured = Structuring.StructuredExpressionMap.Map(
                existingStructured,
                expr =>
                {
                    var localNext = counter[0];
                    var mapped = Substitute(expr, captures, enclosingThis, hoisted, ref localNext);
                    counter[0] = localNext;
                    return mapped;
                },
                stmt =>
                {
                    var localNext = counter[0];
                    var mapped = Substitute(stmt, captures, enclosingThis, hoisted, ref localNext);
                    counter[0] = localNext;
                    return mapped;
                });
            next = counter[0];
        }

        nextLocal = next;
        return lambda with
        {
            Body = body,
            Graph = graph,
            StructuredBody = structured
        };
    }

    private static ImmutableArray<SemanticStatement> SubstituteLambda(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        Dictionary<string, SemanticExpression.Local> hoisted,
        ref int nextLocal)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Substitute(
                builder[index],
                captures,
                enclosingThis,
                hoisted,
                ref nextLocal);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticExpression> SubstituteAll(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        Dictionary<string, SemanticExpression.Local> hoisted,
        ref int nextLocal)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Substitute(
                builder[index],
                captures,
                enclosingThis,
                hoisted,
                ref nextLocal);
        }

        return builder.ToImmutable();
    }

    private static bool IsLeftoverResidue(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Branch
            or SemanticStatement.ConditionalBranch
            or SemanticStatement.Return
            or SemanticStatement.Throw
            or SemanticStatement.IndirectBranch)
        {
            return false;
        }

        if (IsYield(statement))
        {
            return false;
        }

        if (IsCompilerBookkeeping(statement, out var yielded) && yielded is null)
        {
            return true;
        }

        if (IsFinallyCall(statement) || IsMachineProtocolStore(statement))
        {
            return true;
        }

        return MentionsProtocolStateInUnknownCall(statement);
    }

    private static bool IsFinallyCall(SemanticStatement statement)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.Call call
                && CompilerGeneratedNames.IsIteratorFinallyMethod(
                    call.Method?.Name ?? call.DisplayName))
            {
                return true;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic { Name: { } name }
                && CompilerGeneratedNames.IsIteratorFinallyMethod(name))
            {
                return true;
            }
        }

        return false;
    }

    private static bool IsMachineProtocolStore(SemanticStatement statement)
    {
        ImmutableArray<SemanticExpression> arguments = statement switch
        {
            SemanticStatement.StoreIntrinsic { Name: { } name } store
                when name.StartsWith("store.", StringComparison.Ordinal) => store.Arguments,
            SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: { } name } intrinsic
            } when name.StartsWith("store.", StringComparison.Ordinal) => intrinsic.Arguments,
            _ => default
        };
        return !arguments.IsDefaultOrEmpty && arguments.Any(IsStateMachineInstance);
    }

    private static bool MentionsProtocolStateInUnknownCall(SemanticStatement statement)
    {
        var calls = statement switch
        {
            SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } intrinsic
            } => SemanticExpressionWalk.All(intrinsic),
            SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } intrinsic
            } => SemanticExpressionWalk.All(intrinsic),
            _ => []
        };

        return calls.Any(item =>
            item is SemanticExpression.Field { Key.Name: { } name }
            && name.Contains("1__state", StringComparison.Ordinal));
    }

    /// <summary>
    /// MoveNext 里读捕获字段的接收者：就是状态机 this。类型还没收成
    /// <c>d__</c> 时，也认 <c>Parameter(-1)</c>。
    /// </summary>
    /// <summary>
    /// 这个 <c>&lt;&gt;4__this</c> 是状态机自己的字段，而不是显示类的：显示类里的 iterator 局部函数是两层
    /// （<c>this.&lt;&gt;4__this</c> 是显示类实例，再 <c>.&lt;&gt;4__this</c> 才是外层对象），已折进 MoveNext 的 lambda 体里
    /// 也带着显示类自己的 this。按字段的声明类型认；声明类型说不清时看接收者是不是状态机类型的 this。
    /// </summary>
    private static bool IsStateMachineOwnCapture(SemanticExpression.Field capture)
    {
        var owner = capture.Key.DeclaringType.Name;
        if (DisplayClassLambdaFolding.IsDisplayClassName(owner))
        {
            return false;
        }

        if (DisplayClassLambdaFolding.IsStateMachineName(owner))
        {
            return capture.Receiver is null || IsMoveNextReceiver(capture.Receiver);
        }

        return capture.Receiver is null
            || capture.Receiver is SemanticExpression.Parameter { Index: -1, Type: var receiverType }
                && (IsStateMachineTyped(receiverType) || receiverType is TypeConstraint.Unknown)
            || IsStateMachineInstance(capture.Receiver);
    }

    /// <summary>
    /// MoveNext 的 this。定型成别的类的 this 不是：lambda 体里那个 this 是委托目标（外层对象，<c>&lt;&gt;4__this</c>），
    /// 闭包折叠在 MoveNext 上把它留成定型为外层类的下标 -1 形参；当成状态机就把 <c>this.loadSlider</c> 抬成一颗没有定义的局部
    /// （cd SceneLoader.Start 的 <c>(float f) =&gt; loadSlider.value = f</c> 发射成「未定义局部值」）。
    /// </summary>
    private static bool IsMoveNextReceiver(SemanticExpression? expression) =>
        expression is SemanticExpression.Parameter { Index: -1, Type: var selfType }
            && !(selfType is TypeConstraint.ManagedReference { Type: not null } && !IsStateMachineTyped(selfType))
        || IsStateMachineInstance(expression);

    /// <summary>
    /// 折回宿主之后还在的状态机实例。不能把宿主自己的 <c>this</c> 算进来，
    /// 否则实例方法里对 <c>this</c> 的 store 会被当成协议残渣删掉。
    /// </summary>
    private static bool IsStateMachineInstance(SemanticExpression? expression)
    {
        if (expression is null)
        {
            return false;
        }

        if (IsStateMachineTyped(expression.Type))
        {
            return true;
        }

        return expression is SemanticExpression.Unknown { Reason: { } reason }
            && reason.Contains("未声明参数索引 -1", StringComparison.Ordinal);
    }

    private static bool IsStateMachineTyped(TypeConstraint? type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type.Name: { } name } => DisplayClassLambdaFolding.IsStateMachineName(name),
            TypeConstraint.ManagedValue { Type.Name: { } name } => DisplayClassLambdaFolding.IsStateMachineName(name),
            TypeConstraint.ManagedByRef { Type.Name: { } name } => DisplayClassLambdaFolding.IsStateMachineName(name),
            _ => false
        };

    private static SemanticMethod RebindHostParameters(SemanticMethod method)
    {
        var parameters = HostParameters(method);
        if (parameters.Count == 0)
        {
            return method;
        }

        var locals = HasYield(method)
            ? UniqueTypeLocals(method, parameters.Values.DistinctBy(item => item.Index))
            : [];
        if (parameters.Count == 0 && locals.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rebind(statement, parameters, locals);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static Dictionary<string, SemanticExpression.Parameter> HostParameters(
        SemanticMethod method)
    {
        var parameters = new Dictionary<string, SemanticExpression.Parameter>(
            StringComparer.Ordinal);
        foreach (var parameter in method.Parameters)
        {
            if (parameter.Index < 0 || string.IsNullOrEmpty(parameter.Name))
            {
                continue;
            }

            parameters[parameter.Name] = parameter;
            parameters[CompilerGeneratedNames.Normalize(parameter.Name)] = parameter;
        }

        return parameters;
    }

    private static bool TryHostParameter(
        string? fieldName,
        IReadOnlyDictionary<string, SemanticExpression.Parameter> parameters,
        out SemanticExpression.Parameter parameter)
    {
        parameter = null!;
        var user = CompilerGeneratedNames.UserCaptureName(fieldName);
        if (string.IsNullOrEmpty(user))
        {
            return false;
        }

        return parameters.TryGetValue(user, out parameter!)
            || parameters.TryGetValue(CompilerGeneratedNames.Normalize(user), out parameter!);
    }

    private static Dictionary<int, SemanticExpression.Parameter> UniqueTypeLocals(
        SemanticMethod method,
        IEnumerable<SemanticExpression.Parameter> parameters)
    {
        // 必须递归收集所有嵌套 lambda（Body / Graph / StructuredBody）内部的局部赋值：
        // 下方 SemanticExpressionWalk.All 会走入 lambda 内部，若只扫顶层块，lambda 自己定义的局部会被误判为「未赋值局部」，
        // 进而在唯一类型匹配时被覆写成宿主形参（如 colordots DotDef.MoveFinalRoutine 把 Action<bool> 覆写成 Action<Transform> Callback）。
        var assigned = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            CollectAssignedLocals(statement, assigned);
        }

        var used = new Dictionary<int, SemanticExpression.Local>();
        foreach (var expression in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local && !assigned.Contains(local.Id))
            {
                used.TryAdd(local.Id, local);
            }
        }

        var referencedParams = new HashSet<int>();
        foreach (var expression in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Parameter p && p.Index >= 0)
            {
                referencedParams.Add(p.Index);
            }
        }

        var copies = new Dictionary<int, SemanticExpression.Parameter>();
        foreach (var local in used.Values)
        {
            if (MatchHostParameterByName(local, parameters) is { } named)
            {
                copies[local.Id] = named;
                continue;
            }

            // 仅凭类型唯一匹配把未赋值局部代换成宿主形参风险极高：
            // 1) 若局部已有明确用户变量名（非空且非寄存器名）且与形参名不符，绝不按类型强行顶替；
            // 2) 数值/布尔原始类型（float/int/bool）的未赋值局部往往是被常量折叠掉 `= 0` 的计数器/计时器（如 float elapsed），
            //    绝不能错换成宿主形参（如 float duration）！
            // 3) 若该宿主形参已经在方法体中正常出现，则未赋值局部不是丢失的形参副本。
            if (HasDistinctUserLocalName(local.PreferredName)
                || local.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Unknown)
            {
                continue;
            }

            SemanticExpression.Parameter? match = null;
            var found = 0;
            foreach (var parameter in parameters)
            {
                if (!SameUserType(local.Type, parameter.Type))
                {
                    continue;
                }

                match = parameter;
                found++;
                if (found > 1)
                {
                    break;
                }
            }

            if (found == 1 && match is not null && !referencedParams.Contains(match.Index))
            {
                copies[local.Id] = match;
            }
        }

        return copies;

        static bool HasDistinctUserLocalName(string? name)
        {
            if (string.IsNullOrWhiteSpace(name))
            {
                return false;
            }

            var cleaned = CompilerGeneratedNames.UserCaptureName(name) ?? name;
            if (cleaned.Length == 0 || cleaned.StartsWith("local", StringComparison.Ordinal))
            {
                return false;
            }

            // ARM64 寄存器/临时名（x0..x30, w0..w30, s0..s31, d0..d31, q0..q31, v0..v31, t123）不算明确用户变量名。
            if (cleaned[0] is 'x' or 'w' or 's' or 'd' or 'q' or 'v' or 't' or 'r'
                && cleaned.Length >= 2
                && char.IsDigit(cleaned[1]))
            {
                return false;
            }

            return true;
        }
    }

    private static SemanticExpression.Parameter? MatchHostParameterByName(
        SemanticExpression.Local local,
        IEnumerable<SemanticExpression.Parameter> parameters)
    {
        var name = CompilerGeneratedNames.UserCaptureName(local.PreferredName)
            ?? local.PreferredName;
        if (string.IsNullOrEmpty(name))
        {
            return null;
        }

        SemanticExpression.Parameter? match = null;
        foreach (var parameter in parameters)
        {
            if (!CompilerGeneratedNames.Same(name, parameter.Name)
                && !CompilerGeneratedNames.Same(
                    CompilerGeneratedNames.Normalize(name),
                    CompilerGeneratedNames.Normalize(parameter.Name)))
            {
                continue;
            }

            if (match is not null)
            {
                return null;
            }

            match = parameter;
        }

        return match;
    }

    private static void CollectAssignedLocals(SemanticStatement statement, HashSet<int> assigned)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
        {
            assigned.Add(local.Id);
        }

        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            if (expr is not SemanticExpression.Lambda lambda)
            {
                continue;
            }

            if (!lambda.Body.IsDefaultOrEmpty)
            {
                foreach (var inner in lambda.Body)
                {
                    CollectAssignedLocals(inner, assigned);
                }
            }

            if (lambda.Graph is { } graph)
            {
                foreach (var inner in graph.Blocks.SelectMany(block => block.Statements))
                {
                    CollectAssignedLocals(inner, assigned);
                }
            }

            if (lambda.StructuredBody is { } structured)
            {
                CollectAssignedLocalsFromStructured(structured, assigned);
            }
        }
    }

    private static void CollectAssignedLocalsFromStructured(
        Structuring.StructuredStatement statement,
        HashSet<int> assigned)
    {
        switch (statement)
        {
            case Structuring.StructuredStatement.Semantic semantic:
                CollectAssignedLocals(semantic.Statement, assigned);
                break;
            case Structuring.StructuredStatement.Block block:
                foreach (var item in block.Statements)
                {
                    CollectAssignedLocalsFromStructured(item, assigned);
                }

                break;
            case Structuring.StructuredStatement.If conditional:
                CollectAssignedLocalsFromStructured(conditional.Then, assigned);
                if (conditional.Else is { } otherwise)
                {
                    CollectAssignedLocalsFromStructured(otherwise, assigned);
                }

                break;
            case Structuring.StructuredStatement.While loop:
                CollectAssignedLocalsFromStructured(loop.Body, assigned);
                break;
            case Structuring.StructuredStatement.DoWhile loop:
                CollectAssignedLocalsFromStructured(loop.Body, assigned);
                break;
            case Structuring.StructuredStatement.For loop:
                CollectAssignedLocals(loop.Initializer, assigned);
                CollectAssignedLocals(loop.Iterator, assigned);
                CollectAssignedLocalsFromStructured(loop.Body, assigned);
                break;
            case Structuring.StructuredStatement.ForEach loop:
                if (loop.Item is { } itemLocal)
                {
                    assigned.Add(itemLocal.Id);
                }

                CollectAssignedLocalsFromStructured(loop.Body, assigned);
                break;
            case Structuring.StructuredStatement.Using scope:
                assigned.Add(scope.Resource.Id);
                CollectAssignedLocalsFromStructured(scope.Body, assigned);
                break;
            case Structuring.StructuredStatement.Switch selection:
                foreach (var arm in selection.Cases)
                {
                    CollectAssignedLocalsFromStructured(arm.Body, assigned);
                }

                CollectAssignedLocalsFromStructured(selection.Default, assigned);
                break;
            case Structuring.StructuredStatement.Try guarded:
                if (guarded.Exception is { } exLocal)
                {
                    assigned.Add(exLocal.Id);
                }

                CollectAssignedLocalsFromStructured(guarded.Body, assigned);
                CollectAssignedLocalsFromStructured(guarded.Handler, assigned);
                break;
        }
    }

    private static bool SameUserType(TypeConstraint left, TypeConstraint right)
    {
        if (TypeConstraintShape.Same(left, right))
        {
            return true;
        }

        if (TypeKeyOf(left) is not { } leftKey || TypeKeyOf(right) is not { } rightKey)
        {
            return false;
        }

        if (!CompilerGeneratedNames.SameTypeName(leftKey.Name, rightKey.Name))
        {
            return false;
        }

        // 若两侧都带有闭合泛型实参，必须逐项匹配；绝不能把 Action<bool> 当成 Action<Transform>。
        if (!leftKey.Arguments.IsDefaultOrEmpty && !rightKey.Arguments.IsDefaultOrEmpty)
        {
            return SameClosedTypeKey(leftKey, rightKey);
        }

        return true;
    }

    private static bool SameClosedTypeKey(TypeKey left, TypeKey right)
    {
        if (!CompilerGeneratedNames.SameTypeName(left.Name, right.Name))
        {
            return false;
        }

        if (left.Arguments.IsDefaultOrEmpty || right.Arguments.IsDefaultOrEmpty)
        {
            return true;
        }

        if (left.Arguments.Length != right.Arguments.Length)
        {
            return false;
        }

        for (var i = 0; i < left.Arguments.Length; i++)
        {
            if (!SameClosedTypeKey(left.Arguments[i], right.Arguments[i]))
            {
                return false;
            }
        }

        return true;
    }

    private static TypeKey? TypeKeyOf(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: var key } => key,
            TypeConstraint.Enum { Type: var key } => key,
            _ => null
        };

    private static bool HasYield(SemanticMethod method) =>
        method.Blocks.SelectMany(block => block.Statements).Any(IsYield);

    private static SemanticStatement Rebind(
        SemanticStatement statement,
        IReadOnlyDictionary<string, SemanticExpression.Parameter> parameters,
        IReadOnlyDictionary<int, SemanticExpression.Parameter> locals) =>
        statement switch
        {
            // 写的字段本身不换（宿主里 `d.scr = scr` 写的是状态机字段），它的接收者照换：
            // `scr.demolitionType = 0` 的 scr 是抬出来的局部，只在这里不换成形参，就成了没有定义的局部（发射成 `(null).demolitionType`，g3 RFLimitations.DemolishableCor）。
            SemanticStatement.Assign assign => assign with
            {
                Target = assign.Target switch
                {
                    SemanticExpression.Field { Receiver: { } receiver } field => field with { Receiver = Rebind(receiver, parameters, locals) },
                    SemanticExpression.Field field => field,
                    var other => Rebind(other, parameters, locals)
                },
                Value = Rebind(assign.Value, parameters, locals)
            },
            SemanticStatement.Expression expression =>
                expression with { Value = Rebind(expression.Value, parameters, locals) },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rebind(value, parameters, locals) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rebind(thrown.Value, parameters, locals) },
            SemanticStatement.ConditionalBranch branch =>
                branch with { Condition = Rebind(branch.Condition, parameters, locals) },
            SemanticStatement.StoreIntrinsic store =>
                store with { Arguments = RebindAll(store.Arguments, parameters, locals) },
            _ => statement
        };

    private static SemanticExpression Rebind(
        SemanticExpression expression,
        IReadOnlyDictionary<string, SemanticExpression.Parameter> parameters,
        IReadOnlyDictionary<int, SemanticExpression.Parameter> locals)
    {
        if (expression is SemanticExpression.Local local
            && locals.TryGetValue(local.Id, out var copied))
        {
            return copied;
        }

        if (expression is SemanticExpression.Field field
            && TryHostParameter(field.Key.Name, parameters, out var captured)
            && (IsStateMachineInstance(field.Receiver)
                || DisplayClassLambdaFolding.IsStateMachineName(field.Key.DeclaringType.Name)))
        {
            return captured;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Rebind(nested, parameters, locals)
                    : null,
                Arguments = RebindAll(call.Arguments, parameters, locals)
            },
            SemanticExpression.Field nestedField => nestedField with
            {
                Receiver = nestedField.Receiver is { } nested
                    ? Rebind(nested, parameters, locals)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rebind(binary.Left, parameters, locals),
                Right = Rebind(binary.Right, parameters, locals)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rebind(unary.Operand, parameters, locals) },
            SemanticExpression.NewObject created =>
                created with { Arguments = RebindAll(created.Arguments, parameters, locals) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = RebindAll(intrinsic.Arguments, parameters, locals) },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = lambda.Body.IsDefaultOrEmpty ? lambda.Body : [.. lambda.Body.Select(item => Rebind(item, parameters, locals))],
                Graph = lambda.Graph is { } graph ? MapGraph(graph, item => Rebind(item, parameters, locals)) : null,
                StructuredBody = lambda.StructuredBody is { } structured
                    ? Structuring.StructuredExpressionMap.Map(
                        structured,
                        expr => Rebind(expr, parameters, locals),
                        stmt => Rebind(stmt, parameters, locals))
                    : null
            },
            SemanticExpression.Await awaitExpression => awaitExpression with
            {
                Expression = Rebind(awaitExpression.Expression, parameters, locals)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rebind(element.Array, parameters, locals),
                Index = Rebind(element.Index, parameters, locals),
                Second = element.Second is { } trailing ? Rebind(trailing, parameters, locals) : null
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticExpression> RebindAll(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<string, SemanticExpression.Parameter> parameters,
        IReadOnlyDictionary<int, SemanticExpression.Parameter> locals)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rebind(builder[index], parameters, locals);
        }

        return builder.ToImmutable();
    }

    private static bool SameYieldedType(
        SemanticExpression yielded,
        SemanticExpression.NewObject created)
    {
        foreach (var expression in SemanticExpressionWalk.All(yielded))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic intrinsic
                && FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                    intrinsic.Name,
                    out _,
                    out var fullName)
                && CompilerGeneratedNames.Same(
                    CompilerGeneratedNames.NestedSimpleName(fullName),
                    created.ObjectType.Name))
            {
                return true;
            }
        }

        return yielded.Type is TypeConstraint.ManagedReference { Type: { } type }
            && CompilerGeneratedNames.Same(type.Name, created.ObjectType.Name);
    }
}
