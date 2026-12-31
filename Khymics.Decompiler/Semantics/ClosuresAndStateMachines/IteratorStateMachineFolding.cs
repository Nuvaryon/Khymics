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
        (closures as IClosureSwitchLookup)?.CaptureCurrentSwitchProvider(method, switches);
        switches = ClosureSwitchHelper.WrapNormalizing(switches ?? ClosureSwitchHelper.FromCurrentRegistry());
        var attrLookup = fields as IStateMachineAttributeLookup;
        StateMachineAttributeKind attrKind = default;
        TypeKey attrMachine = default;
        var hasAttr = attrLookup is not null && attrLookup.TryGetStateMachine(method, out attrKind, out attrMachine);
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

        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method);
        if (IsIteratorMoveNext(method, attrLookup))
        {
            var enclosingThis = EnclosingThis(method);
            var inPlace = RewriteMoveNext(
                method,
                new Dictionary<string, SemanticExpression>(StringComparer.Ordinal),
                enclosingThis,
                switches,
                closures,
                coreLib,
                fields);
            return Finish(method, inPlace, method.Method.DeclaringType, fields);
        }

        // 状态机类型自身的非 MoveNext 协议方法（如 IEnumerable<T>.GetEnumerator、Reset、Dispose、get_Current、.ctor）
        // 在慢路径上也会 `new d__N(0)` 克隆枚举器：它们不是宿主启动方法，绝不能把 MoveNext 折进去。
        if (IsIteratorProtocolNonMoveNext(method.Method, attrLookup))
        {
            return new IteratorStateMachineFoldingResult(method, 0);
        }

        if (closures is null)
        {
            return new IteratorStateMachineFoldingResult(method, 0);
        }

        var foundInKickoff = TryFindStateMachine(method, out var allocated, out var captures, attrLookup, fields);
        if (hasAttr && attrKind == StateMachineAttributeKind.Iterator)
        {
            if (!foundInKickoff
                || (!TypeKey.SameDefinition(allocated, attrMachine) && method.Method.Token is not (null or 0)))
            {
                allocated = attrMachine;
                CollectKickoffCapturesForKnownStateMachine(method, allocated, captures, fields);
            }
            else if (TypeKey.SameDefinition(allocated, attrMachine)
                     && allocated.Arguments.IsDefaultOrEmpty
                     && !attrMachine.Arguments.IsDefaultOrEmpty)
            {
                allocated = attrMachine;
            }
        }
        else if (!foundInKickoff)
        {
            var isIterReturn = method.ReturnType is TypeConstraint.ManagedReference { Type.Name: var retName }
                && (retName.StartsWith("IEnumerable", StringComparison.Ordinal)
                    || retName.StartsWith("IEnumerator", StringComparison.Ordinal));
            if (!isIterReturn
                || method.Blocks.Count > 4
                || (closures as Pipeline.INestedStateMachineLookup)?.TryFindNestedStateMachine(method.Method, expectAsync: false, fields) is not { } nestedIter)
            {
                return new IteratorStateMachineFoldingResult(method, 0);
            }

            allocated = nestedIter;
            CollectKickoffCapturesForKnownStateMachine(method, allocated, captures, fields);
        }

        SeedDefaultHostCaptures(method, captures);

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
        var remappedCaptures = RemapKickoffCaptures(captures, moveNext);
        var moveNextSwitches = ClosureSwitchHelper.ResolveForClosure(moveNext, closures, switches);
        IteratorStateMachineFoldingResult result;
        Disassembly.JumpTableRegistry? hostRegistry;
        Disassembly.JumpTableRegistry? closureRegistry;
        using (ClosureSwitchHelper.EnterClosureJumpTables(moveNext, closures, switches, out hostRegistry, out closureRegistry))
        {
            var rewrittenMoveNext = RewriteMoveNext(moveNext, remappedCaptures, hostThis, moveNextSwitches, closures, coreLib, fields, allocated);
            result = Finish(method, rewrittenMoveNext, allocated, fields);
        }

        if (result.Folded > 0)
        {
            ClosureSwitchHelper.MergeInlinedJumpTables(result.Method, closureRegistry, hostRegistry);
        }

        return result;
    }

    /// <summary>
    /// 仅在嵌入启动方法时对 <c>MoveNext</c> 就地折回 yield。独立输出必须保留布尔返回及状态更新。
    /// </summary>
    internal static bool IsIteratorMoveNext(
        SemanticMethod method,
        IStateMachineAttributeLookup? attrLookup = null) =>
        (DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name)
            || (attrLookup is not null
                && attrLookup.IsCompilerStateMachineType(method.Method.DeclaringType, out var smKind)
                && smKind == StateMachineAttributeKind.Iterator))
        && (string.Equals(method.Method.Name, "MoveNext", StringComparison.Ordinal)
            || method.Method.Name.EndsWith(".MoveNext", StringComparison.Ordinal));

    private static bool IsIteratorProtocolNonMoveNext(
        MethodKey method,
        IStateMachineAttributeLookup? attrLookup) =>
        (DisplayClassLambdaFolding.IsStateMachineName(method.DeclaringType.Name)
            || (attrLookup is not null
                && attrLookup.IsCompilerStateMachineType(method.DeclaringType, out _)))
        && !string.Equals(method.Name, "MoveNext", StringComparison.Ordinal)
        && !method.Name.EndsWith(".MoveNext", StringComparison.Ordinal);

    private static IteratorStateMachineFoldingResult Finish(
        SemanticMethod method,
        SemanticMethod rewrittenMoveNext,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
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

        rewritten = Refine(rewritten, machineType, fields);
        return new IteratorStateMachineFoldingResult(rewritten, 1);
    }

    /// <summary>
    /// 折回之后、以及晚一趟 store/load 又收成字段之后：丢掉协议残渣，并把
    /// 状态机字段读折回宿主形参。对不上就原样保留。
    /// </summary>
    public static SemanticMethod Refine(SemanticMethod method) =>
        Refine(method, null, null);

    internal static SemanticMethod Refine(
        SemanticMethod method,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        // 没折成 yield 的启动方法还顶着 new d__ / 字段抄写，不能剥 store。
        var current = HasYield(method) ? StripResidue(method, machineType, fields) : method;
        current = RebindHostParameters(current);
        current = RebindAlreadyHoistedLocals(current);
        return RebindEnclosingThis(current);
    }

    /// <summary>联合求解在状态机展开后才识别出的字段写，也要使用先前已经提升的存储。</summary>
    internal static SemanticMethod RebindRecoveredStorage(SemanticMethod method)
    {
        if (!HasYield(method)) return method;
        var slots = new Dictionary<FieldKey, SemanticExpression.Local?>(FieldKey.ByDeclaringAndName);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local
                    {
                        IteratorStorage: { Receiver: SemanticExpression.Parameter { Index: -1 } } source
                    } local
                }) continue;
            if (!slots.TryGetValue(source.Key, out var prior))
                slots.Add(source.Key, local);
            else if (prior?.Id != local.Id || !FieldKey.TokenCompatibleEquals(prior.IteratorStorage!.Key, source.Key))
                slots[source.Key] = null;
        }
        if (slots.Count == 0) return method;

        return SemanticExpressionMap.Map(method, expression =>
            expression is SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Index: -1 } receiver } field
            && IsMoveNextReceiver(receiver)
            && slots.TryGetValue(field.Key, out var local)
            && local?.IteratorStorage is { } source
            && FieldKey.TokenCompatibleEquals(source.Key, field.Key)
                ? local
                : expression, descendIntoLambdas: false);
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
                } && CompilerGeneratedNames.IsOuterThisField(name)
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
            && CompilerGeneratedNames.IsOuterThisField(name)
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
                Second = element.Second is { } trailing ? ReplaceThisCapture(trailing, self) : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : ReplaceThisCaptureAll(element.ExtraIndices, self)
            },
            SemanticExpression.NewArray array => array with
            {
                Length = ReplaceThisCapture(array.Length, self),
                ExtraLengths = ReplaceThisCaptureAll(array.ExtraLengths, self),
                Elements = ReplaceThisCaptureAll(array.Elements, self)
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = ReplaceThisCapture(deref.Pointer, self)
            },
            SemanticExpression.AddressOf addressOf => addressOf with
            {
                Target = ReplaceThisCapture(addressOf.Target, self)
            },
            SemanticExpression.StackAlloc stackAlloc => stackAlloc with
            {
                Count = ReplaceThisCapture(stackAlloc.Count, self)
            },
            SemanticExpression.Await awaited => awaited with
            {
                Expression = ReplaceThisCapture(awaited.Expression, self)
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

    public static SemanticMethod StripResidue(SemanticMethod method) =>
        StripResidue(method, null, null);

    internal static SemanticMethod StripResidue(
        SemanticMethod method,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var effectiveMachineType = machineType ?? (IsIteratorMoveNext(method, fields as IStateMachineAttributeLookup) ? method.Method.DeclaringType : (TypeKey?)null);
        var readLocalIds = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? [assign.Value]
                : SemanticExpressionWalk.Roots(statement);
            foreach (var local in roots.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                readLocalIds.Add(local.Id);
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var changed = false;
        foreach (var block in method.Blocks)
        {
            var kept = block.Statements
                .Where(statement => !IsLeftoverResidue(statement, definitions, effectiveMachineType, fields)
                    && !(statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local wbTarget,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback }
                    } && !readLocalIds.Contains(wbTarget.Id)))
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
        out Dictionary<string, SemanticExpression> captures,
        IStateMachineAttributeLookup? attrLookup = null,
        IInstanceFieldLookup? fields = null)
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
                && (DisplayClassLambdaFolding.IsStateMachineName(created.ObjectType.Name)
                    || (attrLookup is not null
                        && attrLookup.IsCompilerStateMachineType(created.ObjectType, out var createdKind)
                        && createdKind == StateMachineAttributeKind.Iterator
                        && attrLookup.IsImmediateNestedInType(created.ObjectType, method.Method.DeclaringType))))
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
                && TryStateMachineType(allocated, value, method, out var found, attrLookup))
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

        if (localId is { } id)
        {
            CollectKickoffCapturesForLocal(method, id, type, captures, fields);
        }

        return true;
    }

    private static void RegisterKickoffCapture(
        Dictionary<string, SemanticExpression> captures,
        string field,
        SemanticExpression captured)
    {
        captures[field] = captured;
        captures[CompilerGeneratedNames.Normalize(field)] = captured;
        var paramMarker = field.IndexOf("3__", StringComparison.Ordinal);
        if (paramMarker >= 0 && paramMarker + 3 < field.Length)
        {
            var bareParam = field[(paramMarker + 3)..];
            captures.TryAdd(bareParam, captured);
            captures.TryAdd(CompilerGeneratedNames.Normalize(bareParam), captured);
        }
    }

    private static void CollectKickoffCapturesForLocal(
        SemanticMethod method,
        int rootLocalId,
        TypeKey machineType,
        Dictionary<string, SemanticExpression> captures,
        IInstanceFieldLookup? fields)
    {
        var smAliases = new HashSet<int> { rootLocalId };
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local aliasLoc, Value: var rhs }
                && PeelReceiverCast(rhs) is SemanticExpression.Local srcLoc
                && smAliases.Contains(srcLoc.Id))
            {
                smAliases.Add(aliasLoc.Id);
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: { } rawRecv,
                        Key.Name: { } field
                    },
                    Value: { } captured
                }
                && PeelReceiverCast(rawRecv) is SemanticExpression.Local receiver
                && smAliases.Contains(receiver.Id))
            {
                RegisterKickoffCapture(captures, field, captured);
                continue;
            }

            if (fields is not null
                && statement is SemanticStatement.StoreIntrinsic
                {
                    Name: "store.unknown",
                    Arguments: [var rawCaptured, var rawTarget, var offExpr]
                }
                && PeelReceiverCast(rawTarget) is SemanticExpression.Local storeRecv
                && smAliases.Contains(storeRecv.Id)
                && SemanticConstants.TryInt64(offExpr, out var offset)
                && fields.FindInstanceField(machineType, offset, method.Method.DeclaringType) is { Key.Name: { Length: > 0 } offsetField }
                && !CompilerGeneratedNames.IsIteratorStateField(offsetField)
                && !CompilerGeneratedNames.IsIteratorCurrentField(offsetField))
            {
                RegisterKickoffCapture(captures, offsetField, rawCaptured);
            }
        }
    }

    private static void CollectKickoffCapturesForKnownStateMachine(
        SemanticMethod method,
        TypeKey machineType,
        Dictionary<string, SemanticExpression> captures,
        IInstanceFieldLookup? fields)
    {
        int? returnedLocalId = null;
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Return { Value: { } retVal }
                && PeelReceiverCast(retVal) is SemanticExpression.Local retLoc)
            {
                returnedLocalId = retLoc.Id;
                break;
            }
        }

        if (returnedLocalId is { } id)
        {
            CollectKickoffCapturesForLocal(method, id, machineType, captures, fields);
        }
    }

    private static void SeedDefaultHostCaptures(
        SemanticMethod method,
        Dictionary<string, SemanticExpression> captures)
    {
        foreach (var parameter in method.Parameters)
        {
            if (parameter.Index < 0 || string.IsNullOrEmpty(parameter.Name))
            {
                continue;
            }

            captures.TryAdd(parameter.Name, parameter);
            captures.TryAdd(CompilerGeneratedNames.Normalize(parameter.Name), parameter);
            captures.TryAdd($"<>3__{parameter.Name}", parameter);
            captures.TryAdd($"__3__{parameter.Name}", parameter);
        }
    }

    private static bool TryStateMachineType(
        SemanticExpression.Local allocated,
        SemanticExpression value,
        SemanticMethod method,
        out TypeKey type,
        IStateMachineAttributeLookup? attrLookup = null)
    {
        type = default;
        if (TryExtractAllocatedTypeKey(value, out var valueTypeKey)
            && IsValidIteratorMachineCandidate(valueTypeKey, method.Method.DeclaringType, attrLookup))
        {
            if (allocated.Type is TypeConstraint.ManagedReference { Type: { } allocRefType }
                && TypeKey.SameDefinition(allocRefType, valueTypeKey)
                && !allocRefType.Arguments.IsDefaultOrEmpty)
            {
                type = allocRefType;
            }
            else
            {
                type = valueTypeKey;
            }

            return true;
        }

        if (allocated.Type is TypeConstraint.ManagedReference { Type: { } allocatedTypeKey }
            && IsValidIteratorMachineCandidate(allocatedTypeKey, method.Method.DeclaringType, attrLookup))
        {
            type = allocatedTypeKey;
            return true;
        }

        var name = TypeNameOf(value);
        if (string.IsNullOrEmpty(name)
            && allocated.Type is TypeConstraint.ManagedReference { Type.Name: { } typed })
        {
            name = typed;
        }

        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var candidate = new TypeKey(
            method.Method.DeclaringType.Assembly,
            method.Method.DeclaringType.Namespace,
            CompilerGeneratedNames.NestedSimpleName(name));
        if (!IsValidIteratorMachineCandidate(candidate, method.Method.DeclaringType, attrLookup))
        {
            return false;
        }

        type = candidate;
        return true;
    }

    private static bool IsValidIteratorMachineCandidate(
        TypeKey candidate,
        TypeKey hostDeclaringType,
        IStateMachineAttributeLookup? attrLookup) =>
        !string.IsNullOrEmpty(candidate.Name)
        && (DisplayClassLambdaFolding.IsStateMachineName(candidate.Name)
            || DisplayClassLambdaFolding.IsStateMachineName(CompilerGeneratedNames.NestedSimpleName(candidate.Name))
            || (attrLookup is not null
                && attrLookup.IsCompilerStateMachineType(candidate, out var candKind)
                && candKind == StateMachineAttributeKind.Iterator
                && attrLookup.IsImmediateNestedInType(candidate, hostDeclaringType)));

    private static bool TryExtractAllocatedTypeKey(SemanticExpression expression, out TypeKey typeKey)
    {
        var peeled = PeelReceiverCast(expression);
        switch (peeled)
        {
            case SemanticExpression.NewObject created:
                typeKey = created.ObjectType;
                return !string.IsNullOrEmpty(typeKey.Name);
            case SemanticExpression.RuntimeIntrinsic intrinsic
                when FactDbVirtualDispatchResolver.TryParseTypeUsageName(intrinsic.Name, out var asm, out var fullName)
                    && FactDbVirtualDispatchResolver.TypeKeyFromFullName(asm, fullName) is { Name.Length: > 0 } parsed:
                typeKey = parsed;
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.object_new" or "object_new" or "typeof", Arguments: [var arg0, ..] }
                when TryExtractAllocatedTypeKey(arg0, out typeKey):
                return true;
            case SemanticExpression.Call
            {
                Method.Name: "GetUninitializedObject" or "GetTypeFromHandle",
                Arguments: [var typeArg, ..]
            } when TryExtractAllocatedTypeKey(typeArg, out typeKey):
                return true;
            case SemanticExpression.RuntimeIntrinsic { Name: "call.unknown", Arguments.Length: >= 1 } call
                when TryExtractAllocatedTypeKey(call.Arguments[0], out typeKey):
                return true;
        }

        if (expression.Type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } exprRef }
            && !(exprRef.Namespace == "System" && exprRef.Name is "Object" or "Type"))
        {
            typeKey = exprRef;
            return true;
        }

        typeKey = default;
        return false;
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

    private static Dictionary<string, SemanticExpression> RemapKickoffCaptures(
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticMethod moveNext)
    {
        if (captures.Count == 0)
        {
            return new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        }

        var moveNextLocals = new HashSet<int>();
        var nextLocal = NextLocalId(moveNext);
        foreach (var expression in moveNext.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                moveNextLocals.Add(local.Id);
            }
        }

        var remap = new Dictionary<int, int>();
        var result = new Dictionary<string, SemanticExpression>(captures.Count, StringComparer.Ordinal);
        foreach (var (key, value) in captures)
        {
            result[key] = SemanticExpressionMap.Map(
                value,
                node =>
                {
                    if (node is SemanticExpression.Local local && moveNextLocals.Contains(local.Id))
                    {
                        if (!remap.TryGetValue(local.Id, out var freshId))
                        {
                            freshId = nextLocal++;
                            remap[local.Id] = freshId;
                        }

                        return local with { Id = freshId };
                    }

                    return node;
                },
                descendIntoLambdas: true);
        }

        return result;
    }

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
        IClosureMethodResolver? closures,
        string coreLib = "mscorlib.dll",
        IInstanceFieldLookup? fields = null,
        TypeKey? explicitMachineType = null)
    {
        var irMachineType = IsIteratorMoveNext(moveNext, fields as IStateMachineAttributeLookup)
            || string.Equals(moveNext.Method.Name, "MoveNext", StringComparison.Ordinal)
            || moveNext.Method.Name.EndsWith(".MoveNext", StringComparison.Ordinal)
            ? moveNext.Method.DeclaringType
            : UnwrapOwner(moveNext.Parameters.FirstOrDefault(p => p.Index == -1)?.Type);
        var machineType = explicitMachineType is { Name.Length: > 0 } em ? em : irMachineType;
        moveNext = JointSolver.UnifiedStateMachineReducer.NormalizeFgsFieldData(moveNext, fields);
        moveNext = FoldNonNullStateMachineReceiverChecks(moveNext, machineType);
        moveNext = CollapseDisposingProtocolGuards(moveNext);
        if (!HasYield(moveNext))
        {
            moveNext = ForwardCurrentAddress(moveNext);
            moveNext = NormalizeStateMachineStructAccesses(moveNext, machineType, irMachineType ?? moveNext.Method.DeclaringType, fields, captures);
            moveNext = CoalesceCurrentStructWrites(moveNext);
        }

        moveNext = SplitMergedYields(moveNext, machineType, fields, forceIterator: true);
        // 已经折过的体（宿主拿到的是 MoveNext 自己那一趟折好的结果）上的异常边是还原出来的 try 区域，原样带着走。
        var fresh = !HasYield(moveNext);
        if (fresh)
        {
            var original = moveNext;
            moveNext = ForwardCurrentAddress(moveNext);
            moveNext = NormalizeStateMachineStructAccesses(moveNext, machineType, irMachineType ?? moveNext.Method.DeclaringType, fields, captures);
            moveNext = CoalesceCurrentStructWrites(moveNext);
            moveNext = DropFaultEdges(moveNext);
            if (closures is not null)
            {
                if (RestoreFinallyRegions(moveNext, closures, switches, machineType, fields) is not { } guarded)
                {
                    return original;
                }

                moveNext = guarded;
            }
            else if (moveNext.Blocks.SelectMany(block => block.Statements).Any(statement =>
                         IsFinallyCall(statement) || TryFrameStateWrite(statement, out var state) && state <= -3))
            {
                return original;
            }
        }

        var stateLocals = StateLocals(moveNext);
        var yieldStates = MapYieldStates(moveNext, machineType, fields);
        var resumes = MapStateResumes(moveNext, stateLocals, yieldStates.Values, switches, machineType, fields);
        if (MissingYieldState(resumes, yieldStates, moveNext) is not null)
        {
            var normalizedCurrent = NormalizeFgsDirectCurrentCalls(moveNext, resumes, yieldStates, machineType, fields);
            if (!ReferenceEquals(normalizedCurrent, moveNext))
            {
                moveNext = normalizedCurrent;
                yieldStates = MapYieldStates(moveNext, machineType, fields);
                resumes = MapStateResumes(moveNext, stateLocals, yieldStates.Values, switches, machineType, fields);
            }
        }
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
        if (MissingYieldState(resumes, yieldStates, moveNext) is { } missing)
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
        foreach (var captured in captures.Values)
        {
            foreach (var local in SemanticExpressionWalk.All(captured).OfType<SemanticExpression.Local>())
            {
                if (local.Id >= nextLocal)
                {
                    nextLocal = local.Id + 1;
                }
            }
        }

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
                    coreLib,
                    machineType,
                    fields,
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
            // 无状态开关的极简单块 MoveNext（未读 `<>1__state`，仅有一块直接 yield 后返回或纯 yield break）：无需解析恢复分发，入口即首块。
            if (stateLocals.Count == 0
                && resumes.Count == 0
                && moveNext.Blocks.Count == 1
                && (yieldStates.Count == 1
                    || (yieldStates.Count == 0 && IsYieldBreakOnlyDispatcher(moveNext))))
            {
                entry = moveNext.EntryBlockId;
            }
            else if (unresolved
                || !resumes.TryGetValue(0, out entry)
                || (yieldStates.Count == 0 && !IsYieldBreakOnlyDispatcher(moveNext)))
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
        var definedByStorage = new Dictionary<string, Dictionary<int, SemanticExpression.Local>>(StringComparer.Ordinal);
        var definedByName = new Dictionary<string, Dictionary<int, SemanticExpression.Local>>(StringComparer.Ordinal);
        foreach (var statement in moveNext.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: var target, Value: var value })
            {
                if (TryHoistUserField(target, out var writtenKey))
                {
                    writtenFields.Add(writtenKey);
                }
                else if (target is SemanticExpression.Local local
                    && !(value is SemanticExpression.Field { Receiver: { } rhsReceiver } && IsMoveNextReceiver(rhsReceiver)))
                {
                    if (local.IteratorStorage is { Key.Name: { Length: > 0 } storageName })
                    {
                        var storageKey = CompilerGeneratedNames.Normalize(storageName);
                        if (!definedByStorage.TryGetValue(storageKey, out var byStorage))
                        {
                            definedByStorage[storageKey] = byStorage = [];
                        }

                        byStorage.TryAdd(local.Id, local);
                    }

                    if (local.PreferredName is { Length: > 0 } preferred)
                    {
                        if (!definedByName.TryGetValue(preferred, out var locals))
                        {
                            definedByName[preferred] = locals = [];
                        }

                        locals.TryAdd(local.Id, local);
                    }
                }
            }
        }

        if (definedByStorage.Count == 0 && definedByName.Count == 0)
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
                    || CompilerGeneratedNames.IsIteratorCurrentField(name)
                    || CompilerGeneratedNames.IsIteratorStateField(name)
                    || CompilerGeneratedNames.IsOuterThisField(name)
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
                    || hoisted.ContainsKey(key))
                {
                    continue;
                }

                SemanticExpression.Local? match = null;
                if (definedByStorage.TryGetValue(key, out var exactStorage) && exactStorage.Count == 1)
                {
                    match = exactStorage.Values.First();
                }
                else if (CompilerGeneratedNames.UserCaptureName(name) is { } userName
                    && definedByName.TryGetValue(userName, out var candidates))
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
    private static int? MissingYieldState(
        IReadOnlyDictionary<int, int> resumes,
        IReadOnlyDictionary<int, int> yieldStates,
        SemanticMethod? method = null)
    {
        if (!resumes.TryGetValue(-1, out var invalid))
        {
            return null;
        }

        var blocks = method?.Blocks.ToDictionary(b => b.Id);
        var written = yieldStates.Values.ToHashSet();
        for (var state = 1; resumes.TryGetValue(state, out var target) && target != invalid; state++)
        {
            if (blocks is not null
                && blocks.TryGetValue(target, out var targetBlock)
                && IsInvalidStateExitBlock(targetBlock))
            {
                break;
            }

            if (!written.Contains(state))
            {
                return state;
            }
        }

        return null;
    }

    private static bool IsInvalidStateExitBlock(SemanticBlock block) =>
        block.Statements is [SemanticStatement.Return { Value: SemanticExpression.Constant { Value: false or 0 or 0L or 0U or 0UL } }];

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

        // 依赖在前：按派发块里原来的先后（SplitMergedYields 复制共享尾块时可能共享同一语句实例引用，用 TryAdd 保持首次出现序）。
        var order = new Dictionary<SemanticStatement, int>(ReferenceEqualityComparer.Instance);
        var orderIndex = 0;
        foreach (var (_, block) in rewritten.OrderBy(pair => pair.Key))
        {
            foreach (var statement in block.Statements)
            {
                order.TryAdd(statement, orderIndex++);
            }
        }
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
        assign.Value is SemanticExpression.Field { Key.Name: var stateName } state
            && CompilerGeneratedNames.IsIteratorStateField(stateName)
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
            or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "sizeof" }
            or SemanticExpression.Binary { Operator: not ("/" or "%" or "div" or "udiv" or "rem" or "urem") }
            or SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "truncate" or "zero_extend" or "sign_extend" or "-" or "~" or "!" });

    private static SemanticBlock RewriteBlock(
        SemanticBlock block,
        IReadOnlyDictionary<string, SemanticExpression> captures,
        SemanticExpression.Parameter? enclosingThis,
        IReadOnlyDictionary<int, int> resumes,
        IReadOnlyDictionary<int, int> yieldStates,
        Dictionary<string, SemanticExpression.Local> hoisted,
        IReadOnlyDictionary<int, SemanticExpression> methodThisCopies,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        string coreLib,
        TypeKey? machineType,
        IInstanceFieldLookup? fields,
        ref int nextLocal,
        ref bool unresolved)
    {
        var protocolLocals = ProtocolLocals(block);
        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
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
            if (TryStateWrite(statement, out _, definitions, machineType, fields))
            {
                if (TraceFinallyRegions && statement is SemanticStatement.StoreIntrinsic)
                {
                    Console.Error.WriteLine($"[iterator raw-state] B{block.Id}\t{SemanticDump.Statement(statement)}");
                }

                continue;
            }

            if (IsIteratorProtocolResidue(statement, definitions, machineType, fields))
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
                        statements[earlier] = YieldReturn(value, statement.Evidence, coreLib, currentFieldType);
                        yieldCaptured = false;
                    }
                    else
                    {
                        yieldAt = statements.Count;
                        statements.Add(YieldReturn(value, statement.Evidence, coreLib, currentFieldType));
                    }

                    yielded = true;
                    if (TryResumeTarget(block.Id, yieldStates, resumes, out var resume))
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
                    && TryResumeTarget(block.Id, yieldStates, resumes, out var resume))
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
                    statements[at + 1] = YieldReturn(temporary, statements[at + 1].Evidence, coreLib);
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
            && TryResumeTarget(block.Id, yieldStates, resumes, out var target))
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
        IReadOnlyDictionary<int, int> yieldStates,
        IReadOnlyDictionary<int, int> resumes,
        out int target)
    {
        target = 0;
        return yieldStates.TryGetValue(blockId, out var state) && resumes.TryGetValue(state, out target);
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
        Structuring.ISwitchStructureProvider? switches,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var states = new HashSet<int>(yieldStates) { 0, -1 };
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (TryStateWrite(statement, out var written, definitions, machineType, fields))
                {
                    states.Add(written);
                }

                if (statement is SemanticStatement.ConditionalBranch branch)
                {
                    var hasRangeCompare = MentionsState(branch.Condition, stateLocals)
                        && SemanticExpressionWalk.All(branch.Condition).Any(e =>
                            e is SemanticExpression.Binary
                            {
                                Operator: "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u"
                                    or "lt" or "le" or "gt" or "ge" or "ult" or "ule" or "ugt" or "uge"
                            });
                    foreach (var expression in SemanticExpressionWalk.All(branch.Condition))
                    {
                        if (expression is SemanticExpression.Constant { Value: { } value }
                            && TryInt(value, out var compared))
                        {
                            states.Add(compared);
                            if (hasRangeCompare && compared is >= 0 and <= 64)
                            {
                                for (var s = 0; s <= compared; s++)
                                {
                                    states.Add(s);
                                }
                            }
                        }
                    }
                }
                else if (statement is SemanticStatement.Assign { Value: var rhs } && MentionsState(rhs, stateLocals))
                {
                    foreach (var expression in SemanticExpressionWalk.All(rhs))
                    {
                        if (expression is SemanticExpression.Constant { Value: { } value }
                            && TryInt(value, out var compared))
                        {
                            states.Add(compared);
                        }
                    }
                }
                else if (statement is SemanticStatement.IndirectBranch
                         && switches?.GetSwitch(method, block) is { } table)
                {
                    foreach (var item in table.Cases)
                    {
                        if (SemanticConstants.TryInt64(item.Match, out var m) && m is >= -16 and <= 512)
                        {
                            var cm = (int)m;
                            states.Add(cm - 1);
                            states.Add(cm);
                            states.Add(cm + 1);
                        }
                    }
                }
            }
        }

        var resumes = new Dictionary<int, int>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var start = DispatcherStart(method, blocks, stateLocals);
        foreach (var state in states)
        {
            if (TryFollowDispatcher(method, blocks, definitions, start, state, stateLocals, switches, out var user, machineType, fields))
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
    private static Dictionary<int, int> MapYieldStates(
        SemanticMethod method,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = StatementPredecessors(method);
        var definitions = SemanticDefinitions.Collect(method);
        var yields = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            if (!WritesCurrent(block)
                || !TryProtocolResumeState(block, blocks, predecessors, definitions, out var state, machineType, fields))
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
        out int state,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        var chain = ProtocolChain(start, blocks, definitions, machineType, fields);
        // 分裂共享块时保留全部语句。真正折叠前还要证明写入的是当前枚举器的状态。
        state = 0;
        if (!TryChainStateRegister(chain, out var position, out var value, definitions, machineType, fields)
            || chain[position.Block].Statements[position.Index] is SemanticStatement.Assign
                { Target: SemanticExpression.Field { Receiver: { } receiver } }
                && !IsStateMachineThisInChain(chain, position, receiver, definitions))
        {
            return false;
        }

        if (value is SemanticExpression.Constant constant)
        {
            return TryInt(constant.Value!, out state) && IsResumeState(state);
        }

        if (value is not SemanticExpression.Local register
            || ResolveInChain(chain, position, register.Id, blocks, predecessors) is not { } resolved)
        {
            return false;
        }

        state = unchecked((int)resolved);
        return IsResumeState(state);
    }

    /// <summary>yield 块及其后只做协议收尾（状态写、writeback、return）的块，按跳转顺序排成一串。</summary>
    private static List<SemanticBlock> ProtocolChain(
        SemanticBlock start,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        var chain = new List<SemanticBlock>();
        var current = start.Id;
        var seen = new HashSet<int>();
        while (seen.Add(current) && blocks.TryGetValue(current, out var block) && chain.Count < 16)
        {
            if (chain.Count > 0 && !IsProtocolBlock(block, definitions, machineType, fields))
            {
                break;
            }

            chain.Add(block);
            current = block.Statements.LastOrDefault() is SemanticStatement.Branch jump ? jump.TargetBlock : -1;
        }

        return chain;
    }

    /// <summary>按逆序找到最后一次状态写入，支持具名字段以及地址已证实的存储。</summary>
    private static bool TryChainStateRegister(
        IReadOnlyList<SemanticBlock> chain,
        out (int Block, int Index) position,
        out SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        for (var block = chain.Count - 1; block >= 0; block--)
        {
            var statements = chain[block].Statements;
            for (var index = statements.Length - 1; index >= 0; index--)
            {
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Key.Name: { } name },
                        Value: var written
                    }
                    && CompilerGeneratedNames.IsIteratorStateField(name))
                {
                    position = (block, index);
                    value = written;
                    return true;
                }

                if (statements[index] is SemanticStatement.StoreIntrinsic store
                    && IsStateFieldStoreTarget(store, definitions, machineType, fields))
                {
                    position = (block, index);
                    value = store.Arguments[0];
                    return true;
                }
            }
        }

        position = default;
        value = null!;
        return false;
    }

    private static bool IsStateMachineThisInChain(
        IReadOnlyList<SemanticBlock> chain,
        (int Block, int Index) position,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        int depth = 0)
    {
        if (depth > 8)
        {
            return false;
        }

        receiver = PeelReceiverCast(receiver);
        if (IsStateMachineThis(receiver, definitions, depth))
        {
            return true;
        }

        if (receiver is not SemanticExpression.Local local)
        {
            return false;
        }

        for (var bi = position.Block; bi >= 0; bi--)
        {
            var statements = chain[bi].Statements;
            var end = bi == position.Block ? position.Index : statements.Length;
            for (var si = end - 1; si >= 0; si--)
            {
                if (statements[si] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var assigned
                    }
                    && target.Id == local.Id)
                {
                    return IsStateMachineThisInChain(chain, (bi, si), assigned, definitions, depth + 1);
                }
            }
        }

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
    /// 一个块对应不了两个恢复点。寄存器拆分前就能从 current 的成员写识别挂起点，
    /// 这样各路径的字段、宽拷贝与状态号都能沿自己的定义传播。语义层仍可复用同一证明处理晚绑定的字段。
    /// </summary>
    internal static SemanticMethod SplitMergedYields(SemanticMethod method) =>
        SplitMergedYields(method, null, null, forceIterator: false);

    internal static SemanticMethod SplitMergedYields(
        SemanticMethod method,
        TypeKey? machineType,
        IInstanceFieldLookup? fields,
        bool forceIterator)
    {
        if (!forceIterator && !IsIteratorMoveNext(method, fields as IStateMachineAttributeLookup))
        {
            return method;
        }

        var current = ThreadConstantBooleanRouters(method);
        current = UnmergeSharedProtocolTails(current, machineType, fields);
        current = SinkHoistedCurrentWrites(current, machineType, fields);
        for (var round = 0; round < 8; round++)
        {
            var routed = ThreadConstantBooleanRouters(current);
            var next = SplitMergedYieldsOnce(routed);
            if (ReferenceEquals(next, current))
            {
                break;
            }

            current = UnmergeSharedProtocolTails(next, machineType, fields);
            current = SinkHoistedCurrentWrites(current, machineType, fields);
        }

        return current;
    }

    /// <summary>
    /// Clang 的 SimplifyCFG 常把分支两侧相同的 <c>this.&lt;&gt;2__current = V</c> 提公因式到条件分支之前：
    /// <c>B_pre: this.&lt;&gt;2__current = V; if (cond) goto B_s1 else B_s2;</c>（其中 <c>B_s1: state = s1; return true;</c>、
    /// <c>B_s2: state = s2; return true;</c>）。将无副作用的 <c>current</c> 写入下沉回各纯协议恢复叶子块，使每个恢复状态各自对应完整的 yield 块。
    /// </summary>
    private static SemanticMethod SinkHoistedCurrentWrites(
        SemanticMethod method,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        if (method.Blocks.Count == 0 || HasAsyncBuilderField(method))
        {
            return method;
        }

        var current = method;
        for (var pass = 0; pass < 4; pass++)
        {
            var blocks = current.Blocks.ToDictionary(b => b.Id);
            var predecessors = StatementPredecessors(current);
            var definitions = SemanticDefinitions.Collect(current);
            var nextId = current.Blocks.Max(b => b.Id) + 1;
            var rewritten = new Dictionary<int, SemanticBlock>();
            var added = new List<SemanticBlock>();
            var touchedBlocks = new HashSet<int>();
            var changed = false;

            static bool IsPureCurrentExpr(SemanticExpression expr) =>
                expr is SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter
                || expr is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
                || (expr is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner } && IsPureCurrentExpr(inner));

            static bool IsPureBranchExpr(SemanticExpression expr) =>
                SemanticExpressionWalk.All(expr).All(n => n is not (SemanticExpression.Call
                    or SemanticExpression.NewObject
                    or SemanticExpression.NewArray
                    or SemanticExpression.Await
                    or SemanticExpression.StackAlloc
                    or SemanticExpression.Lambda
                    or SemanticExpression.RuntimeIntrinsic));

            foreach (var sourceBlock in current.Blocks)
            {
                if (touchedBlocks.Contains(sourceBlock.Id) || sourceBlock.Statements.Length == 0)
                {
                    continue;
                }

                var currentIdx = -1;
                SemanticStatement? currentStmt = null;
                SemanticExpression? currentVal = null;
                var multipleCurrentWrites = false;
                for (var i = 0; i < sourceBlock.Statements.Length; i++)
                {
                    if (IsCompilerBookkeeping(sourceBlock.Statements[i], out var cVal) && cVal is not null)
                    {
                        if (currentIdx >= 0)
                        {
                            multipleCurrentWrites = true;
                            break;
                        }

                        currentIdx = i;
                        currentStmt = sourceBlock.Statements[i];
                        currentVal = cVal;
                    }
                }

                if (multipleCurrentWrites
                    || currentIdx < 0
                    || currentStmt is null
                    || currentVal is null
                    || !IsPureCurrentExpr(currentVal)
                    || TryProtocolResumeState(sourceBlock, blocks, predecessors, definitions, out _, machineType, fields))
                {
                    continue;
                }

                var valLocals = SemanticExpressionWalk.All(currentVal)
                    .OfType<SemanticExpression.Local>()
                    .Select(l => l.Id)
                    .ToHashSet();

                var tailClobbers = false;
                for (var i = currentIdx + 1; i < sourceBlock.Statements.Length - 1; i++)
                {
                    var afterStmt = sourceBlock.Statements[i];
                    if (afterStmt is not SemanticStatement.Assign { Target: SemanticExpression.Local afterLoc, Value: var afterVal }
                        || valLocals.Contains(afterLoc.Id)
                        || !IsPureBranchExpr(afterVal))
                    {
                        tailClobbers = true;
                        break;
                    }
                }

                if (tailClobbers)
                {
                    continue;
                }

                var pendingEdges = new Stack<(int FromId, int TargetId)>();
                switch (sourceBlock.Statements[^1])
                {
                    case SemanticStatement.Branch jmp:
                        pendingEdges.Push((sourceBlock.Id, jmp.TargetBlock));
                        break;
                    case SemanticStatement.ConditionalBranch cb when IsPureBranchExpr(cb.Condition):
                        pendingEdges.Push((sourceBlock.Id, cb.FalseBlock));
                        pendingEdges.Push((sourceBlock.Id, cb.TrueBlock));
                        break;
                    default:
                        continue;
                }

                var interiorVisited = new HashSet<int> { sourceBlock.Id };
                var leafEdges = new List<(int FromId, int TargetId)>();
                var treeValid = true;
                while (pendingEdges.TryPop(out var edge))
                {
                    if (touchedBlocks.Contains(edge.TargetId) || !blocks.TryGetValue(edge.TargetId, out var targetBlk))
                    {
                        treeValid = false;
                        break;
                    }

                    if (!WritesCurrent(targetBlk)
                        && TryProtocolResumeState(targetBlk, blocks, predecessors, definitions, out _, machineType, fields))
                    {
                        leafEdges.Add(edge);
                        continue;
                    }

                    if (interiorVisited.Count > 8
                        || !interiorVisited.Add(edge.TargetId)
                        || predecessors.GetValueOrDefault(edge.TargetId) is not [var solePred]
                        || solePred != edge.FromId
                        || !targetBlk.ExceptionSuccessors.SequenceEqual(sourceBlock.ExceptionSuccessors)
                        || targetBlk.Statements.Length == 0)
                    {
                        treeValid = false;
                        break;
                    }

                    var interiorOk = true;
                    for (var i = 0; i < targetBlk.Statements.Length - 1; i++)
                    {
                        if (targetBlk.Statements[i] is not SemanticStatement.Assign { Target: SemanticExpression.Local tLoc, Value: var tVal }
                            || valLocals.Contains(tLoc.Id)
                            || !IsPureBranchExpr(tVal))
                        {
                            interiorOk = false;
                            break;
                        }
                    }

                    if (!interiorOk)
                    {
                        treeValid = false;
                        break;
                    }

                    switch (targetBlk.Statements[^1])
                    {
                        case SemanticStatement.Branch nextJmp:
                            pendingEdges.Push((edge.TargetId, nextJmp.TargetBlock));
                            break;
                        case SemanticStatement.ConditionalBranch nextCb when IsPureBranchExpr(nextCb.Condition):
                            pendingEdges.Push((edge.TargetId, nextCb.FalseBlock));
                            pendingEdges.Push((edge.TargetId, nextCb.TrueBlock));
                            break;
                        default:
                            treeValid = false;
                            break;
                    }

                    if (!treeValid)
                    {
                        break;
                    }
                }

                if (!treeValid || leafEdges.Count < 2)
                {
                    continue;
                }

                var srcTrimmed = sourceBlock.Statements.RemoveAt(currentIdx);
                rewritten[sourceBlock.Id] = sourceBlock with { Statements = srcTrimmed };
                touchedBlocks.UnionWith(interiorVisited);

                foreach (var group in leafEdges.GroupBy(e => e.TargetId))
                {
                    var leafId = group.Key;
                    var leafBlk = blocks[leafId];
                    var edgeFromSet = group.Select(e => e.FromId).ToHashSet();
                    var allLeafPreds = predecessors.GetValueOrDefault(leafId) ?? [];
                    if (!touchedBlocks.Contains(leafId) && allLeafPreds.All(edgeFromSet.Contains))
                    {
                        rewritten[leafId] = leafBlk with { Statements = leafBlk.Statements.Insert(0, currentStmt) };
                        touchedBlocks.Add(leafId);
                    }
                    else
                    {
                        var cloneId = nextId++;
                        added.Add(leafBlk with
                        {
                            Id = cloneId,
                            Statements = leafBlk.Statements.Insert(0, currentStmt)
                        });
                        foreach (var fromId in edgeFromSet)
                        {
                            var baseFrom = rewritten.GetValueOrDefault(fromId) ?? blocks[fromId];
                            rewritten[fromId] = Retarget(baseFrom, leafId, cloneId);
                        }
                    }
                }

                changed = true;
            }

            if (!changed)
            {
                break;
            }

            var rebuilt = new SemanticMethod(current.Method, current.IsStatic, current.ReturnType, current.Parameters)
            {
                EntryBlockId = current.EntryBlockId
            };
            rebuilt.CopyMetadataFrom(current, copyDiagnostics: true);
            foreach (var blk in current.Blocks)
            {
                rebuilt.AddBlock(rewritten.GetValueOrDefault(blk.Id) ?? blk);
            }

            foreach (var blk in added)
            {
                rebuilt.AddBlock(blk);
            }

            current = rebuilt;
        }

        return current;
    }

    private static bool WritesAnyIteratorCurrent(SemanticMethod method) =>
        method.Blocks.SelectMany(b => b.Statements).Any(stmt =>
        {
            if (IsCompilerBookkeeping(stmt, out var cur) && cur is not null)
            {
                return true;
            }

            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Field leaf })
            {
                for (var f = leaf.Receiver as SemanticExpression.Field; f is not null; f = f.Receiver as SemanticExpression.Field)
                {
                    if (CompilerGeneratedNames.IsIteratorCurrentField(f.Key.Name) && IsOwnStateMachineField(f))
                    {
                        return true;
                    }
                }
            }

            return false;
        });

    private static bool HasAsyncBuilderField(SemanticMethod method) =>
        method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All).Any(e =>
            e is SemanticExpression.Field { Key.Name: var fn }
            && (fn.Contains("t__builder", StringComparison.Ordinal)
                || fn.Contains("v__promiseOfValueOrEnd", StringComparison.Ordinal)
                || fn.Contains("u__", StringComparison.Ordinal)));

    /// <summary>
    /// 拆解多跳共享协议尾巴 DAG（例如各 <c>yield return</c> 臂与最终 <c>yield break</c> 臂共同跳进
    /// <c>B_state: this.&lt;&gt;1__state = stateReg; goto B_ret; B_ret: return retReg;</c>），
    /// 并沿展开后的单前驱路径将常量状态号（含 <c>-1</c>）与布尔返回值就地物化。
    /// </summary>
    private static SemanticMethod UnmergeSharedProtocolTails(
        SemanticMethod method,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        if (method.Blocks.Count == 0
            || !WritesAnyIteratorCurrent(method)
            || HasAsyncBuilderField(method))
        {
            return method;
        }

        var current = method;
        for (var round = 0; round < 16 && current.Blocks.Count <= 4096; round++)
        {
            var blocks = current.Blocks.ToDictionary(b => b.Id);
            var definitions = SemanticDefinitions.Collect(current);
            var tailIds = ComputePureProtocolTailBlocks(current, blocks, definitions, machineType, fields);
            if (tailIds.Count == 0)
            {
                break;
            }

            var predecessors = StatementPredecessors(current);
            var multiPredTails = tailIds
                .Where(id => predecessors.TryGetValue(id, out var p)
                    && p.Distinct().Count() >= 2
                    && !p.Contains(id)
                    && TailChainReadsAnyLocal(id, blocks, tailIds)
                    && TailChainHasDisagreeingProtocolOutcomes(id, blocks, predecessors, definitions, tailIds, machineType, fields))
                .ToHashSet();
            if (multiPredTails.Count == 0)
            {
                break;
            }

            // 自顶向下展开共享尾巴 DAG：优先克隆前驱里不含其它多前驱尾巴块的节点，避免指数重复克隆。
            var frontier = multiPredTails
                .Where(id => !predecessors[id].Any(multiPredTails.Contains))
                .OrderBy(id => id)
                .ToList();
            if (frontier.Count == 0)
            {
                frontier.Add(multiPredTails.Min());
            }

            var nextId = current.Blocks.Max(b => b.Id) + 1;
            var replaced = new Dictionary<int, SemanticBlock>();
            var added = new List<SemanticBlock>();
            foreach (var targetId in frontier)
            {
                var distinctPreds = predecessors[targetId].Distinct().ToList();
                var template = blocks[targetId];
                for (var i = 1; i < distinctPreds.Count; i++)
                {
                    var predId = distinctPreds[i];
                    var cloneId = nextId++;
                    added.Add(template with { Id = cloneId });
                    var predBlock = replaced.GetValueOrDefault(predId) ?? blocks[predId];
                    replaced[predId] = Retarget(predBlock, targetId, cloneId);
                }
            }

            if (added.Count == 0)
            {
                break;
            }

            var nextMethod = new SemanticMethod(current.Method, current.IsStatic, current.ReturnType, current.Parameters)
            {
                EntryBlockId = current.EntryBlockId
            };
            nextMethod.CopyMetadataFrom(current, copyDiagnostics: true);
            foreach (var block in current.Blocks)
            {
                nextMethod.AddBlock(replaced.GetValueOrDefault(block.Id) ?? block);
            }

            foreach (var block in added)
            {
                nextMethod.AddBlock(block);
            }

            current = nextMethod;
        }

        return ReferenceEquals(current, method)
            ? method
            : MaterializeConstantProtocolTails(current, machineType, fields);
    }

    private static HashSet<int> ComputePureProtocolTailBlocks(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        var tailIds = new HashSet<int>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                if (block.Id == method.EntryBlockId
                    || !block.ExceptionSuccessors.IsEmpty
                    || block.Statements.Length == 0
                    || tailIds.Contains(block.Id))
                {
                    continue;
                }

                var term = block.Statements[^1];
                var validTerminator = term is SemanticStatement.Return
                    || (term is SemanticStatement.Branch { TargetBlock: var jumpTarget }
                        && jumpTarget != block.Id
                        && tailIds.Contains(jumpTarget)
                        && !ReachesInTailGraph(jumpTarget, block.Id, blocks, tailIds));
                if (!validTerminator)
                {
                    continue;
                }

                var allPure = true;
                for (var i = 0; i < block.Statements.Length - 1; i++)
                {
                    if (!IsPureProtocolTailStatement(block.Statements[i], definitions, machineType, fields))
                    {
                        allPure = false;
                        break;
                    }
                }

                if (allPure && tailIds.Add(block.Id))
                {
                    changed = true;
                }
            }
        }

        return tailIds;

        static bool ReachesInTailGraph(
            int from,
            int goal,
            IReadOnlyDictionary<int, SemanticBlock> blocks,
            HashSet<int> tailIds)
        {
            var cur = from;
            var seen = new HashSet<int>();
            while (seen.Add(cur) && tailIds.Contains(cur) && blocks.TryGetValue(cur, out var blk))
            {
                if (cur == goal)
                {
                    return true;
                }

                if (blk.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next })
                {
                    break;
                }

                cur = next;
            }

            return cur == goal;
        }
    }

    private static bool TailChainReadsAnyLocal(
        int startId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlySet<int> tailIds)
    {
        var cur = startId;
        var seen = new HashSet<int>();
        var definedInChain = new HashSet<int>();
        while (seen.Add(cur) && tailIds.Contains(cur) && blocks.TryGetValue(cur, out var blk))
        {
            foreach (var stmt in blk.Statements)
            {
                var roots = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    ? [assign.Value]
                    : SemanticExpressionWalk.Roots(stmt);
                if (roots.SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Any(loc => !definedInChain.Contains(loc.Id)))
                {
                    return true;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local def })
                {
                    definedInChain.Add(def.Id);
                }
            }

            if (blk.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next })
            {
                break;
            }

            cur = next;
        }

        return false;
    }

    private static bool TailChainHasDisagreeingProtocolOutcomes(
        int startId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> tailIds,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        if (!predecessors.TryGetValue(startId, out var rawPreds))
        {
            return false;
        }

        var distinctPreds = rawPreds.Distinct().ToList();
        if (distinctPreds.Count < 2)
        {
            return false;
        }

        var chain = new List<SemanticBlock>();
        var cur = startId;
        var seen = new HashSet<int>();
        while (seen.Add(cur) && tailIds.Contains(cur) && blocks.TryGetValue(cur, out var blk))
        {
            chain.Add(blk);
            if (blk.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next })
            {
                break;
            }

            cur = next;
        }

        if (chain.Count == 0
            || chain[^1].Statements.LastOrDefault() is not SemanticStatement.Return { Value: { } retExpr })
        {
            return false;
        }

        var retPos = (BlockIdx: chain.Count - 1, StmtIdx: chain[^1].Statements.Length - 1);
        SemanticExpression? stateExpr = null;
        int? literalChainState = null;
        (int BlockIdx, int StmtIdx) statePos = (-1, -1);

        for (var bi = 0; bi < chain.Count; bi++)
        {
            var stmts = chain[bi].Statements;
            for (var si = 0; si < stmts.Length; si++)
            {
                var stmt = stmts[si];
                if (TryStateWrite(stmt, out var stConst, definitions, machineType, fields))
                {
                    literalChainState = stConst;
                    stateExpr = null;
                    statePos = (bi, si);
                }
                else if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Key.Name: var sname },
                        Value: var sval
                    } && CompilerGeneratedNames.IsIteratorStateField(sname))
                {
                    literalChainState = null;
                    stateExpr = sval;
                    statePos = (bi, si);
                }
                else if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: [var storeVal, ..]
                    } store && IsStateFieldStoreTarget(store, definitions, machineType, fields))
                {
                    literalChainState = null;
                    stateExpr = storeVal;
                    statePos = (bi, si);
                }
            }
        }

        HashSet<long>? EvalExprForPred(int predId, SemanticExpression expr, int blockIdx, int stmtIdx)
        {
            var peeled = UnwrapProtocolReturnOrCast(expr);
            if (peeled is SemanticExpression.Constant { Value: bool b })
            {
                return [b ? 1L : 0L];
            }

            if (SemanticConstants.TryInt64(peeled, out var lit))
            {
                return [lit];
            }

            if (peeled is not SemanticExpression.Local loc)
            {
                return null;
            }

            var traced = loc.Id;
            for (var bi = blockIdx; bi >= 0; bi--)
            {
                var stmts = chain[bi].Statements;
                var end = bi == blockIdx ? stmtIdx : stmts.Length;
                var res = ResolveInBlock(stmts, end, ref traced);
                if (res is Resolution.Found found)
                {
                    return [found.Value];
                }

                if (res is not Resolution.NotHere)
                {
                    return null;
                }
            }

            var budget = 256;
            return ResolveConstantSetFromBlockEnd(predId, traced, blocks, predecessors, [], ref budget);
        }

        if (statePos.BlockIdx >= 0)
        {
            var outcomes = new HashSet<(long State, long Ret)>();
            foreach (var predId in distinctPreds)
            {
                var stateSet = literalChainState is { } cs
                    ? new HashSet<long> { cs }
                    : EvalExprForPred(predId, stateExpr!, statePos.BlockIdx, statePos.StmtIdx);
                var retSet = EvalExprForPred(predId, retExpr, retPos.BlockIdx, retPos.StmtIdx);
                if (stateSet is null || stateSet.Count == 0
                    || retSet is null || retSet.Count == 0
                    || retSet.Any(r => r is not (0 or 1)))
                {
                    return false;
                }

                foreach (var rawS in stateSet)
                {
                    var s = rawS is >= int.MinValue and <= uint.MaxValue ? unchecked((int)rawS) : rawS;
                    if (s >= 1 && s <= int.MaxValue)
                    {
                        if (!retSet.Contains(1) || (retSet.Count == 1 && retSet.Contains(0)))
                        {
                            return false;
                        }

                        outcomes.Add((s, 1));
                    }
                    else if (s == -1)
                    {
                        if (!retSet.Contains(0) || (retSet.Count == 1 && retSet.Contains(1)))
                        {
                            return false;
                        }

                        outcomes.Add((s, 0));
                    }
                    else
                    {
                        return false;
                    }
                }
            }

            return outcomes.Count >= 2;
        }
        else
        {
            var retOutcomes = new HashSet<long>();
            foreach (var predId in distinctPreds)
            {
                var retSet = EvalExprForPred(predId, retExpr, retPos.BlockIdx, retPos.StmtIdx);
                if (retSet is null || retSet.Count == 0 || retSet.Any(r => r is not (0 or 1)))
                {
                    return false;
                }

                retOutcomes.UnionWith(retSet);
            }

            return retOutcomes.Count >= 2;
        }

        static HashSet<long>? ResolveConstantSetFromBlockEnd(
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
            var res = ResolveInBlock(block.Statements, block.Statements.Length, ref traced);
            HashSet<long>? result = null;
            switch (res)
            {
                case Resolution.Found found:
                    result = [found.Value];
                    break;
                case Resolution.NotHere when predecessors.TryGetValue(blockId, out var preds) && preds.Count > 0:
                    var merged = new HashSet<long>();
                    var ok = true;
                    foreach (var pred in preds.Distinct())
                    {
                        var sub = ResolveConstantSetFromBlockEnd(pred, traced, blocks, predecessors, visiting, ref budget);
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

                    break;
            }

            visiting.Remove((blockId, local));
            return result;
        }
    }

    private static bool IsPureProtocolTailStatement(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        if (IsIteratorProtocolResidue(statement, definitions, machineType, fields)
            || TryStateWrite(statement, out _, definitions, machineType, fields))
        {
            return true;
        }

        if (IsCompilerBookkeeping(statement, out var yielded))
        {
            return yielded is null || IsSideEffectFree(yielded);
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Key.Name: var sname },
                Value: var sval
            }
            && CompilerGeneratedNames.IsIteratorStateField(sname)
            && IsSideEffectFree(sval))
        {
            return true;
        }

        if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
            && IsStateFieldStoreTarget(store, definitions, machineType, fields)
            && store.Arguments.All(IsSideEffectFree))
        {
            return true;
        }

        return statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Local,
            Value: var rhs
        } && (IsSideEffectFree(rhs)
            || rhs is SemanticExpression.RuntimeIntrinsic
            {
                Name: "Default" or "ssa.select" or "cselect" or WritebackFolding.StoreWriteback
            });
    }

    private static SemanticMethod MaterializeConstantProtocolTails(
        SemanticMethod method,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var definitions = SemanticDefinitions.Collect(method);
        var tailIds = ComputePureProtocolTailBlocks(method, blocks, definitions, machineType, fields);
        if (tailIds.Count == 0)
        {
            return method;
        }

        var predecessors = StatementPredecessors(method);
        var replaced = new Dictionary<int, SemanticBlock>();
        foreach (var blockId in tailIds)
        {
            var block = blocks[blockId];
            ImmutableArray<SemanticStatement>.Builder? builder = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var stmt = block.Statements[index];
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Key.Name: var sname } stateField,
                        Value: SemanticExpression.Local stateReg
                    } stateAssign
                    && CompilerGeneratedNames.IsIteratorStateField(sname))
                {
                    var chain = new List<SemanticBlock> { block };
                    if (ResolveInChain(chain, (0, index), stateReg.Id, blocks, predecessors) is { } constState
                        && constState is >= int.MinValue and <= uint.MaxValue)
                    {
                        builder ??= block.Statements.ToBuilder();
                        builder[index] = stateAssign with
                        {
                            Value = new SemanticExpression.Constant(unchecked((int)constState), stateField.Type, stateAssign.Evidence)
                        };
                    }
                }
                else if (stmt is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown",
                        Arguments: [SemanticExpression.Local storeReg, ..]
                    } store
                    && IsStateFieldStoreTarget(store, definitions, machineType, fields))
                {
                    var chain = new List<SemanticBlock> { block };
                    if (ResolveInChain(chain, (0, index), storeReg.Id, blocks, predecessors) is { } constState
                        && constState is >= int.MinValue and <= uint.MaxValue)
                    {
                        builder ??= block.Statements.ToBuilder();
                        builder[index] = store with
                        {
                            Arguments = store.Arguments.SetItem(
                                0,
                                new SemanticExpression.Constant(unchecked((int)constState), storeReg.Type, store.Evidence))
                        };
                    }
                }
                else if (stmt is SemanticStatement.Return { Value: { } rawRetVal } ret
                    && UnwrapProtocolReturnOrCast(rawRetVal) is SemanticExpression.Local retReg)
                {
                    var chain = new List<SemanticBlock> { block };
                    if (ResolveInChain(chain, (0, index), retReg.Id, blocks, predecessors) is { } constRet
                        && constRet is 0 or 1)
                    {
                        builder ??= block.Statements.ToBuilder();
                        builder[index] = ret with
                        {
                            Value = new SemanticExpression.Constant(constRet != 0, retReg.Type, ret.Evidence)
                        };
                    }
                }
            }

            if (builder is not null)
            {
                if (builder.Count > 0 && ReturnsConstantFalse(builder[^1]))
                {
                    for (var i = builder.Count - 2; i >= 0; i--)
                    {
                        if (IsCompilerBookkeeping(builder[i], out var deadCur)
                            && deadCur is not null
                            && IsSideEffectFree(deadCur))
                        {
                            builder.RemoveAt(i);
                        }
                    }
                }

                replaced[blockId] = block with { Statements = builder.ToImmutable() };
            }
            else if (block.Statements.Length > 1
                && ReturnsConstantFalse(block.Statements[^1])
                && block.Statements.Any(s => IsCompilerBookkeeping(s, out var dc) && dc is not null && IsSideEffectFree(dc)))
            {
                var stripped = block.Statements
                    .Where(s => !(IsCompilerBookkeeping(s, out var dc) && dc is not null && IsSideEffectFree(dc)))
                    .ToImmutableArray();
                replaced[blockId] = block with { Statements = stripped };
            }
        }

        static bool ReturnsConstantFalse(SemanticStatement stmt) =>
            stmt is SemanticStatement.Return { Value: { } rv }
            && UnwrapProtocolReturnOrCast(rv) is var inner
            && (inner is SemanticExpression.Constant { Value: false }
                || (SemanticConstants.TryInt64(inner, out var iv) && iv == 0));

        if (replaced.Count == 0)
        {
            return method;
        }

        var materialized = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        materialized.CopyMetadataFrom(method, copyDiagnostics: true);
        foreach (var block in method.Blocks)
        {
            materialized.AddBlock(replaced.GetValueOrDefault(block.Id) ?? block);
        }

        return materialized;
    }

    private static SemanticExpression UnwrapProtocolReturnOrCast(SemanticExpression expr)
    {
        var cur = expr;
        while (true)
        {
            if (cur is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var arg0] })
            {
                cur = arg0;
                continue;
            }

            if (cur is SemanticExpression.Unary
                {
                    Operator: "copy" or "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert",
                    Operand: var inner
                })
            {
                cur = inner;
                continue;
            }

            return cur;
        }
    }

    private static SemanticMethod SplitMergedYieldsOnce(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var definitions = SemanticDefinitions.Collect(method);
        var predecessors = StatementPredecessors(method);
        var nextId = method.Blocks.Count == 0 ? 0 : method.Blocks.Max(block => block.Id) + 1;
        var replaced = new Dictionary<int, SemanticBlock>();
        var added = new List<SemanticBlock>();
        var touchedChainBlocks = new HashSet<int>();
        foreach (var yieldBlock in method.Blocks)
        {
            var chain = ProtocolChain(yieldBlock, blocks, definitions);
            if (!TryChainStateRegister(chain, out var position, out var value, definitions)
                || value is not SemanticExpression.Local register
                || chain[position.Block].Statements[position.Index] is not SemanticStatement.Assign
                    { Target: SemanticExpression.Field stateField } stateAssign)
            {
                continue;
            }

            var writesCurrentInBlock = yieldBlock.Statements.Any(statement => WritesCurrentStorage(statement, stateField));
            if (!writesCurrentInBlock)
            {
                continue;
            }

            // 沿单前驱无条件跳转前缀逆推到真正的共享尾巴汇合块（涵盖多层嵌套尾合并 DAG，例如状态 1/3 先汇合 Wait() 再与状态 2 汇合 current/state 写）。
            var prefix = new List<SemanticBlock>();
            var joinBlock = yieldBlock;
            for (var hops = 0; hops < 6; hops++)
            {
                if (!predecessors.TryGetValue(joinBlock.Id, out var preds) || preds.Distinct().Count() != 1)
                {
                    break;
                }

                var uniquePred = preds[0];
                if (uniquePred == joinBlock.Id
                    || !blocks.TryGetValue(uniquePred, out var predBlock)
                    || predBlock.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var hopTarget }
                    || hopTarget != joinBlock.Id
                    || prefix.Any(b => b.Id == uniquePred)
                    || chain.Take(position.Block + 1).Any(b => b.Id == uniquePred))
                {
                    break;
                }

                prefix.Insert(0, predBlock);
                joinBlock = predBlock;
            }

            var fullSegment = new List<SemanticBlock>(prefix.Count + position.Block + 1);
            fullSegment.AddRange(prefix);
            for (var bi = 0; bi <= position.Block; bi++)
            {
                fullSegment.Add(chain[bi]);
            }

            if (fullSegment.Any(b => touchedChainBlocks.Contains(b.Id) || replaced.ContainsKey(b.Id))
                || fullSegment.Skip(1).Any(b => !predecessors.TryGetValue(b.Id, out var segPreds) || segPreds.Distinct().Count() != 1)
                || !predecessors.TryGetValue(joinBlock.Id, out var sources)
                || sources.Distinct().Count() < 2
                || sources.Any(source => blocks[source].Statements.LastOrDefault() is not
                    (SemanticStatement.Branch or SemanticStatement.ConditionalBranch))
                || sources.Any(source => fullSegment.Any(b => b.Id == source)))
            {
                continue;
            }

            // 寄存器在共享段内已被重赋值时，各前驱给什么都一样，不用拆。
            var local = register.Id;
            var stateIndexInFull = prefix.Count + position.Block;
            var inChain = false;
            for (var bi = stateIndexInFull; bi >= 0 && !inChain; bi--)
            {
                var statements = fullSegment[bi].Statements;
                var end = bi == stateIndexInFull ? position.Index : statements.Length;
                inChain = ResolveInBlock(statements, end, ref local) is not Resolution.NotHere;
            }

            if (inChain)
            {
                continue;
            }

            var distinct = sources.Distinct().ToList();
            var armSets = new List<HashSet<long>?>();
            var unionStates = new HashSet<long>();
            var allValid = true;
            foreach (var source in distinct)
            {
                var budget = 256;
                var set = ResolvePositiveSetFromBlockEnd(source, local, blocks, predecessors, [], ref budget);
                if (set is null || set.Count == 0 || set.Any(v => v <= 0 || v > int.MaxValue))
                {
                    allValid = false;
                    break;
                }

                armSets.Add(set);
                unionStates.UnionWith(set);
            }

            if (!allValid || unionStates.Count < 2)
            {
                continue;
            }

            foreach (var segBlock in fullSegment)
            {
                touchedChainBlocks.Add(segBlock.Id);
            }

            SemanticStatement MakeConstStateAssign(int stateConst) =>
                stateAssign with
                {
                    Value = new SemanticExpression.Constant(stateConst, stateField.Type, stateAssign.Evidence)
                };

            // 单值前驱直接固化常量状态号；多值前驱（上层仍存在嵌套尾合并）保留寄存器写，供下一轮不动点继续向上拆分。
            if (armSets[0]!.Count == 1)
            {
                var arm0StateBlock = fullSegment[stateIndexInFull];
                replaced[arm0StateBlock.Id] = arm0StateBlock with
                {
                    Statements = arm0StateBlock.Statements.SetItem(position.Index, MakeConstStateAssign((int)armSets[0]!.First()))
                };
            }

            for (var arm = 1; arm < distinct.Count; arm++)
            {
                var source = distinct[arm];
                var clonedIds = new int[fullSegment.Count];
                for (var bi = 0; bi < fullSegment.Count; bi++)
                {
                    clonedIds[bi] = nextId++;
                }

                var armConst = armSets[arm]!.Count == 1 ? (int?)armSets[arm]!.First() : null;
                for (var bi = 0; bi < fullSegment.Count; bi++)
                {
                    var template = fullSegment[bi];
                    var stmts = template.Statements;
                    if (bi == stateIndexInFull && armConst is { } singleState)
                    {
                        stmts = stmts.SetItem(position.Index, MakeConstStateAssign(singleState));
                    }

                    var clonedBlock = template with { Id = clonedIds[bi], Statements = stmts };
                    if (bi + 1 < fullSegment.Count)
                    {
                        clonedBlock = Retarget(clonedBlock, fullSegment[bi + 1].Id, clonedIds[bi + 1]);
                    }

                    added.Add(clonedBlock);
                }

                var origin = replaced.GetValueOrDefault(source) ?? blocks[source];
                replaced[source] = Retarget(origin, joinBlock.Id, clonedIds[0]);
            }
        }

        if (added.Count == 0 && replaced.Count == 0)
        {
            return method;
        }

        var split = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        split.CopyMetadataFrom(method, copyDiagnostics: true);
        foreach (var block in method.Blocks)
        {
            split.AddBlock(replaced.GetValueOrDefault(block.Id) ?? block);
        }

        foreach (var block in added)
        {
            split.AddBlock(block);
        }

        return split;

        static bool PredecessorWritesCurrentWithinHops(
            int blockId,
            SemanticExpression.Field stateField,
            IReadOnlyDictionary<int, SemanticBlock> blocks,
            IReadOnlyDictionary<int, List<int>> predecessors,
            int maxHops)
        {
            var cur = blockId;
            for (var hop = 0; hop <= maxHops; hop++)
            {
                if (!blocks.TryGetValue(cur, out var blk))
                {
                    return false;
                }

                if (blk.Statements.Any(s => WritesCurrentStorage(s, stateField)))
                {
                    return true;
                }

                if (!predecessors.TryGetValue(cur, out var preds) || preds.Distinct().Count() != 1)
                {
                    return false;
                }

                var next = preds[0];
                if (next == cur)
                {
                    return false;
                }

                cur = next;
            }

            return false;
        }

        static HashSet<long>? ResolvePositiveSetFromBlockEnd(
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
            var res = ResolveInBlock(block.Statements, block.Statements.Length, ref traced);
            HashSet<long>? result = null;
            switch (res)
            {
                case Resolution.Found found when found.Value > 0 && found.Value <= int.MaxValue:
                    result = [found.Value];
                    break;
                case Resolution.NotHere when predecessors.TryGetValue(blockId, out var preds) && preds.Count > 0:
                    var merged = new HashSet<long>();
                    var ok = true;
                    foreach (var pred in preds.Distinct())
                    {
                        var sub = ResolvePositiveSetFromBlockEnd(pred, traced, blocks, predecessors, visiting, ref budget);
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

                    break;
            }

            visiting.Remove((blockId, local));
            return result;
        }

        static bool WritesCurrentStorage(SemanticStatement statement, SemanticExpression.Field stateField)
        {
            if (statement is SemanticStatement.Assign assign)
            {
                for (var target = assign.Target; target is SemanticExpression.Field { IsStatic: false } field; target = field.Receiver)
                {
                    if (CompilerGeneratedNames.IsIteratorCurrentField(field.Key.Name)
                        && (TypeKey.SameDefinition(field.Key.DeclaringType, stateField.Key.DeclaringType) || IsOwnStateMachineField(field)))
                    {
                        return true;
                    }
                }
            }
            else if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.Call { StructureReturn: { } sret }
            })
            {
                for (var target = sret; target is SemanticExpression.Field { IsStatic: false } field; target = field.Receiver)
                {
                    if (CompilerGeneratedNames.IsIteratorCurrentField(field.Key.Name)
                        && (TypeKey.SameDefinition(field.Key.DeclaringType, stateField.Key.DeclaringType) || IsOwnStateMachineField(field)))
                    {
                        return true;
                    }
                }
            }

            return false;
        }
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

    private static bool IsResumeState(int state) => state >= 1;

    private static bool IsProtocolBlock(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Branch or SemanticStatement.Return)
            {
                continue;
            }

            if (IsIteratorProtocolResidue(statement, definitions, machineType, fields)
                || (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments.Length: >= 2 } store
                    && IsStateFieldStoreTarget(store, definitions, machineType, fields))
                || IsCompilerBookkeeping(statement, out _)
                || TryStateWrite(statement, out _, definitions, machineType, fields))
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
                    else if (!FieldKey.TokenCompatibleEquals(currentRoot.Key, root.Key))
                    {
                        aborted = true;
                        break;
                    }

                    if (writes.Any(existing => FieldKey.TokenCompatibleEquals(existing.Subfield.Key, subField.Key)))
                    {
                        aborted = true;
                        break;
                    }

                    writes.Add((index, subField, subValue));
                    continue;
                }

                // 若块内还存在多层嵌套的 `this.<>2__current.a.b = ...` 或面向状态机 `this` 的原始字节块写，
                // 绝不能只把单层子字段拼成不完整的 `new TStruct { ... }`（交由 NormalizeStateMachineStructAccesses 统一完整合成）。
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field deeperLeaf })
                {
                    for (var cur = deeperLeaf.Receiver as SemanticExpression.Field; cur is not null; cur = cur.Receiver as SemanticExpression.Field)
                    {
                        if (cur.Key.Name.Contains("2__current", StringComparison.Ordinal)
                            && cur.Receiver is SemanticExpression.Parameter { Index: -1 })
                        {
                            aborted = true;
                            break;
                        }
                    }

                    if (aborted)
                    {
                        break;
                    }
                }
                else if (statement is SemanticStatement.StoreIntrinsic { Arguments: var rawArgs }
                    && rawArgs.Any(a => PeelReceiverCast(a) is SemanticExpression.Parameter { Index: -1 }))
                {
                    aborted = true;
                    break;
                }
                else if (statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call { Method.Name: "CopyBlockUnaligned" or "CopyBlock" }
                    })
                {
                    aborted = true;
                    break;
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


    private static bool IsIteratorProtocolResidue(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } store
            && store.Arguments.Length >= 2
            && TryConstantInt(store.Arguments[0], out var stored)
            && stored >= -2
            && IsStateFieldStoreTarget(store, definitions, machineType, fields))
        {
            return true;
        }

        // 状态机自身字段（如 `<>2__current` 或已提升成局部的 `<x>5__N` / `<>7__wrapN`）上的 GC 写屏障与配套 `arm64.store_writeback`
        // 均为状态机实例堆存储协议残留（折回宿主后状态机实例已消失）。仅在目标地址确属状态机实例时一并摘除，
        // 避免误删用户对象字段写屏障所依赖的 `store_writeback` 局部定义。
        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "il2cpp.write_barrier" or "il2cpp.memory_barrier",
                    Arguments: [var barrierTarget, ..]
                }
            }
            && ((barrierTarget is SemanticExpression.Field { Key.Name: { } fieldTarget } barrierField
                    && CompilerGeneratedNames.IsIteratorCurrentField(fieldTarget)
                    && IsOwnStateMachineField(barrierField))
                || IsStateMachineBarrierAddress(barrierTarget, definitions, machineType)))
        {
            return true;
        }

        return statement is SemanticStatement.Assign
        {
            Value: SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback } wb
        } && IsStateMachineBarrierAddress(wb, definitions, machineType);
    }

    private static bool IsStateMachineBarrierAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        TypeKey? machineType,
        int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        switch (address)
        {
            case SemanticExpression.Field { IsStatic: false, Receiver: { } recv, Key: var key }
                when !DisplayClassLambdaFolding.IsDisplayClassName(key.DeclaringType.Name):
                return IsStateMachineBarrierReceiver(recv, definitions, machineType, depth + 1)
                    || (machineType is { } mt && TypeKey.SameDefinition(key.DeclaringType, mt));
            case SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.StoreWriteback, Arguments: [var wbBase, ..] }:
                return IsStateMachineBarrierReceiver(wbBase, definitions, machineType, depth + 1);
            case SemanticExpression.Binary { Operator: "+" or "-", Left: var lhs, Right: SemanticExpression.Constant }:
                return IsStateMachineBarrierReceiver(lhs, definitions, machineType, depth + 1);
            case SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var inner }:
                return IsStateMachineBarrierAddress(inner, definitions, machineType, depth + 1);
            case SemanticExpression.Local loc when definitions is not null && definitions.TryGetValue(loc.Id, out var def):
                return IsStateMachineBarrierAddress(def, definitions, machineType, depth + 1);
            default:
                return false;
        }
    }

    private static bool IsStateMachineBarrierReceiver(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        TypeKey? machineType,
        int depth)
    {
        if (depth > 5)
        {
            return false;
        }

        if (IsMoveNextReceiver(receiver) || IsStateMachineInstance(receiver))
        {
            return true;
        }

        return receiver switch
        {
            SemanticExpression.Parameter { Index: -1, Type: TypeConstraint.ManagedReference { Type: { } pt } }
                when machineType is { } mt && TypeKey.SameDefinition(pt, mt) => true,
            SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: { } lt } }
                when machineType is { } mt2 && TypeKey.SameDefinition(lt, mt2) => true,
            SemanticExpression.Local loc when definitions is not null && definitions.TryGetValue(loc.Id, out var def) =>
                IsStateMachineBarrierReceiver(def, definitions, machineType, depth + 1),
            SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var inner } =>
                IsStateMachineBarrierReceiver(inner, definitions, machineType, depth + 1),
            _ => false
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

            if (!IsThinPrologue(block, definitions))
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

        return IsThinPath(branch.TrueBlock, join, blocks, entry, definitions)
            || IsThinPath(branch.FalseBlock, join, blocks, entry, definitions);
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
        int forbidden,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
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
                || !IsThinPrologue(block, definitions)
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

    private static bool IsThinPrologue(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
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

            if (statement is SemanticStatement.StoreIntrinsic store && IsFrameSpill(store, definitions))
            {
                continue;
            }

            if (statement is SemanticStatement.Expression { Value: var initExpr }
                && IsFrameZeroInit(initExpr, definitions))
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

    private static bool IsFrameZeroInit(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        SemanticExpression? dst = null;
        SemanticExpression? val = null;
        SemanticExpression? len = null;
        if (expression is SemanticExpression.Call
            {
                Method.Name: "CopyBlockUnaligned" or "InitBlock" or "InitBlockUnaligned",
                Arguments: [var cdst, var cval, var clen]
            })
        {
            (dst, val, len) = (cdst, cval, clen);
        }
        else if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Kind: SemanticIntrinsicKind.CallMemset,
                Arguments: [var mdst, var mval, var mlen, ..]
            })
        {
            (dst, val, len) = (mdst, mval, mlen);
        }

        if (dst is null
            || !TryUnwrappedInt64(val!, out var zero)
            || zero != 0
            || !((TryUnwrappedInt64(len!, out var bytes) && bytes > 0) || IsPrologueValue(len!)))
        {
            return false;
        }

        var peeledDst = UnwrapProtocolReturnOrCast(dst);
        return (FramePointerAddressFolding.TryFrameOffset(peeledDst, definitions, out var frameOff) && frameOff < 0)
            || IsStackDerivedAddress(peeledDst, definitions, 0);
    }

    private static bool IsStackDerivedAddress(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 6)
        {
            return false;
        }

        var unwrapped = UnwrapProtocolReturnOrCast(expr);
        if (FramePointerAddressFolding.TryFrameOffset(unwrapped, definitions, out var off) && off < 0)
        {
            return true;
        }

        return unwrapped switch
        {
            SemanticExpression.Local loc when definitions.TryGetValue(loc.Id, out var def) =>
                IsStackDerivedAddress(def, definitions, depth + 1),
            SemanticExpression.Binary { Operator: "-" or "+", Left: var lhs, Right: var rhs } =>
                IsStackDerivedAddress(lhs, definitions, depth + 1) && IsPrologueValue(rhs),
            _ => false
        };
    }

    private static bool TryUnwrappedInt64(SemanticExpression expr, out long value) =>
        SemanticConstants.TryInt64(UnwrapProtocolReturnOrCast(expr), out value);

    // 编译器可能把 this、方法元数据和清理帧地址成对保存。目标与每个写入值都需有帧准备的证据。
    private static bool IsFrameSpill(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (store.Name is not ("store.unknown" or "store.compound")
            || !FramePointerAddressFolding.TryStoreDestination(store, out var target, out var displacement)
            || !FramePointerAddressFolding.TryFrameOffset(target, definitions, out var offset))
        {
            return false;
        }

        var values = store.Arguments.Length - 1;
        if (displacement >= 0)
        {
            if (displacement != store.Arguments.Length - 1
                || !SemanticConstants.TryInt64(store.Arguments[displacement], out var delta))
            {
                return false;
            }

            offset += delta;
            values--;
        }

        if (offset >= 0 || store.ValueCount != 0 && store.ValueCount != values)
        {
            return false;
        }

        for (var i = 0; i < values; i++)
        {
            var value = store.Arguments[i];
            if (value is not (SemanticExpression.Parameter { Index: -1 }
                    or SemanticExpression.RuntimeIntrinsic { Name: "runtime.methodinfo", Arguments.IsDefaultOrEmpty: true })
                && !(SemanticConstants.TryInt64(value, out var literal) && literal == 0)
                && !FramePointerAddressFolding.TryFrameOffset(value, definitions, out _))
            {
                return false;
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
        out int user,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        user = entry;
        var current = entry;
        var dispatched = false;
        var seen = new HashSet<int>();
        var values = new DispatchEvaluation(state, definitions, machineType, fields);
        while (seen.Add(current) && blocks.TryGetValue(current, out var block))
        {
            // 读状态、比较和后续比较之间可能隔着纯跳转。跳转本身没有选择状态。
            if (block.ExceptionSuccessors.IsEmpty && block.Statements is [SemanticStatement.Branch forward])
            {
                current = forward.TargetBlock;
                continue;
            }

            // 跳转表分发：只有一条 br 的块，按表的选择子取 case 目标（表外走守卫给的 default）。
            if (switches is not null
                && block.Statements.LastOrDefault() is SemanticStatement.IndirectBranch
                && block.Statements.SkipLast(1).All(statement => IsDispatcherPayload(statement, stateLocals, definitions))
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

            if (!IsDispatcherBlock(block, stateLocals, definitions))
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
    private static bool IsDispatcherPayload(
        SemanticStatement statement,
        IReadOnlySet<int> stateLocals,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null) =>
        statement switch
        {
            // 局部函数的声明（闭包折叠放在入口）：没有运行时效果，折回时挪到新入口。
            _ when IsLocalFunctionDeclaration(statement) => true,
            SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } =>
                MentionsState(value, stateLocals) || MentionsThisCapture(value) || IsThisParameter(value) || IsPrologueValue(value),
            _ when IsFrameValueInitialization(statement) => true,
            _ when TryStateWrite(statement, out _) => true,
            SemanticStatement.StoreIntrinsic => true,
            SemanticStatement.Expression { Value: var initExpr }
                when definitions is not null && IsFrameZeroInit(initExpr, definitions) => true,
            SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic { Name: var store } } =>
                store.StartsWith("store.", StringComparison.Ordinal),
            _ => false
        };

    private static bool IsDispatcherBlock(
        SemanticBlock block,
        IReadOnlySet<int> stateLocals,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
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
                case SemanticStatement.Assign when TryStateWrite(statement, out _):
                    continue;
                case SemanticStatement.StoreIntrinsic:
                    continue;
                case SemanticStatement.Expression
                {
                    Value: var initExpr
                } when definitions is not null && IsFrameZeroInit(initExpr, definitions):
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
                && CompilerGeneratedNames.IsIteratorStateField(name))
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
                && CompilerGeneratedNames.IsOuterThisField(name))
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
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        private const int MaximumDepth = 16;
        private readonly Dictionary<int, long?> _locals = [];
        private readonly Dictionary<int, SemanticExpression> _localExprs = [];
        private long? _state = entryState;

        public void Step(SemanticStatement statement)
        {
            if (TryStateWrite(statement, out var written, definitions, machineType, fields))
            {
                _state = written;
                return;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
            {
                _localExprs[target.Id] = assign.Value;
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

        private (SemanticExpression Left, SemanticExpression Right)? UnwrapCompare(SemanticExpression expr, bool onPath)
        {
            var cur = expr;
            for (var d = 0; d < 6; d++)
            {
                if (cur is SemanticExpression.Binary
                    {
                        Operator: "compare" or "arm64.cmp" or "arm64.nzcv.compare" or "arm64.nzcv.subtract",
                        Left: var bl,
                        Right: var br
                    })
                {
                    return (bl, br);
                }

                if (cur is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "compare" or "arm64.cmp" or "arm64.nzcv.compare" or "arm64.nzcv.subtract",
                        Arguments: [var al, var ar]
                    })
                {
                    return (al, ar);
                }

                if (cur is SemanticExpression.Local loc)
                {
                    if (onPath && _localExprs.TryGetValue(loc.Id, out var pathExpr))
                    {
                        cur = pathExpr;
                        continue;
                    }

                    if (definitions.TryGetValue(loc.Id, out var defExpr))
                    {
                        cur = defExpr;
                        onPath = false;
                        continue;
                    }
                }

                break;
            }

            return null;
        }

        private long? TryEvaluateNzcv(SemanticExpression.Binary binary, bool onPath, int depth)
        {
            if (Value(binary.Right, onPath, depth + 1) == 0
                && UnwrapCompare(binary.Left, onPath) is var (cmpA, cmpB)
                && Value(cmpA, onPath, depth + 1) is { } valA
                && Value(cmpB, onPath, depth + 1) is { } valB
                && CompareValues(binary.Operator, valA, valB, cmpA.Type, cmpB.Type, fromNzcv: true) is { } relR)
            {
                return relR ? 1 : 0;
            }

            if (Value(binary.Left, onPath, depth + 1) == 0
                && UnwrapCompare(binary.Right, onPath) is var (cmpA2, cmpB2)
                && Value(cmpA2, onPath, depth + 1) is { } valA2
                && Value(cmpB2, onPath, depth + 1) is { } valB2
                && InvertComparisonOp(binary.Operator) is { } swappedOp
                && CompareValues(swappedOp, valA2, valB2, cmpA2.Type, cmpB2.Type, fromNzcv: true) is { } relL)
            {
                return relL ? 1 : 0;
            }

            return null;
        }

        private long? TryEvaluateArm64Condition(string condSuffix, SemanticExpression flags, bool onPath, int depth)
        {
            var mappedOp = condSuffix switch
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
            if (mappedOp is null)
            {
                return null;
            }

            if (UnwrapCompare(flags, onPath) is var (cmpL, cmpR)
                && Value(cmpL, onPath, depth + 1) is { } valA
                && Value(cmpR, onPath, depth + 1) is { } valB
                && CompareValues(mappedOp, valA, valB, cmpL.Type, cmpR.Type, fromNzcv: true) is { } rel)
            {
                return rel ? 1 : 0;
            }

            if (condSuffix is "mi" or "pl" && Value(flags, onPath, depth + 1) is { } flagVal)
            {
                return (condSuffix == "mi" ? flagVal < 0 : flagVal >= 0) ? 1 : 0;
            }

            return null;
        }

        private long? Value(SemanticExpression expression, bool onPath, int depth)
        {
            if (depth > MaximumDepth)
            {
                return null;
            }

            switch (expression)
            {
                case SemanticExpression.Field { Key.Name: { } name } when CompilerGeneratedNames.IsIteratorStateField(name):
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
                        "!" or "not" => operand == 0 ? 1 : 0,
                        "-" => Truncate(-operand, expression.Type),
                        "~" => Truncate(~operand, expression.Type),
                        "copy" or "cast" or "conv" or "int_convert" or "uint_convert" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc" =>
                            Truncate(operand, expression.Type),
                        _ => null
                    };
                case SemanticExpression.Binary binary:
                    if (TryEvaluateNzcv(binary, onPath, depth) is { } nzcvVal)
                    {
                        return nzcvVal;
                    }

                    if (Value(binary.Left, onPath, depth + 1) is { } left
                        && Value(binary.Right, onPath, depth + 1) is { } right)
                    {
                        return Combine(binary, left, right);
                    }

                    return null;
                case SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ssa.select" or "cselect",
                        Arguments: [var cond, var whenTrue, var whenFalse]
                    }
                    when Value(cond, onPath, depth + 1) is { } condVal:
                    return Value(condVal != 0 ? whenTrue : whenFalse, onPath, depth + 1) is { } chosen
                        ? Truncate(chosen, expression.Type)
                        : null;
                case SemanticExpression.RuntimeIntrinsic
                    {
                        Name: var condIntrinsic,
                        Arguments: [var condFlags]
                    }
                    when condIntrinsic.StartsWith("arm64.condition.", StringComparison.Ordinal):
                    return TryEvaluateArm64Condition(condIntrinsic["arm64.condition.".Length..], condFlags, onPath, depth + 1);
                default:
                    return null;
            }
        }

        private static long? Combine(SemanticExpression.Binary binary, long left, long right)
        {
            if (CompareValues(binary.Operator, left, right, binary.Left.Type, binary.Right.Type, fromNzcv: false) is { } relation)
            {
                return relation ? 1 : 0;
            }

            long? value = binary.Operator switch
            {
                "+" or "add" => left + right,
                "-" or "sub" => left - right,
                "*" or "mul" => left * right,
                "&" or "and" => left & right,
                "|" or "or" => left | right,
                "^" or "xor" => left ^ right,
                "<<" or "shl" when right is >= 0 and < 64 => left << (int)right,
                ">>" or "shr" when right is >= 0 and < 64 => left >> (int)right,
                ">>u" or ">>>" or "ushr" when right is >= 0 and < 64 => (long)((ulong)left >> (int)right),
                "&&" => left != 0 && right != 0 ? 1 : 0,
                "||" => left != 0 || right != 0 ? 1 : 0,
                _ => null
            };
            return value is { } computed ? Truncate(computed, binary.Type) : null;
        }

        private static string? InvertComparisonOp(string op) =>
            op switch
            {
                "==" or "eq" or "ceq" => "==",
                "!=" or "ne" or "cne" => "!=",
                "<" or "lt" or "clt" => ">",
                ">" or "gt" or "cgt" => "<",
                "<=" or "le" or "cle" => ">=",
                ">=" or "ge" or "cge" => "<=",
                "<u" or "ult" or "cltu" => ">u",
                ">u" or "ugt" or "cgtu" => "<u",
                "<=u" or "ule" or "cleu" => ">=u",
                ">=u" or "uge" or "cgeu" => "<=u",
                _ => null
            };

        private static bool? CompareValues(
            string op,
            long left,
            long right,
            TypeConstraint leftType,
            TypeConstraint rightType,
            bool fromNzcv)
        {
            var isExplicitUnsignedOp = op is "<u" or "<=u" or ">u" or ">=u" or "ult" or "ule" or "ugt" or "uge" or "cltu" or "cleu" or "cgtu" or "cgeu";
            if (!isExplicitUnsignedOp
                && op is not ("==" or "!=" or "<" or ">" or "<=" or ">=" or "eq" or "ne" or "lt" or "gt"
                    or "le" or "ge" or "ceq" or "cne" or "clt" or "cgt" or "cle" or "cge"))
            {
                return null;
            }

            var width = Math.Max(ValueWidth(leftType), ValueWidth(rightType));
            var mask = width >= 64 ? ulong.MaxValue : (1UL << width) - 1;
            var useUnsigned = isExplicitUnsignedOp
                || (!fromNzcv && (IsUnsignedType(leftType) || IsUnsignedType(rightType)));
            var compare = useUnsigned
                ? ((ulong)left & mask).CompareTo((ulong)right & mask)
                : SignExtend(left, width).CompareTo(SignExtend(right, width));
            return op switch
            {
                "==" or "eq" or "ceq" => compare == 0,
                "!=" or "ne" or "cne" => compare != 0,
                "<" or "lt" or "clt" or "<u" or "ult" or "cltu" => compare < 0,
                ">" or "gt" or "cgt" or ">u" or "ugt" or "cgtu" => compare > 0,
                "<=" or "le" or "cle" or "<=u" or "ule" or "cleu" => compare <= 0,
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
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        state = 0;
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Key.Name: { } name, Receiver: var receiver },
                Value: SemanticExpression.Constant { Value: { } value }
            }
            && CompilerGeneratedNames.IsIteratorStateField(name)
            && (receiver is null || IsStateMachineThis(receiver, definitions))
            && TryInt(value, out state))
        {
            return true;
        }

        // ARM64 上 1__state 常被降成 store_writeback(this, off) + store.unknown(N, ptr, -8)；
        // 必须校验目标地址明确指向 <>1__state（或经元数据验证的 <>1__state 偏移），绝不误删对 this 或 this + 非状态字段偏移的写！
        return statement is SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: { Length: >= 2 } arguments
            } store
            && TryConstantInt(arguments[0], out state)
            && state >= -2
            && IsStateFieldStoreTarget(store, definitions, machineType, fields);
    }

    private static bool IsStateMachineThis(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        int depth = 0)
    {
        if (depth > 8)
        {
            return false;
        }

        return expression switch
        {
            SemanticExpression.Parameter { Index: -1 } => true,
            SemanticExpression.Local local when definitions is not null && definitions.TryGetValue(local.Id, out var defined) =>
                IsStateMachineThis(defined, definitions, depth + 1),
            SemanticExpression.AddressOf { Target: var target } =>
                IsStateMachineThis(target, definitions, depth + 1),
            SemanticExpression.Unary { Operator: "&" or "addr" or "ref" or "out" or "cast" or "copy", Operand: var operand } =>
                IsStateMachineThis(operand, definitions, depth + 1),
            _ => false
        };
    }

    private static bool IsStateFieldStoreTarget(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        TypeKey? machineType,
        IInstanceFieldLookup? fields) =>
        store.Name == "store.unknown"
        && IsStateFieldStoreTarget(store.Arguments, definitions, machineType, fields);

    private static bool IsStateFieldStoreTarget(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        if (arguments.Length is < 2 or > 3)
        {
            return false;
        }

        long storeOffset = 0;
        if (arguments.Length == 3
            && !SemanticConstants.TryConstantInt64(arguments[2], out storeOffset))
        {
            return false;
        }

        if (!TryResolveStateAddress(
                arguments[1],
                definitions,
                out var hasStateField,
                out var isThisRelative,
                out var addressOffset,
                out var viaStoreWriteback,
                out var resolvedOwner))
        {
            return false;
        }

        var totalOffset = addressOffset + storeOffset;
        if (hasStateField)
        {
            return totalOffset == 0;
        }

        if (!isThisRelative)
        {
            return false;
        }

        var owner = resolvedOwner ?? machineType;
        if (fields is not null && owner is { Name.Length: > 0 } targetType)
        {
            if (fields.FindInstanceField(targetType, totalOffset, targetType) is { Key.Name: var resolvedName })
            {
                return CompilerGeneratedNames.IsIteratorStateField(resolvedName);
            }

            var candidates = fields.InstanceFieldsAt(targetType, totalOffset, targetType);
            if (candidates.Count > 0)
            {
                return candidates.Count == 1
                    && CompilerGeneratedNames.IsIteratorStateField(candidates[0].Key.Name);
            }

            foreach (var stateFieldName in new[] { "<>1__state", "$PC", "_PC", "U24PC" })
            {
                if (fields.FindInstanceFieldByName(targetType, stateFieldName, targetType) is not null
                    || fields.InstanceFieldOffset(targetType, new FieldKey(targetType, stateFieldName), targetType) is not null)
                {
                    var stateOffset = fields.InstanceFieldOffset(targetType, new FieldKey(targetType, stateFieldName), targetType);
                    return stateOffset is { } knownOffset && knownOffset == totalOffset;
                }
            }
        }

        // When IInstanceFieldLookup is null (or a stub with no layout facts for `owner`),
        // NEVER match bare `this` (offset 0) or arbitrary `Binary("+"/"-", Parameter(-1), const)` / `ptr.add` / `arm64.add`.
        // Only recognize the explicit ARM64 post-`<>2__current` writeback idiom:
        // `arm64.store_writeback(this, 24)` + `store.unknown(v, wb, -8)` landing at IL2CPP 64-bit `<>1__state` offset 16.
        return viaStoreWriteback && storeOffset < 0 && totalOffset == 16;
    }

    private static bool TryResolveStateAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out bool hasStateField,
        out bool isThisRelative,
        out long addressOffset,
        out bool viaStoreWriteback,
        out TypeKey? resolvedOwner,
        int depth = 0)
    {
        hasStateField = false;
        isThisRelative = false;
        addressOffset = 0;
        viaStoreWriteback = false;
        resolvedOwner = null;
        if (depth > 8)
        {
            return false;
        }

        switch (address)
        {
            case SemanticExpression.Field { Key.Name: var name, Receiver: var receiver } field
                when CompilerGeneratedNames.IsIteratorStateField(name):
                if (receiver is not null && !IsStateMachineThis(receiver, definitions, depth + 1))
                {
                    return false;
                }

                hasStateField = true;
                isThisRelative = true;
                resolvedOwner = field.Key.DeclaringType.Name.Length > 0 ? field.Key.DeclaringType : null;
                return true;

            case SemanticExpression.Parameter { Index: -1 } p:
                isThisRelative = true;
                resolvedOwner = UnwrapOwner(p.Type);
                return true;

            case SemanticExpression.Local local when definitions is not null && definitions.TryGetValue(local.Id, out var defined):
                return TryResolveStateAddress(
                    defined,
                    definitions,
                    out hasStateField,
                    out isThisRelative,
                    out addressOffset,
                    out viaStoreWriteback,
                    out resolvedOwner,
                    depth + 1);

            case SemanticExpression.AddressOf { Target: var target }:
                return TryResolveStateAddress(
                    target,
                    definitions,
                    out hasStateField,
                    out isThisRelative,
                    out addressOffset,
                    out viaStoreWriteback,
                    out resolvedOwner,
                    depth + 1);

            case SemanticExpression.Unary { Operator: "&" or "addr" or "ref" or "out" or "cast" or "copy", Operand: var operand }:
                return TryResolveStateAddress(
                    operand,
                    definitions,
                    out hasStateField,
                    out isThisRelative,
                    out addressOffset,
                    out viaStoreWriteback,
                    out resolvedOwner,
                    depth + 1);

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: WritebackFolding.StoreWriteback,
                Arguments: [var inner, var step]
            } when SemanticConstants.TryConstantInt64(step, out var delta)
                && TryResolveStateAddress(
                    inner,
                    definitions,
                    out hasStateField,
                    out isThisRelative,
                    out var innerOffset,
                    out _,
                    out resolvedOwner,
                    depth + 1)
                && !hasStateField
                && isThisRelative:
                addressOffset = innerOffset + delta;
                viaStoreWriteback = true;
                return true;

            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments: [var left, var right]
            }:
            {
                SemanticExpression baseExpr;
                long delta;
                if (SemanticConstants.TryConstantInt64(right, out delta))
                {
                    baseExpr = left;
                }
                else if (SemanticConstants.TryConstantInt64(left, out delta))
                {
                    baseExpr = right;
                }
                else
                {
                    return false;
                }

                if (!TryResolveStateAddress(
                        baseExpr,
                        definitions,
                        out hasStateField,
                        out isThisRelative,
                        out var innerOffset,
                        out viaStoreWriteback,
                        out resolvedOwner,
                        depth + 1))
                {
                    return false;
                }

                if (hasStateField && delta != 0)
                {
                    return false;
                }

                addressOffset = innerOffset + delta;
                return true;
            }

            case SemanticExpression.Binary { Operator: "+" or "-", Left: var left, Right: var right } binary:
            {
                SemanticExpression baseExpr;
                long delta;
                if (SemanticConstants.TryConstantInt64(right, out var rightConst))
                {
                    baseExpr = left;
                    delta = binary.Operator == "-" ? -rightConst : rightConst;
                }
                else if (binary.Operator == "+" && SemanticConstants.TryConstantInt64(left, out var leftConst))
                {
                    baseExpr = right;
                    delta = leftConst;
                }
                else
                {
                    return false;
                }

                if (!TryResolveStateAddress(
                        baseExpr,
                        definitions,
                        out hasStateField,
                        out isThisRelative,
                        out var innerOffset,
                        out viaStoreWriteback,
                        out resolvedOwner,
                        depth + 1))
                {
                    return false;
                }

                if (hasStateField && delta != 0)
                {
                    return false;
                }

                addressOffset = innerOffset + delta;
                return true;
            }

            default:
                return false;
        }
    }

    private static TypeKey? UnwrapOwner(TypeConstraint? type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } owner } => owner,
            TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } owner } => owner,
            TypeConstraint.ManagedByRef { Type: { Name.Length: > 0 } owner } => owner,
            TypeConstraint.NativePointer { Pointee: { } pointee } => UnwrapOwner(pointee),
            _ => null
        };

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

    private static bool IsOwnStateMachineField(SemanticExpression.Field field) =>
        !field.IsStatic
        && field.Receiver is { } receiver
        && !DisplayClassLambdaFolding.IsDisplayClassName(field.Key.DeclaringType.Name)
        && IsMoveNextReceiver(PeelReceiverCast(receiver))
        && (field.Key.Name != "_current"
            || DisplayClassLambdaFolding.IsStateMachineName(field.Key.DeclaringType.Name));

    private static bool IsCompilerBookkeeping(
        SemanticStatement statement,
        out SemanticExpression? current,
        out TypeConstraint? currentFieldType)
    {
        current = null;
        currentFieldType = null;
        // 显示类自己的 `<>4__this`（lambda 捕获的外层 this：`d.<>4__this = this.<>4__this`）是用户捕获，不是状态机簿记；
        // 删掉它，闭包折叠就只能给 lambda 体里的外层 this 补一个未赋值的局部。
        // 同样，提升的 `List<T>.Enumerator` 局部字段上的 `this.<>s__9._current = ...` 接收者是子字段而非状态机 `this`，绝不能误判成 `yield return`。
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Key.Name: { } name } target,
                Value: { } value
            }
            && IsOwnStateMachineField(target))
        {
            if (CompilerGeneratedNames.IsIteratorCurrentField(name))
            {
                current = value;
                currentFieldType = target.Type;
                return true;
            }

            return CompilerGeneratedNames.IsStateMachineField(name)
                || CompilerGeneratedNames.IsIteratorStateField(name);
        }

        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    StructureReturn: SemanticExpression.Field { Key.Name: { } sretName } sretTarget
                } sretCall
            }
            && IsOwnStateMachineField(sretTarget)
            && CompilerGeneratedNames.IsIteratorCurrentField(sretName))
        {
            current = sretCall with { StructureReturn = null };
            currentFieldType = sretTarget.Type;
            return true;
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
        string coreLib = "mscorlib.dll",
        TypeConstraint? currentFieldType = null)
    {
        if (IsNullYield(value, currentFieldType))
        {
            value = new SemanticExpression.Constant(
                null,
                new TypeConstraint.ManagedReference(
                    new TypeKey(coreLib, "System", "Object"),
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

    private static bool IsYieldBreakOnlyDispatcher(SemanticMethod moveNext)
    {
        var definitions = SemanticDefinitions.Collect(moveNext);
        var hasReturn = false;
        foreach (var statement in moveNext.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Return { Value: { } value })
            {
                hasReturn = true;
                var resolved = SemanticDefinitions.Deref(value, definitions);
                if (resolved is SemanticExpression.Constant { Value: true }
                    || (TryConstantInt(resolved, out var returned) && returned != 0))
                {
                    return false;
                }
            }
        }

        return hasReturn;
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
                    rootField.Evidence) { IteratorStorage = rootField };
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
            var targetField = (SemanticExpression.Field)assign.Target;
            var authoritativeFieldType = targetField.Type is not TypeConstraint.Unknown
                && !IsStateMachineTyped(targetField.Type)
                && !ContainsGenericAbiPlaceholder(targetField.Type)
                ? targetField.Type
                : value.Type;
            // <>7__wrapN（foreach 枚举器 / using 资源）没有用户名：留空，发射时按类型起名。
            local = new SemanticExpression.Local(
                nextLocal++,
                CompilerGeneratedNames.UserCaptureName(key) ?? (CompilerGeneratedNames.IsWrapField(key) ? null : key),
                authoritativeFieldType,
                targetField.Evidence) { IteratorStorage = targetField };
            hoisted[key] = local;
        }

        return assign with { Target = local, Value = value };
    }

    private static bool ContainsGenericAbiPlaceholder(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => ContainsGenericAbiPlaceholder(key),
            TypeConstraint.ManagedValue { Type: { } key } => ContainsGenericAbiPlaceholder(key),
            TypeConstraint.ManagedByRef { Type: { } key } => ContainsGenericAbiPlaceholder(key),
            _ => false
        };

    private static bool ContainsGenericAbiPlaceholder(TypeKey key) =>
        key.Name is "__Canon" or "Il2CppFullySharedGenericAny" or "__Il2CppFullySharedGenericType" or "__Il2CppFullySharedGenericStructType"
        || (key.Name is { Length: > 0 } n && (n.Contains("__Canon", StringComparison.Ordinal) || n.Contains("FullySharedGeneric", StringComparison.Ordinal)))
        || (key.FullName is { Length: > 0 } f && (f.Contains("__Canon", StringComparison.Ordinal) || f.Contains("FullySharedGeneric", StringComparison.Ordinal)));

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
            || CompilerGeneratedNames.IsIteratorCurrentField(name)
            || CompilerGeneratedNames.IsIteratorStateField(name)
            || CompilerGeneratedNames.IsOuterThisField(name))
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
                FieldKey.TokenCompatibleEquals(first.Key, second.Key)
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
        IReadOnlyDictionary<int, SemanticExpression.Local> names) =>
        SemanticExpressionMap.Map(
            expression,
            node => node is SemanticExpression.Local local && names.TryGetValue(local.Id, out var named)
                ? named
                : node,
            descendIntoLambdas: true);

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
        if (PeelReceiverCast(expression) is SemanticExpression.Parameter { Index: -1 } peeledParam
            && IsMoveNextReceiver(peeledParam)
            && enclosingThis is { } host && !IsStateMachineTyped(host.Type))
        {
            return host;
        }

        if (expression is SemanticExpression.Field { Key.Name: { } name, Receiver: var receiver } read)
        {
            // 只认状态机自己的 <>4__this（接收者是 MoveNext 的 this）。显示类里的 iterator 局部函数是两层：
            // `this.<>4__this`（显示类实例）再 `.<>4__this`（外层对象）——外层那一层的接收者是个字段读，不是 this，
            // 得递归进去先换里层，否则两层塌成一层，`display.transform` 这种就出来了。
            if (CompilerGeneratedNames.IsOuterThisField(name) && IsStateMachineOwnCapture(read))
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
                && !CompilerGeneratedNames.IsIteratorCurrentField(name)
                && !CompilerGeneratedNames.IsIteratorStateField(name))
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
                    expression.Evidence) { IteratorStorage = read };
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
                    : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : SubstituteAll(element.ExtraIndices, captures, enclosingThis, hoisted, ref nextLocal)
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = Substitute(deref.Pointer, captures, enclosingThis, hoisted, ref nextLocal)
            },
            SemanticExpression.AddressOf addressOf => addressOf with
            {
                Target = Substitute(addressOf.Target, captures, enclosingThis, hoisted, ref nextLocal)
            },
            SemanticExpression.StackAlloc stackAlloc => stackAlloc with
            {
                Count = Substitute(stackAlloc.Count, captures, enclosingThis, hoisted, ref nextLocal)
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

    private static bool IsLeftoverResidue(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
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

        if (IsFinallyCall(statement) || IsMachineProtocolStore(statement, definitions, machineType, fields))
        {
            return true;
        }

        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "il2cpp.write_barrier" or "il2cpp.memory_barrier",
                    Arguments: [var leftoverBarrierTarget, ..]
                }
            }
            && IsStateMachineBarrierAddress(leftoverBarrierTarget, definitions, machineType))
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

    private static bool IsMachineProtocolStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        TypeKey? machineType = null,
        IInstanceFieldLookup? fields = null)
    {
        if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" } unknownStore)
        {
            return IsStateFieldStoreTarget(unknownStore.Arguments, definitions, machineType, fields);
        }

        if (statement is SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "store.unknown", Arguments: var exprArgs }
            })
        {
            return IsStateFieldStoreTarget(exprArgs, definitions, machineType, fields);
        }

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
            && CompilerGeneratedNames.IsIteratorStateField(name));
    }

    /// <summary>
    /// <c>MoveNext</c> 是编译器生成的状态机实例方法，调用方刚分配或持有非空枚举器实例，其自身接收者 <c>this</c> 恒非空。
    /// IL2CPP 有时在 <c>MoveNext</c> 内生成对状态机自身 <c>Parameter(-1)</c> 的冗余空检查（<c>if (this == null) throw new NullReferenceException();</c>）；
    /// 当宿主是 <c>static</c> 方法（无外层 <c>this</c>）时，不折叠该死分支会导致 <c>Parameter(-1)</c> 残留为「未声明参数索引 -1」并保留对 <c>d__N</c> 类型的引用。
    /// </summary>
    private static SemanticMethod FoldNonNullStateMachineReceiverChecks(
        SemanticMethod method,
        TypeKey? machineType)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var methodCopies = MethodThisCopies(method);
        var rewritten = new Dictionary<int, SemanticBlock>();

        bool IsOwnMachineReceiver(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> blockCopies, int depth = 0)
        {
            if (depth > 6)
            {
                return false;
            }

            while (expr is SemanticExpression.Unary { Operator: "copy" or "cast" or "zero_extend" or "sign_extend", Operand: var inner })
            {
                expr = inner;
            }

            if (expr is SemanticExpression.Parameter { Index: -1 } param)
            {
                if (UnwrapOwner(param.Type) is { } owner)
                {
                    if (machineType is { } mt && TypeKey.SameDefinition(owner, mt))
                    {
                        return true;
                    }

                    return DisplayClassLambdaFolding.IsStateMachineName(owner.Name);
                }

                return DisplayClassLambdaFolding.IsStateMachineName(method.Method.DeclaringType.Name);
            }

            if (expr is SemanticExpression.Local loc)
            {
                if (blockCopies.TryGetValue(loc.Id, out var copied)
                    && IsOwnMachineReceiver(copied, blockCopies, depth + 1))
                {
                    return true;
                }

                if (definitions.TryGetValue(loc.Id, out var defined)
                    && IsOwnMachineReceiver(defined, blockCopies, depth + 1))
                {
                    return true;
                }
            }

            return false;
        }

        static bool IsNullOrZero(SemanticExpression expr) =>
            expr is SemanticExpression.Constant { Value: null }
            || (SemanticConstants.TryInt64(expr, out var val) && val == 0);

        bool IsCompareReceiverWithNull(
            SemanticBlock blk,
            SemanticExpression expr,
            IReadOnlyDictionary<int, SemanticExpression> blockCopies,
            int depth = 0)
        {
            if (depth > 6)
            {
                return false;
            }

            if (expr is SemanticExpression.Local loc)
            {
                for (var i = blk.Statements.Length - 2; i >= 0; i--)
                {
                    if (blk.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v }
                        && t.Id == loc.Id)
                    {
                        return IsCompareReceiverWithNull(blk, v, blockCopies, depth + 1);
                    }
                }

                if (definitions.TryGetValue(loc.Id, out var def))
                {
                    return IsCompareReceiverWithNull(blk, def, blockCopies, depth + 1);
                }

                return false;
            }

            if (expr is SemanticExpression.Binary
                {
                    Operator: "compare" or "arm64.cmp" or "arm64.nzcv.compare" or "arm64.nzcv.subtract",
                    Left: var bl,
                    Right: var br
                })
            {
                return (IsOwnMachineReceiver(bl, blockCopies) && IsNullOrZero(br))
                    || (IsNullOrZero(bl) && IsOwnMachineReceiver(br, blockCopies));
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "compare" or "arm64.cmp" or "arm64.nzcv.compare" or "arm64.nzcv.subtract",
                    Arguments: [var al, var ar]
                })
            {
                return (IsOwnMachineReceiver(al, blockCopies) && IsNullOrZero(ar))
                    || (IsNullOrZero(al) && IsOwnMachineReceiver(ar, blockCopies));
            }

            return false;
        }

        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch cb
                || cb.Condition is not SemanticExpression.Binary { Operator: ("==" or "!=") and var op, Left: var lhs, Right: var rhs })
            {
                continue;
            }

            var blockCopies = new Dictionary<int, SemanticExpression>(methodCopies);
            for (var i = 0; i < block.Statements.Length - 1; i++)
            {
                TrackThisCopy(block.Statements[i], blockCopies);
            }

            var matched = (IsOwnMachineReceiver(lhs, blockCopies) && IsNullOrZero(rhs))
                || (IsNullOrZero(lhs) && IsOwnMachineReceiver(rhs, blockCopies))
                || (IsCompareReceiverWithNull(block, lhs, blockCopies) && IsNullOrZero(rhs))
                || (IsNullOrZero(lhs) && IsCompareReceiverWithNull(block, rhs, blockCopies));
            if (!matched)
            {
                continue;
            }

            var nonNullTarget = op == "!=" ? cb.TrueBlock : cb.FalseBlock;
            var builder = block.Statements.ToBuilder();
            builder[^1] = new SemanticStatement.Branch(nonNullTarget, cb.Evidence);
            rewritten[block.Id] = block with { Statements = builder.MoveToImmutable() };
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }


    /// <summary>
    /// 在完全共享泛型（FGS）迭代器 <c>MoveNext</c> 中，当 <c>yield return expr;</c> 的 <c>expr</c> 是返回开放类型形参 <c>T</c> 的调用时，
    /// IL2CPP 按 FGS ABI 将 <c>&amp;this.&lt;&gt;2__current</c> 作为隐藏返回缓冲传给被调方；若降层未保留 <c>StructureReturn</c>，
    /// 紧接在 <c>this.&lt;&gt;1__state = s (s &gt;= 1); return true;</c> 协议链之前的该尾调用在 IR 中表现为丢弃返回值的 <c>Expression(Call)</c>。
    /// 按元数据恢复其 <c>StructureReturn = this.&lt;&gt;2__current</c>，使 <c>yield return</c> 精确复原。
    /// </summary>
    private static SemanticMethod NormalizeFgsDirectCurrentCalls(
        SemanticMethod method,
        IReadOnlyDictionary<int, int> resumes,
        IReadOnlyDictionary<int, int> existingYieldStates,
        TypeKey? machineType,
        IInstanceFieldLookup? fields)
    {
        if (machineType is not { } mt
            || fields is not IStateMachineAttributeLookup attrLookup
            || !attrLookup.TryResolveIteratorCurrentField(mt, out var currentFieldKey, out var currentFieldType))
        {
            return method;
        }

        var selfParam = method.Parameters.FirstOrDefault(p => p.Index == -1);
        if (selfParam is null)
        {
            var ev = method.Blocks.SelectMany(b => b.Statements).Select(s => s.Evidence).FirstOrDefault() ?? EvidenceSet.Empty;
            selfParam = new SemanticExpression.Parameter(-1, "this", new TypeConstraint.ManagedReference(mt, ev), ev);
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = StatementPredecessors(method);
        var definitions = SemanticDefinitions.Collect(method);
        var claimedStates = existingYieldStates.Values.ToHashSet();
        var rewritten = new Dictionary<int, SemanticBlock>();

        static bool IsNonVoidCompatible(TypeConstraint callType, TypeConstraint fieldType)
        {
            if (callType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
                or TypeConstraint.Unknown)
            {
                return false;
            }

            if (TypeConstraintShape.Same(callType, fieldType))
            {
                return true;
            }

            var callKey = callType switch
            {
                TypeConstraint.ManagedReference { Type: { } r } => r,
                TypeConstraint.ManagedValue { Type: var v } => v,
                _ => (TypeKey?)null
            };
            var fieldKey = fieldType switch
            {
                TypeConstraint.ManagedReference { Type: { } r } => r,
                TypeConstraint.ManagedValue { Type: var v } => v,
                _ => (TypeKey?)null
            };
            return callKey is { } ck && fieldKey is { } fk
                && (JointSolver.UnifiedMemoryFacts.IsTypeParameter(ck) || JointSolver.UnifiedMemoryFacts.IsTypeParameter(fk));
        }

        foreach (var blk in method.Blocks)
        {
            if (WritesCurrent(blk)
                || !TryProtocolResumeState(blk, blocks, predecessors, definitions, out var resumedState, machineType, fields)
                || resumedState < 1
                || !resumes.ContainsKey(resumedState)
                || claimedStates.Contains(resumedState))
            {
                continue;
            }

            var candidateIdx = -1;
            for (var i = blk.Statements.Length - 1; i >= 0; i--)
            {
                var s = blk.Statements[i];
                if (s is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch or SemanticStatement.Return)
                {
                    continue;
                }

                if (TryStateWrite(s, out _, definitions, machineType, fields)
                    || IsIteratorProtocolResidue(s, definitions, machineType, fields))
                {
                    continue;
                }

                candidateIdx = i;
                break;
            }

            if (candidateIdx < 0
                || blk.Statements[candidateIdx] is not SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call { StructureReturn: null } call
                } exprStmt
                || !IsNonVoidCompatible(call.Type, currentFieldType))
            {
                continue;
            }

            var sretField = new SemanticExpression.Field(currentFieldKey, selfParam, false, currentFieldType, call.Evidence);
            var builder = blk.Statements.ToBuilder();
            builder[candidateIdx] = exprStmt with { Value = call with { StructureReturn = sretField } };
            rewritten[blk.Id] = blk with { Statements = builder.MoveToImmutable() };
            claimedStates.Add(resumedState);
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// Mono mcs 迭代器协议在每个 <c>yield return</c> 写入 <c>$current</c> 后发射
    /// <c>if (!this.$disposing) this.$PC = state; return true;</c>（仅 <c>Dispose()</c> 会将 <c>$disposing</c> 置真）。
    /// 在正常枚举路径中 <c>$disposing == false</c> 恒成立；将该协议分支折叠至非 disposing 臂，
    /// 使 <c>$current = expr</c> 与 <c>$PC = state; return true</c> 归入同一条无条件协议链。
    /// </summary>
    private static SemanticMethod CollapseDisposingProtocolGuards(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || !TryMatchDisposingFieldTest(branch.Condition, definitions, out var disposingWhenTrue))
            {
                continue;
            }

            var normalTarget = disposingWhenTrue ? branch.FalseBlock : branch.TrueBlock;
            var builder = block.Statements.ToBuilder();
            builder[^1] = new SemanticStatement.Branch(normalTarget, branch.Evidence);
            rewritten[block.Id] = block with { Statements = builder.ToImmutable() };
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }


    private static bool TryMatchDisposingFieldTest(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out bool disposingWhenTrue)
    {
        disposingWhenTrue = true;
        var negated = false;
        var current = condition;
        while (true)
        {
            if (current is SemanticExpression.Unary { Operator: "!" or "not", Operand: var innerNot })
            {
                negated = !negated;
                current = innerNot;
                continue;
            }

            if (current is SemanticExpression.Unary
                {
                    Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc",
                    Operand: var innerCast
                })
            {
                current = innerCast;
                continue;
            }

            break;
        }

        if (current is SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" or "cmp.eq" or "cmp.ne" } cmp)
        {
            var isEq = cmp.Operator is "==" or "eq" or "cmp.eq";
            if (SemanticConstants.TryInt64(cmp.Right, out var rv) && rv is 0 or 1)
            {
                current = cmp.Left;
                if ((isEq && rv == 0) || (!isEq && rv == 1))
                {
                    negated = !negated;
                }
            }
            else if (SemanticConstants.TryInt64(cmp.Left, out var lv) && lv is 0 or 1)
            {
                current = cmp.Right;
                if ((isEq && lv == 0) || (!isEq && lv == 1))
                {
                    negated = !negated;
                }
            }
            else
            {
                return false;
            }
        }

        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
            && seen.Add(local.Id)
            && definitions.TryGetValue(local.Id, out var def))
        {
            current = def;
            while (current is SemanticExpression.Unary
                {
                    Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc",
                    Operand: var innerDef
                })
            {
                current = innerDef;
            }
        }

        if (current is SemanticExpression.Field { IsStatic: false, Key.Name: var fieldName, Receiver: var recv }
            && CompilerGeneratedNames.IsIteratorDisposingField(fieldName)
            && (recv is null || IsStateMachineThis(recv, definitions)))
        {
            disposingWhenTrue = !negated;
            return true;
        }

        return false;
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
    private static SemanticExpression PeelReceiverCast(SemanticExpression expression) =>
        expression is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner }
            ? PeelReceiverCast(inner)
            : expression;

    private static bool IsMoveNextReceiver(SemanticExpression? expression)
    {
        if (expression is null)
        {
            return false;
        }

        var peeled = PeelReceiverCast(expression);
        return (peeled is SemanticExpression.Parameter { Index: -1, Type: var selfType }
                && !(selfType is TypeConstraint.ManagedReference { Type: not null } && !IsStateMachineTyped(selfType)))
            || IsStateMachineInstance(peeled);
    }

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

        var peeled = PeelReceiverCast(expression);
        if (IsStateMachineTyped(expression.Type) || IsStateMachineTyped(peeled.Type))
        {
            return true;
        }

        return peeled is SemanticExpression.Unknown { Reason: { } reason }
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
            SemanticExpression.NewArray array => array with
            {
                Length = Rebind(array.Length, parameters, locals),
                ExtraLengths = RebindAll(array.ExtraLengths, parameters, locals),
                Elements = RebindAll(array.Elements, parameters, locals)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rebind(element.Array, parameters, locals),
                Index = Rebind(element.Index, parameters, locals),
                Second = element.Second is { } trailing ? Rebind(trailing, parameters, locals) : null,
                ExtraIndices = RebindAll(element.ExtraIndices, parameters, locals)
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = Rebind(deref.Pointer, parameters, locals)
            },
            SemanticExpression.AddressOf addressOf => addressOf with
            {
                Target = Rebind(addressOf.Target, parameters, locals)
            },
            SemanticExpression.StackAlloc stackAlloc => stackAlloc with
            {
                Count = Rebind(stackAlloc.Count, parameters, locals)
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
