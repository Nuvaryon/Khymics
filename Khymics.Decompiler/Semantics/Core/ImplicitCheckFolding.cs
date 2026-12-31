using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics.JointSolver;

namespace Khymics.Decompiler.Semantics;

public sealed record ImplicitCheckFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 删掉 il2cpp 内联出来的空引用检查与数组越界检查——这两件事 C# 的 <c>a.b</c> 与
/// <c>arr[i]</c> 本身就会做。
///
/// il2cpp 的 codegen 在每次解引用前显式发一条检查，跳去一个只调用运行时抛出助手的死胡同块
/// （<c>il2cpp_codegen_raise_null_reference_exception</c> 一类，已被 no-return 分析证实不返回）。
/// 照实翻译出来，源码里一行 <c>arr[i].DORestart()</c> 会变成"判空 + 抛、判越界 + 抛、再取
/// 下标"三段十来行；一个五行的 <c>for</c> 循环因此膨胀到四十行，这是产物与源码结构差距最大
/// 的一处。把检查折进下标/成员访问后，异常仍会在同一位置抛出，只是由 C# 语言而非显式分支
/// 负责——这与 Ghidra 折叠编译器插入的检查是同一种取舍。
///
/// 失败边统一由 ExceptionPathFacts 核对异常来源和副作用。显式构造还要证明后续操作抛出同一异常。
/// </summary>
public static class ImplicitCheckFolding
{
    public static ImplicitCheckFoldingResult Apply(
        SemanticMethod method,
        IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, null, abi);
        var arrayLayout = ManagedArrayType.LayoutFor(pointerSize);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var singleAssignments = SingleAssignments(method);
        var bounds = new ArrayBoundsFacts(method, blocks, arrayLayout);
        var receivers = new ReceiverFlow(method, blocks);
        var conversions = new ConversionGuards(method, blocks);
        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault()
                is not SemanticStatement.ConditionalBranch branch)
            {
                continue;
            }

            var kept = conversions.Resolve(block, branch, rewritten)
                ?? receivers.Resolve(block, branch, rewritten)
                ?? Safe(block, branch, blocks, singleAssignments, bounds, rewritten);
            if (kept is null)
            {
                continue;
            }

            folded++;
            var current = rewritten.GetValueOrDefault(block.Id, block);
            rewritten[block.Id] = current with
            {
                Statements = current.Statements.SetItem(current.Statements.Length - 1,
                    new SemanticStatement.Branch(kept.Value, branch.Evidence))
            };
        }

        if (folded == 0)
        {
            return new ImplicitCheckFoldingResult(method, 0);
        }

        return new ImplicitCheckFoldingResult(
            Rebuild(method, rewritten),
            folded);
    }

    private static int? Safe(
        SemanticBlock block,
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        ArrayBoundsFacts bounds, Dictionary<int, SemanticBlock> rewritten)
    {
        var direct = Unwrap(branch.Condition, out var inverted);
        if (direct is SemanticExpression.Binary comparison
            && bounds.Resolve(block, comparison, inverted ? branch.FalseBlock : branch.TrueBlock,
                inverted ? branch.TrueBlock : branch.FalseBlock, out var access) is { } retained)
        {
            var eliminated = retained == branch.TrueBlock ? branch.FalseBlock : branch.TrueBlock;
            if (ComparisonUsesRawUnknownLoad(comparison, assignments)
                && !ThrowsRuntimeException(eliminated, "IndexOutOfRangeException", blocks))
            {
                return null;
            }

            if (access is not null && !rewritten.TryAdd(access.Id, access)) return null;
            return retained;
        }

        var condition = Unwrap(Resolve(branch.Condition, assignments), out var negated);
        return condition is SemanticExpression.Binary binary
            ? LeftoverSealedCastThrow(binary, assignments, negated ? branch.FalseBlock : branch.TrueBlock,
                negated ? branch.TrueBlock : branch.FalseBlock, blocks)
            : null;
    }

    /// <summary>
    /// 目标块（可经几跳 goto）以抛出指定异常收尾：<c>throw new T()</c>，或先 <c>x = new T()</c>（异常构造 helper）再 <c>throw x</c>。
    /// </summary>
    private static bool ThrowsRuntimeException(int blockId, string exceptionName, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        ExceptionPathFacts.Solve(blockId, blocks).Name == exceptionName;

    private static bool ComparisonUsesRawUnknownLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var seen = new HashSet<int>();
        bool Walk(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" }:
                    return true;
                case SemanticExpression.Local local
                    when seen.Add(local.Id) && assignments.TryGetValue(local.Id, out var assigned):
                    return Walk(assigned);
                default:
                    return SemanticExpressionWalk.Children(node).Any(Walk);
            }
        }

        return Walk(expression);
    }

    // IsInst 的结果只有在输入已非空时，失败抛出的 InvalidCastException 才等价于显式转换。
    // 从检查点逆向追踪到达定义。不同基本块复用同一寄存器时，方法级唯一赋值表不够。
    private sealed class ConversionGuards(SemanticMethod method, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        private Dictionary<int, List<int>>? _predecessors;

        public int? Resolve(SemanticBlock block, SemanticStatement.ConditionalBranch branch,
            Dictionary<int, SemanticBlock> rewritten)
        {
            if (!NullTest(branch, out var result, out var fail, out var success)
                || result is not SemanticExpression.Local local
                || ExceptionPathFacts.Solve(fail, blocks, block) is not { Name: "InvalidCastException" } and not { Synthetic: true })
            {
                return null;
            }

            var current = block;
            var visited = new HashSet<int>();
            var id = local.Id;
            var priorChecked = false;
            SemanticExpression.Unary? cast = null;
            (SemanticBlock Owner, int Index) definition = default;
            while (visited.Add(current.Id))
            {
                for (var i = current.Statements.Length - 2; i >= 0; --i)
                {
                    if (current.Statements[i] is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } target,
                            Value: var value
                        })
                        return null;

                    if (cast is null && target.Id == id)
                    {
                        if (value is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } copy)
                        {
                            id = copy.Id;
                            continue;
                        }

                        if (value is not SemanticExpression.Unary
                            {
                                Operator: "as" or "cast",
                                Type: TypeConstraint.ManagedReference { Type: not null },
                                Operand: SemanticExpression.Local or SemanticExpression.Parameter
                            } conversion || conversion.Operand.Type is TypeConstraint.ManagedByRef)
                            return null;

                        cast = conversion;
                        definition = (current, i);
                        continue;
                    }

                    if (cast?.Operand is SemanticExpression.Local source && target.Id == source.Id)
                        return null;

                    // 已经实际执行的同一强制转换能证明再次转换不可能失败。
                    if (cast is not null && value is SemanticExpression.Unary { Operator: "cast" } prior
                        && SemanticDefinitions.StructurallyEqual(prior with { Operator = cast.Operator }, cast)
                        && prior.Type is TypeConstraint.ManagedReference { Type: { } first }
                        && cast.Type is TypeConstraint.ManagedReference { Type: { } second } && first.Equals(second))
                    {
                        priorChecked = true;
                        continue;
                    }

                    if (!ConditionEvaluation.CanDiscard(value))
                        return null;
                }

                _predecessors ??= SemanticFlow.Predecessors(method);
                if (current.Id == method.EntryBlockId
                    || _predecessors.GetValueOrDefault(current.Id) is not [var parentId]
                    || !blocks.TryGetValue(parentId, out var parent)
                    || (!parent.ExceptionSuccessors.IsDefaultOrEmpty && parent.ExceptionSuccessors.Contains(current.Id)))
                    return null;

                if (parent.Statements.LastOrDefault() is SemanticStatement.Branch jump
                    && jump.TargetBlock == current.Id && ExceptionPathFacts.SameHandlers(block, parent, blocks))
                {
                    current = parent;
                    continue;
                }

                if (cast is null || parent.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch guard
                    || !NullTest(guard, out var operand, out _, out var nonNull) || nonNull != current.Id
                    || !SemanticDefinitions.StructurallyEqual(cast.Operand, operand)
                    || !priorChecked && ExceptionPathFacts.Solve(fail, blocks, block).Name != "InvalidCastException")
                    return null;

                if (cast.Operator == "as")
                {
                    var owner = rewritten.GetValueOrDefault(definition.Owner!.Id, definition.Owner);
                    var assignment = (SemanticStatement.Assign)owner.Statements[definition.Index];
                    rewritten[owner.Id] = owner with
                    {
                        Statements = owner.Statements.SetItem(definition.Index,
                            assignment with { Value = cast with { Operator = "cast" } })
                    };
                }

                return success;
            }

            return null;
        }

        private static bool NullTest(SemanticStatement.ConditionalBranch branch, out SemanticExpression operand,
            out int whenNull, out int nonNull)
        {
            operand = branch.Condition;
            whenNull = nonNull = 0;
            if (branch.TrueBlock == branch.FalseBlock
                || !NullTestFacts.TryRead(branch.Condition, out operand, out var trueWhenNull))
                return false;

            (whenNull, nonNull) = trueWhenNull
                ? (branch.TrueBlock, branch.FalseBlock)
                : (branch.FalseBlock, branch.TrueBlock);
            return operand is SemanticExpression.Local or SemanticExpression.Parameter;
        }
    }


    /// <summary>
    /// 内联的 <c>IsInstSealed</c> / <c>CastclassSealed</c>：<c>obj-&gt;klass != typeof(T)</c>
    /// 然后走运行时抛出。libil2cpp 2020–6000 的密封快路径就是这次指针比较；
    /// 源码没有这句。用户写的 <c>GetType() != typeof(T)</c> 是调用，对不上。
    /// </summary>
    private static int? LeftoverSealedCastThrow(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments,
        int whenTrue,
        int whenFalse,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (binary.Operator is not ("==" or "!=")
            || !IsKlassVersusTypeof(binary, assignments))
        {
            return null;
        }

        var failing = binary.Operator == "==" ? whenFalse : whenTrue;
        var kept = binary.Operator == "==" ? whenTrue : whenFalse;
        // CastclassSealed 走 InvalidCast；IsInstSealed 失败后立刻用结果则是 NRE。
        // helper 识别之后常已写成 `throw new …`，不能只认未具名的 runtime throw。
        return ExceptionPathFacts.Solve(failing, blocks) is { Synthetic: true } or { Name: "InvalidCastException" or "NullReferenceException" }
            ? kept
            : null;
    }

    private static bool IsKlassVersusTypeof(
        SemanticExpression.Binary binary,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var left = PeelConversions(Resolve(binary.Left, assignments));
        var right = PeelConversions(Resolve(binary.Right, assignments));
        return IsObjectKlassLoad(left) && IsTypeofUsage(right)
            || IsObjectKlassLoad(right) && IsTypeofUsage(left);
    }

    private static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: not ("!" or "not") } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static bool IsObjectKlassLoad(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound",
            Arguments: [_]
        };

    private static bool IsTypeofUsage(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: { } name }
        && (name.StartsWith("metadata.type:", StringComparison.Ordinal)
            || name.StartsWith("typeof:", StringComparison.Ordinal));

    private static SemanticExpression? DereferencedBy(SemanticExpression access) => access switch
    {
        SemanticExpression.Field { IsStatic: false, Receiver: { Type: not TypeConstraint.ManagedValue } receiver } => receiver,
        SemanticExpression.Call { Receiver: { Type: not TypeConstraint.ManagedValue } receiver } => receiver,
        SemanticExpression.ArrayElement element => element.Array,
        _ => null
    };

    /// <summary>il2cpp <c>NullCheck</c> 失败的那条边：运行时抛出助手，或 helper 识别已经写成的 <c>throw new NullReferenceException()</c>。</summary>
    internal static bool FailsWithNullReference(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        ExceptionPathFacts.Solve(blockId, blocks) is { Synthetic: true } or { Name: "NullReferenceException" };

    /// <summary>失败边是 helper 识别已经写成的 <c>throw new NullReferenceException()</c>（不认别的运行时抛出助手）。</summary>
    internal static bool ThrowsNullReference(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        ThrowsRuntimeException(blockId, "NullReferenceException", blocks);

    private static SemanticExpression Unwrap(
        SemanticExpression condition,
        out bool negated)
    {
        negated = false;
        while (condition is SemanticExpression.Unary { Operator: "!" or "not" } unary)
        {
            negated = !negated;
            condition = unary.Operand;
        }

        return condition;
    }

    private static SemanticExpression Resolve(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> assignments)
    {
        var seen = new HashSet<int>();
        while (expression is SemanticExpression.Local local
               && seen.Add(local.Id)
               && assignments.TryGetValue(local.Id, out var value))
        {
            expression = value;
        }

        return expression;
    }

    /// <summary>只被赋值一次的局部才可以代回它的定义式。</summary>
    private static Dictionary<int, SemanticExpression> SingleAssignments(
        SemanticMethod method)
    {
        var counts = new Dictionary<int, int>();
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            counts[local.Id] = counts.GetValueOrDefault(local.Id) + 1;
            values[local.Id] = assign.Value;
        }

        return values
            .Where(entry => counts[entry.Key] == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

    /// <summary>
    /// 反向求每个块入口必定访问的接收者。以无事实为起点，只有全部正常后继
    /// 都有同一证据时才向前传播。未访问就可能回到自身的路径不能自证。
    /// </summary>
    private sealed class ReceiverFlow(SemanticMethod method, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        private readonly record struct Use(SemanticExpression Value, bool Native = false, bool Delayed = false);
        private Dictionary<int, Use>? _entries;
        private HashSet<int>? _byRef;
        private Dictionary<int, HashSet<int>>? _handlerLocals;
        private ReachingDefinitions? _definitions;
        private NonNullFlow? _prior;
        private SemanticCfg? _graph;
        private SemanticCfg Graph => _graph ??= SemanticCfg.Build(method);
        private NonNullFlow Prior => _prior ??= NonNullFlow.Compute(method, new HashSet<int>(), dereferenced: true, cfg: Graph);

        internal int? Resolve(SemanticBlock block, SemanticStatement.ConditionalBranch branch,
            Dictionary<int, SemanticBlock> rewritten)
        {
            if (branch.TrueBlock == branch.FalseBlock
                || !NullTestFacts.TryRead(branch.Condition, out var tested, out var trueWhenNull)
                || tested is not (SemanticExpression.Local or SemanticExpression.Parameter
                    or SemanticExpression.Field or SemanticExpression.Call or SemanticExpression.ArrayElement))
                return null;

            var (failed, kept) = trueWhenNull
                ? (branch.TrueBlock, branch.FalseBlock) : (branch.FalseBlock, branch.TrueBlock);
            if (!blocks.TryGetValue(kept, out var next)) return null;
            var failure = ExceptionPathFacts.Solve(failed, blocks, next);
            if (failure == default && tested is SemanticExpression.Local { Type: TypeConstraint.ManagedReference } reference
                && next.ExceptionSuccessors.IsDefaultOrEmpty
                && TryTransferProtection(block, failed, next, reference, rewritten)) return kept;
            if (!failure.Synthetic && failure.Name != "NullReferenceException") return null;
            var compiler = failure.Implicit("NullReferenceException");
            if ((ConditionEvaluation.CanDiscard(tested) || ExceptionPathFacts.SameHandlers(block, next, blocks))
                && (_entries ??= Solve()).TryGetValue(kept, out var use)
                && (!use.Native || compiler) && Matches(tested, use.Value, block))
            {
                if (!use.Delayed) return kept;

                // 中间可能先调用用户代码。保留原位置的检查，由发射器写成
                // _ = x ?? throw new NullReferenceException()，不增加局部或实参写入。
                if (compiler && ExceptionPathFacts.SameHandlers(block, next, blocks)
                    && tested is SemanticExpression.Local { Type: TypeConstraint.ManagedReference }
                    && Same(tested, use.Value))
                {
                    var ev = branch.Evidence;
                    var key = new Model.TypeKey("mscorlib.dll", "System", "NullReferenceException");
                    var exception = new SemanticExpression.NewObject(key, [], new TypeConstraint.ManagedReference(key, ev), ev);
                    var check = new SemanticExpression.Binary("??", tested,
                        new SemanticExpression.Unary("throw", exception, tested.Type, ev), tested.Type, ev);
                    var owner = rewritten.GetValueOrDefault(block.Id, block);
                    rewritten[block.Id] = owner with { Statements = owner.Statements.Insert(owner.Statements.Length - 1,
                        new SemanticStatement.Expression(check, ev)) };
                    return kept;
                }
            }

            // 已解引用的旧值只在支配该判断、其间未重写时有效。
            return tested is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } candidate
                && !Graph.HasUnresolvedIndirectBranch
                && Prior.IsNonNullAtEnd(block, tested)
                && !(_byRef ??= SemanticDefinitions.ByRefArguments(method)).Contains(candidate.Id) ? kept : null;
        }

        // An inlined guard can carry the only exceptional edge for a native load.
        // Move that edge only when the guarded read is the sole possible fault in
        // the successor, and none of the preceding writes is visible to a handler.
        private bool TryTransferProtection(SemanticBlock guard, int failed, SemanticBlock next,
            SemanticExpression.Local reference, Dictionary<int, SemanticBlock> rewritten)
        {
            if (!ExceptionPathFacts.TryProtectedThrow(failed, blocks, "NullReferenceException", out var source, out _)
                || source.Statements is not [SemanticStatement.Throw { IsRethrow: false }]
                || source.ExceptionSuccessors.IsDefaultOrEmpty
                || !guard.ExceptionSuccessors.IsDefaultOrEmpty && !ExceptionPathFacts.SameHandlers(guard, source, blocks)
                || next.Id == method.EntryBlockId || Graph.HasUnresolvedIndirectBranch
                || Graph.PredecessorsOf(next.Id) is not [var parent] || parent != guard.Id
                || rewritten.ContainsKey(next.Id)
                || (_byRef ??= SemanticDefinitions.ByRefArguments(method)).Contains(reference.Id)
                || !(_entries ??= Solve()).TryGetValue(next.Id, out var use)
                || use.Delayed || use.Native || !Same(use.Value, reference)) return false;

            var guardedRead = false;
            for (int i = 0; i < next.Statements.Length; i++)
            {
                SemanticExpression value;
                switch (next.Statements[i])
                {
                    case SemanticStatement.Assign
                        { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } target } assignment:
                        if (target.Id == reference.Id || _byRef.Contains(target.Id)
                            || source.ExceptionSuccessors.Any(handler => HandlerLocals(handler).Contains(target.Id))) return false;
                        value = assignment.Value;
                        break;
                    case SemanticStatement.ConditionalBranch branch: value = branch.Condition; break;
                    case SemanticStatement.Return { Value: { } result }: value = result; break;
                    case SemanticStatement.Return or SemanticStatement.Branch: continue;
                    default: return false;
                }
                if (!SafeExpression(value, i)) return false;
            }
            if (!guardedRead) return false;
            rewritten.Add(next.Id, next with { ExceptionSuccessors = source.ExceptionSuccessors });
            return true;

            bool SafeExpression(SemanticExpression value, int index)
            {
                if (ConditionEvaluation.CanDiscard(value)) return true;
                if (value is SemanticExpression.Unary unary && ConditionEvaluation.IsRegisterOperator(unary))
                    return SafeExpression(unary.Operand, index);
                if (value is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" } compare)
                    return SafeExpression(compare.Left, index) && SafeExpression(compare.Right, index);
                if (value is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver }) return false;
                if (!Same(receiver, reference)) return ProvenNonNull(next, index, receiver);
                guardedRead = true;
                return true;
            }
        }

        private HashSet<int> HandlerLocals(int handler)
        {
            _handlerLocals ??= [];
            if (_handlerLocals.TryGetValue(handler, out var seen)) return seen;
            seen = [];
            foreach (var id in Graph.ReachableFrom(handler))
                foreach (var statement in blocks[id].Statements)
                    foreach (var expression in SemanticExpressionWalk.All(statement))
                        if (expression is SemanticExpression.Local local) seen.Add(local.Id);
            _handlerLocals.Add(handler, seen);
            return seen;
        }

        private static bool Same(SemanticExpression a, SemanticExpression b) => (a, b) switch
        {
            (SemanticExpression.Local x, SemanticExpression.Local y) => x.Id == y.Id,
            (SemanticExpression.Parameter x, SemanticExpression.Parameter y) => x.Index == y.Index,
            _ => ReferenceEquals(a, b)
        };

        private bool Matches(SemanticExpression tested, SemanticExpression receiver, SemanticBlock block)
        {
            if (Same(tested, receiver)) return true;
            if (tested is not (SemanticExpression.Parameter or SemanticExpression.Local)
                || receiver is not (SemanticExpression.Parameter or SemanticExpression.Local))
                return false;

            // φ 合流里的非零哨兵一定跳过检查；其余每个来源都必须是当前接收者。
            var point = (block.Id, block.Statements.Length - 1);
            _definitions ??= new ReachingDefinitions(method);
            if (tested is SemanticExpression.Local local
                && _definitions.TryResolveAll(local.Id, point, out var inputs)
                && inputs.Any(source => Same(source, receiver))
                && inputs.All(source => Same(source, receiver) || SemanticConstants.TryInt64(source, out var n) && n != 0))
                return true;
            return receiver is SemanticExpression.Local copy
                && _definitions.TryResolveAll(copy.Id, point, out var sources)
                && sources.All(source => Same(source, tested));
        }

        private Dictionary<int, Use> Solve()
        {
            var order = Graph.ReversePostOrder();
            order.Reverse();
            var entries = new Dictionary<int, Use>();
            var pending = new Queue<int>(order);
            var queued = order.ToHashSet();
            while (pending.TryDequeue(out var id))
            {
                queued.Remove(id);
                var block = blocks[id];
                var fact = Join(block, entries);
                for (int index = block.Statements.Length - 1; index >= 0; --index)
                {
                    var statement = block.Statements[index];
                    if (fact is { } later && statement is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } target,
                            Value: var value
                        } && !Same(target, later.Value) && FieldOwner(value) is { } receiver && !Same(receiver, later.Value)
                        && ProvenNonNull(block, index, receiver))
                        continue;
                    fact = Transfer(statement, fact);
                }

                if (fact is not { } current) continue;
                if (entries.TryGetValue(id, out var old) && Same(current.Value, old.Value)
                    && current.Native == old.Native && current.Delayed == old.Delayed) continue;
                entries[id] = current;
                foreach (var pred in Graph.PredecessorsOf(id, includeExceptions: false))
                    if (queued.Add(pred)) pending.Enqueue(pred);
            }
            return entries;
        }

        private static SemanticExpression? FieldOwner(SemanticExpression value)
        {
            while (value is SemanticExpression.Unary unary && ConditionEvaluation.IsRegisterOperator(unary))
                value = unary.Operand;
            return value is SemanticExpression.Field { IsStatic: false } field ? field.Receiver : null;
        }

        private bool ProvenNonNull(SemanticBlock block, int index, SemanticExpression receiver)
        {
            if (receiver.Type is TypeConstraint.ManagedByRef || Graph.HasUnresolvedIndirectBranch) return false;
            if (receiver is SemanticExpression.Local local)
                return Prior.NonNullBefore(block, index).Contains(local.Id)
                    && !(_byRef ??= SemanticDefinitions.ByRefArguments(method)).Contains(local.Id);
            if (receiver is not SemanticExpression.Parameter parameter
                || !(_definitions ??= new ReachingDefinitions(method)).IsUnwritten(parameter)) return false;
            if (block.Id == method.EntryBlockId || Graph.PredecessorsOf(block.Id) is not { Length: > 0 } predecessors)
                return false;
            foreach (var pred in predecessors)
            {
                var source = blocks[pred];
                if (!source.ExceptionSuccessors.IsDefaultOrEmpty && source.ExceptionSuccessors.Contains(block.Id))
                    return false;
                if (!source.Statements.Any(s => SemanticExpressionWalk.Roots(s)
                    .Any(root => DereferencedBy(root) is SemanticExpression.Parameter p && p.Index == parameter.Index)))
                    return false;
            }
            return true;
        }

        private Use? Join(SemanticBlock block, Dictionary<int, Use> entries)
        {
            if (block.Statements.LastOrDefault() is not (SemanticStatement.Branch or SemanticStatement.ConditionalBranch))
                return null;
            Use? merged = null;
            foreach (var target in SemanticReachability.StatementSuccessors(block))
            {
                if (!entries.TryGetValue(target, out var next) || !ExceptionPathFacts.SameHandlers(block, blocks[target], blocks))
                    return null;
                if (merged is not { } prior) merged = next;
                else if (!Same(prior.Value, next.Value)) return null;
                else merged = new Use(prior.Value, prior.Native || next.Native, prior.Delayed || next.Delayed);
            }
            return merged;
        }

        private static Use? Transfer(SemanticStatement statement, Use? later)
        {
            switch (statement)
            {
                case SemanticStatement.Branch:
                    return later;
                case SemanticStatement.Assign { Target: SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef } target, Value: var value }:
                    if (later is { } read && Same(read.Value, target))
                        return Source(value) is { } source ? read with { Value = source } : Access(value, null);
                    if (later is { Value: not (SemanticExpression.Parameter or SemanticExpression.Local) }) later = null;
                    return Access(value, later);
                case SemanticStatement.Assign assign:
                    return Access(assign.Target, null, assign.Value);
                case SemanticStatement.StoreIntrinsic store:
                    if (store.Kind == SemanticIntrinsicKind.StoreUnknown && store.ValueCount > 0
                        && store.ValueCount < store.Arguments.Length && store.Arguments.All(ConditionEvaluation.CanDiscard)
                        && Source(store.Arguments[store.ValueCount]) is { } address)
                        return new Use(address, Native: true);
                    return null;
                case SemanticStatement.ConditionalBranch split:
                    return Access(split.Condition, later);
                case SemanticStatement.Return { Value: { } value }:
                    return Access(value, null);
                case SemanticStatement.Throw { IsRethrow: false } thrown:
                    return Access(thrown.Value, null);
                case SemanticStatement.Expression expression:
                    return Access(expression.Value, later);
                default:
                    return null;
            }
        }

        private static SemanticExpression? Source(SemanticExpression value)
        {
            while (value is SemanticExpression.Unary { Operator: "as" or "cast", Type: TypeConstraint.ManagedReference } unary)
                value = unary.Operand;
            return value is SemanticExpression.Local or SemanticExpression.Parameter
                && value.Type is not TypeConstraint.ManagedByRef ? value : null;
        }

        private static Use? Access(SemanticExpression node, Use? later, SemanticExpression? stored = null)
        {
            if (stored is null && (SemanticAbi.IsPlaceholder(node) || ConditionEvaluation.CanDiscard(node))) return later;
            while (true)
            {
                if (node is SemanticExpression.Binary { Operator: "&&" or "||" or "??" } lazy)
                {
                    node = lazy.Left;
                    later = null;
                    stored = null;
                    continue;
                }
                if (node is SemanticExpression.RuntimeIntrinsic { Arguments: [var test, ..] } select
                    && SemanticSubstitution.IsSelect(select.Name))
                {
                    node = test;
                    later = null;
                    stored = null;
                    continue;
                }
                if (node is SemanticExpression.Lambda) return null;

                var receiver = DereferencedBy(node);
                var child = SemanticExpressionWalk.Children(node).FirstOrDefault(item => !ConditionEvaluation.CanDiscard(item));
                if (child is not null)
                {
                    // 同一个内联节点同时作为判空值和接收者，移除检查后只求值一次。
                    if (ReferenceEquals(child, receiver) && receiver is SemanticExpression.Call
                        && SemanticExpressionWalk.Children(node).Skip(1).All(ConditionEvaluation.CanDiscard)
                        && (stored is null || ConditionEvaluation.CanDiscard(stored)))
                        return new Use(receiver);
                    node = child;
                    later = null;
                    stored = null;
                    continue;
                }

                if (stored is not null && !ConditionEvaluation.CanDiscard(stored))
                {
                    node = stored;
                    later = null;
                    stored = null;
                    continue;
                }
                if (receiver is not null && Source(receiver) is { } target) return new Use(target);
                if (node is SemanticExpression.RuntimeIntrinsic
                    { Kind: SemanticIntrinsicKind.LoadUnknown or SemanticIntrinsicKind.CallUnknown,
                      CallsResolvedMethod: false, Arguments: [var first, ..] } intr
                    && (intr.Operation is null || (intr.Operation == RuntimeOperation.Unbox && intr.Arguments.Length <= 2))
                    && Source(first) is { } native) return new Use(native, Native: true);
                if (node is SemanticExpression.Call { Receiver: null, StructureReturn: null }
                    && later is { Value: SemanticExpression.Local local } delayed
                    && !SemanticFlow.ByRefLocals(node).Contains(local.Id))
                    return delayed with { Delayed = true };
                return null;
            }
        }
    }

    private static SemanticMethod Rebuild(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> rewritten) =>
        SemanticReachability.KeepReachable(method, rewritten);

}
