using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 删掉从未被读过的纯赋值，并剥掉 <c>typeof(T)</c> / <c>metadata.type:T</c>
/// / <c>metadata.method:Type::Name</c> 上多余的局部实参。
///
/// il2cpp（2020–6000）把 TypeInfo 先装进寄存器再交给
/// <c>Enum.GetValues</c>：<c>t = typeof(E); GetValues(metadata.type:E(t))</c>。
/// 委托构造同样：<c>adrp+add</c> 先把 MethodInfo 槽装进 callee-saved，
/// 再 <c>new Action(this, metadata.method:Type::OnFoo)</c>。名字里已经有
/// 方法，发射层也不看页地址 / 偏置。未读的那份槽就是死的。
/// 同样，越界检查摊平后常留下未读的 <c>n = arr.Length</c>。
///
/// 只删可证无副作用的右值。用户的 <c>Type t = typeof(E); Use(t)</c> 仍会读 t，不动。
/// 调用、分配一律保留。迭代到不动点。
/// 未读的 ABI leftover（未绑定 live-in / caller-saved）也删——文案是本仓库
/// lowering 的标记，跟 Unity / metadata 版本无关。用户自己的 Unknown 不动。
/// </summary>
public sealed class StructuredUnusedAssignPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var statics = context.FieldLookup as IStaticFieldLookup;
        var host = context.Semantic.Method.DeclaringType;
        var captured = new HashSet<int>(StructuredLiveness.CollectCaptured(body));
        foreach (var sym in context.Semantic.Locals.Symbols.Values)
        {
            if (sym.IsCaptured)
            {
                captured.Add(sym.Id);
            }
        }

        var addressTaken = CollectAddressTaken(body);
        var deadJumpTargets = CollectIndirectBranchTargetLocals(context.Semantic);
        var current = DropDiscardedExpressions(DropTrailingDefault(DropOverwritten(StripTypeHandleArgs(body), statics, captured, addressTaken, new HashSet<int>())));
        for (var round = 0; round < 16; round++)
        {
            var reads = new HashSet<int>(captured);
            CollectReads(current, reads);
            var swept = DropDiscardedExpressions(Sweep(current, reads, statics, host, deadJumpTargets));
            var next = DropDeadStores(swept, statics, captured, addressTaken);
            if (SameShape(current, next))
            {
                var webSwept = DropDiscardedExpressions(DropDeadWebs(next, statics, captured, addressTaken));
                if (SameShape(next, webSwept))
                {
                    return webSwept;
                }

                current = webSwept;
                continue;
            }

            current = next;
        }

        return current;
    }

    private static StructuredStatement.Block DropDiscardedExpressions(StructuredStatement.Block block) =>
        StructuredStatementFactory.Block(
            block.Statements
                .Select(statement => StructuredRewrite.MapBlocks(statement, DropDiscardedExpressions))
                .Where(statement => statement is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression { Value: { } value }
                } || !IsSideEffectFreeDiscarded(value)));

    private static bool IsSideEffectFreeDiscarded(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant
                or SemanticExpression.Local
                or SemanticExpression.Parameter => true,
            SemanticExpression.Unknown unknown => SemanticAbi.IsPlaceholder(unknown),
            SemanticExpression.Unary unary =>
                unary.Operator is not (
                    "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
                    or "&" or "ref" or "out" or "byref" or "address_of" or "addressof"
                    or "*" or "deref" or "unbox" or "unbox_any" or "checked_cast" or "box")
                && unary.Operand.Type is not TypeConstraint.ManagedByRef
                && IsSideEffectFreeDiscarded(unary.Operand),
            SemanticExpression.Binary binary =>
                (binary.Type is TypeConstraint.Float
                 || binary.Operator is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un"))
                && IsSideEffectFreeDiscarded(binary.Left)
                && IsSideEffectFreeDiscarded(binary.Right),
            SemanticExpression.Field field =>
                !field.IsStatic && field.Receiver is not null && IsSideEffectFreeDiscarded(field.Receiver),
            SemanticExpression.ArrayElement element =>
                IsSideEffectFreeDiscarded(element.Array)
                && IsSideEffectFreeDiscarded(element.Index)
                && (element.Second is null || IsSideEffectFreeDiscarded(element.Second))
                && (element.ExtraIndices.IsDefaultOrEmpty || element.ExtraIndices.All(IsSideEffectFreeDiscarded)),
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Receiver: null,
                Arguments: [var converted]
            } => IsSideEffectFreeDiscarded(converted),
            SemanticExpression.Call { Receiver: { } receiver } call
                when InlinedAccessorPurity.IsPureLoad(call) => IsSideEffectFreeDiscarded(receiver),
            SemanticExpression.RuntimeIntrinsic intrinsic
                when IsDiscardedConversionOrType(intrinsic.Name)
                    && intrinsic.Arguments.All(IsSideEffectFreeDiscarded) => true,
            _ => false
        };

    private static bool IsDiscardedConversionOrType(string name) =>
        name is "op_Implicit" or "op_Explicit" or "abi.return_cast"
            or "Default" or "Uninitialized"
            or "truncate" or "zero_extend" or "sign_extend"
            or "int_convert" or "uint_convert" or "float_convert" or "cast"
        || name.StartsWith("metadata.type:", StringComparison.Ordinal)
        || name.StartsWith("typeof:", StringComparison.Ordinal);

    /// <summary>
    /// 死局部网的标记-清除（结构化阶段版，对应 <c>DeadLocalElimination.EliminateDeadWebs</c>）：
    /// 消解只在环内互相搬运的纯局部赋值（如 <c>m3 = ToPointer(m2); while (...) { m4 = m3; ... m3 = m4; }</c>）。
    /// 任何被非纯语句、条件、调用、存储、返回、捕获、取址、for 头/步进或 ref 局部写入触及的局部均标为需要，
    /// 顺纯赋值右值反向闭包后，删去未被需要局部的全部纯赋值。
    /// </summary>
    private static StructuredStatement.Block DropDeadWebs(
        StructuredStatement.Block root,
        IStaticFieldLookup? statics,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> addressTaken)
    {
        var aliasedByRefs = CollectAliasedByRefLocals(root);
        var needed = new HashSet<int>(captured);
        needed.UnionWith(addressTaken);
        var feeds = new Dictionary<int, HashSet<int>>();
        CollectWebGraph(root, statics, aliasedByRefs, needed, feeds);

        var pending = new Queue<int>(needed);
        while (pending.TryDequeue(out var id))
        {
            if (!feeds.TryGetValue(id, out var sources))
            {
                continue;
            }

            foreach (var source in sources)
            {
                if (needed.Add(source))
                {
                    pending.Enqueue(source);
                }
            }
        }

        return SweepDeadWebs(root, needed, aliasedByRefs, statics);
    }

    /// <summary>
    /// 收集可能持有真实托管/内存地址的 <see cref="TypeConstraint.ManagedByRef"/> 局部：
    /// 若某 <c>ManagedByRef</c> 局部从未收到任何地址源（参数/字段/数组元素/取址/调用/指针/加载，仅在纯值局部与 Default 之间循环搬运），
    /// 则对其赋值不可能写穿外部内存，可安全纳入死局部网清理（如寄存器复用形成的死 ref 环）。
    /// </summary>
    private static HashSet<int> CollectAliasedByRefLocals(StructuredStatement.Block root)
    {
        var seeded = new HashSet<int>();
        var copyEdges = new Dictionary<int, HashSet<int>>();

        void Scan(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } target,
                        Value: var value
                    }
                }:
                    if (value is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } srcByRef)
                    {
                        if (!copyEdges.TryGetValue(srcByRef.Id, out var targets))
                        {
                            copyEdges[srcByRef.Id] = targets = [];
                        }

                        targets.Add(target.Id);
                    }
                    else if (value is SemanticExpression.Local { Type: not TypeConstraint.NativePointer }
                        or SemanticExpression.Constant
                        or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                        || SemanticAbi.IsPlaceholder(value))
                    {
                        // 非指针值局部 / 常量 / Default 不可能建立对外部内存的别名。
                    }
                    else
                    {
                        seeded.Add(target.Id);
                    }

                    break;
                case StructuredStatement.Block block:
                    foreach (var child in block.Statements)
                    {
                        Scan(child);
                    }

                    break;
                case StructuredStatement.If conditional:
                    Scan(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Scan(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Scan(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Scan(loop.Body);
                    break;
                case StructuredStatement.For loop:
                    Scan(loop.Body);
                    break;
                case StructuredStatement.ForEach loop:
                    Scan(loop.Body);
                    break;
                case StructuredStatement.Using scoped:
                    Scan(scoped.Body);
                    break;
                case StructuredStatement.Switch selection:
                    foreach (var item in selection.Cases)
                    {
                        Scan(item.Body);
                    }

                    Scan(selection.Default);
                    break;
                case StructuredStatement.Try guarded:
                    Scan(guarded.Body);
                    foreach (var clause in guarded.AllCatches())
                    {
                        Scan(clause.Body);
                    }

                    if (guarded.EffectiveFinally is { } finallyBlock)
                    {
                        Scan(finallyBlock);
                    }

                    break;
            }
        }

        Scan(root);
        var queue = new Queue<int>(seeded);
        while (queue.TryDequeue(out var id))
        {
            if (!copyEdges.TryGetValue(id, out var targets))
            {
                continue;
            }

            foreach (var next in targets)
            {
                if (seeded.Add(next))
                {
                    queue.Enqueue(next);
                }
            }
        }

        return seeded;
    }

    private static void CollectWebGraph(
        StructuredStatement statement,
        IStaticFieldLookup? statics,
        IReadOnlySet<int> aliasedByRefs,
        HashSet<int> needed,
        Dictionary<int, HashSet<int>> feeds)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                }
            } when !(target.Type is TypeConstraint.ManagedByRef && aliasedByRefs.Contains(target.Id))
                && IsWebDroppable(value, statics):
                if (!feeds.TryGetValue(target.Id, out var sources))
                {
                    sources = [];
                    feeds[target.Id] = sources;
                }

                CollectReads(value, sources);
                break;
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            }:
                CollectReads(assign.Value, needed);
                if (assign.Target is SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } byRefTarget
                    && aliasedByRefs.Contains(byRefTarget.Id))
                {
                    needed.Add(byRefTarget.Id);
                }
                else if (assign.Target is not SemanticExpression.Local)
                {
                    CollectReads(assign.Target, needed);
                }

                break;
            case StructuredStatement.Semantic { Statement: { } semantic }:
                foreach (var expression in SemanticExpressionWalk.All(semantic))
                {
                    CollectLocal(expression, needed);
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectWebGraph(child, statics, aliasedByRefs, needed, feeds);
                }

                break;
            case StructuredStatement.If conditional:
                CollectReads(conditional.Condition, needed);
                CollectWebGraph(conditional.Then, statics, aliasedByRefs, needed, feeds);
                if (conditional.Else is { } otherwise)
                {
                    CollectWebGraph(otherwise, statics, aliasedByRefs, needed, feeds);
                }

                break;
            case StructuredStatement.While loop:
                CollectReads(loop.Condition, needed);
                CollectWebGraph(loop.Body, statics, aliasedByRefs, needed, feeds);
                break;
            case StructuredStatement.DoWhile loop:
                CollectReads(loop.Condition, needed);
                CollectWebGraph(loop.Body, statics, aliasedByRefs, needed, feeds);
                break;
            case StructuredStatement.For loop:
                CollectForHeaderAssign(loop.Initializer, needed);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extraInit in loop.ExtraInitializers)
                    {
                        CollectForHeaderAssign(extraInit, needed);
                    }
                }

                CollectReads(loop.Condition, needed);
                CollectForHeaderAssign(loop.Iterator, needed);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extraIter in loop.ExtraIterators)
                    {
                        CollectForHeaderAssign(extraIter, needed);
                    }
                }

                CollectWebGraph(loop.Body, statics, aliasedByRefs, needed, feeds);
                break;
            case StructuredStatement.ForEach loop:
                CollectReads(loop.Collection, needed);
                CollectWebGraph(loop.Body, statics, aliasedByRefs, needed, feeds);
                break;
            case StructuredStatement.Using scoped:
                CollectReads(scoped.Initializer, needed);
                CollectWebGraph(scoped.Body, statics, aliasedByRefs, needed, feeds);
                break;
            case StructuredStatement.Switch selection:
                CollectReads(selection.Selector, needed);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        CollectReads(match, needed);
                    }

                    CollectWebGraph(item.Body, statics, aliasedByRefs, needed, feeds);
                }

                CollectWebGraph(selection.Default, statics, aliasedByRefs, needed, feeds);
                break;
            case StructuredStatement.Try guarded:
                CollectWebGraph(guarded.Body, statics, aliasedByRefs, needed, feeds);
                foreach (var clause in guarded.AllCatches())
                {
                    if (clause.Filter is { } filter)
                    {
                        CollectReads(filter, needed);
                    }

                    CollectWebGraph(clause.Body, statics, aliasedByRefs, needed, feeds);
                }

                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    CollectWebGraph(finallyBlock, statics, aliasedByRefs, needed, feeds);
                }

                break;
        }
    }

    private static void CollectForHeaderAssign(SemanticStatement.Assign assign, HashSet<int> needed)
    {
        if (assign.Target is SemanticExpression.Local target)
        {
            needed.Add(target.Id);
        }
        else
        {
            CollectReads(assign.Target, needed);
        }

        CollectReads(assign.Value, needed);
    }

    private static StructuredStatement.Block SweepDeadWebs(
        StructuredStatement.Block block,
        IReadOnlySet<int> needed,
        IReadOnlySet<int> aliasedByRefs,
        IStaticFieldLookup? statics)
    {
        var changed = false;
        var output = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    }
                }
                && !(target.Type is TypeConstraint.ManagedByRef && aliasedByRefs.Contains(target.Id))
                && !needed.Contains(target.Id)
                && IsWebDroppable(value, statics))
            {
                changed = true;
                continue;
            }

            var rewritten = StructuredRewrite.MapBlocks(statement, inner => SweepDeadWebs(inner, needed, aliasedByRefs, statics));
            changed |= !ReferenceEquals(rewritten, statement);
            output.Add(rewritten);
        }

        return changed ? StructuredStatementFactory.Block(output) : block;
    }

    /// <summary>
    /// 死局部网内允许随整张无人读取的环一起消除的纯右值：在 <see cref="IsDroppable"/> 基础上，
    /// 允许无副作用的基元/指针转换（<c>(nint)n</c>）以及对参数/局部取址（<c>ToPointer(param)</c>），
    /// 不吞掉可能抛 <c>InvalidCastException</c> 的引用类型强转或解引用。
    /// </summary>
    private static bool IsWebDroppable(SemanticExpression expression, IStaticFieldLookup? statics) =>
        IsDroppable(expression, statics)
        || expression switch
        {
            SemanticExpression.AddressOf { Target: SemanticExpression.Parameter or SemanticExpression.Local } => true,
            SemanticExpression.Unary
            {
                Operator: "&" or "addr_of" or "ref",
                Operand: SemanticExpression.Parameter or SemanticExpression.Local
            } => true,
            SemanticExpression.Unary
            {
                Operator: "cast",
                Type: TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.NativePointer,
                Operand: var inner
            } => IsWebDroppable(inner, statics),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ToPointer" or "ptr.from_ref",
                Arguments: [SemanticExpression.Parameter or SemanticExpression.Local]
            } => true,
            _ => false
        };

    private static HashSet<int> CollectAddressTaken(StructuredStatement.Block body)
    {
        var taken = new HashSet<int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            switch (node)
            {
                case SemanticExpression.AddressOf { Target: SemanticExpression.Local loc }:
                    taken.Add(loc.Id);
                    break;
                case SemanticExpression.Unary { Operator: "&" or "addr_of" or "ref", Operand: SemanticExpression.Local loc }:
                    taken.Add(loc.Id);
                    break;
                case SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty:
                    for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                    {
                        if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.Out }
                            && call.Arguments[i] is SemanticExpression.Local argLoc)
                        {
                            taken.Add(argLoc.Id);
                        }
                    }

                    break;
                case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                    for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                    {
                        if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: not ByRefDirection.Out }
                            && created.Arguments[i] is SemanticExpression.Local argLoc)
                        {
                            taken.Add(argLoc.Id);
                        }
                    }

                    break;
            }
        }

        return taken;
    }

    /// <summary>
    /// 活跃性驱动的死存储消除：当纯赋值 <c>v = expr</c> 之后沿全部可达控制流路径（含 if/switch/try/loop/goto）
    /// 都不可能先读到 <c>v</c> 时，该赋值是死的（典型来源：EH 展开块 <c>_Unwind_Resume</c> 被剥离后，
    /// 仅服务于异常清理槽的栈复用赋值残留，而 <c>v</c> 在别处另有独立生命周期、先写后读，全局读计数不为 0）。
    /// 不删 <c>Default()</c> / <c>Uninitialized()</c>（确定赋值初始化由专用 pass 管理）。
    /// </summary>
    private static StructuredStatement.Block DropDeadStores(
        StructuredStatement.Block root,
        IStaticFieldLookup? statics,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> addressTaken)
    {
        var liveness = new StructuredLiveness(root);
        return DropDeadStoresInBlock(root, liveness, statics, captured, addressTaken);
    }

    private static StructuredStatement.Block DropDeadStoresInBlock(
        StructuredStatement.Block block,
        StructuredLiveness liveness,
        IStaticFieldLookup? statics,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> addressTaken)
    {
        var changed = false;
        var output = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        foreach (var statement in block.Statements)
        {
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    }
                }
                && !captured.Contains(target.Id)
                && !addressTaken.Contains(target.Id)
                && !IsDefaultOrUninitialized(value)
                && IsDroppable(value, statics)
                && !liveness.LiveAfter(statement, target.Id))
            {
                changed = true;
                continue;
            }

            var rewritten = DropDeadStoresInStatement(statement, liveness, statics, captured, addressTaken);
            changed |= !ReferenceEquals(rewritten, statement);
            output.Add(rewritten);
        }

        return changed ? StructuredStatementFactory.Block(output) : block;
    }

    private static StructuredStatement DropDeadStoresInStatement(
        StructuredStatement statement,
        StructuredLiveness liveness,
        IStaticFieldLookup? statics,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> addressTaken) =>
        StructuredRewrite.MapBlocks(statement, inner => DropDeadStoresInBlock(inner, liveness, statics, captured, addressTaken));

    private static bool IsDefaultOrUninitialized(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" };

    private static bool SameShape(StructuredStatement left, StructuredStatement right) =>
        CountStatements(left) == CountStatements(right);

    private static int CountStatements(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Block block =>
                block.Statements.Sum(CountStatements),
            StructuredStatement.If conditional =>
                1 + CountStatements(conditional.Then)
                + (conditional.Else is { } otherwise ? CountStatements(otherwise) : 0),
            StructuredStatement.While loop => 1 + CountStatements(loop.Body),
            StructuredStatement.DoWhile loop => 1 + CountStatements(loop.Body),
            StructuredStatement.For loop => 1 + CountStatements(loop.Body),
            StructuredStatement.ForEach loop => 1 + CountStatements(loop.Body),
            StructuredStatement.Using scoped => 1 + CountStatements(scoped.Body),
            StructuredStatement.Switch selection =>
                1 + selection.Cases.Sum(item => CountStatements(item.Body))
                + CountStatements(selection.Default),
            StructuredStatement.Try guarded =>
                1 + StructuredBlocks.Children(guarded).Sum(CountStatements),
            _ => 1
        };

    private static StructuredStatement.Block StripTypeHandleArgs(StructuredStatement.Block block) =>
        StructuredStatementFactory.Block(
            block.Statements.Select(StripTypeHandleArgs));

    private static StructuredStatement StripTypeHandleArgs(StructuredStatement statement) =>
        statement switch
        {
            StructuredStatement.Semantic semantic => semantic with
            {
                Statement = StripTypeHandleArgs(semantic.Statement)
            },
            StructuredStatement.Block block => StripTypeHandleArgs(block),
            StructuredStatement.If conditional => new StructuredStatement.If(
                StripTypeHandleArgs(conditional.Condition),
                StripTypeHandleArgs(conditional.Then),
                conditional.Else is { } otherwise ? StripTypeHandleArgs(otherwise) : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Condition = StripTypeHandleArgs(loop.Condition),
                Body = StripTypeHandleArgs(loop.Body)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Condition = StripTypeHandleArgs(loop.Condition),
                Body = StripTypeHandleArgs(loop.Body)
            },
            StructuredStatement.For loop => loop with
            {
                Initializer = (SemanticStatement.Assign)StripTypeHandleArgs(loop.Initializer),
                ExtraInitializers = loop.ExtraInitializers.IsDefaultOrEmpty
                    ? loop.ExtraInitializers
                    : [.. loop.ExtraInitializers.Select(item => (SemanticStatement.Assign)StripTypeHandleArgs(item))],
                Condition = StripTypeHandleArgs(loop.Condition),
                Iterator = (SemanticStatement.Assign)StripTypeHandleArgs(loop.Iterator),
                ExtraIterators = loop.ExtraIterators.IsDefaultOrEmpty
                    ? loop.ExtraIterators
                    : [.. loop.ExtraIterators.Select(item => (SemanticStatement.Assign)StripTypeHandleArgs(item))],
                Body = StripTypeHandleArgs(loop.Body)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Item = loop.Item is null ? null : (SemanticExpression.Local)StripTypeHandleArgs(loop.Item),
                Collection = StripTypeHandleArgs(loop.Collection),
                Body = StripTypeHandleArgs(loop.Body)
            },
            StructuredStatement.Using scoped => scoped with
            {
                Resource = (SemanticExpression.Local)StripTypeHandleArgs(scoped.Resource),
                Initializer = StripTypeHandleArgs(scoped.Initializer),
                Body = StripTypeHandleArgs(scoped.Body)
            },
            StructuredStatement.Switch selection => selection with
            {
                Selector = StripTypeHandleArgs(selection.Selector),
                Cases = selection.Cases
                    .Select(item => item with
                    {
                        Matches = item.Matches
                            .Select(StripTypeHandleArgs)
                            .ToImmutableArray(),
                        Body = StripTypeHandleArgs(item.Body)
                    })
                    .ToImmutableArray(),
                Default = StripTypeHandleArgs(selection.Default)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = StripTypeHandleArgs(guarded.Body),
                Handler = StripTypeHandleArgs(guarded.Handler),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Filter = clause.Filter is { } f ? StripTypeHandleArgs(f) : null,
                        Body = StripTypeHandleArgs(clause.Body)
                    })],
                Finally = guarded.Finally is { } fin ? StripTypeHandleArgs(fin) : null
            },
            _ => statement
        };

    private static SemanticStatement StripTypeHandleArgs(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = StripTypeHandleArgs(assign.Target),
                Value = StripTypeHandleArgs(assign.Value)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = StripTypeHandleArgs(expression.Value)
            },
            SemanticStatement.Return returned => returned with
            {
                Value = returned.Value is null ? null : StripTypeHandleArgs(returned.Value)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = StripTypeHandleArgs(thrown.Value)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = store.Arguments
                    .Select(StripTypeHandleArgs)
                    .ToImmutableArray()
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = StripTypeHandleArgs(branch.Condition)
            },
            _ => statement
        };

    private static SemanticExpression StripTypeHandleArgs(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic when IsMetadataUsage(intrinsic.Name) =>
                intrinsic with
                {
                    Arguments = intrinsic.Arguments
                        .Where(item => item is not SemanticExpression.Local)
                        .Select(StripTypeHandleArgs)
                        .ToImmutableArray()
                },
            SemanticExpression.Binary binary => binary with
            {
                Left = StripTypeHandleArgs(binary.Left),
                Right = StripTypeHandleArgs(binary.Right)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = StripTypeHandleArgs(unary.Operand)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is null ? null : StripTypeHandleArgs(call.Receiver),
                Arguments = call.Arguments
                    .Select(StripTypeHandleArgs)
                    .ToImmutableArray()
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = intrinsic.Arguments
                    .Select(StripTypeHandleArgs)
                    .ToImmutableArray()
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is null ? null : StripTypeHandleArgs(field.Receiver)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = StripTypeHandleArgs(element.Array),
                Index = StripTypeHandleArgs(element.Index),
                Second = element.Second is { } trailing ? StripTypeHandleArgs(trailing) : null,
                ExtraIndices = element.ExtraIndices.IsDefaultOrEmpty
                    ? element.ExtraIndices
                    : [.. element.ExtraIndices.Select(StripTypeHandleArgs)]
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = created.Arguments
                    .Select(StripTypeHandleArgs)
                    .ToImmutableArray()
            },
            SemanticExpression.NewArray array => array.MapOperands(StripTypeHandleArgs),
            SemanticExpression.AddressOf addr => addr with
            {
                Target = StripTypeHandleArgs(addr.Target)
            },
            SemanticExpression.Dereference deref => deref with
            {
                Pointer = StripTypeHandleArgs(deref.Pointer)
            },
            SemanticExpression.StackAlloc alloc => alloc with
            {
                Count = StripTypeHandleArgs(alloc.Count)
            },
            SemanticExpression.Await awaited => awaited with
            {
                Expression = StripTypeHandleArgs(awaited.Expression)
            },
            SemanticExpression.Lambda lambda when lambda.StructuredBody is { } structured => lambda with
            {
                StructuredBody = StripTypeHandleArgs(structured)
            },
            _ => expression
        };

    private static bool IsTypeHandle(string name) =>
        name.StartsWith("metadata.type:", StringComparison.Ordinal)
        || name.StartsWith("typeof:", StringComparison.Ordinal);

    private static bool IsMethodUsage(string name) =>
        name.StartsWith("metadata.method:", StringComparison.Ordinal);

    private static bool IsMetadataUsage(string name) =>
        IsTypeHandle(name) || IsMethodUsage(name);

    private static void CollectReads(StructuredStatement statement, HashSet<int> reads)
    {
        switch (statement)
        {
            case StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            }:
                CollectReads(assign.Value, reads);
                if (assign.Target is not SemanticExpression.Local)
                {
                    CollectReads(assign.Target, reads);
                }

                break;
            case StructuredStatement.Semantic { Statement: { } semantic }:
                foreach (var expression in SemanticExpressionWalk.All(semantic))
                {
                    CollectLocal(expression, reads);
                }

                break;
            case StructuredStatement.Block block:
                foreach (var child in block.Statements)
                {
                    CollectReads(child, reads);
                }

                break;
            case StructuredStatement.If conditional:
                CollectReads(conditional.Condition, reads);
                CollectReads(conditional.Then, reads);
                if (conditional.Else is { } otherwise)
                {
                    CollectReads(otherwise, reads);
                }

                break;
            case StructuredStatement.While loop:
                CollectReads(loop.Condition, reads);
                CollectReads(loop.Body, reads);
                break;
            case StructuredStatement.DoWhile loop:
                CollectReads(loop.Condition, reads);
                CollectReads(loop.Body, reads);
                break;
            case StructuredStatement.For loop:
                CollectAssignReads(loop.Initializer, reads);
                if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                {
                    foreach (var extraInit in loop.ExtraInitializers)
                    {
                        CollectAssignReads(extraInit, reads);
                    }
                }

                CollectReads(loop.Condition, reads);
                CollectAssignReads(loop.Iterator, reads);
                if (!loop.ExtraIterators.IsDefaultOrEmpty)
                {
                    foreach (var extraIter in loop.ExtraIterators)
                    {
                        CollectAssignReads(extraIter, reads);
                    }
                }

                CollectReads(loop.Body, reads);
                break;
            case StructuredStatement.ForEach loop:
                CollectReads(loop.Collection, reads);
                CollectReads(loop.Body, reads);
                break;
            case StructuredStatement.Using scoped:
                CollectReads(scoped.Initializer, reads);
                CollectReads(scoped.Body, reads);
                break;
            case StructuredStatement.Switch selection:
                CollectReads(selection.Selector, reads);
                foreach (var item in selection.Cases)
                {
                    foreach (var match in item.Matches)
                    {
                        CollectReads(match, reads);
                    }

                    CollectReads(item.Body, reads);
                }

                CollectReads(selection.Default, reads);
                break;
            case StructuredStatement.Try guarded:
                CollectReads(guarded.Body, reads);
                foreach (var clause in guarded.AllCatches())
                {
                    if (clause.Filter is { } filter)
                    {
                        CollectReads(filter, reads);
                    }

                    CollectReads(clause.Body, reads);
                }

                if (guarded.EffectiveFinally is { } finallyBlock)
                {
                    CollectReads(finallyBlock, reads);
                }

                break;
        }
    }

    private static void CollectAssignReads(SemanticStatement.Assign assign, HashSet<int> reads)
    {
        CollectReads(assign.Value, reads);
        if (assign.Target is not SemanticExpression.Local)
        {
            CollectReads(assign.Target, reads);
        }
    }

    private static void CollectReads(SemanticExpression expression, HashSet<int> reads)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            CollectLocal(node, reads);
        }
    }

    private static void CollectLocal(SemanticExpression expression, HashSet<int> reads)
    {
        if (expression is SemanticExpression.Local local)
        {
            reads.Add(local.Id);
        }
        else if (expression is SemanticExpression.Lambda { StructuredBody: { } structured })
        {
            CollectReads(structured, reads);
        }
    }

    /// <summary>
    /// 同一块里 <c>x = Default(); x = y</c> 的前一次是作用域提升，不是源码。
    /// il2cpp（2020–6000）按值抄结构体时还常留下
    /// <c>t = default(T); t.f = leftover; t = whole</c>：字段写发生在整颗覆盖之前，
    /// 接收者不是对 <c>t</c> 的值读。只删可证无副作用、且在下一次同级赋值之前
    /// 没有真读的右值。<c>x = Default(); if (…) x = y</c> 的 Default 是汇合初值，不动。
    /// 同级的 <c>F(out x)</c> 也是覆盖：out 实参在被调方返回前必被写、被调方不能先读它（ECMA-334 §15.6.2.5），
    /// il2cpp 在入口给 out 实参的栈槽清的零（<c>x = 0; …; TryGet(…, out x)</c>，Car.UpdateUpgrades）源码里没有。
    /// </summary>
    private static StructuredStatement.Block DropOverwritten(
        StructuredStatement.Block block,
        IStaticFieldLookup? statics,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> addressTaken,
        IReadOnlySet<int> protectedByHandler)
    {
        var statements = block.Statements.Select(item => DropOverwritten(item, statics, captured, addressTaken, protectedByHandler)).ToList();
        var skip = new HashSet<int>();
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.If branch)
            {
                statements[index] = DropOverwrittenInArms(branch, statements, index + 1, statics, captured, addressTaken, protectedByHandler);
                continue;
            }

            if (statements[index] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: var target, Value: { } value }
                }
                || !IsDroppable(value, statics)
                    && !(value is SemanticExpression.Constant && target is SemanticExpression.Local { Id: var slot } && OverwrittenByOut(statements, index + 1, slot))
                || OverwrittenLocal(target) is not { } localId
                || addressTaken.Contains(localId)
                || (captured.Contains(localId) && IsDefaultOrUninitialized(value))
                || !HasLaterAssign(statements, index + 1, localId)
                || ReadBeforeReassign(statements, index + 1, localId, statics, captured, protectedByHandler))
            {
                continue;
            }

            skip.Add(index);
        }

        return StructuredStatementFactory.Block(
            statements.Where((_, index) => !skip.Contains(index)));
    }

    /// <summary>
    /// 汇合之后紧接着整个盖掉的局部，臂尾那次写也是死的：<c>if (c) { x = alloc; a = 1; } else { x = alloc; a = 2; } x = new T(a);</c>
    /// （尾巴合并把 <c>new T(a)</c> 的构造留在汇合点，各臂只剩分配）。臂里写之后只许有不读它、不跳转的简单语句。
    /// </summary>
    private static StructuredStatement.If DropOverwrittenInArms(
        StructuredStatement.If branch,
        List<StructuredStatement> statements,
        int next,
        IStaticFieldLookup? statics,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> addressTaken,
        IReadOnlySet<int> protectedByHandler)
    {
        StructuredStatement.Block Arm(StructuredStatement.Block arm)
        {
            for (var index = arm.Statements.Length - 1; index >= 0; index--)
            {
                if (arm.Statements[index] is not StructuredStatement.Semantic { Statement: var statement })
                {
                    return arm;
                }

                if (statement is SemanticStatement.Branch or SemanticStatement.Return or SemanticStatement.Throw)
                {
                    return arm;
                }

                if (statement is SemanticStatement.Assign { Target: var target, Value: { } value }
                    && IsDroppable(value, statics)
                    && OverwrittenLocal(target) is { } localId
                    && !addressTaken.Contains(localId)
                    && !(captured.Contains(localId) && IsDefaultOrUninitialized(value))
                    && HasLaterAssign(statements, next, localId)
                    && !ReadBeforeReassign(statements, next, localId, statics, captured, protectedByHandler)
                    && !ReadBeforeReassign([.. arm.Statements], index + 1, localId, statics, captured, protectedByHandler))
                {
                    return arm with { Statements = arm.Statements.RemoveAt(index) };
                }
            }

            return arm;
        }

        var then = Arm(branch.Then);
        var otherwise = branch.Else is { } other ? Arm(other) : null;
        return ReferenceEquals(then, branch.Then) && ReferenceEquals(otherwise, branch.Else)
            ? branch
            : branch with { Then = then, Else = otherwise };
    }

    private static StructuredStatement DropOverwritten(
        StructuredStatement statement,
        IStaticFieldLookup? statics,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> addressTaken,
        IReadOnlySet<int> protectedByHandler)
    {
        if (statement is StructuredStatement.Try guarded)
        {
            // try 体（以及有 finally 保护的 catch 体）内：若对应处理器读了局部 v，则中间任何可能抛异常的语句都会让 v 提前被处理器读到！
            var bodyProtected = new HashSet<int>(protectedByHandler);
            foreach (var clause in guarded.AllCatches())
            {
                if (clause.Filter is { } f)
                {
                    CollectReads(f, bodyProtected);
                }

                CollectReads(clause.Body, bodyProtected);
            }

            HashSet<int>? catchProtected = null;
            if (guarded.EffectiveFinally is { } finallyBlock)
            {
                CollectReads(finallyBlock, bodyProtected);
                catchProtected = new HashSet<int>(protectedByHandler);
                CollectReads(finallyBlock, catchProtected);
            }

            var catchHandlerProtected = catchProtected ?? protectedByHandler;
            return guarded with
            {
                Body = DropOverwritten(guarded.Body, statics, captured, addressTaken, bodyProtected),
                Handler = DropOverwritten(guarded.Handler, statics, captured, addressTaken, guarded.IsFinally ? protectedByHandler : catchHandlerProtected),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Body = DropOverwritten(clause.Body, statics, captured, addressTaken, catchHandlerProtected)
                    })],
                Finally = guarded.Finally is { } fin ? DropOverwritten(fin, statics, captured, addressTaken, protectedByHandler) : null
            };
        }

        return StructuredRewrite.MapBlocks(statement, inner => DropOverwritten(inner, statics, captured, addressTaken, protectedByHandler));
    }

    /// <summary>
    /// 作用域提升的 <c>Default()</c> 代进字段之后，会紧挨着盖掉刚写上的值：
    /// <c>_uvs = new Vector2[n]; _uvs = default;</c>。2020–6000 的数组字段都是
    /// 先 <c>newarr</c> 再 <c>stfld</c>，源码没有这第二次写。用户的 <c>null</c>
    /// 是常量，不是这个 intrinsic。中间夹了别的语句就不动——那次 Default 可能属于另一条边。
    /// 为避免误删用户有意紧接着清零结构体字段的 <c>s = x; s = default;</c>，
    /// 仅对 <c>Uninitialized</c>、局部、或紧跟在 <c>NewArray</c>/<c>NewObject</c> 之后的 <c>Default</c> 生效。
    /// </summary>
    private static StructuredStatement.Block DropTrailingDefault(StructuredStatement.Block block)
    {
        var statements = block.Statements.Select(DropTrailingDefault).ToList();
        var skip = new HashSet<int>();
        for (var index = 1; index < statements.Count; index++)
        {
            if (!IsDefaultAssign(statements[index], out var target, out var isUninitialized))
            {
                continue;
            }

            var previous = index - 1;
            while (previous >= 0 && IsDefaultAssign(statements[previous], out var earlierDefault, out _)
                && SameAssignTarget(earlierDefault, target))
            {
                previous--;
            }

            if (previous >= 0
                && statements[previous] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: { } earlier, Value: { } value }
                }
                && SameAssignTarget(earlier, target)
                && !IsDefaultValue(value)
                && (isUninitialized
                    || value is SemanticExpression.NewArray or SemanticExpression.NewObject))
            {
                skip.Add(index);
            }
        }

        return StructuredStatementFactory.Block(
            statements.Where((_, index) => !skip.Contains(index)));
    }

    private static StructuredStatement DropTrailingDefault(StructuredStatement statement) =>
        StructuredRewrite.MapBlocks(statement, DropTrailingDefault);

    private static bool IsDefaultAssign(
        StructuredStatement statement,
        out SemanticExpression target,
        out bool isUninitialized)
    {
        target = null!;
        isUninitialized = false;
        if (statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign { Target: { } assigned, Value: SemanticExpression.RuntimeIntrinsic { Name: ("Default" or "Uninitialized") and var name } }
            })
        {
            target = assigned;
            isUninitialized = name == "Uninitialized";
            return true;
        }

        return false;
    }

    private static bool IsDefaultValue(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" };

    private static bool SameAssignTarget(SemanticExpression left, SemanticExpression right) =>
        left switch
        {
            SemanticExpression.Local local when right is SemanticExpression.Local other =>
                local.Id == other.Id,
            SemanticExpression.Field field when right is SemanticExpression.Field other =>
                field.IsStatic == other.IsStatic
                && FieldKey.TokenCompatibleEquals(field.Key, other.Key)
                && SameReceiver(field.Receiver, other.Receiver),
            _ => false
        };

    private static bool SameReceiver(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (SemanticExpression.Local local, SemanticExpression.Local other) => local.Id == other.Id,
            (SemanticExpression.Parameter parameter, SemanticExpression.Parameter other) =>
                parameter.Index == other.Index,
            _ => false
        };

    private static int? OverwrittenLocal(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local local => local.Id,
            // 仅值类型结构体局部的字段写才会在该局部本身被整颗覆写时变死；
            // 引用类型上的 `node.Next = cur; node = cur;` 是活堆写，绝不可删！
            SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } scratch
            } => scratch.Id,
            _ => null
        };

    private static bool HasLaterAssign(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        int localId)
    {
        for (var index = start; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    }
                }
                && local.Id == localId)
            {
                return true;
            }

            if (statements[index] is StructuredStatement.Semantic { Statement: var semantic } && OutArguments(semantic, localId) > 0)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 同级往后第一次覆盖这个局部的是 out 实参（不是直接赋值）。il2cpp 给每个局部清零，out 实参的栈槽地址交了出去，
    /// clang 删不掉这次清零；源码里是 <c>T x;</c> 或 <c>out T x</c>。这种初值即使是常量（不算可丢的右值）也能删。
    /// </summary>
    private static bool OverwrittenByOut(IReadOnlyList<StructuredStatement> statements, int start, int localId)
    {
        for (var index = start; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local } }
                && local.Id == localId)
            {
                return false;
            }

            if (statements[index] is StructuredStatement.Semantic { Statement: var semantic } && OutArguments(semantic, localId) > 0)
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>这句（不算 lambda 体）里把这个局部当 out 实参交出去的次数。</summary>
    private static int OutArguments(SemanticStatement statement, int localId)
    {
        var count = 0;
        var pending = new Stack<SemanticExpression>(SemanticExpressionWalk.Roots(statement));
        while (pending.Count > 0)
        {
            var expression = pending.Pop();
            if (expression is SemanticExpression.Lambda)
            {
                continue;
            }

            if (expression is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
            {
                for (var index = 0; index < call.Arguments.Length && index < call.ParameterTypes.Length; index++)
                {
                    if (call.Arguments[index] is SemanticExpression.Local { Id: var passed }
                        && passed == localId
                        && call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out })
                    {
                        count++;
                    }
                }
            }

            foreach (var child in SemanticExpressionWalk.Children(expression))
            {
                pending.Push(child);
            }
        }

        return count;
    }

    private static bool ReadBeforeReassign(
        IReadOnlyList<StructuredStatement> statements,
        int start,
        int localId,
        IStaticFieldLookup? statics,
        IReadOnlySet<int> captured,
        IReadOnlySet<int> protectedByHandler)
    {
        for (var index = start; index < statements.Count; index++)
        {
            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    } assign
                }
                && local.Id == localId)
            {
                // t = y; t = t * s：覆盖赋值的右值仍读旧的 t，前一次不能删；
                // 若在 try 体中且 handler 读 t，且覆盖赋值右值可能抛异常（如 `step = GetNext();`），前一次也不能删！
                return ReadsAssign(assign, localId)
                    || (protectedByHandler.Contains(localId) && ExpressionMayThrow(assign.Value));
            }

            if (statements[index] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } scratch
                        },
                        Value: { } spilled
                    }
                }
                && scratch.Id == localId)
            {
                if (!IsDroppable(spilled, statics) || Reads(spilled, localId)
                    || (protectedByHandler.Contains(localId) && ExpressionMayThrow(spilled)))
                {
                    return true;
                }

                continue;
            }

            // `F(out x)`：除了这几个 out 实参之外这句不再提到它，就是覆盖（实参先求值，读不到 out 位上的旧值）。
            // 但若在 try 体中且 handler 读 x，F 抛出异常时 x 仍保持前一次赋值，绝不可删！
            if (statements[index] is StructuredStatement.Semantic { Statement: var semantic }
                && OutArguments(semantic, localId) is var outs and > 0)
            {
                if (protectedByHandler.Contains(localId))
                {
                    return true;
                }

                return SemanticExpressionWalk.All(semantic).Count(item => item is SemanticExpression.Local { Id: var id } && id == localId) > outs;
            }

            // 在 try 体（或有 finally 保护的 catch 体）中，一旦处理器会读 localId，任何可能抛异常的中间语句都能让处理器读到前一次写。
            if (protectedByHandler.Contains(localId) && StatementMayThrow(statements[index]))
            {
                return true;
            }

            // 被闭包 / 局部函数捕获的局部在任何调用点都可能被间接地读到，不能跨调用删掉前一次写。
            if (captured.Contains(localId)
                && StructuredExpressionWalk.Evaluated(statements[index])
                    .Any(node => node is SemanticExpression.Call or SemanticExpression.NewObject
                        || node is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("call.", StringComparison.Ordinal)))
            {
                return true;
            }

            // 区间里有 goto / 标签：跳转可以绕过后面的覆盖，从标签进来的路径没走过前面的写。
            // continue / break 同理：在覆盖之前离开这段，回到循环条件或走到循环后面，那里都可能读它
            // （Newtonsoft StringUtils.Trim：`start++; if (n != 0) continue; start = end;` 删掉 start++，条件里的 `s[start]` 每轮读同一个字符）。
            if (Reads(statements[index], localId)
                || StructuredLabels.ContainsJumpOrLabel(statements[index])
                || LeavesSequence(statements[index]))
            {
                return true;
            }
        }

        return false;
    }

    private static bool StatementMayThrow(StructuredStatement statement)
    {
        if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Throw or SemanticStatement.StoreIntrinsic })
        {
            return true;
        }

        if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: not SemanticExpression.Local } })
        {
            return true;
        }

        return StructuredExpressionWalk.Evaluated(statement).Any(ExpressionMayThrowNode);
    }

    private static bool ExpressionMayThrow(SemanticExpression expression) =>
        SemanticExpressionWalk.Evaluated(expression).Any(ExpressionMayThrowNode);

    private static bool ExpressionMayThrowNode(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => false,
            SemanticExpression.Call call => !KnownPureCalls.CannotThrow(call),
            SemanticExpression.NewObject created => !KnownPureCalls.IsPure(created),
            SemanticExpression.NewArray => true,
            SemanticExpression.ArrayElement or SemanticExpression.Dereference => true,
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } } => false,
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } } => false,
            SemanticExpression.Field => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" } => true,
            SemanticExpression.Binary => false,
            SemanticExpression.Unary { Operator: "cast" or "unbox" or "box" } => true,
            SemanticExpression.Unary => false,
            SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" or "ssa.select" or "cselect" or "truncate" or "zero_extend" or "sign_extend" } => false,
            _ => true
        };

    /// <summary>这句里有 continue / break（任何深度）：控制可能在这里离开当前的直线段。保守：嵌套循环里的也算。</summary>
    private static bool LeavesSequence(StructuredStatement statement)
    {
        if (statement is StructuredStatement.Continue or StructuredStatement.Break)
        {
            return true;
        }

        foreach (var child in StructuredBlocks.Children(statement))
        {
            foreach (var item in child.Statements)
            {
                if (LeavesSequence(item))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool Reads(StructuredStatement statement, int localId) =>
        statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            } => ReadsAssign(assign, localId),
            StructuredStatement.Semantic { Statement: { } semantic } =>
                SemanticExpressionWalk.All(semantic).Any(item =>
                    item is SemanticExpression.Local local && local.Id == localId),
            StructuredStatement.If conditional =>
                Reads(conditional.Condition, localId)
                || Reads(conditional.Then, localId)
                || conditional.Else is { } otherwise && Reads(otherwise, localId),
            StructuredStatement.Block block =>
                block.Statements.Any(item => Reads(item, localId)),
            StructuredStatement.While loop =>
                Reads(loop.Condition, localId) || Reads(loop.Body, localId),
            StructuredStatement.DoWhile loop =>
                Reads(loop.Body, localId) || Reads(loop.Condition, localId),
            StructuredStatement.For loop =>
                ReadsAssign(loop.Initializer, localId)
                || (!loop.ExtraInitializers.IsDefaultOrEmpty && loop.ExtraInitializers.Any(init => ReadsAssign(init, localId)))
                || Reads(loop.Condition, localId)
                || ReadsAssign(loop.Iterator, localId)
                || (!loop.ExtraIterators.IsDefaultOrEmpty && loop.ExtraIterators.Any(iter => ReadsAssign(iter, localId)))
                || Reads(loop.Body, localId),
            StructuredStatement.ForEach loop =>
                Reads(loop.Collection, localId) || Reads(loop.Body, localId),
            StructuredStatement.Using scoped =>
                Reads(scoped.Initializer, localId) || Reads(scoped.Body, localId),
            StructuredStatement.Switch selection =>
                Reads(selection.Selector, localId)
                || selection.Cases.Any(item => Reads(item.Body, localId))
                || Reads(selection.Default, localId),
            StructuredStatement.Try guarded =>
                (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c => c.Filter is { } f && Reads(f, localId)))
                || StructuredBlocks.Children(guarded).Any(child => Reads(child, localId)),
            _ => false
        };

    private static bool Reads(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Any(item =>
            item is SemanticExpression.Local local && local.Id == localId);

    /// <summary>
    /// <c>t = …</c> 与 <c>t.f = …</c> 是写，不算对 <c>t</c> 的值读。
    /// 右值里的 <c>t</c> 仍算读。
    /// </summary>
    private static bool ReadsAssign(SemanticStatement.Assign assign, int localId)
    {
        if (Reads(assign.Value, localId))
        {
            return true;
        }

        if (assign.Target is SemanticExpression.Local)
        {
            return false;
        }

        // 仅当接收者是值类型局部（结构体字段写 `v.x = 1` 覆写的是 v 自身存储）才不算读；
        // 引用类型局部的字段写（`node = prev; node.Next = cur; node = cur;`）必须先读取对象引用 node！
        if (assign.Target is SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedValue } receiver
            }
            && receiver.Id == localId)
        {
            return false;
        }

        return Reads(assign.Target, localId);
    }

    /// <summary>
    /// 收集原始语义图中作为 <see cref="SemanticStatement.IndirectBranch"/> 跳转目标的局部编号（含同块内仅为其计算只读表项的前置局部）：
    /// 跳转表已由结构化器转换为 <c>switch</c> 后，<c>IndirectBranch</c> 本身被移除，其只读跳转表地址计算变为死代码；
    /// 该表访问已由 <see cref="JumpTableSwitchProvider"/> 的无符号上界守卫与 rodata 表校验保证无副作用，可在零读时安全清理。
    /// </summary>
    private static HashSet<int> CollectIndirectBranchTargetLocals(SemanticMethod semantic)
    {
        var targets = new HashSet<int>();
        foreach (var block in semantic.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.IndirectBranch { Target: SemanticExpression.Local targetLocal })
            {
                continue;
            }

            targets.Add(targetLocal.Id);
            var pending = new Queue<int>();
            pending.Enqueue(targetLocal.Id);
            while (pending.TryDequeue(out var id))
            {
                foreach (var stmt in block.Statements)
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var rhs }
                        && assigned.Id == id
                        && IsPureJumpTableAddress(rhs))
                    {
                        foreach (var dep in SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>())
                        {
                            if (block.Statements.Any(s => s is SemanticStatement.Assign { Target: SemanticExpression.Local def, Value: var defVal }
                                && def.Id == dep.Id && IsPureJumpTableAddress(defVal))
                                && targets.Add(dep.Id))
                            {
                                pending.Enqueue(dep.Id);
                            }
                        }
                    }
                }
            }
        }

        return targets;
    }

    private static bool IsPureJumpTableAddress(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } => IsPureJumpTableAddress(receiver),
            SemanticExpression.Binary { Operator: "+" or "-" or "<<" or ">>" or ">>u" or "&" or "|" or "^" or "*" } bin =>
                IsPureJumpTableAddress(bin.Left) && IsPureJumpTableAddress(bin.Right),
            SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "truncate" or "cast" or "int_convert" or "uint_convert" } u =>
                IsPureJumpTableAddress(u.Operand),
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [SemanticExpression.Constant, ..] } load =>
                load.Arguments.All(IsPureJumpTableAddress),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub" or "truncate" or "zero_extend" or "sign_extend" } intr =>
                intr.Arguments.All(IsPureJumpTableAddress),
            _ => false
        };

    private static StructuredStatement.Block Sweep(
        StructuredStatement.Block block,
        IReadOnlySet<int> reads,
        IStaticFieldLookup? statics,
        TypeKey host,
        IReadOnlySet<int> deadJumpTargets)
    {
        var output = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        for (var i = 0; i < block.Statements.Length; i++)
        {
            var statement = block.Statements[i];
            if (i + 1 < block.Statements.Length
                && IsDeadDefaultFieldWriteMatchedByNext(statement, block.Statements[i + 1]))
            {
                continue;
            }

            if (Sweep(statement, reads, statics, host, deadJumpTargets) is { } swept)
            {
                output.Add(swept);
            }
        }

        return StructuredStatementFactory.Block(output);
    }

    private static bool IsDeadDefaultFieldWriteMatchedByNext(
        StructuredStatement statement,
        StructuredStatement next)
    {
        if (statement is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "Default" or "Uninitialized"
                        }
                    },
                    Value: SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } baseExpr } spilled
                }
            })
        {
            return false;
        }

        while (baseExpr is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } inner })
        {
            baseExpr = inner;
        }

        if (SemanticExpressionWalk.All(baseExpr).Any(e =>
                e is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray or SemanticExpression.Await
                || e is SemanticExpression.Unary u && SemanticAliasing.IsMutatingUnary(u)))
        {
            return false;
        }

        var nextFirst = next switch
        {
            StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } v } } => v,
            StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: { } v } } => v,
            StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: { } v } } => v,
            _ => null
        };
        return nextFirst is not null && StructuralEquality.Equal(baseExpr, nextFirst);
    }

    private static StructuredStatement? Sweep(
        StructuredStatement statement,
        IReadOnlySet<int> reads,
        IStaticFieldLookup? statics,
        TypeKey host,
        IReadOnlySet<int> deadJumpTargets) =>
        statement switch
        {
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign assign
            } when IsIdentityAssign(assign) => null,
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "Default" or "Uninitialized"
                        }
                    },
                    Value: { } spilled
                }
            } when IsDroppable(spilled, statics) => null,
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
            } when !reads.Contains(local.Id)
                && (IsDroppable(value, statics)
                    || (deadJumpTargets.Contains(local.Id) && IsPureJumpTableAddress(value)))
                => null,
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression { Value: { } leftover }
            } when IsTlsHelperResidue(leftover, statics, host) => null,
            // 纯数学调用没人读：`Mathf.Clamp01(t);` 是范围检查收完后剩下的那一次。
            StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression { Value: SemanticExpression.Call call }
            } when IsPureScalarMathCall(call)
                && call.Arguments.All(item => IsDroppableOperand(item, statics)) => null,
            StructuredStatement.Block block => Sweep(block, reads, statics, host, deadJumpTargets),
            StructuredStatement.If conditional => new StructuredStatement.If(
                conditional.Condition,
                Sweep(conditional.Then, reads, statics, host, deadJumpTargets),
                conditional.Else is { } otherwise
                    ? Sweep(otherwise, reads, statics, host, deadJumpTargets)
                    : null,
                conditional.Evidence),
            StructuredStatement.While loop => loop with
            {
                Body = Sweep(loop.Body, reads, statics, host, deadJumpTargets)
            },
            StructuredStatement.DoWhile loop => loop with
            {
                Body = Sweep(loop.Body, reads, statics, host, deadJumpTargets)
            },
            StructuredStatement.For loop => loop with
            {
                Body = Sweep(loop.Body, reads, statics, host, deadJumpTargets)
            },
            StructuredStatement.ForEach loop => loop with
            {
                Body = Sweep(loop.Body, reads, statics, host, deadJumpTargets)
            },
            StructuredStatement.Using scoped => scoped with
            {
                Body = Sweep(scoped.Body, reads, statics, host, deadJumpTargets)
            },
            StructuredStatement.Switch selection => selection with
            {
                Cases = selection.Cases
                    .Select(item => item with { Body = Sweep(item.Body, reads, statics, host, deadJumpTargets) })
                    .ToImmutableArray(),
                Default = Sweep(selection.Default, reads, statics, host, deadJumpTargets)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = Sweep(guarded.Body, reads, statics, host, deadJumpTargets),
                Handler = Sweep(guarded.Handler, reads, statics, host, deadJumpTargets),
                // 没人读的 catch 变量（接异常的局部后来的读都折掉了）：源码写不写它都一样，写了还占名字。
                Exception = guarded.Exception is { } caught && reads.Contains(caught.Id) ? caught : null,
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with
                    {
                        Body = Sweep(clause.Body, reads, statics, host, deadJumpTargets),
                        Exception = clause.Exception is { } clauseCaught && reads.Contains(clauseCaught.Id) ? clauseCaught : null
                    })],
                Finally = guarded.Finally is { } fin ? Sweep(fin, reads, statics, host, deadJumpTargets) : null
            },
            _ => statement
        };

    /// <summary>
    /// 回边 / 汇合抄写常留下 <c>x = x</c>。值没变，源码没有这次赋值。
    /// 不剥转换：<c>x = (int)x</c> 可能是截位。
    /// </summary>
    private static bool IsIdentityAssign(SemanticStatement.Assign assign) =>
        SameLvalue(assign.Target, assign.Value);

    private static bool SameLvalue(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.IsStatic == second.IsStatic
                && first.Key.Name == second.Key.Name
                && TypeKey.SameDefinition(first.Key.DeclaringType, second.Key.DeclaringType)
                && ((first.Receiver, second.Receiver) is (null, null)
                    || first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameLvalue(leftReceiver, rightReceiver)),
            _ => false
        };

    /// <summary>
    /// 只删编译器残留的那几类右值：类型句柄、Length/Count、局部拷贝、
    /// Default / 转换 / 纯比较 / 纯算术、页对齐的 ADRP 立即数、
    /// 以及未读的数组元素 / 字段读 / HFA 分栏 / 隐藏 MethodInfo*。
    /// 普通立即数赋值留下——CFG 测试和
    /// 用户的 <c>int n = 0</c> 都靠它们占位，死常量消除会把汇合尾的
    /// 标记一起吃掉。
    /// </summary>
    private static bool IsDroppable(
        SemanticExpression expression,
        IStaticFieldLookup? statics) =>
        expression switch
        {
            _ when SemanticAbi.IsPlaceholder(expression) => true,
            SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Constant constant when IsAdrpPage(constant) => true,
            SemanticExpression.Unary unary
                when unary.Operator is not ("++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec" or "cast" or "unbox" or "box" or "deref" or "&" or "addr_of" or "ref" or "out") =>
                IsDroppable(unary.Operand, statics),
            SemanticExpression.Binary binary
                when IsPureOperator(binary.Operator)
                    && IsDroppableOperand(binary.Left, statics)
                    && IsDroppableOperand(binary.Right, statics) => true,
            // 值类型上的纯取值访问器（`bounds.center.z`，内联的字段读）：读的是值本身，不会空引用。
            SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } owner } accessor }
                when InlinedAccessorPurity.IsPureLoad(accessor) && IsDroppable(owner, statics) => true,
            // Mathf / Math 的纯函数没有副作用。没人读的 compare.f(Clamp01(x), 0)
            // 只是编译器没看穿范围的标志位。
            SemanticExpression.Call call
                when IsPureMathCall(call)
                    && call.Arguments.All(item => IsDroppableOperand(item, statics)) => true,
            SemanticExpression.Call { Receiver: { } vector } getter
                when KnownPureCalls.IsPureValueGetter(getter) && IsDroppable(vector, statics) => true,
            SemanticExpression.Call
            {
                DisplayName: "op_Implicit" or "op_Explicit",
                Receiver: null,
                Arguments: [var converted]
            } convCall when KnownPureCalls.IsPure(convCall) =>
                IsDroppable(converted, statics) || converted is SemanticExpression.Constant,
            SemanticExpression.Call
            {
                DisplayName: "op_Equality" or "op_Inequality" or "op_LessThan"
                    or "op_GreaterThan" or "op_LessThanOrEqual" or "op_GreaterThanOrEqual",
                Receiver: null,
                Arguments: [var left, var right]
            } opCall when KnownPureCalls.IsPure(opCall) =>
                IsDroppable(left, statics) && IsDroppable(right, statics)
                || left is SemanticExpression.Constant && IsDroppable(right, statics)
                || right is SemanticExpression.Constant && IsDroppable(left, statics),
            SemanticExpression.Call
            {
                DisplayName: "get_Length" or "get_Count" or "Length" or "Count",
                Receiver: { } receiver,
                Arguments.IsDefaultOrEmpty: true
            } lenCall when IsKnownLengthOrCountOwner(lenCall.Method?.DeclaringType) =>
                IsCopyOrLengthReceiver(receiver),
            // KeyValuePair 的 Key / Value 就是读字段；jump table 的下标（int n = (int)item.Key - 1）在 switch 收回 item.Key 之后没人读。
            SemanticExpression.Call
            {
                DisplayName: "get_Key" or "get_Value",
                Receiver: { Type: TypeConstraint.ManagedValue { Type.Name: "KeyValuePair`2" } } pair
            } => IsCopyOrLengthReceiver(pair),
            // 数学值类型的构造只从实参算出一颗新值。
            SemanticExpression.NewObject mathValue when KnownPureCalls.IsPure(mathValue)
                && mathValue.Arguments.All(item => IsDroppableOperand(item, statics)) => true,
            SemanticExpression.NewObject created
                when IsUnreadTlsHostAllocation(created, statics) => true,
            // 光分配没构造（尾巴合并时 `new T(…)` 落在了汇合点上，各臂只剩 object_new）：没人读就什么也没发生。
            SemanticExpression.Call { DisplayName: AllocationCtorFolding.UninitializedName, Receiver: null } => true,
            SemanticExpression.RuntimeIntrinsic intrinsic
                when IsDroppableIntrinsic(intrinsic.Name)
                    && (intrinsic.Arguments.Length == 0
                        || intrinsic.Arguments.All(item => IsDroppableOperand(item, statics))) =>
                true,
            _ => false
        };

    private static bool IsDroppableOperand(
        SemanticExpression expression,
        IStaticFieldLookup? statics) =>
        IsDroppable(expression, statics) || expression is SemanticExpression.Constant;

    /// <summary>
    /// <c>get_thread_static_data</c> 被收成 <c>new T()</c> 之后，字段折叠把
    /// TLS 读改成静态字段，这句分配再也没人读。只删「类型上真有 ThreadStatic」
    /// 的未读构造——<c>new GameObject()</c> 这类有副作用的用户分配不在此列。
    /// 实参必须是可删残留（立即数 / MethodInfo / 局部），否则可能是真的
    /// <c>new T(userArg)</c>。
    /// </summary>
    private static bool IsUnreadTlsHostAllocation(
        SemanticExpression.NewObject created,
        IStaticFieldLookup? statics) =>
        statics?.HasThreadStaticFields(created.ObjectType) == true
        && created.Arguments.All(item => IsDroppableOperand(item, statics));

    /// <summary>
    /// 字段折叠之后，<c>get_thread_static_data</c> 有时剩一句空的
    /// <c>call.unknown()</c>。只在当前类型确有 ThreadStatic 时删——
    /// 别的空 helper 可能是没认出的真实调用。
    /// </summary>
    private static bool IsTlsHelperResidue(
        SemanticExpression expression,
        IStaticFieldLookup? statics,
        TypeKey host) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "call.unknown" or "object_new" or "call.indirect"
        } intrinsic
        && (intrinsic.Arguments.IsDefaultOrEmpty
            || intrinsic.Arguments.All(item => IsDroppableOperand(item, statics)))
        && statics?.HasThreadStaticFields(host) == true;

    private static bool IsPureMathCall(SemanticExpression.Call call) =>
        (call.Receiver is null && KnownPureCalls.CannotThrow(call))
        || IsPureScalarMathCall(call);

    private static bool IsPureScalarMathCall(SemanticExpression.Call call)
    {
        if (call.Receiver is not null)
        {
            return false;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        if (name is not ("Clamp01" or "Clamp" or "Min" or "Max" or "Abs" or "Sign" or "Repeat" or "Floor" or "Ceil" or "Round"))
        {
            return false;
        }

        // Math.Abs(int.MinValue / long.MinValue) 会抛 OverflowException，仅浮点 Abs 绝不抛。
        if (name == "Abs" && call.Type is not TypeConstraint.Float)
        {
            return false;
        }

        if (call.Method?.DeclaringType is not { } type)
        {
            return true;
        }

        return type.Name == "Mathf" && type.Namespace == "UnityEngine"
            || type.Name is "Math" or "MathF" && type.Namespace == "System";
    }

    private static bool IsPureOperator(string op) =>
        op is "+" or "-" or "*"
            or "&" or "|" or "^" or "<<" or ">>"
            or "==" or "!=" or "<" or ">" or "<=" or ">="
            or "*f" or "/f" or "+f" or "-f"
            or "compare" or "compare.f" or "ssa.floatcompare"
            or "arm64.cmp" or "arm64.fcmp"
            or "arm64.nzcv.compare" or "arm64.nzcv.subtract";

    private static bool IsAdrpPage(SemanticExpression.Constant constant) =>
        SemanticConstants.TryInt64(constant.Value ?? 0, out var bits)
        && bits >= 0x1000
        && (bits & 0xFFF) == 0;

    private static bool IsCopyOrLengthReceiver(SemanticExpression expression) =>
        expression is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Field { Receiver: null }
        || expression is SemanticExpression.Field { Receiver: { } inner }
            && IsCopyOrLengthReceiver(inner);

    private static bool IsLengthName(string name) =>
        name is "Length" or "Count" or "_size";

    private static bool IsKnownLengthOrCountOwner(TypeKey? owner)
    {
        if (owner is null)
        {
            return true;
        }

        var ns = owner.Value.Namespace;
        var name = owner.Value.Name;
        if (ns == "System")
        {
            return name is "Array" or "String" or "Span`1" or "ReadOnlySpan`1" or "Memory`1" or "ReadOnlyMemory`1" or "ArraySegment`1";
        }

        if (ns is "System.Collections" or "System.Collections.Generic" or "System.Collections.ObjectModel" or "System.Collections.Concurrent" or "System.Collections.Immutable")
        {
            return name is "List`1" or "Dictionary`2" or "HashSet`1" or "Queue`1" or "Stack`1" or "LinkedList`1"
                or "SortedList`2" or "SortedDictionary`2" or "SortedSet`1"
                or "ICollection" or "IList" or "IDictionary" or "ArrayList" or "Hashtable" or "BitArray"
                or "ICollection`1" or "IReadOnlyCollection`1" or "IList`1" or "IReadOnlyList`1" or "IDictionary`2" or "IReadOnlyDictionary`2" or "ISet`1"
                or "Collection`1" or "ReadOnlyCollection`1" or "KeyCollection" or "ValueCollection"
                or "ConcurrentDictionary`2" or "ConcurrentQueue`1" or "ConcurrentBag`1" or "ConcurrentStack`1"
                or "ImmutableArray`1" or "ImmutableList`1" or "ImmutableDictionary`2" or "ImmutableHashSet`1";
        }

        if (ns == "System.Text" && name == "StringBuilder")
        {
            return true;
        }

        if (ns == "Unity.Collections" && name is "NativeArray`1" or "NativeList`1" or "NativeSlice`1" or "NativeHashMap`2")
        {
            return true;
        }

        return false;
    }

    private static bool IsDroppableIntrinsic(string name) =>
        name is "op_Implicit" or "op_Explicit" or "abi.return_cast"
            or "Default" or "Uninitialized"
            or "truncate" or "zero_extend" or "sign_extend"
            or "int_convert" or "uint_convert" or "float_convert" or "cast"
            or "ssa.select" or "cselect"
            or "load.unknown" or "load.compound" or "load.compound_part" or "load.register_lane"
            or "insert.compound_part" or "insert.register_lane" or "arm64.lane_splat"
            or "arm64.bfi" or "arm64.bfxil" or "arm64.ubfx" or "arm64.sbfx" or "arm64.ubfiz" or "arm64.sbfiz" or "arm64.bfc"
            or "arm64.fcmgt" or "arm64.fcmge" or "arm64.fcmlt" or "arm64.fcmle" or "arm64.fcmeq"
            or "arm64.cmgt" or "arm64.cmge" or "arm64.cmlt" or "arm64.cmle" or "arm64.cmeq"
            or "arm64.cmhi" or "arm64.cmhs" or "arm64.cmtst"
            or "arm64.xtn" or "arm64.xtn2" or "arm64.shl" or "arm64.ushll" or "arm64.ushl" or "arm64.bsl" or "arm64.uminv" or "arm64.umaxv"
            or "runtime.methodinfo"
            or "il2cpp.virtual" or "il2cpp.interface"
            // 数组元素写收成 arr[i].f 之后，剩下的
            // `addr = ptr.add(cursor, arr); field = ptr.add(addr, 32)`
            // 没人读。和 Binary + 一样没有副作用；不删的话发射层会把
            // 托管数组加进整数收成 ToPointer。2020–6000 的 AAPCS64
            // 都是这套数据指针算术，不绑类型名或脚本。
            or "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub"
            or "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback"
            or StructuredCxxPersonality.CaughtWrapperName
            or StructuredCxxPersonality.CaughtExceptionName
        || name.StartsWith(Semantics.RuntimeStructureFolding.InternalCallPrefix, StringComparison.Ordinal)
        || IsMetadataUsage(name);
}
