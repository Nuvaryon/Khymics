using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record FieldCopyPropagationResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「局部 = 实例/静态字段」在字段仍然有效时代回使用点。
///
/// il2cpp 把字段打进寄存器，源码写的是 <c>pressLocalPos</c>、<c>glowOrbitRadius</c>。
/// 身份拷贝只收局部/形参；单次字段转发又要求根是值类型。中间没有对该字段的写入、
/// 也没有以 <c>this</c> 为接收者的调用时，再读一次字段和使用那份拷贝等价。
/// <c>t = flag; flag = false; use(t)</c> 中间覆写了字段，拷贝必须留下。
///
/// 静态字段的拷贝过了一次调用就失效：被调方可以写任何静态字段，clang 也不会把调用两侧的两次读并成一次——
/// 机器码里一次读在调用之后还被用，源码就只读了一次（显式局部或 <c>lock</c> / <c>using</c> 的临时量）。
/// 一颗拷贝要么所有使用点都代回字段（拷贝随之消失），要么一个都不代：只代一部分会让同一个值一半写成字段、
/// 一半写成局部（<c>Monitor.Enter(Queue)</c> 配 <c>Monitor.Exit(queue)</c>），既不像源码，finally 的两份也对不上。
/// </summary>
public static class FieldCopyPropagation
{
    private sealed class PropagationState(
        Dictionary<int, int>? replaced,
        HashSet<int>? allowed,
        IInstanceFieldLookup? lookup,
        Model.TypeKey context,
        HashSet<int> escapedLocals)
    {
        public Dictionary<int, int>? Replaced { get; } = replaced;

        public HashSet<int>? Allowed { get; } = allowed;

        public IInstanceFieldLookup? Lookup { get; } = lookup;

        public Model.TypeKey Context { get; } = context;

        public HashSet<int> EscapedLocals { get; } = escapedLocals;
    }

    public static FieldCopyPropagationResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var context = method.Method.DeclaringType;
        var escaped = CollectEscapedLocals(method);
        // 第一遍只数：每颗拷贝有几处使用代得回字段。
        var probeState = new PropagationState([], null, lookup, context, escaped);
        var probe = Propagate(method, probeState);
        if (probe.Folded == 0)
        {
            return probe;
        }

        var reads = ReadCounts(method);
        var allowed = probeState.Replaced!
            .Where(pair => reads.TryGetValue(pair.Key, out var count) && count == pair.Value)
            .Select(pair => pair.Key)
            .ToHashSet();
        if (allowed.Count == 0)
        {
            return new FieldCopyPropagationResult(method, 0);
        }

        return Propagate(method, new PropagationState(null, allowed, lookup, context, escaped));
    }

    private static HashSet<int> CollectEscapedLocals(SemanticMethod method)
    {
        var escaped = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                switch (node)
                {
                    case SemanticExpression.AddressOf addressOf:
                        AddRootLocal(addressOf.Target, escaped);
                        break;
                    case SemanticExpression.Unary { Operator: "&" or "ref" or "out" or "addr", Operand: var operand }:
                        AddRootLocal(operand, escaped);
                        break;
                    case SemanticExpression.Call call:
                        if (!call.ParameterTypes.IsDefaultOrEmpty)
                        {
                            var count = Math.Min(call.Arguments.Length, call.ParameterTypes.Length);
                            for (var i = 0; i < count; i++)
                            {
                                if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                                {
                                    AddRootLocal(call.Arguments[i], escaped);
                                }
                            }
                        }

                        if (call.StructureReturn is { } sret)
                        {
                            AddRootLocal(sret, escaped);
                        }

                        break;
                    case SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty:
                    {
                        var count = Math.Min(created.Arguments.Length, created.ParameterTypes.Length);
                        for (var i = 0; i < count; i++)
                        {
                            if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                            {
                                AddRootLocal(created.Arguments[i], escaped);
                            }
                        }

                        break;
                    }
                    case SemanticExpression.Lambda lambda:
                        foreach (var inner in lambda.BodyStatements)
                        {
                            foreach (var captured in SemanticExpressionWalk.All(inner).OfType<SemanticExpression.Local>())
                            {
                                escaped.Add(captured.Id);
                            }
                        }

                        break;
                }
            }

            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                foreach (var local in store.Arguments.Skip(1).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    escaped.Add(local.Id);
                }
            }
        }

        return escaped;

        static void AddRootLocal(SemanticExpression expr, HashSet<int> set)
        {
            while (expr is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
            {
                expr = receiver;
            }

            if (expr is SemanticExpression.Local local)
            {
                set.Add(local.Id);
            }
        }
    }

    /// <summary>每个局部被读的次数（赋值目标不算）。lambda 体里的读也算：代换不进 lambda，那颗拷贝就留着。</summary>
    private static Dictionary<int, int> ReadCounts(SemanticMethod method)
    {
        var reads = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var roots = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? [assign.Value]
                : SemanticExpressionWalk.Roots(statement);
            foreach (var local in roots.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
            {
                reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
            }
        }

        return reads;
    }

    private const int MaximumRounds = 8;

    /// <summary>
    /// 可用拷贝按逆后序走一遍时，循环头的回边前驱还没算过：只用已算的前驱会让环里一处都代不回去
    /// （latch 上 <c>arr = this.breaks</c> 重读、体里 <c>arr[i]</c>）。回边前驱取上一轮的出口再算，直到出口不再变。
    /// 交汇取交集，任何满足方程的解都只声称每条路径上都成立的可用性，所以收敛到哪个不动点都可靠。
    /// </summary>
    private static FieldCopyPropagationResult Propagate(SemanticMethod method, PropagationState state)
    {
        Dictionary<int, Dictionary<int, SemanticExpression.Field>>? previous = null;
        FieldCopyPropagationResult? result = null;
        for (var round = 0; round < MaximumRounds; round++)
        {
            state.Replaced?.Clear();
            var (once, exits, usedPrevious) = PropagateOnce(method, previous, state);
            result = once;
            if (!usedPrevious && previous is not null || previous is not null && SameExits(previous, exits))
            {
                break;
            }

            if (previous is null && !usedPrevious && !HasBackEdges(method))
            {
                break;
            }

            previous = exits;
        }

        return result!;
    }

    private static bool HasBackEdges(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var order = ReversePostOrder(method, blocks);
        var rank = order.Select((id, index) => (id, index)).ToDictionary(item => item.id, item => item.index);
        return method.Blocks.Any(block => rank.TryGetValue(block.Id, out var from)
            && SemanticReachability.StatementSuccessors(block).Any(target => rank.TryGetValue(target, out var to) && to <= from));
    }

    private static bool SameExits(
        Dictionary<int, Dictionary<int, SemanticExpression.Field>> left,
        Dictionary<int, Dictionary<int, SemanticExpression.Field>> right) =>
        left.Count == right.Count
        && left.All(pair => right.TryGetValue(pair.Key, out var other)
            && pair.Value.Count == other.Count
            && pair.Value.All(entry => other.TryGetValue(entry.Key, out var field) && SameField(entry.Value, field)));

    private static (FieldCopyPropagationResult Result, Dictionary<int, Dictionary<int, SemanticExpression.Field>> Exits, bool UsedPrevious) PropagateOnce(
        SemanticMethod method,
        IReadOnlyDictionary<int, Dictionary<int, SemanticExpression.Field>>? previous,
        PropagationState state)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
        var order = ReversePostOrder(method, blocks);
        var availableAtExit = new Dictionary<int, Dictionary<int, SemanticExpression.Field>>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var usedPrevious = false;
        var isInstance = !method.IsStatic;
        foreach (var id in order)
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            var available = Incoming(id, predecessors, availableAtExit, previous, ref usedPrevious);
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(statement, available, state, ref folded);
                changed |= !ReferenceEquals(next, statement);
                Kill(next, available, isInstance, state.Lookup, state.EscapedLocals);
                Record(next, available);
                statements.Add(next);
            }

            availableAtExit[id] = available;
            if (changed)
            {
                rewritten[id] = new SemanticBlock(
                    id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        if (folded == 0)
        {
            return (new FieldCopyPropagationResult(method, 0), availableAtExit, usedPrevious);
        }

        var result = SemanticReachability.KeepReachable(method, rewritten);
        return (new FieldCopyPropagationResult(result, folded), availableAtExit, usedPrevious);
    }

    private static Dictionary<int, SemanticExpression.Field> Incoming(
        int block,
        IReadOnlyDictionary<int, ImmutableArray<(int Id, bool IsException)>> predecessors,
        IReadOnlyDictionary<int, Dictionary<int, SemanticExpression.Field>> exits,
        IReadOnlyDictionary<int, Dictionary<int, SemanticExpression.Field>>? previous,
        ref bool usedPrevious)
    {
        if (!predecessors.TryGetValue(block, out var incoming) || incoming.Length == 0)
        {
            return [];
        }

        Dictionary<int, SemanticExpression.Field>? merged = null;
        foreach (var (predecessor, isException) in incoming)
        {
            // 绝不可将 try 块出口的字段拷贝状态经异常边带入 catch/finally 落地点：
            // `int x = 1; try { MayThrow(); x = this.f; } catch { Use(x); }` 抛出时 x 仍为 1，不是 this.f！
            if (isException)
            {
                return [];
            }

            if (!exits.TryGetValue(predecessor, out var available))
            {
                // 回边前驱本轮还没算：用上一轮的出口；第一轮没有就保守地什么都不认。
                if (previous is null || !previous.TryGetValue(predecessor, out available))
                {
                    return [];
                }

                usedPrevious = true;
            }

            if (merged is null)
            {
                merged = new Dictionary<int, SemanticExpression.Field>(available);
                continue;
            }

            foreach (var id in merged.Keys.ToArray())
            {
                if (!available.TryGetValue(id, out var other)
                    || !SameField(merged[id], other))
                {
                    merged.Remove(id);
                }
            }
        }

        return merged ?? [];
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression.Field> available,
        PropagationState state,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = RewriteWriteTarget(assign.Target, available, state, ref folded),
                Value = Rewrite(assign.Value, available, state, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, available, state, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, available, state, ref folded) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = Rewrite(thrown.Value, available, state, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, available, state, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, available, state, ref folded)
            },
            _ => statement
        };

    private static SemanticExpression RewriteWriteTarget(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression.Field> available,
        PropagationState state,
        ref int folded) =>
        expression switch
        {
            SemanticExpression.Local => expression,
            SemanticExpression.Field field => field with
            {
                Receiver = RewriteWriteThroughReceiver(field.Receiver, available, state, ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, available, state, ref folded),
                Index = Rewrite(element.Index, available, state, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, available, state, ref folded) : null,
                ExtraIndices = Rewrite(element.ExtraIndices, available, state, ref folded)
            },
            _ => Rewrite(expression, available, state, ref folded)
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression.Field> available,
        PropagationState state,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], available, state, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression.Field> available,
        PropagationState state,
        ref int folded)
    {
        if (expression is SemanticExpression.Local local
            && (state.Allowed is null || state.Allowed.Contains(local.Id))
            && available.TryGetValue(local.Id, out var field))
        {
            folded++;
            if (state.Replaced is not null)
            {
                state.Replaced[local.Id] = state.Replaced.GetValueOrDefault(local.Id) + 1;
            }

            // 局部只是寄存器宽度（整数、符号未定）时留字段自己的类型：`x8 = arr.Length`（ldrsw 进 x，局部是 i64）
            // 或 `x8 = prop.DefaultValueHandling`（ldr 进 x，字段是 Nullable<T> 等值类型 / 枚举 / 引用 / 浮点）
            // 代回去仍是字段本身的元数据声明类型，不能被未定符号的原始寄存器宽度覆盖（否则 Nullable/Color32 的移位切片折叠看不见值类型）。
            // 局部带着无符号（无符号比较给的）时照旧随局部：比较的有无符号靠操作数类型表达。
            // 局部没定型（Unknown）时它什么也没说，字段的声明类型才是事实：bool 字段 `toggle` 代回去成了 Unknown，
            // `!lTDescr.toggle` 就写不出来（LeanTween.isTweening）。
            return field with
            {
                Type = local.Type is TypeConstraint.Unknown
                    || local.Type is TypeConstraint.Integer { Width: var held, Signedness: Signedness.Unknown }
                        && (field.Type is TypeConstraint.Integer { Width: var stored } && stored != held
                            || field.Type is TypeConstraint.ManagedValue or TypeConstraint.Enum or TypeConstraint.ManagedReference or TypeConstraint.Float)
                    || local.Type is TypeConstraint.ManagedValue { Type: var localValue }
                        && field.Type is TypeConstraint.ManagedValue { Type: var fieldValue }
                        && !Model.TypeKey.SameDefinition(localValue, fieldValue)
                        ? field.Type
                        : local.Type,
                Evidence = local.Evidence.Union(field.Evidence)
            };
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = RewriteCallReceiver(call.Receiver, available, state, ref folded),
                Arguments = RewriteCallArguments(call, available, state, ref folded),
                StructureReturn = call.StructureReturn is { } sret
                    ? Rewrite(sret, available, state, ref folded)
                    : null
            },
            SemanticExpression.Field nested => RewriteFieldAccess(nested, available, state, ref folded),
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteOperand(binary.Left, binary, available, state, ref folded),
                Right = RewriteOperand(binary.Right, binary, available, state, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, available, state, ref folded) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Rewrite(created.Arguments, available, state, ref folded) },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, available, state, ref folded) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, available, state, ref folded),
                Index = Rewrite(element.Index, available, state, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, available, state, ref folded) : null,
                ExtraIndices = Rewrite(element.ExtraIndices, available, state, ref folded)
            },
            _ => expression
        };
    }

    /// <summary>
    /// 改写成员读 <c>nested.Receiver.F</c>：若接收者局部带着寄存器复用残留的旧结构体类型（如 <c>v1:Vector2 = sample.color:Color</c>），
    /// 早先按旧类型投出的成员（<c>Vector2.y</c>@4）在代回真实字段 <c>sample.color:Color</c> 时必须按同一字节偏移重投影到真实宿主
    /// （<c>Color.g</c>@4）；若真实宿主上该偏移没有同型成员则不代换，绝不生成不存在的 <c>Color.y</c>。
    /// </summary>
    private static SemanticExpression RewriteFieldAccess(
        SemanticExpression.Field nested,
        IReadOnlyDictionary<int, SemanticExpression.Field> available,
        PropagationState state,
        ref int folded)
    {
        if (nested.Receiver is null)
        {
            return nested;
        }

        if (!nested.IsStatic
            && nested.Receiver is SemanticExpression.Local local
            && (state.Allowed is null || state.Allowed.Contains(local.Id))
            && available.TryGetValue(local.Id, out var replacement)
            && replacement.Type is TypeConstraint.ManagedValue { Type: var actualOwner }
            && !Model.TypeKey.SameDefinition(actualOwner, nested.Key.DeclaringType))
        {
            if (state.Lookup is { } lookup
                && lookup.InstanceFieldOffset(nested.Key) is { } byteOffset
                && lookup.FindInstanceField(actualOwner, byteOffset, state.Context) is { } actualMember
                && TypeConstraintShape.Same(actualMember.Type, nested.Type))
            {
                var rewrittenReceiver = Rewrite(nested.Receiver, available, state, ref folded);
                return new SemanticExpression.Field(
                    actualMember.Key,
                    rewrittenReceiver,
                    false,
                    actualMember.Type,
                    nested.Evidence);
            }

            return nested;
        }

        return nested with
        {
            Receiver = Rewrite(nested.Receiver, available, state, ref folded)
        };
    }

    /// <summary>
    /// 64 位整数运算的操作数上，代回的字段读随局部的寄存器宽度：那次 ldrsw 加载本来就是 64 位操作数，运算仍是同宽的 64 位；
    /// 留字段的 int 类型就成了「int 操作数、long 结果」的混合节点，写出来是 <c>array[(long)(array.Length - 1)]</c>。
    /// 比较、截断、直接使用的位置照旧留字段自己的类型。
    /// </summary>
    private static SemanticExpression RewriteOperand(
        SemanticExpression operand,
        SemanticExpression.Binary parent,
        IReadOnlyDictionary<int, SemanticExpression.Field> available,
        PropagationState state,
        ref int folded)
    {
        var rewritten = Rewrite(operand, available, state, ref folded);
        return parent.Type is TypeConstraint.Integer { Width: 64 }
            && operand is SemanticExpression.Local { Type: TypeConstraint.Integer { Width: 64 } held }
            && rewritten is SemanticExpression.Field { Type: TypeConstraint.Integer { Width: < 64 } } narrow
                ? narrow with { Type = held }
                : rewritten;
    }

    private static void Record(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression.Field> available)
    {
        // `e = e.NextInAEL` 之后 e 已经不是读字段时的那颗接收者，这份拷贝不成立。
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: SemanticExpression.Field field
            }
            || !IsPureReceiver(field.Receiver)
            || SameReceiver(field.Receiver, local))
        {
            return;
        }

        available[local.Id] = field;
    }

    private static SemanticExpression? RewriteCallReceiver(
        SemanticExpression? receiver,
        IReadOnlyDictionary<int, SemanticExpression.Field> available,
        PropagationState state,
        ref int folded)
    {
        if (receiver is SemanticExpression.Local local
            && available.TryGetValue(local.Id, out var field)
            && !IsReferenceCopy(field))
        {
            return receiver;
        }

        return receiver is null ? null : Rewrite(receiver, available, state, ref folded);
    }

    private static ImmutableArray<SemanticExpression> RewriteCallArguments(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression.Field> available,
        PropagationState state,
        ref int folded)
    {
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return call.Arguments;
        }

        var builder = call.Arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            if (IsByRefParameter(call, index)
                && builder[index] is SemanticExpression.Local local
                && available.TryGetValue(local.Id, out var field)
                && !IsReferenceCopy(field))
            {
                continue;
            }

            builder[index] = Rewrite(builder[index], available, state, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression? RewriteWriteThroughReceiver(
        SemanticExpression? receiver,
        IReadOnlyDictionary<int, SemanticExpression.Field> available,
        PropagationState state,
        ref int folded)
    {
        if (StorageRoot(receiver) is SemanticExpression.Local local
            && available.TryGetValue(local.Id, out var field)
            && !IsReferenceCopy(field))
        {
            return receiver;
        }

        return receiver is null ? null : Rewrite(receiver, available, state, ref folded);
    }

    /// <summary>
    /// 写入落在哪颗值的存储里：沿值类型字段链往上找到根；引用字段指向别的对象，到它为止。
    /// 只看直接接收者时 <c>t.m_Extents.y = …</c> 的根 t 不算被写：t 是 <c>shard.bnd</c> 的值类型拷贝，写被代成了
    /// <c>shard.bnd.m_Extents.y = …</c>，写拷贝成了写原对象（g3 RFCluster.GetClusterBound）。根留着，这颗拷贝就有一处读代不回字段，
    /// 按全代或全不代整颗留下。
    /// </summary>
    private static SemanticExpression? StorageRoot(SemanticExpression? receiver)
    {
        while (receiver is SemanticExpression.Field { Receiver: { } owner, Type: TypeConstraint.ManagedValue })
        {
            receiver = owner;
        }

        return receiver;
    }

    private static bool IsByRefParameter(SemanticExpression.Call call, int index) =>
        !call.ParameterTypes.IsDefaultOrEmpty
        && index < call.ParameterTypes.Length
        && call.ParameterTypes[index] is TypeConstraint.ManagedByRef;

    /// <summary>
    /// 引用类型拷贝和字段指向同一对象，经它写入/调用就是在写那个字段。
    /// 值类型拷贝是一份独立的值，<c>t.x = …</c> / <c>t.Normalize()</c> 不能换成字段。
    /// </summary>
    private static bool IsReferenceCopy(SemanticExpression.Field field) =>
        field.Type is TypeConstraint.ManagedReference;

    private static bool IsPureReceiver(SemanticExpression? receiver) =>
        receiver is null
            or SemanticExpression.Parameter
            or SemanticExpression.Local;

    private static void Kill(
        SemanticStatement statement,
        Dictionary<int, SemanticExpression.Field> available,
        bool isInstance,
        IInstanceFieldLookup? lookup,
        HashSet<int> escapedLocals)
    {
        // yield return / await 是挂起点：挂起期间别的代码照常运行，任何字段都可能被改。
        if (SemanticExpressionWalk.All(statement).Any(item =>
                item is SemanticExpression.Await or SemanticExpression.RuntimeIntrinsic { Name: "yield.return" }))
        {
            available.Clear();
            return;
        }

        switch (statement)
        {
            case SemanticStatement.Assign assign:
                if (assign.Target is SemanticExpression.Local overwritten)
                {
                    available.Remove(overwritten.Id);
                    KillReceiver(available, overwritten);
                }
                else if (assign.Target is SemanticExpression.Parameter reassigned)
                {
                    KillReceiver(available, reassigned);
                }
                else if (assign.Target is SemanticExpression.Field stored)
                {
                    KillField(available, stored, assign.Value, lookup, escapedLocals);
                    KillValueCopyReceiver(available, stored.Receiver);
                }
                else if (assign.Target is SemanticExpression.Dereference)
                {
                    // 经非托管指针写内存（*ptr = v）可能别名任意堆字段、静态字段、结构体 this 或取过地址的栈值。
                    available.Clear();
                    return;
                }

                break;
            case SemanticStatement.StoreIntrinsic:
                available.Clear();
                return;
            case SemanticStatement.MemoryFence:
                // 内存屏障之后其他线程可能已改写任何堆/静态字段，只保留独占栈值与只读不可变静态常量。
                KillNonStackFields(available, lookup, escapedLocals);
                return;
        }

        // 遍历语句内所有被求值的子表达式（含嵌套在二元运算、条件分支、参数列表、返回值中的调用）：
        // 旧版仅检查顶层 assign.Value / Expression.Value，完全漏掉 `x = 1 + Foo()` 或 `if (Foo() != 0)` 的副作用！
        foreach (var node in SemanticExpressionWalk.Evaluated(statement))
        {
            if (node is SemanticExpression.Call call)
            {
                KillCall(available, call, isInstance, lookup, escapedLocals);
            }
            else if (node is SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic
                && name.StartsWith("call.", StringComparison.Ordinal)
                && EvaluationEffects.WritesMemory(intrinsic))
            {
                // call.unknown / call.indirect 可能修改任意堆对象实例字段和静态字段，不能只作废静态字段！
                KillNonStackFields(available, lookup, escapedLocals);
            }
        }
    }

    private static bool IsImmutableStaticRoot(SemanticExpression.Field field, IInstanceFieldLookup? lookup)
    {
        SemanticExpression current = field;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            current = receiver;
        }

        if (current is not SemanticExpression.Field { IsStatic: true } root)
        {
            return false;
        }

        if (KnownVectorConstants.Component(root.Key.DeclaringType.Name, root.Key.Name, "x") is not null)
        {
            return true;
        }

        if (root.Key.DeclaringType.Namespace == "UnityEngine"
            && root.Key.DeclaringType.Name is "Quaternion" or "Color" or "Matrix4x4" or "Vector2Int" or "Vector3Int"
            && root.Key.Name is "identity" or "zero" or "one" or "white" or "black" or "red" or "green" or "blue" or "clear" or "gray" or "grey" or "yellow" or "cyan" or "magenta"
                or "up" or "down" or "left" or "right" or "forward" or "back")
        {
            return true;
        }

        return lookup is IInitOnlyFieldLookup initOnly && initOnly.IsInitOnly(root.Key) == true;
    }

    private static void KillNonStackFields(
        Dictionary<int, SemanticExpression.Field> available,
        IInstanceFieldLookup? lookup,
        HashSet<int> escapedLocals)
    {
        foreach (var id in available.Keys.ToArray())
        {
            var entry = available[id];
            if (IsImmutableStaticRoot(entry, lookup))
            {
                continue;
            }

            if (entry.IsStatic || !IsNonEscapedStackValue(entry.Receiver, escapedLocals))
            {
                available.Remove(id);
            }
        }
    }

    private static void KillStaticFields(Dictionary<int, SemanticExpression.Field> available, IInstanceFieldLookup? lookup)
    {
        foreach (var id in available.Keys.ToArray())
        {
            var entry = available[id];
            if (entry.IsStatic && !IsImmutableStaticRoot(entry, lookup))
            {
                available.Remove(id);
            }
        }
    }

    private static void KillCall(
        Dictionary<int, SemanticExpression.Field> available,
        SemanticExpression.Call call,
        bool isInstance,
        IInstanceFieldLookup? lookup,
        HashSet<int> escapedLocals)
    {
        // 纯数学库调用、只读引擎/列表取值器和内联字段取值器不会修改任何托管字段，绝不作废可用字段拷贝。
        if (KnownPureCalls.IsPure(call)
            || KnownPureCalls.IsPureValueGetter(call)
            || KnownPureCalls.IsReadOnly(call)
            || call.InlinedAccessor == InlinedAccessorKind.Getter)
        {
            return;
        }

        if (IsThis(call.Receiver, isInstance) || call.Arguments.Any(argument => IsThis(argument, isInstance)))
        {
            KillThisFields(available);
        }

        KillStaticFields(available, lookup);

        // 任意非纯调用（含虚派发、接口调用与合成调用，不限于带 arm64.lift.call 标签的直接 bl）：
        // 被调方能经任何别名引用修改堆对象实例字段，只保留独占且未逃逸的栈值类型局部/按值形参字段拷贝与不可变静态常量。
        KillNonStackFields(available, lookup, escapedLocals);

        KillValueCopyReceiver(available, call.Receiver);
        if (!call.ParameterTypes.IsDefaultOrEmpty)
        {
            for (var index = 0; index < call.Arguments.Length; index++)
            {
                if (IsByRefParameter(call, index))
                {
                    KillValueCopyReceiver(available, call.Arguments[index]);
                    KillReceiver(available, call.Arguments[index]);
                }
            }
        }
    }

    /// <summary>
    /// 接收者局部 / 形参被重新赋值（或按引用交给被调方）：经它读出的字段拷贝不再是「它的那个字段」。拆网之后局部可以多次赋值，
    /// <c>t = e.WindDelta; e = e.NextInAEL; s += t</c> 把 t 代回去就读成了下一条边的字段（Cinemachine ClipperLib.SetWindingCount）。
    /// </summary>
    private static void KillReceiver(
        Dictionary<int, SemanticExpression.Field> available,
        SemanticExpression overwritten)
    {
        foreach (var id in available.Keys.ToArray())
        {
            if (SameReceiver(available[id].Receiver, overwritten))
            {
                available.Remove(id);
            }
        }
    }

    private static void KillValueCopyReceiver(
        Dictionary<int, SemanticExpression.Field> available,
        SemanticExpression? receiver)
    {
        if (receiver is SemanticExpression.Local local
            && available.TryGetValue(local.Id, out var field)
            && !IsReferenceCopy(field))
        {
            available.Remove(local.Id);
        }
    }

    private static bool IsMachineCall(SemanticExpression.Call call) =>
        call.Evidence.Items.Any(item => item.SourceKind == Evidence.EvidenceSourceKind.Instruction && item.RuleId == "arm64.lift.call");

    /// <summary>字段所在的那颗值在独占且未逃逸的栈上：接收者沿字段链往上都是值类型，根是未取地址的局部或按值传的形参。</summary>
    private static bool IsNonEscapedStackValue(SemanticExpression? receiver, HashSet<int> escapedLocals) =>
        NonEscapedStackRoot(receiver, escapedLocals) is not null;

    private static (bool IsLocal, int Id)? NonEscapedStackRoot(SemanticExpression? receiver, HashSet<int> escapedLocals)
    {
        while (receiver is SemanticExpression.Field { Receiver: { } owner } field && field.Type is TypeConstraint.ManagedValue)
        {
            receiver = owner;
        }

        if (receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local
            && !escapedLocals.Contains(local.Id))
        {
            return (true, local.Id);
        }

        if (receiver is SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue } parameter
            && parameter.Index >= 0
            && !ByRefParameterAccessFolding.IsByRef(parameter))
        {
            return (false, parameter.Index);
        }

        return null;
    }

    private static bool IsThis(SemanticExpression? expression, bool isInstance) =>
        isInstance && expression is SemanticExpression.Parameter { Index: -1 };

    private static void KillThisFields(Dictionary<int, SemanticExpression.Field> available)
    {
        foreach (var id in available.Keys.ToArray())
        {
            if (available[id].Receiver is SemanticExpression.Parameter { Index: -1 })
            {
                available.Remove(id);
            }
        }
    }

    /// <summary>
    /// 写一次字段：同名字段的拷贝不论接收者是谁都作废——两个不同的引用局部可能指着同一个对象
    /// （MultiplyCoinsScreen.HandleShowRV 的两次 <c>GameManager.Instance</c>：一份读 coinReward 存起来，
    /// 另一份把 coinReward 改掉，存起来的那份不能再代回字段读）。存进去的就是那个字段的当前值（它的一份还有效的拷贝，或直接读它）时不作废：
    /// 就算两边是同一个对象，写进去的也是它原来的值（SplineMesh.Channel.CopyTo：<c>v0 = this._clipFrom; target._clipFrom = v0;</c>
    /// 之后 v0 仍是 <c>this._clipFrom</c>）。
    /// 未逃逸的独占栈值类型局部/按值形参上的写与堆字段或其他不同栈值互不相交，不会互相别名。
    /// </summary>
    private static void KillField(
        Dictionary<int, SemanticExpression.Field> available,
        SemanticExpression.Field stored,
        SemanticExpression value,
        IInstanceFieldLookup? lookup,
        HashSet<int> escapedLocals)
    {
        var source = value switch
        {
            SemanticExpression.Local copy when available.TryGetValue(copy.Id, out var field) => field,
            SemanticExpression.Field read => read,
            _ => null
        };
        var storedStackRoot = stored.IsStatic ? null : NonEscapedStackRoot(stored.Receiver, escapedLocals);
        foreach (var id in available.Keys.ToArray())
        {
            var entry = available[id];
            var entryStackRoot = entry.IsStatic ? null : NonEscapedStackRoot(entry.Receiver, escapedLocals);
            if ((storedStackRoot is not null || entryStackRoot is not null) && storedStackRoot != entryStackRoot)
            {
                continue;
            }

            if (Overlaps(entry, stored, lookup)
                && !(source is not null && SameField(source, entry)))
            {
                available.Remove(id);
            }
        }
    }

    /// <summary>
    /// 这次写碰到这份拷贝的存储：同一个字段，或者一个是另一个的一部分。写 <c>this.position.x</c> 之后，先前读出来的整颗 <c>this.position</c> 也不能再代回去读
    /// （SplinePoint.SetPosition：<c>v = position; position.x = pos.x; delta = v - pos</c>），反过来写整颗也一样。
    /// 「同一个字段」按定义认，不按键相等：泛型实例的方法里同一个字段有两种拼法——降层按方法自己的写法记声明类型
    /// （<c>&lt;Run&gt;d__5&lt;object&gt;</c>），后面几趟按 metadata 的写法（<c>&lt;Run&gt;d__5`1</c>）。按键比的话这次写就「碰不到」那份拷贝，
    /// <c>awaiter = this.u__1; this.u__1 = default;</c> 的读被代到清零之后。
    /// </summary>
    private static bool Overlaps(SemanticExpression.Field copy, SemanticExpression.Field stored, IInstanceFieldLookup? lookup)
    {
        lookup ??= SemanticValueStability.CurrentInitOnlyFields.Value as IInstanceFieldLookup;
        foreach (var left in Containing(copy))
        {
            foreach (var right in Containing(stored))
            {
                if (left.IsStatic != right.IsStatic)
                {
                    continue;
                }

                if (Model.FieldKey.SameDefinition(left.Key, right.Key))
                {
                    return true;
                }

                // 显式布局联合体（[StructLayout(Explicit)] + [FieldOffset]）：不同字段名若字节区间重叠即互为别名。
                if (!left.IsStatic
                    && lookup is not null
                    && Model.TypeKey.SameDefinition(left.Key.DeclaringType, right.Key.DeclaringType)
                    && SemanticValueStability.FieldsOverlapExplicitly(left.Key, right.Key, lookup, left.Key.DeclaringType))
                {
                    return true;
                }
            }
        }

        return false;

        // 这个字段，以及沿值类型接收者往上的外层字段（引用类型的接收者是另一个对象，写它的字段碰不到接收者那格）。
        static IEnumerable<SemanticExpression.Field> Containing(SemanticExpression.Field field)
        {
            yield return field;
            while (field.Receiver is SemanticExpression.Field { Type: TypeConstraint.ManagedValue } outer)
            {
                yield return outer;
                field = outer;
            }
        }
    }

    private static bool SameField(SemanticExpression.Field left, SemanticExpression.Field right) =>
        left.Key == right.Key
        && left.IsStatic == right.IsStatic
        && SameReceiver(left.Receiver, right.Receiver);

    private static bool SameReceiver(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            _ => false
        };

    private static Dictionary<int, ImmutableArray<(int Id, bool IsException)>> Predecessors(SemanticMethod method)
    {
        var predecessors = method.Blocks.ToDictionary(
            block => block.Id,
            _ => ImmutableArray.CreateBuilder<(int Id, bool IsException)>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add((block.Id, false));
                }
            }

            foreach (var handler in block.ExceptionSuccessors)
            {
                if (predecessors.TryGetValue(handler, out var list))
                {
                    list.Add((block.Id, true));
                }
            }
        }

        return predecessors.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutable());
    }

    private static List<int> ReversePostOrder(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var seen = new HashSet<int>();
        var post = new List<int>();
        void Walk(int id)
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                return;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                Walk(successor);
            }

            post.Add(id);
        }

        Walk(method.EntryBlockId);
        post.Reverse();
        foreach (var block in method.Blocks)
        {
            if (seen.Add(block.Id))
            {
                post.Add(block.Id);
            }
        }

        return post;
    }
}
