using Khymics.Decompiler.Ir;
using Available = System.Collections.Generic.Dictionary<int, Khymics.Decompiler.Ir.SemanticExpression.Field>;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// A field copy reaching a use is a must fact. A mutable reference carries
/// one observation per path, renewed by an actual field load. Independent
/// rereads cannot justify the identity of a checked receiver and its use.
/// </summary>
internal sealed class FieldSnapshotFacts
{
    private readonly HashSet<int> _escaped;
    private readonly IInstanceFieldLookup? _lookup;
    private readonly SemanticValueStability.ImmutableStorage? _immutable;
    internal SemanticCfg Cfg { get; }
    internal IReadOnlyDictionary<int, int> Reads { get; }

    internal FieldSnapshotFacts(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        Cfg = SemanticCfg.Build(method);
        _lookup = lookup;
        _escaped = CollectEscapedLocals(method);
        Reads = ReadCounts(method);
        _immutable = SemanticValueStability.ImmutableStorage.For(method, lookup as IInitOnlyFieldLookup);
    }

    internal Dictionary<(int Block, int Index), Available> Solve()
    {
        if (Cfg.HasUnresolvedIndirectBranch) return [];
        var order = Cfg.ReversePostOrder();
        var reachable = order.ToHashSet();
        var queued = new HashSet<int>(reachable);
        var pending = new Queue<int>(order);
        var exits = new Dictionary<int, Available>();
        var entries = new Dictionary<int, Available>();
        while (pending.TryDequeue(out var id))
        {
            queued.Remove(id);
            var available = Incoming(id);
            if (entries.TryGetValue(id, out var previous) && Same(previous, available)) continue;
            entries[id] = new(available);
            foreach (var statement in Cfg.Blocks[id].Statements)
                Transfer(statement, available, null);
            if (exits.TryGetValue(id, out var prior) && Same(prior, available)) continue;
            exits[id] = available;
            foreach (var next in Cfg.SuccessorsOf(id, includeExceptions: false))
                if (queued.Add(next)) pending.Enqueue(next);
        }

        var sites = new Dictionary<(int Block, int Index), Available>();
        var uses = new Available();
        foreach (var (id, available) in entries)
        {
            var statements = Cfg.Blocks[id].Statements;
            for (var i = 0; i < statements.Length; i++)
            {
                Transfer(statements[i], available, uses);
                if (uses.Count == 0) continue;
                sites.Add((id, i), uses);
                uses = new();
            }
        }
        return sites;

        Available Incoming(int id)
        {
            if (id == Cfg.EntryBlockId) return [];
            Available? result = null;
            foreach (var parent in Cfg.PredecessorsOf(id))
            {
                if (!reachable.Contains(parent)) continue;
                var exceptional = Cfg.Blocks[parent].ExceptionSuccessors;
                if (!exceptional.IsDefaultOrEmpty && exceptional.Contains(id)
                    || !exits.TryGetValue(parent, out var fields) || fields.Count == 0) return [];
                if (result is null) result = new(fields);
                else foreach (var local in result.Keys.ToArray())
                {
                    if (!fields.TryGetValue(local, out var other) || !SameField(result[local], other))
                        result.Remove(local);
                    else if (result[local].Key.Token is null && other.Key.Token is not null)
                        result[local] = other;
                }
                if (result.Count == 0) break;
            }
            return result ?? [];
        }

        static bool Same(Available left, Available right) => left.Count == right.Count
            && left.All(pair => right.TryGetValue(pair.Key, out var other)
                && SameField(pair.Value, other)
                && pair.Value.Key.Token == other.Key.Token);
    }

    private void Transfer(SemanticStatement statement, Available available, Available? uses)
    {
        if (available.Count != 0)
        {
            // An unused register copy has no observing consumer. A live alias
            // consumes the snapshot here, before any later use of that alias.
            var deadCopy = statement is SemanticStatement.Assign
                { Target: SemanticExpression.Local target, Value: SemanticExpression.Local }
                && !Reads.ContainsKey(target.Id) && !_escaped.Contains(target.Id);
            var skipTarget = statement is SemanticStatement.Assign { Target: SemanticExpression.Local };
            foreach (var node in SemanticExpressionWalk.EvaluatedPostOrder(statement))
            {
                if (skipTarget)
                {
                    skipTarget = false;
                    continue;
                }
                switch (node)
                {
                    case SemanticExpression.Local local:
                        if (!available.TryGetValue(local.Id, out var field))
                        {
                            // The same statement can consume a reference twice
                            // or invalidate a field between two occurrences.
                            uses?.Remove(local.Id);
                            break;
                        }
                        if (uses is not null) uses[local.Id] = field;
                        if (!deadCopy && (field.Type is TypeConstraint.ManagedReference
                                || local.Type is TypeConstraint.ManagedReference)
                            && !IsNonEscapedStackValue(field.Receiver, _escaped)
                            && _immutable?.Field(field) != true)
                            available.Remove(local.Id);
                        break;
                    case SemanticExpression.Await or SemanticExpression.RuntimeIntrinsic { Name: "yield.return" }:
                        available.Clear();
                        break;
                    case SemanticExpression.Call call:
                        KillCall(available, call);
                        break;
                    case SemanticExpression.Unary unary when EvaluationEffects.WritesMemory(unary):
                        available.Clear();
                        break;
                    default:
                        if (EvaluationEffects.WritesMemory(node)
                            || node is SemanticExpression.RuntimeIntrinsic load && FrameByteIntervals.IsVolatileOrAcquireLoad(load))
                            KillNonStackFields(available);
                        break;
                }
            }
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local overwritten }:
                    available.Remove(overwritten.Id);
                    KillReceiver(available, overwritten);
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Parameter reassigned }:
                    KillReceiver(available, reassigned);
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Field stored } write:
                    KillField(available, stored, write.Value, _lookup, _escaped);
                    KillValueCopyReceiver(available, stored.Receiver);
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Dereference } or SemanticStatement.StoreIntrinsic:
                    available.Clear();
                    break;
                case SemanticStatement.MemoryFence:
                    KillNonStackFields(available);
                    break;
            }
        }

        if (statement is SemanticStatement.Assign
            { Target: SemanticExpression.Local localTarget, Value: SemanticExpression.Field source }
            && !_escaped.Contains(localTarget.Id)
            && source.Receiver is null or SemanticExpression.Parameter or SemanticExpression.Local
            && !(source.Receiver is SemanticExpression.Local receiver && _escaped.Contains(receiver.Id))
            && !SameReceiver(source.Receiver, localTarget))
            available[localTarget.Id] = source;
    }

    private void KillNonStackFields(Available available)
    {
        foreach (var (id, field) in available)
            if (_immutable?.Field(field) != true && !IsNonEscapedStackValue(field.Receiver, _escaped))
                available.Remove(id);
    }

    private void KillCall(Available available, SemanticExpression.Call call)
    {
        if (EvaluationEffects.WritesMemory(call)
            && !KnownPureCalls.IsPureValueGetter(call) && !KnownPureCalls.IsReadOnly(call))
        {
            KillNonStackFields(available);
            KillValueCopyReceiver(available, call.Receiver);
        }
        if (call.ParameterTypes.IsDefaultOrEmpty) return;
        for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
        {
            if (call.ParameterTypes[i] is not TypeConstraint.ManagedByRef) continue;
            KillValueCopyReceiver(available, call.Arguments[i]);
            KillReceiver(available, call.Arguments[i]);
        }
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
                    case SemanticExpression.RuntimeIntrinsic { Name: var callName } intrinsic
                        when callName is "memcpy" or "memset" or "call.unknown" or "call.indirect" or "call.memcpy"
                            || callName.StartsWith("call.", StringComparison.Ordinal):
                        foreach (var arg in intrinsic.Arguments)
                        {
                            if (arg is SemanticExpression.AddressOf addr)
                            {
                                AddRootLocal(addr.Target, escaped);
                            }
                            else if (arg is SemanticExpression.Local or SemanticExpression.Field
                                && arg.Type is TypeConstraint.ManagedByRef or TypeConstraint.NativePointer)
                            {
                                AddRootLocal(arg, escaped);
                            }
                        }

                        if (intrinsic.StructureReturn is { } intrinsicSret)
                        {
                            AddRootLocal(intrinsicSret, escaped);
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

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }, Value: var byRefSource })
            {
                AddRootLocal(byRefSource, escaped);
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
            && field.Type is not TypeConstraint.ManagedReference)
        {
            available.Remove(local.Id);
        }
    }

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
        Model.FieldKey.TokenCompatibleEquals(left.Key, right.Key)
        && TypeConstraintShape.Same(left.Type, right.Type)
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
}
