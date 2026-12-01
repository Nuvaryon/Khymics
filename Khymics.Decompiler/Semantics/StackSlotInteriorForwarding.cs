using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 整颗值类型先写进栈槽、再从槽的中间按字段读回来：读的是那颗值在这个位移上的字段。
/// 48 字节的 ContactPoint 经栈中转（<c>ldr q2, [x0, #0x20]; str q2, [sp]</c>，随后 <c>ldr s, [sp, #12]</c>），
/// 槽转发只认同一位移的读，<c>[sp, #12]</c> 留成了一次没人写过的栈读，最后写成 <c>(float)contacts[0]</c>（g3 RayfireRigid，错码）。
/// <para>
/// 只在同一块里（或沿唯一前驱接下来）：写是位移 0、值是一颗值类型（类型由值本身给出）、写宽盖住读的那几个字节；之间没有调用、没有别的经这个基址的写、基址局部没改。
/// 读到的位移按 metadata 布局一层层解到宽度和这次读相同的那个字段，解不到就不动。
/// </para>
/// </summary>
internal static class StackSlotInteriorForwarding
{
    private sealed record Stored(SemanticExpression Value, TypeKey Type, int Width);

    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var changed = false;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        // 只有一个前驱且该前驱不是异常边的块才接着前驱末尾的槽内容（写完槽之后隔着一次判空分支才读，ContactPoint 那条就是）。
        // 通过 SemanticCfg 纳入 IndirectBranch（跳转表）与 ExceptionSuccessors，防止多前驱汇合或异常入口错继承。
        var cfg = SemanticCfg.Build(method);
        var exits = new Dictionary<int, Dictionary<int, Stored>>();
        foreach (var block in method.Blocks)
        {
            var allPreds = cfg.PredecessorsOf(block.Id, includeExceptions: true).ToList();
            var normalPreds = cfg.PredecessorsOf(block.Id, includeExceptions: false).ToList();
            var stored = allPreds.Count == 1
                && normalPreds.Count == 1
                && allPreds[0] == normalPreds[0]
                && exits.TryGetValue(normalPreds[0], out var inherited)
                ? new Dictionary<int, Stored>(inherited)
                : new Dictionary<int, Stored>();
            var statements = block.Statements.ToBuilder();
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = statements[index];
                if (stored.Count > 0)
                {
                    var next = SemanticExpressionRewrite.Statement(statement, expression => Forwarded(expression, stored, lookup, context) ?? expression);
                    if (!ReferenceEquals(next, statement))
                    {
                        statements[index] = next;
                        statement = next;
                        changed = true;
                    }
                }

                Update(stored, statement);
            }

            exits[block.Id] = stored;
            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        return changed ? AccessPathFolding.WithBlocks(method, blocks) : method;
    }

    private static SemanticExpression? Forwarded(SemanticExpression expression, Dictionary<int, Stored> stored, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local { Id: var root }, var displacement] } load)
        {
            return null;
        }

        var width = load.AccessWidth > 0 ? load.AccessWidth : Bytes(load.Type) ?? 0;
        if (width <= 0
            || !SemanticConstants.TryInt64(displacement, out var offset)
            || offset <= 0
            || !stored.TryGetValue(root, out var slot)
            || offset + width > slot.Width)
        {
            return null;
        }

        // 落在嵌套的值类型字段上（ContactPoint 的 12 是 m_Normal）：沿首字段往里走到和这次读一样宽的标量（m_Normal.x）。
        SemanticExpression? leaf = InstanceOffsetFields.Resolve(slot.Type, offset, slot.Value, lookup, context, load.Evidence);
        for (var depth = 0; depth < 8 && leaf is { Type: TypeConstraint.ManagedValue { Type: var inner } }; depth++)
        {
            leaf = lookup.IsValueType(inner, context) == true ? InstanceOffsetFields.Resolve(inner, 0, leaf, lookup, context, load.Evidence) : null;
        }

        return leaf is not null && Bytes(leaf.Type) == width ? leaf : null;
    }

    private static void Update(Dictionary<int, Stored> stored, SemanticStatement statement)
    {
        if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", AccessWidth: > 0 and var width } store
            && store.Arguments.Length is 2 or 3
            && store.Arguments[1] is SemanticExpression.Local { Id: var root }
            && (store.Arguments.Length == 2 || SemanticConstants.TryInt64(store.Arguments[2], out var at) && at == 0)
            && store.Arguments[0].Type is TypeConstraint.ManagedValue { Type: var type })
        {
            stored.Remove(root);
            // 禁止缓存带可观测副作用的表达式，避免多次槽读重复求值。
            if (!EvaluationEffects.AnyObservable(store.Arguments[0]))
            {
                stored[root] = new Stored(store.Arguments[0], type, width);
            }

            return;
        }

        if (stored.Count == 0)
        {
            return;
        }

        if (statement is SemanticStatement.MemoryFence)
        {
            stored.Clear();
            return;
        }

        // 调用、说不清的存储或内存屏障都可能改写槽内或槽值引用的内存。
        if (SemanticExpressionWalk.All(statement).Any(node =>
                node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                    or SemanticExpression.RuntimeIntrinsic { Name: not ("load.unknown" or "load.compound" or "load.compound_part") }))
        {
            stored.Clear();
            return;
        }

        if (statement is SemanticStatement.StoreIntrinsic other)
        {
            var writtenLocals = other.Arguments
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Select(local => local.Id)
                .ToHashSet();
            if (writtenLocals.Any(stored.ContainsKey))
            {
                foreach (var id in writtenLocals)
                {
                    stored.Remove(id);
                }
            }
            else
            {
                stored.Clear();
                return;
            }

            // 其它内存写可能改写槽值本身依赖的内存读（Field / ArrayElement / Dereference / load.*）。
            foreach (var key in stored.Keys.ToArray())
            {
                if (ReadsMemory(stored[key].Value))
                {
                    stored.Remove(key);
                }
            }

            return;
        }

        // 赋值会改写基址局部、槽值所依赖的局部/形参/结构体字段，或任意内存（Field / ArrayElement / Dereference / ManagedByRef）。
        var writesMemory = SemanticExpressionWalk.Roots(statement).Any(EvaluationEffects.WritesMemory)
            || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local and not SemanticExpression.Parameter }
            || statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } }
            || statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef } };
        var writtenLocal = statement is SemanticStatement.Assign { Target: SemanticExpression.Local written } ? (int?)written.Id : null;
        var writtenParam = statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter writtenP } ? (int?)writtenP.Index : null;
        HashSet<int>? mutatedLocals = null;
        HashSet<int>? mutatedParams = null;
        if (writtenLocal is { } wl)
        {
            stored.Remove(wl);
            (mutatedLocals ??= []).Add(wl);
        }

        if (writtenParam is { } wp)
        {
            (mutatedParams ??= []).Add(wp);
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field targetField })
        {
            var rootExpr = targetField.Receiver;
            while (rootExpr is SemanticExpression.Field { Receiver: { } inner })
            {
                rootExpr = inner;
            }

            if (rootExpr is SemanticExpression.Local rootLocal)
            {
                (mutatedLocals ??= []).Add(rootLocal.Id);
            }
            else if (rootExpr is SemanticExpression.Parameter rootParam)
            {
                (mutatedParams ??= []).Add(rootParam.Index);
            }
        }

        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLocal })
            {
                stored.Remove(addrLocal.Id);
                (mutatedLocals ??= []).Add(addrLocal.Id);
            }
            else if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Parameter addrParam })
            {
                (mutatedParams ??= []).Add(addrParam.Index);
            }
        }

        if (!writesMemory && mutatedLocals is null && mutatedParams is null)
        {
            return;
        }

        foreach (var key in stored.Keys.ToArray())
        {
            var value = stored[key].Value;
            if (writesMemory && ReadsMemory(value))
            {
                stored.Remove(key);
                continue;
            }

            foreach (var node in SemanticExpressionWalk.All(value))
            {
                if (node is SemanticExpression.Local l && mutatedLocals is not null && mutatedLocals.Contains(l.Id)
                    || node is SemanticExpression.Parameter p && mutatedParams is not null && mutatedParams.Contains(p.Index))
                {
                    stored.Remove(key);
                    break;
                }
            }
        }

        static bool ReadsMemory(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(node =>
                node is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference
                    or SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] }
                    or SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                    or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef });
    }

    private static int? Bytes(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: > 0 and var bits } => bits / 8,
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer { Width: > 0 and var bits } when bits % 8 == 0 => bits / 8,
        TypeConstraint.Enum { Underlying: var underlying } => Bytes(underlying),
        TypeConstraint.ManagedReference => 8,
        _ => null
    };
}
