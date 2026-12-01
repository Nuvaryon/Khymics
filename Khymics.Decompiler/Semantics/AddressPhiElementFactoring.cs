using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record AddressPhiElementFactoringResult(SemanticMethod Method, int Factored);

/// <summary>
/// clang 把 <c>(c ? a : b)[j].x = v</c> 这一类写合成「各条来路各算一次元素字段的地址、汇合后写一次」：来路里 <c>p = &amp;a[j].x</c> /
/// <c>p = &amp;b[j].x</c>（各条来路的算法可以不同：这条用强度削减的字节游标，那条用 <c>base + j·12</c>），汇合后 <c>store(v, p)</c>。
/// p 的几次赋值各不相同、哪个字段也对不上，这次写只能留成一条访存（sa VehicleDamage.DamageApplication 三个分量各一个这样的 p）。
///
/// 每次赋值经元素寻址（<see cref="ArrayAddressing.TrySlot"/>，认字节游标）解成（数组ᵢ，下标，字段位移）：下标结构相同、字段位移与元素类型相同、
/// p 只被当作访存基址用时，p 就是 <c>&amp;Q[下标].字段</c>，Q 是各条来路上的那个数组。每次赋值前插 <c>Q = 数组ᵢ</c>，赋值改成同一棵规范地址
/// <c>Q + (下标 × 元素体积 + 32 + 字段位移)</c>——Q 是新局部，这只是换个写法；p 的各次赋值从此是同一棵纯表达式，
/// 下游的写折叠按「寄存器稳定」决定能不能把它代入写的那一处、落成 <c>Q[j].x = v</c>。数组都相同时不另立 Q。
/// </summary>
public static class AddressPhiElementFactoring
{
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHI_ELEMENT") == "1";

    public static AddressPhiElementFactoringResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new AddressPhiElementFactoringResult(method, 0);
        }

        var assigns = new Dictionary<int, List<(int Block, int Index, SemanticStatement.Assign Assign)>>();
        var occurrences = new Dictionary<int, int>();
        var baseUses = new Dictionary<int, int>();
        var maxLocal = 0;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (!assigns.TryGetValue(target.Id, out var list))
                    {
                        assigns[target.Id] = list = [];
                    }

                    list.Add((block.Id, index, assign));
                }

                foreach (var local in SemanticExpressionWalk.Roots(statement).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    maxLocal = Math.Max(maxLocal, local.Id);
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local written } && ReferenceEquals(written, local))
                    {
                        continue;
                    }

                    occurrences[local.Id] = occurrences.GetValueOrDefault(local.Id) + 1;
                }

                if (MemoryBase(statement) is SemanticExpression.Local used)
                {
                    baseUses[used.Id] = baseUses.GetValueOrDefault(used.Id) + 1;
                }
            }
        }

        var definitions = SemanticDefinitions.Collect(method);
        var uncovered = DefinitionCoverage.Uncovered(method);
        var byRef = SemanticDefinitions.ByRefArguments(method);
        var addressOrLambda = new HashSet<int>(uncovered);
        addressOrLambda.UnionWith(byRef);
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLoc })
            {
                addressOrLambda.Add(addrLoc.Id);
            }
            else if (node is SemanticExpression.Lambda lambda && !lambda.Body.IsDefaultOrEmpty)
            {
                foreach (var loc in lambda.Body.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    addressOrLambda.Add(loc.Id);
                }
            }
        }

        var blockLocalAssignIndices = new Dictionary<int, Dictionary<int, List<int>>>();
        foreach (var block in method.Blocks)
        {
            var perLocal = new Dictionary<int, List<int>>();
            for (var stmtIdx = 0; stmtIdx < block.Statements.Length; stmtIdx++)
            {
                if (block.Statements[stmtIdx] is SemanticStatement.Assign { Target: SemanticExpression.Local assignedLocal })
                {
                    if (!perLocal.TryGetValue(assignedLocal.Id, out var indices))
                    {
                        perLocal[assignedLocal.Id] = indices = [];
                    }

                    indices.Add(stmtIdx);
                }
            }

            blockLocalAssignIndices[block.Id] = perLocal;
        }
        var cursors = ArrayAddressing.CollectByteCursors(method);
        var context = method.Method.DeclaringType;
        var inserts = new Dictionary<SemanticStatement, List<SemanticStatement>>(ReferenceEqualityComparer.Instance);
        // 同一处汇合的几个分量（x、y、z 各一个地址局部）在各条来路上取的是同一个数组：共用一个 Q，且每块仅在最早站点前赋一次 Q。
        var shared = new Dictionary<string, SemanticExpression.Local>();
        var sharedInserts = new Dictionary<(int LocalId, int BlockId), (int Index, SemanticStatement Target, SemanticExpression.Local Chosen, SemanticExpression Array)>();
        var replaced = new Dictionary<SemanticStatement, SemanticStatement>(ReferenceEqualityComparer.Instance);
        var factored = 0;
        foreach (var (id, sites) in assigns)
        {
            if (sites.Count < 2
                || definitions.ContainsKey(id)
                || addressOrLambda.Contains(id)
                || baseUses.GetValueOrDefault(id) == 0
                || baseUses[id] != occurrences.GetValueOrDefault(id))
            {
                continue;
            }

            var slots = new List<(SemanticExpression Array, SemanticExpression Index, long Field, TypeConstraint Element)>();
            foreach (var (_, _, assign) in sites)
            {
                if (!ArrayAddressing.TrySlot(assign.Value, 0, definitions, lookup, context, out var array, out var slotIndex, out var fieldOffset, out var element, cursors))
                {
                    if (Trace)
                    {
                        Console.Error.WriteLine($"[phi-element] {method.Method.Name} #{id}: 解不出 {SemanticDump.Expression(assign.Value)}");
                    }

                    slots.Clear();
                    break;
                }

                slots.Add((array, slotIndex, fieldOffset, element));
            }

            if (Trace && slots.Count > 0)
            {
                foreach (var slot in slots)
                {
                    Console.Error.WriteLine($"[phi-element] {method.Method.Name} #{id}: {SemanticDump.Expression(slot.Array)}[{SemanticDump.Expression(slot.Index)}] +{slot.Field} {slot.Element}");
                }
            }

            if (slots.Count != sites.Count
                || slots.Skip(1).Any(slot => !SemanticDefinitions.StructurallyEqual(slot.Index, slots[0].Index)
                    || slot.Field != slots[0].Field
                    || !TypeConstraintShape.Same(slot.Element, slots[0].Element))
                || SemanticExpressionWalk.All(slots[0].Index).Any(item => item is SemanticExpression.Local { Id: var used } && used == id)
                || ElementSize(slots[0].Element, lookup, context) is not { } size)
            {
                continue;
            }

            SemanticExpression basis;
            if (slots.Skip(1).All(slot => SemanticDefinitions.StructurallyEqual(slot.Array, slots[0].Array)))
            {
                basis = slots[0].Array;
            }
            else
            {
                TypeConstraint arrayType;
                if (ManagedArrayType.IsArray(slots[0].Array.Type))
                {
                    arrayType = slots[0].Array.Type;
                }
                else if (ManagedArrayType.TryCreate(slots[0].Element, out var created))
                {
                    arrayType = new TypeConstraint.ManagedReference(created, slots[0].Array.Evidence);
                }
                else
                {
                    continue;
                }

                // 若每个来路块仅出现一次、数组表达式不读内存、且其依赖的局部在对应来路块内不会在首站点后被重写，可跨分量共享同一个 Q，且每块只在最早站点前赋一次 Q。
                var canShare = sites.Select(s => s.Block).Distinct().Count() == sites.Count;
                for (var position = 0; canShare && position < sites.Count; position++)
                {
                    var perLocal = blockLocalAssignIndices[sites[position].Block];
                    var siteIndex = sites[position].Index;
                    if (SemanticExpressionWalk.All(slots[position].Array).Any(node =>
                            node is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference
                                or SemanticExpression.Call or SemanticExpression.NewObject
                                or SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] }
                                or SemanticExpression.Local { Type: TypeConstraint.ManagedByRef }
                                or SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef })
                        || SemanticExpressionWalk.All(slots[position].Array)
                            .OfType<SemanticExpression.Local>()
                            .Any(l => perLocal.TryGetValue(l.Id, out var indices) && (indices.Count > 1 || indices[0] > siteIndex)))
                    {
                        canShare = false;
                        break;
                    }
                }

                var key = canShare
                    ? string.Join(";", sites
                        .Select((site, position) => (site.Block, Array: SemanticDump.Expression(slots[position].Array)))
                        .Distinct()
                        .OrderBy(entry => entry.Block)
                        .ThenBy(entry => entry.Array, StringComparer.Ordinal)
                        .Select(entry => $"{entry.Block}:{entry.Array}"))
                    : $"unique:{id}";
                if (!shared.TryGetValue(key, out var chosen))
                {
                    shared[key] = chosen = new SemanticExpression.Local(++maxLocal, "array", arrayType, slots[0].Array.Evidence);
                }

                basis = chosen;
                for (var site = 0; site < sites.Count; site++)
                {
                    var (siteBlock, siteIndex, at) = sites[site];
                    if (canShare)
                    {
                        var insertKey = (chosen.Id, siteBlock);
                        if (!sharedInserts.TryGetValue(insertKey, out var existing) || siteIndex < existing.Index)
                        {
                            sharedInserts[insertKey] = (siteIndex, at, chosen, slots[site].Array);
                        }
                    }
                    else
                    {
                        if (!inserts.TryGetValue(at, out var before))
                        {
                            inserts[at] = before = [];
                        }

                        before.Add(new SemanticStatement.Assign(chosen, slots[site].Array, at.Evidence));
                    }
                }
            }

            // 写成与降层同形的 `(Q + 下标 × 体积) + (32 + 字段位移)`：元素寻址按「元素起点 + 元素内位移」拆。
            var evidence = sites[0].Assign.Evidence;
            var integer = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
            var scaled = new SemanticExpression.Binary("*", slots[0].Index, new SemanticExpression.Constant(size, integer, evidence), integer, evidence);
            var within = new SemanticExpression.Constant(ManagedArrayType.VectorOffset + slots[0].Field, integer, evidence);
            foreach (var (_, _, assign) in sites)
            {
                replaced[assign] = assign with
                {
                    Value = new SemanticExpression.Binary(
                        "+",
                        new SemanticExpression.Binary("+", basis, scaled, assign.Value.Type, assign.Value.Evidence),
                        within,
                        assign.Value.Type,
                        assign.Value.Evidence)
                };
            }

            factored++;
        }

        if (factored == 0)
        {
            return new AddressPhiElementFactoringResult(method, 0);
        }

        foreach (var (_, target, chosen, arrayExpr) in sharedInserts.Values)
        {
            if (!inserts.TryGetValue(target, out var before))
            {
                inserts[target] = before = [];
            }

            before.Add(new SemanticStatement.Assign(chosen, arrayExpr, target.Evidence));
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (!block.Statements.Any(statement => replaced.ContainsKey(statement)))
            {
                continue;
            }

            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            foreach (var statement in block.Statements)
            {
                if (inserts.TryGetValue(statement, out var before))
                {
                    statements.AddRange(before);
                }

                statements.Add(replaced.GetValueOrDefault(statement, statement));
            }

            rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
        }

        return new AddressPhiElementFactoringResult(SemanticReachability.KeepReachable(method, rewritten), factored);
    }

    /// <summary>访存语句的基址位：<c>store.unknown(v, 基址[, 位移])</c>、<c>store.compound(v…, 基址[, 位移])</c>、<c>x = load.*(基址[, 位移])</c>。</summary>
    private static SemanticExpression? MemoryBase(SemanticStatement statement)
    {
        if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: { Length: >= 2 } arguments })
        {
            var addressCount = arguments.Length >= 3 && SemanticConstants.TryInt64(arguments[^1], out _) ? 2 : 1;
            return arguments[^addressCount];
        }

        return statement is SemanticStatement.Assign
        {
            Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var basis, ..] }
        }
            ? basis
            : null;
    }

    private static long? ElementSize(TypeConstraint element, IInstanceFieldLookup lookup, TypeKey context) =>
        element switch
        {
            TypeConstraint.ManagedValue { Type: var type } => lookup.UnboxedInstanceSize(type, context),
            TypeConstraint.ManagedReference { Type: { } type } when lookup.IsValueType(type, context) == true => lookup.UnboxedInstanceSize(type, context),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.Float { Width: var width } => width / 8,
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: >= 8 and var width } => width / 8,
            TypeConstraint.Enum { Underlying.Width: > 0 and var width } => Math.Max(1, width / 8),
            _ => null
        };
}
