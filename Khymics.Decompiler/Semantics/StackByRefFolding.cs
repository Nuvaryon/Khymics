using System.Collections.Immutable;
using System.Diagnostics;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record StackByRefFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把「栈上值类型槽 + 按地址传递」收成 C# 局部 / <c>out</c> 实参。
///
/// AAPCS64 下大于 16 字节的结构体、以及 metadata 里的 byref，都是一枚指针。il2cpp 的
/// 写法是：在 <c>sp-N</c> 清零、把这个地址传给 <c>Physics.Raycast(..., out hit)</c>、
/// 再按字段拷回。源码里没有那次指针往返。
///
/// 判据只靠签名与地址形状：形参是 <see cref="TypeConstraint.ManagedByRef"/>，或是
/// 非 System 值类型而实参看起来仍是裸地址。不钉类型名、也不钉某个脚本。
/// </summary>
public static class StackByRefFolding
{
    private static readonly bool TraceDefUse = Environment.GetEnvironmentVariable("IL2CPP_TRACE_DEFUSE") == "1";

    /// <summary>
    /// 槽换成新局部时，槽上的每一次读写都必须一起换掉。槽的写入若已被前面的趟提升成对另一个变量的赋值
    /// （帧变量恢复），这里只换得到使用、换不到定义——新局部被读却从未被赋值，随后的死局部消除会把真正的
    /// 定义当成没人读删掉（async 恢复路径的 awaiter 就是这样丢的）。所以改写之后核对定义-使用：
    /// 哪个槽的新局部「被读却无定义」，就把那个槽排除后重做；归不到具体槽的破坏，整趟作废。
    /// </summary>
    public static StackByRefFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        method = FieldAddressArguments(method, lookup, out var fieldArguments);
        var settled = ApplySlots(method, lookup);
        return fieldArguments == 0 ? settled : settled with { Folded = settled.Folded + fieldArguments };
    }

    private static StackByRefFoldingResult ApplySlots(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        var before = SemanticDefUse.UndefinedReads(method);
        var whollyDefined = SemanticDefUse.WhollyDefined(method);
        var excluded = new HashSet<AddressKey>();
        var reinitializations = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        for (var attempt = 0; attempt < 6; attempt++)
        {
            var result = ApplyOnce(method, lookup, excluded, reinitializations, out var slotLocals, out var stale, out var observed);
            if (result.Folded == 0)
            {
                return result;
            }

            // 槽此前用过、这次写又被当成「初值」丢掉：它是这格的又一段生命期，写成对槽局部的赋值重做（见 ObservedDroppedWrites）。
            if (observed.Count > 0)
            {
                reinitializations.UnionWith(observed);
                continue;
            }

            // 槽上有一次写没收到槽局部上、又到得了槽局部的读：那一处读的是这次写，不是槽局部（见 StaleSlots）。排除这些槽重做。
            if (stale.Count > 0)
            {
                if (TraceDefUse)
                {
                    Console.Error.WriteLine($"[byref-stale] {method.Method} attempt={attempt} slots={stale.Count}");
                }

                excluded.UnionWith(stale);
                continue;
            }

            // 只追究两类：这一趟新铸的槽位局部，和原本有整值定义、改写后却丢了定义的局部。原本只靠「可能定义」
            // （比如交给 call.unknown 的地址）沾上定义的局部，在那条内建被折掉后变成未定义，不是这一趟弄丢了值。
            var introduced = SemanticDefUse.UndefinedReads(result.Method);
            introduced.ExceptWith(before);
            introduced.IntersectWith(slotLocals.Values.Concat(whollyDefined));
            if (introduced.Count == 0)
            {
                return result;
            }

            var broken = slotLocals
                .Where(pair => introduced.Contains(pair.Value))
                .Select(pair => pair.Key)
                .ToArray();
            if (TraceDefUse)
            {
                Console.Error.WriteLine(
                    $"[byref-defuse] {method.Method} attempt={attempt} introduced=[{string.Join(",", introduced.Order())}] "
                    + $"excludedSlots={broken.Length}");
            }

            if (broken.Length == 0)
            {
                break;
            }

            excluded.UnionWith(broken);
        }

        return new StackByRefFoldingResult(method, 0);
    }

    /// <summary>
    /// 按引用交出去的是值类型局部里某个字段的地址（<c>ptr.add(result, 48)</c>，result 是帧变量恢复出来的 SplinePoint）：
    /// 实参就是那个字段 <c>out result.tangent</c>，不是一块新的栈槽。铸成新局部的话，之前对 result 的整颗赋值（<c>result = a</c>）
    /// 写不到它，出调用之前读到的是 default（g3 SplinePoint.Lerp 的 <c>tangent2 = position + (position - tangent)</c> 曾读成
    /// <c>(default(Vector3)).x</c>，错码）。位移按 metadata 的值类型布局逐层找类型正好是形参类型的字段；找不到的照旧当槽。
    /// </summary>
    private static SemanticMethod FieldAddressArguments(SemanticMethod method, IInstanceFieldLookup? lookup, out int folded)
    {
        folded = 0;
        if (lookup is null)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var count = 0;
        var rewritten = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
            {
                return expression;
            }

            var arguments = call.Arguments;
            for (var index = 0; index < arguments.Length && index < call.ParameterTypes.Length; index++)
            {
                if (call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Type: { } wanted }
                    && FrameAddresses.TryFlatten(arguments[index], definitions, null, chaseLoads: false, out var root, out var offset)
                    && FieldAddressTarget(root, offset, wanted, lookup, method.Method.DeclaringType) is { } field)
                {
                    arguments = arguments.SetItem(index, field);
                    count++;
                }
            }

            return arguments == call.Arguments ? expression : call with { Arguments = arguments };
        });
        folded = count;
        return count == 0 ? method : rewritten;
    }

    private static SemanticExpression? FieldAddressTarget(
        SemanticExpression root,
        long offset,
        TypeKey wanted,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (root is not (SemanticExpression.Local or SemanticExpression.Parameter))
        {
            return null;
        }

        switch (root.Type)
        {
            case TypeConstraint.ManagedValue { Type: var holder }
                when !(offset == 0 && TypeKey.SameDefinition(holder, wanted)):
                return FieldAt(root, holder, offset, wanted, lookup, context, 0);

            case TypeConstraint.ManagedByRef { Type: { } holder }
                when !(offset == 0 && TypeKey.SameDefinition(holder, wanted))
                    && lookup.IsValueType(holder, context) == true:
            {
                var valueRoot = root is SemanticExpression.Parameter parameter
                    ? parameter with { Type = new TypeConstraint.ManagedValue(holder, parameter.Evidence) }
                    : root;
                return FieldAt(valueRoot, holder, offset, wanted, lookup, context, 0);
            }

            case TypeConstraint.ManagedReference { Type: { } holder }
                when offset >= InstanceOffsetFields.ObjectHeader:
                return ClassFieldAt(root, holder, offset, wanted, lookup, context);

            default:
                return null;
        }
    }

    private static SemanticExpression? ClassFieldAt(
        SemanticExpression owner,
        TypeKey type,
        long offset,
        TypeKey wanted,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        foreach (var field in lookup.InstanceFieldsAt(type, offset, context))
        {
            if (FieldMatchesWanted(field.Type, wanted))
            {
                return new SemanticExpression.Field(field.Key, owner, false, field.Type, owner.Evidence);
            }
        }

        if (lookup.FindInstanceField(type, offset, context) is { } exact)
        {
            if (FieldMatchesWanted(exact.Type, wanted))
            {
                return new SemanticExpression.Field(exact.Key, owner, false, exact.Type, owner.Evidence);
            }

            if (exact.Type is TypeConstraint.ManagedValue { Type: var inner })
            {
                var read = new SemanticExpression.Field(exact.Key, owner, false, exact.Type, owner.Evidence);
                return FieldAt(read, inner, 0, wanted, lookup, context, 1);
            }
        }

        if (lookup.FindEnclosingValueField(type, offset, out var fieldStart, context) is
            {
                Type: TypeConstraint.ManagedValue { Type: var enclosing }
            } enclosingField)
        {
            var read = new SemanticExpression.Field(enclosingField.Key, owner, false, enclosingField.Type, owner.Evidence);
            return FieldAt(read, enclosing, offset - fieldStart, wanted, lookup, context, 1);
        }

        return null;
    }

    private static SemanticExpression? FieldAt(SemanticExpression owner, TypeKey type, long offset, TypeKey wanted, IInstanceFieldLookup lookup, TypeKey context, int depth)
    {
        if (depth > 4 || lookup.ValueTypeInstanceFields(type, context) is not { } fields)
        {
            return null;
        }

        foreach (var field in fields)
        {
            if (offset < field.Offset)
            {
                continue;
            }

            if (offset == field.Offset && FieldMatchesWanted(field.Type, wanted))
            {
                return new SemanticExpression.Field(field.Key, owner, false, field.Type, owner.Evidence);
            }

            if (field.Type is TypeConstraint.ManagedValue { Type: var fieldType }
                && lookup.UnboxedInstanceSize(fieldType, context) is int size
                && offset < field.Offset + size)
            {
                var read = new SemanticExpression.Field(field.Key, owner, false, field.Type, owner.Evidence);
                if (FieldAt(read, fieldType, offset - field.Offset, wanted, lookup, context, depth + 1) is { } nested)
                {
                    return nested;
                }
            }
        }

        return null;
    }

    private static bool FieldMatchesWanted(TypeConstraint fieldType, TypeKey wanted) =>
        fieldType switch
        {
            TypeConstraint.ManagedValue { Type: var value } => TypeKey.SameDefinition(value, wanted),
            TypeConstraint.ManagedReference { Type: { } reference } => TypeKey.SameDefinition(reference, wanted),
            TypeConstraint.Enum { Type: var enumType } => TypeKey.SameDefinition(enumType, wanted),
            TypeConstraint.Integer { Width: 1 } => wanted.Namespace == "System" && wanted.Name == "Boolean",
            TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => wanted.Namespace == "System" && wanted.Name == "SByte",
            TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned } => wanted.Namespace == "System" && wanted.Name == "Byte",
            TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => wanted.Namespace == "System" && wanted.Name == "Int16",
            TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned } => wanted.Namespace == "System" && wanted.Name is "UInt16" or "Char",
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } => wanted.Namespace == "System" && wanted.Name == "Int32",
            TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned } => wanted.Namespace == "System" && wanted.Name == "UInt32",
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed } => wanted.Namespace == "System" && wanted.Name is "Int64" or "IntPtr",
            TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned } => wanted.Namespace == "System" && wanted.Name is "UInt64" or "UIntPtr",
            TypeConstraint.Float { Width: 32 } => wanted.Namespace == "System" && wanted.Name == "Single",
            TypeConstraint.Float { Width: 64 } => wanted.Namespace == "System" && wanted.Name == "Double",
            _ => false
        };

    private static StackByRefFoldingResult ApplyOnce(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IReadOnlySet<AddressKey> excluded,
        IReadOnlySet<SemanticStatement> reinitializations,
        out Dictionary<AddressKey, int> slotLocals,
        out HashSet<AddressKey> stale,
        out HashSet<SemanticStatement> observed)
    {
        slotLocals = [];
        stale = [];
        observed = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        var clock = Stopwatch.StartNew();
        var definitions = SemanticDefinitions.Collect(method);
        TraceByRef("defs", clock, method.Blocks.Count);
        var slots = StoredTypes(method, definitions, lookup, DiscoverSlots(method, definitions, lookup)
            .Where(slot => !excluded.Contains(slot.Start))
            .ToList());
        TraceByRef("discover", clock, slots.Count);
        // 没有栈槽时绝不能再 Rewrite：虚调用折完后表达式已经很大，
        // Field/Binary 的 with 会整树复制。就地 memcpy 仍要扫一遍 store。
        if (slots.Count == 0)
        {
            // 没有槽就没有 byref 改写。就地 memcpy 只在已认出的槽上有意义；
            // 晚趟再扫一遍 store 会顺着已内联的实参走进整棵调用树。
            TraceByRef("empty", clock, 0);
            return new StackByRefFoldingResult(method, 0);
        }

        var bound = BindReplacements(method, slots, definitions, lookup);
        foreach (var (start, replacement) in bound)
        {
            if (replacement is SemanticExpression.Local local)
            {
                slotLocals[start] = local.Id;
            }
        }

        var replacements = new SlotTable(
            bound,
            lookup,
            method.Method.DeclaringType);
        TraceByRef("bind", clock, replacements.Count);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        var droppedWrites = new List<(int Block, int Local, bool EarlierInBlock, SemanticStatement Store)>();
        var droppedSlots = new Dictionary<SemanticStatement, (AddressKey Key, long Relative)>(ReferenceEqualityComparer.Instance);
        var unfolded = new List<(int Block, int Index, AddressKey Slot, int Local)>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            var copied = new HashSet<(AddressKey Dest, AddressKey Src)>();
            var blockDefs = new Dictionary<int, SemanticExpression>();
            var cleared = ClearedParameters(block, replacements, definitions, lookup, method.Method.DeclaringType);
            var position = -1;
            foreach (var statement in block.Statements)
            {
                position++;
                if (cleared.Emitted.TryGetValue(position, out var whole))
                {
                    folded++;
                    changed = true;
                    statements.Add(whole);
                    RememberAssign(statement, blockDefs);
                    continue;
                }

                if (cleared.Dropped.Contains(position))
                {
                    folded++;
                    changed = true;
                    RememberAssign(statement, blockDefs);
                    continue;
                }

                if (TryFoldStore(
                    statement,
                    replacements,
                    definitions,
                    blockDefs,
                    copied,
                    lookup,
                    method.Method.DeclaringType,
                    out var stored,
                    out var dropped))
                {
                    folded++;
                    changed = true;
                    if (!dropped)
                    {
                        statements.Add(stored);
                    }
                    else if (reinitializations.Contains(statement)
                        && statement is SemanticStatement.StoreIntrinsic reinitialized
                        && TryStoreAddress(reinitialized, definitions, blockDefs, out var reinitializedAddress, out var reinitializedValue)
                        && TrySlot(reinitializedAddress, replacements, out _, out var reinitializedSlot, out var reinitializedAt)
                        && reinitializedAt == 0)
                    {
                        statements.Add(new SemanticStatement.Assign(reinitializedSlot, reinitializedValue, reinitialized.Evidence));
                    }
                    else if (statement is SemanticStatement.StoreIntrinsic store
                        && TryStoreAddress(store, definitions, blockDefs, out var droppedAddress, out var droppedValue)
                        && !IsInPlaceCopy(droppedAddress, droppedValue, definitions, blockDefs)
                        && TrySlot(droppedAddress, replacements, out var droppedKey, out var droppedSlot, out var droppedAt)
                        && droppedSlot is SemanticExpression.Local { Id: var slotLocal })
                    {
                        droppedWrites.Add((block.Id, slotLocal, statements.Any(earlier => Mentions(earlier, slotLocal)), statement));
                        droppedSlots[statement] = (droppedKey, droppedAt);
                    }

                    RememberAssign(statement, blockDefs);
                    continue;
                }

                if (slots.Count > 0
                    && IsWriteBarrierToSlot(statement, replacements, definitions))
                {
                    folded++;
                    changed = true;
                    RememberAssign(statement, blockDefs);
                    continue;
                }

                if (slots.Count == 0)
                {
                    statements.Add(statement);
                    RememberAssign(statement, blockDefs);
                    continue;
                }

                var next = Rewrite(statement, replacements, definitions, ref folded);
                changed |= !ReferenceEquals(next, statement);
                // 落在槽上、却没收到槽局部上的写（写的不是槽里那种值）原样留在帧上：记下来，改写完看它到不到得了槽局部的读。
                if (next is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" } raw
                    && TryStoreAddress(raw, definitions, blockDefs, out var rawAddress, out _)
                    && TrySlot(rawAddress, replacements, out var rawSlot, out var rawReplacement, out _)
                    && rawReplacement is SemanticExpression.Local { Id: var rawLocal })
                {
                    unfolded.Add((block.Id, statements.Count, rawSlot, rawLocal));
                }

                statements.Add(next);
                RememberAssign(statement, blockDefs);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        TraceByRef("rewrite", clock, folded);
        if (folded > 0 && unfolded.Count > 0)
        {
            stale = StaleSlots(method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)).ToList(), unfolded);
        }

        // 丢掉一次写（清零、整数）的前提是这格此刻还是初值：C# 局部本来就是 default。槽此前被访问过（同块在前，或从碰过它的块经控制流到得了）时，
        // 这格可能已经装着别的值——同一格帧先后借给两颗临时量，或者循环里重新初始化——丢掉它，后面读到的就成了先前那颗值。
        // game_10 UniTask WhenAnyPromise`6 续体：fp-32 先是 invoker 实参数组的一格（写结果缓冲的指针），后来装按引用交给元组构造的 int 0，
        // 那次写被当清零丢掉，`(0, result, …)` 成了 `(result, result, …)`（静默错码）。这样的槽和没收上去的写一样处理：排除后重做，留给按网拆帧格的趟。
        if (folded > 0 && droppedWrites.Count > 0)
        {
            foreach (var (local, store) in ObservedDroppedWrites(method, rewritten, droppedWrites))
            {
                if (!droppedSlots.TryGetValue(store, out var dropped))
                {
                    continue;
                }

                // 从槽起点写的一颗值：这一格换了主人，写成对槽局部的赋值。写在槽中间的（只盖住一段）说不清是哪颗值的哪一段，槽作废。
                if (store is SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments.Length: <= 3 } && dropped.Relative == 0)
                {
                    observed.Add(store);
                }
                else
                {
                    stale.Add(dropped.Key);
                }

                if (TraceDroppedWrites)
                {
                    Console.Error.WriteLine($"[byref-zero] {method.Method}	t{local}	不是初值，槽作废	{SemanticDump.Statement(store)}");
                }
            }
        }

        return folded == 0
            ? new StackByRefFoldingResult(method, 0)
            : new StackByRefFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// 槽的地址换成槽局部的前提是：这格帧上的每一次写都成了对槽局部的赋值。有一次写没收上去（写的不是槽里那种值，原样留在帧上），
    /// 它之后、槽局部被整颗另赋之前读槽局部的地方，二进制里读到的是这次写——同一段栈先后借给两颗值（编译器按生存期合并栈槽），
    /// 槽局部只是其中一颗。UniTask WeakDictionary.ToList：<c>[sp+224]</c> 先放 32 字节的 <c>entry.Value</c> 按地址交给
    /// <c>new KeyValuePair(key, value)</c>，后面两路又放 40 字节的 KeyValuePair 交给 <c>set_Item</c> / <c>Add</c>；槽按后一种定型，
    /// 前一次写留在帧上（随后当成没人读的写删掉），构造的实参成了那颗 KeyValuePair 局部自己（静默错码）。
    /// 这样的写到不了任何读（中间槽局部先被整颗另赋：那一格换了主人）时不碍事，照旧。
    /// </summary>
    private static HashSet<AddressKey> StaleSlots(
        List<SemanticBlock> blocks,
        List<(int Block, int Index, AddressKey Slot, int Local)> unfolded)
    {
        var stale = new HashSet<AddressKey>();
        var byId = blocks.ToDictionary(block => block.Id);
        foreach (var (at, index, slot, local) in unfolded)
        {
            if (stale.Contains(slot) || !byId.TryGetValue(at, out var start))
            {
                continue;
            }

            var seen = new HashSet<int>();
            var pending = new Stack<(SemanticBlock Block, int From)>();
            pending.Push((start, index + 1));
            while (pending.TryPop(out var item))
            {
                var killed = false;
                for (var position = item.From; position < item.Block.Statements.Length && !killed; position++)
                {
                    var statement = item.Block.Statements[position];
                    var assigned = statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var target } } && target == local;
                    var read = assigned
                        ? SemanticExpressionWalk.All(((SemanticStatement.Assign)statement).Value).Any(expression => expression is SemanticExpression.Local { Id: var id } && id == local)
                        : Mentions(statement, local);
                    if (read)
                    {
                        stale.Add(slot);
                        pending.Clear();
                        killed = true;
                    }
                    else if (assigned)
                    {
                        killed = true;
                    }
                }

                if (killed)
                {
                    continue;
                }

                // 跳转表的目标不写在语句里：有间接分支的块按到得了每一块算。
                var successors = item.Block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)
                    ? byId.Keys
                    : SemanticReachability.StatementSuccessors(item.Block)
                        .Concat(item.Block.ExceptionSuccessors.IsDefault ? [] : item.Block.ExceptionSuccessors);
                foreach (var successor in successors)
                {
                    if (seen.Add(successor) && byId.TryGetValue(successor, out var next))
                    {
                        pending.Push((next, 0));
                    }
                }
            }
        }

        return stale;
    }

    /// <summary>
    /// IL2CPP_TRACE_BYREFZERO=1：槽上被丢掉的写（清零、整数、就地拷贝）之前有没有别的访问到得了它。丢写的前提是「这格此刻还是初值」；
    /// 同一块里前面、或者别的块经控制流（含回边）到得了这里的访问碰过这格时，丢掉的就可能是一次真的重新初始化
    /// （循环里的 <c>s = default</c>、同一格帧先后借给两颗临时量）。只报告，不改行为。
    /// </summary>
    private static readonly bool TraceDroppedWrites = Environment.GetEnvironmentVariable("IL2CPP_TRACE_BYREFZERO") == "1";

    private static bool Mentions(SemanticStatement statement, int local) =>
        SemanticExpressionWalk.All(statement).Any(expression => expression is SemanticExpression.Local { Id: var id } && id == local);

    /// <summary>被丢掉的写里，之前有对同一槽的访问到得了它的那些（槽局部、原来那句写）。</summary>
    private static IEnumerable<(int Local, SemanticStatement Store)> ObservedDroppedWrites(
        SemanticMethod method,
        Dictionary<int, SemanticBlock> rewritten,
        List<(int Block, int Local, bool EarlierInBlock, SemanticStatement Store)> droppedWrites)
    {
        var blocks = method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)).ToList();
        var successors = blocks.ToDictionary(
            block => block.Id,
            block => block.Statements.Any(statement => statement is SemanticStatement.IndirectBranch)
                ? blocks.Select(other => other.Id).ToArray()
                : SemanticReachability.StatementSuccessors(block).Concat(block.ExceptionSuccessors.IsDefault ? [] : block.ExceptionSuccessors).ToArray());
        var reachedFrom = new Dictionary<int, HashSet<int>>();
        HashSet<int> Reach(int local)
        {
            if (reachedFrom.TryGetValue(local, out var known))
            {
                return known;
            }

            // 从碰过这格的块出发、至少走一条边到得了的块。
            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            foreach (var source in blocks.Where(block => block.Statements.Any(statement => Mentions(statement, local))))
            {
                foreach (var next in successors[source.Id])
                {
                    pending.Push(next);
                }
            }

            while (pending.TryPop(out var id))
            {
                if (seen.Add(id) && successors.TryGetValue(id, out var next))
                {
                    foreach (var target in next)
                    {
                        pending.Push(target);
                    }
                }
            }

            return reachedFrom[local] = seen;
        }

        foreach (var (at, local, earlierInBlock, store) in droppedWrites)
        {
            if (earlierInBlock || Reach(local).Contains(at))
            {
                yield return (local, store);
            }
        }
    }

    private readonly record struct AddressKey(AddressKind Kind, int Id, long Offset);

    /// <summary>
    /// 槽起点 → 替换成的局部，外加每个槽的体积（metadata 量得出时）。
    /// 按地址找槽只能落在 <c>[起点, 起点 + 体积)</c> 之内：sret 结果槽后面紧挨着的
    /// 临时拷贝不是「结果 + 24」，而是另一个槽。
    /// </summary>
    private sealed class SlotTable(
        Dictionary<AddressKey, SemanticExpression> replacements,
        IInstanceFieldLookup? lookup,
        TypeKey context) : IReadOnlyDictionary<AddressKey, SemanticExpression>
    {
        private readonly Dictionary<AddressKey, int> _sizes = replacements
            .Select(entry => (entry.Key, Size: SizeOf(entry.Value.Type, lookup, context)))
            .Where(entry => entry.Size is not null)
            .ToDictionary(entry => entry.Key, entry => entry.Size!.Value);

        public bool Covers(AddressKey start, long offset) =>
            !_sizes.TryGetValue(start, out var size) || offset - start.Offset < size;

        public int? SizeAt(AddressKey start) => _sizes.TryGetValue(start, out var size) ? size : null;

        public SemanticExpression this[AddressKey key] => replacements[key];

        public IEnumerable<AddressKey> Keys => replacements.Keys;

        public IEnumerable<SemanticExpression> Values => replacements.Values;

        public int Count => replacements.Count;

        public bool ContainsKey(AddressKey key) => replacements.ContainsKey(key);

        public bool TryGetValue(AddressKey key, out SemanticExpression value) =>
            replacements.TryGetValue(key, out value!);

        public IEnumerator<KeyValuePair<AddressKey, SemanticExpression>> GetEnumerator() =>
            replacements.GetEnumerator();

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() =>
            replacements.GetEnumerator();

        private static int? SizeOf(TypeConstraint type, IInstanceFieldLookup? lookup, TypeKey context) =>
            type is TypeConstraint.ManagedValue { Type: { } key } && lookup is not null
                ? lookup.UnboxedInstanceSize(key, context)
                : null;
    }

    private enum AddressKind
    {
        Local,
        Parameter
    }

    private sealed record SlotSite(AddressKey Start, TypeKey Type, ByRefDirection Direction);

    /// <summary>
    /// 槽的类型取自被调方的形参或接收者；当该类型仍是开着的类型形参（完全共享的被调方按指针收它的 <c>T</c>），
    /// 或是未带类型实参的泛型定义（例如 <c>UniTask`1.Awaiter::get_IsCompleted</c> 先登记了开放定义 <c>UniTask`1.Awaiter</c>，
    /// 而槽上真正写入的是带实参的 <c>UniTask`1.Awaiter&lt;ValueTuple&lt;IUIScreen&lt;T&gt;, bool&gt;&gt;</c>）时，
    /// 按槽起点写入的同定义构造值类型把槽精确化——否则后续字段展开会落到开放定义布局（导致 <c>result.Item2@16</c> 被错解成 <c>token@16</c>）。
    /// </summary>
    private static List<SlotSite> StoredTypes(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        List<SlotSite> slots)
    {
        if (!slots.Exists(slot => IsOpen(slot) || CanRefineFromStore(slot)))
        {
            return slots;
        }

        var none = new Dictionary<int, SemanticExpression>();
        var openStored = new Dictionary<AddressKey, List<TypeKey>>();
        var constructedStored = new Dictionary<AddressKey, List<TypeKey>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                && TryStoreAddress(store, definitions, none, out var address, out var value))
            {
                var slot = slots.Find(item => item.Start == address);
                if (slot is null)
                {
                    continue;
                }

                if (IsOpen(slot) && store.Name == "store.unknown")
                {
                    if (!openStored.TryGetValue(address, out var types))
                    {
                        openStored[address] = types = [];
                    }

                    // 写进来的不是一颗定了型的值（清零、标量、还开着的 T）：记一个空键，这格就不按写进去的值定型。
                    types.Add(value.Type is TypeConstraint.ManagedValue { Type: var written } && !IsOpenKey(written) ? written : default);
                }
                else if (CanRefineFromStore(slot)
                    && value.Type is TypeConstraint.ManagedValue { Type: var written }
                    && IsMoreSpecificSlotType(written, slot.Type))
                {
                    if (!constructedStored.TryGetValue(address, out var refined))
                    {
                        constructedStored[address] = refined = [];
                    }

                    refined.Add(written);
                }
            }
        }

        return [.. slots.Select(slot =>
        {
            if (IsOpen(slot)
                && openStored.TryGetValue(slot.Start, out var types)
                && types.TrueForAll(type => type.Equals(types[0]))
                && !string.IsNullOrEmpty(types[0].Name))
            {
                return slot with { Type = types[0] };
            }

            if (CanRefineFromStore(slot)
                && constructedStored.TryGetValue(slot.Start, out var refined)
                && refined.Count > 0)
            {
                var best = refined[0];
                for (var i = 1; i < refined.Count; i++)
                {
                    if (IsMoreSpecificSlotType(refined[i], best))
                    {
                        best = refined[i];
                    }
                }

                return slot with { Type = best };
            }

            return slot;
        })];

        bool IsOpen(SlotSite slot) => slot.Start.Kind == AddressKind.Local && IsOpenKey(slot.Type);

        bool CanRefineFromStore(SlotSite slot) =>
            slot.Start.Kind == AddressKind.Local
            && !IsOpenKey(slot.Type)
            && !IsPrimitiveSystemType(slot.Type);

        bool IsOpenKey(TypeKey key) => FactDbSemanticAdapters.IsBareTypeParameter(key) && lookup?.IsValueType(key, method.Method.DeclaringType) is null;
    }

    private static void AddOrUpgradeSlot(Dictionary<AddressKey, SlotSite> found, SlotSite candidate)
    {
        if (!found.TryGetValue(candidate.Start, out var existing))
        {
            found[candidate.Start] = candidate;
        }
        else if (IsMoreSpecificSlotType(candidate.Type, existing.Type))
        {
            found[candidate.Start] = existing with { Type = candidate.Type };
        }
    }

    /// <summary>
    /// 同一栈槽在不同调用点 / 写入处出现多种类型标注时，优先采用更精确的类型：
    /// 1. 裸类型形参（<c>T</c>）升级为具体或构造类型；
    /// 2. 未构造泛型定义（<c>UniTask`1.Awaiter</c>）升级为同一定义的构造实例（<c>UniTask`1.Awaiter&lt;ValueTuple&lt;...&gt;&gt;</c>）；
    /// 3. 同定义的两个构造实例之间，优先采用未把实参擦除成 <c>System.Object</c> 的那一份（例如 <c>IUIScreen&lt;T&gt;</c> 优于 <c>object</c>）。
    /// </summary>
    private static bool IsMoreSpecificSlotType(TypeKey candidate, TypeKey existing)
    {
        if (string.IsNullOrEmpty(candidate.Name) || candidate.Equals(existing))
        {
            return false;
        }

        if (FactDbSemanticAdapters.IsBareTypeParameter(existing) && !FactDbSemanticAdapters.IsBareTypeParameter(candidate))
        {
            return true;
        }

        var candNorm = PrintedGenericTypeKeys.Normalize(candidate);
        var existNorm = PrintedGenericTypeKeys.Normalize(existing);
        if (!SameSlotGenericDefinition(candNorm, existNorm))
        {
            return false;
        }

        if (candNorm.IsConstructed && !existNorm.IsConstructed)
        {
            return true;
        }

        if (candNorm.IsConstructed && existNorm.IsConstructed)
        {
            return ErasedObjectCount(candNorm) < ErasedObjectCount(existNorm);
        }

        return false;
    }

    private static bool SameSlotGenericDefinition(TypeKey a, TypeKey b)
    {
        if (TypeKey.SameDefinition(a, b))
        {
            return true;
        }

        // 处理 script.json 嵌套写法 `UniTask.Awaiter<...>` 与 metadata 定义 `UniTask`1.Awaiter` 的对齐。
        var aName = StripOuterArities(a.Definition.Name);
        var bName = StripOuterArities(b.Definition.Name);
        return string.Equals(a.Namespace, b.Namespace, StringComparison.Ordinal)
            && string.Equals(aName, bName, StringComparison.Ordinal);

        static string StripOuterArities(string name)
        {
            var parts = name.Split('.');
            for (var i = 0; i < parts.Length; i++)
            {
                parts[i] = PrintedGenericTypeKeys.StripArity(parts[i]);
            }

            return string.Join('.', parts);
        }
    }

    private static int ErasedObjectCount(TypeKey key, int depth = 0)
    {
        if (depth > 8)
        {
            return 0;
        }

        if (!key.IsConstructed)
        {
            return string.Equals(key.Name, "Object", StringComparison.Ordinal)
                && (string.IsNullOrEmpty(key.Namespace) || string.Equals(key.Namespace, "System", StringComparison.Ordinal))
                    ? 1
                    : 0;
        }

        var count = 0;
        foreach (var arg in key.Arguments)
        {
            count += ErasedObjectCount(arg, depth + 1);
        }

        return count;
    }

    private static List<SlotSite> DiscoverSlots(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup = null)
    {
        var found = new Dictionary<AddressKey, SlotSite>();
        foreach (var parameter in method.Parameters)
        {
            if (parameter.Type is TypeConstraint.ManagedByRef
                {
                    Type: { } byRefType
                } byRef && !IsExcludedSystemType(byRefType))
            {
                found[new AddressKey(AddressKind.Parameter, parameter.Index, 0)] =
                    new SlotSite(
                        new AddressKey(AddressKind.Parameter, parameter.Index, 0),
                        byRefType,
                        byRef.Direction);
            }
            else if (parameter.Type is TypeConstraint.ManagedValue
                {
                    Type: { } type
                } && !IsExcludedSystemType(type))
            {
                found[new AddressKey(AddressKind.Parameter, parameter.Index, 0)] =
                    new SlotSite(
                        new AddressKey(AddressKind.Parameter, parameter.Index, 0),
                        type,
                        ByRefDirection.Out);
            }
        }

        var hostTypeParameters = PrintedGenericTypeKeys.TypeParametersInScope(method.Method);
        ForEachCall(method, call =>
        {
            if (!call.ParameterTypes.IsDefaultOrEmpty)
            {
                // 形参还开着（被调方自己的 `ref T`）、调用带着 usage 说的实例：这一格的类型就是实例上的那个形参
                // （`AwaitUnsafeOnCompleted<UniTask<bool>.Awaiter, …>(ref awaiter, …)`）。签名定型那一趟还没轮到，这里先按实例问一次，
                // 这格一上来就按它的类型、体积铸成一颗局部——晚了的话帧变量恢复先按写进去的值给它另定一颗（`UniTask<bool>`），一格两个变量。
                var declared = call.ParameterTypes;
                // 实例有两处记法：usage 的 MethodSpec（UsageInstance），或者方法键上已经带着的方法类型实参（RGCTX 里取的 MethodInfo：
                // `builder.Start<<M>d__N<T>>(ref stateMachine)`）。
                if ((call.UsageInstance ?? (call.Method is { IsConstructed: true } ? call.Method : null)) is { } instance
                    && lookup is IMethodReturnTypeLookup signatures
                    && declared.Any(parameter => OpenParameter(parameter) is not null)
                    && (signatures.MethodParameterTypes(instance) ?? signatures.MethodParameterTypesInScope(instance)) is { } closed
                    && closed.Length == declared.Length)
                {
                    // 开着的形参不只有 `ref T` 一种写法：完全共享的被调方按指针收它的 T，规范签名里那一格是对 T 的引用。实例说那一格是个具体类型时
                    // 照实例的来（`new ValueTuple<T[], int>(array, count)` 的第二格是一颗 int 临时量：标量不是这里的槽，留给后面按到达的写取值；
                    // 具体的结构体就按它铸）——T1 是被调方的形参名，在宿主里没有意义，照它铸的局部量不出体积、声明也写不出来
                    // （UniTask ArrayUtil.Materialize：元组的第二格成了从没赋过值的 `T1 t1`）。实例上仍是类型形参的那几格照旧。
                    declared = declared.Any(parameter => parameter is TypeConstraint.ManagedByRef { Type: { } open } && FactDbSemanticAdapters.IsBareTypeParameter(open))
                        ? closed
                        : [.. declared.Select((parameter, index) =>
                            OpenParameter(parameter) is not null && OpenParameter(closed[index]) is null && closed[index] is not (TypeConstraint.Unknown or TypeConstraint.Conflict)
                                ? closed[index]
                                : parameter)];
                }

                CollectParameterSlots(call.Arguments, declared, definitions, hostTypeParameters, found);
            }

            // AAPCS64 / il2cpp：值类型实例方法的 this 就是槽地址本身
            // （`add x0, sp, #off`），类方法会先 `ldr` 出对象指针。任意游戏的
            // foreach 枚举器、栈上 RaycastHit.GetXxx、自定义 struct 方法都是
            // 这个形状，不看类型名。
            if (TryInstanceThisSlot(call, definitions, out var thisAddress, out var thisType))
            {
                AddOrUpgradeSlot(found, new SlotSite(thisAddress, thisType, ByRefDirection.Ref));
            }

            // List<T>.Add / AddWithResize：T 是宽值类型时实参是栈槽地址（或对槽
            // 的 load.compound）。源码是 `list.Add(new T { ... })`，字段写在槽上。
            if (TryListValueTypeAddSlot(call, definitions, out var addAddress, out var addType))
            {
                AddOrUpgradeSlot(found, new SlotSite(addAddress, addType, ByRefDirection.Ref));
            }

            // List<T>.get_Item：T 大于 16 字节时走 sret，结果写在调用方栈槽。
            // 源码是 `T c = list[i]`，随后的 load(slot, off) 才是字段。
            if (TryListGetItemSlot(call, definitions, out var itemAddress, out var itemType))
            {
                AddOrUpgradeSlot(found, new SlotSite(itemAddress, itemType, ByRefDirection.Out));
            }
        });

        // 构造函数 `new T(in/ref/out ...)` 与普通调用遵循相同的 byref 传参协议（仅限 ManagedByRef，避免误捕值类型构造实参）。
        ForEachNewObject(method, created =>
        {
            if (!created.ParameterTypes.IsDefaultOrEmpty)
            {
                CollectParameterSlots(created.Arguments, created.ParameterTypes, definitions, hostTypeParameters, found, byRefOnly: true);
            }
        });

        return [.. found.Values];
    }

    private static void CollectParameterSlots(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> declared,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool hostTypeParameters,
        Dictionary<AddressKey, SlotSite> found,
        bool byRefOnly = false)
    {
        var count = Math.Min(arguments.Length, declared.Length);
        for (var index = 0; index < count; index++)
        {
            if (byRefOnly && declared[index] is not TypeConstraint.ManagedByRef)
            {
                continue;
            }

            if (!TrySlotType(
                    declared[index],
                    arguments[index],
                    definitions,
                    out var type,
                    out var direction)
                || !hostTypeParameters && FactDbSemanticAdapters.IsBareTypeParameter(type)
                || IsInstanceObjectFieldAddress(arguments[index], definitions)
                || !TryCanonicalAddress(arguments[index], definitions, null, out var address)
                || address is { Kind: AddressKind.Parameter, Offset: not 0 }
                || IsDynamicStackSlot(address, definitions))
            {
                continue;
            }

            AddOrUpgradeSlot(found, new SlotSite(address, type, direction));
        }
    }

    private static void ForEachNewObject(SemanticMethod method, Action<SemanticExpression.NewObject> visit)
    {
        var pending = new Stack<SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            PushRoots(statement, pending);
            while (pending.TryPop(out var expression))
            {
                if (expression is SemanticExpression.NewObject created)
                {
                    visit(created);
                }

                PushChildren(expression, pending);
            }
        }
    }

    private static void ForEachCall(SemanticMethod method, Action<SemanticExpression.Call> visit)
    {
        var pending = new Stack<SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            PushRoots(statement, pending);
            while (pending.TryPop(out var expression))
            {
                if (expression is SemanticExpression.Call call)
                {
                    visit(call);
                }

                PushChildren(expression, pending);
            }
        }
    }

    private static void PushRoots(SemanticStatement statement, Stack<SemanticExpression> pending)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                pending.Push(assign.Target);
                pending.Push(assign.Value);
                break;
            case SemanticStatement.Expression expression:
                pending.Push(expression.Value);
                break;
            case SemanticStatement.Return { Value: { } value }:
                pending.Push(value);
                break;
            case SemanticStatement.Throw thrown:
                pending.Push(thrown.Value);
                break;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    pending.Push(argument);
                }

                break;
            case SemanticStatement.ConditionalBranch branch:
                pending.Push(branch.Condition);
                break;
            case SemanticStatement.IndirectBranch indirect:
                pending.Push(indirect.Target);
                break;
        }
    }

    private static void PushChildren(SemanticExpression expression, Stack<SemanticExpression> pending)
    {
        switch (expression)
        {
            case SemanticExpression.Field { Receiver: { } fieldReceiver }:
            {
                pending.Push(fieldReceiver);
                break;
            }
            case SemanticExpression.Binary binary:
                pending.Push(binary.Left);
                pending.Push(binary.Right);
                break;
            case SemanticExpression.Unary unary:
                pending.Push(unary.Operand);
                break;
            case SemanticExpression.Call call:
            {
                if (call.Receiver is { } callReceiver)
                {
                    pending.Push(callReceiver);
                }

                if (call.StructureReturn is { } structureReturn)
                {
                    pending.Push(structureReturn);
                }

                foreach (var argument in call.Arguments)
                {
                    pending.Push(argument);
                }

                break;
            }
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    pending.Push(argument);
                }

                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    pending.Push(argument);
                }

                break;
            case SemanticExpression.NewArray allocated:
                foreach (var operand in allocated.Operands)
                {
                    pending.Push(operand);
                }

                break;
            case SemanticExpression.Lambda lambda:
                foreach (var body in lambda.BodyStatements)
                {
                    PushRoots(body, pending);
                }

                break;
            case SemanticExpression.Await awaitExpression:
                pending.Push(awaitExpression.Expression);
                break;
            case SemanticExpression.ArrayElement element:
                pending.Push(element.Array);
                pending.Push(element.Index);
                if (element.Second is { } trailing)
                {
                    pending.Push(trailing);
                }

                break;
        }
    }

    private static void TraceByRef(string name, Stopwatch clock, int extra)
    {
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_PHASES") != "1")
        {
            return;
        }

        Console.Error.WriteLine(
            $"[semantic byref.{name}] {clock.ElapsedMilliseconds}ms extra={extra}");
        Console.Error.Flush();
        clock.Restart();
    }

    private static bool TryInstanceThisSlot(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out AddressKey address,
        out TypeKey type)
    {
        address = default;
        type = default;
        if (call.Receiver is not { } receiver
            || call.Method is not { DeclaringType: { Name.Length: > 0 } declaring }
            || IsPrimitiveSystemType(declaring)
            || IsInterfaceDispatchName(declaring)
            || !IsValueTypeThisAddress(receiver, definitions)
            // `&display.hit` 上调 RaycastHit.get_point：那是堆对象里的字段，字段地址折叠会收成 display.hit，不是栈槽。
            || IsInstanceObjectFieldAddress(receiver, definitions)
            || !TryCanonicalAddress(receiver, definitions, null, out address)
            || IsDynamicStackSlot(address, definitions))
        {
            return false;
        }

        type = SharedGenericUseFolding.ConcreteWitness(declaring) ?? declaring;
        return type.Name.Length > 0;
    }

    /// <summary>
    /// il2cpp 对大于寄存器的 T 是 <c>memcpy(_items[i], &amp;slot, sizeof(T))</c>
    /// 或 <c>AddWithResize(&amp;slot)</c>。折成 <c>Add</c> 之后实参仍是帧上的槽。
    /// 只认已经收成的 <c>Add</c>，避免抢在菱形折叠前面把 <c>AddWithResize</c>
    /// 的栈地址收成局部。也不把 <c>List&lt;Material&gt;.Add(mat)</c> 当成槽。
    /// </summary>
    private static bool TryListValueTypeAddSlot(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out AddressKey address,
        out TypeKey type)
    {
        address = default;
        type = default;
        if (call.DisplayName is not "Add"
            || call.Arguments.Length < 1
            || !TryListElementType(call, out type)
            || IsPrimitiveSystemType(type)
            || call.Arguments[0].Type is TypeConstraint.ManagedReference)
        {
            return false;
        }

        // 不要走 TryCanonicalAddress 的 Deref：帧分配会变成 live-in - N，
        // 槽就被绑到整帧指针上。绑分配出来的那个局部，装箱头由字段折叠 -16。
        if (!TryFrameAllocatedArgument(call.Arguments[0], definitions, out var id))
        {
            return false;
        }

        address = new AddressKey(AddressKind.Local, id, 0);
        return !IsDynamicStackSlot(address, definitions);
    }

    /// <summary>
    /// 完全共享体里按运行期大小 <c>alloca</c> 开出的动态栈块（<c>sp' = sp - ((size + 15) &amp; ~15)</c>）归 <see cref="FullySharedValueFolding"/> 统一处理；
    /// 提前收成局部会把下游 <c>alloca</c> 链折断成「局部 - 大小」，导致整个共享值模型放弃。
    /// </summary>
    private static bool IsDynamicStackSlot(
        AddressKey address,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        address.Kind == AddressKind.Local
        && definitions.TryGetValue(address.Id, out var definition)
        && FullySharedValueFolding.IsDynamicStackAllocation(definition, definitions);

    /// <summary>
    /// 大于 16 字节的 T，<c>get_Item</c> 走 sret：x8 是调用方栈上的结果槽。
    /// 绑定那个位移，不要抹成整帧 0，否则和同帧别的槽叠在一起。
    /// 不能凭「方法里只有一块帧槽」去猜——同一帧上还有 Clear / 溢出副本。
    /// </summary>
    private static bool TryListGetItemSlot(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out AddressKey address,
        out TypeKey type)
    {
        address = default;
        type = default;
        if (call.DisplayName is not "get_Item"
            || call.StructureReturn is not { } slot
            || !TryListElementType(call, out type)
            || IsPrimitiveSystemType(type)
            || call.Type is TypeConstraint.ManagedReference
            || !TryCanonicalAddress(slot, definitions, null, out address)
            || address.Kind != AddressKind.Local)
        {
            return false;
        }

        // 按运行期类型大小 alloca 出来的块（完全共享体里 sizeof 随 T 变的 Change<T>、UniTask<T>）归完全共享的值模型：
        // 在这里收成局部，alloca 链上它后面几块的地址就成了「局部 - 大小」，值模型认不出链（Mirror SyncList.OnSerializeDelta）。
        return definitions.TryGetValue(address.Id, out var definition)
            && !FullySharedValueFolding.IsDynamicStackAllocation(definition, definitions)
            && (FramePointerAddressFolding.IsLostStackAllocation(definition)
                || FramePointerAddressFolding.IsFrameAddress(definition)
                || definition is SemanticExpression.Binary
                {
                    Operator: "+" or "add" or "-" or "sub"
                });
    }

    private static bool TryFrameAllocatedArgument(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int id)
    {
        id = 0;
        var current = expression;
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                if (!definitions.TryGetValue(local.Id, out var definition))
                {
                    return false;
                }

                if (FramePointerAddressFolding.IsLostStackAllocation(definition))
                {
                    id = local.Id;
                    return true;
                }

                if (definition is SemanticExpression.Local inner)
                {
                    current = inner;
                    continue;
                }

                if (definition is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.compound" or "load.unknown" or "ptr.add" or "arm64.add"
                    } loaded)
                {
                    current = loaded;
                    continue;
                }

                if (definition is SemanticExpression.Binary
                    {
                        Operator: "+" or "add" or "-" or "sub"
                    } copied
                    && (SemanticConstants.TryInt64(copied.Left, out _)
                        || SemanticConstants.TryInt64(copied.Right, out _))
                    && !FramePointerAddressFolding.IsLostStackAllocation(copied))
                {
                    current = copied;
                    continue;
                }

                return false;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                && (SemanticConstants.TryInt64(binary.Right, out _)
                    || SemanticConstants.TryInt64(binary.Left, out _)))
            {
                current = SemanticConstants.TryInt64(binary.Right, out _)
                    ? binary.Left
                    : binary.Right;
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.compound" or "load.unknown" or "ptr.add" or "arm64.add",
                    Arguments.Length: >= 1
                } load)
            {
                current = load.Arguments[0];
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool TryListElementType(SemanticExpression.Call call, out TypeKey element)
    {
        element = default;
        if (call.Method is { DeclaringType: { } declaring }
            && IsGenericList(declaring)
            && declaring.Arguments.Length == 1)
        {
            element = declaring.Arguments[0];
            return element.Name.Length > 0;
        }

        if (call.Receiver is { } receiver
            && TypeKeyOf(receiver.Type) is { } receiverType
            && IsGenericList(receiverType)
            && receiverType.Arguments.Length == 1)
        {
            element = receiverType.Arguments[0];
            return element.Name.Length > 0;
        }

        return false;
    }

    private static bool IsGenericList(TypeKey type) =>
        string.Equals(type.Namespace, "System.Collections.Generic", StringComparison.Ordinal)
        && type.Name.StartsWith("List`", StringComparison.Ordinal);

    private static TypeKey? TypeKeyOf(TypeConstraint constraint) =>
        constraint switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: { } key } => key,
            _ => null
        };

    /// <summary>形参的类型是被调方自己的类型形参（按引用、按值、或规范签名里对它的引用）时给出那个形参名。</summary>
    private static TypeKey? OpenParameter(TypeConstraint parameter) =>
        (parameter is TypeConstraint.ManagedByRef { Type: { } referent } ? referent : TypeKeyOf(parameter)) is { } key
        && FactDbSemanticAdapters.IsBareTypeParameter(key)
            ? key
            : null;

    /// <summary>
    /// 值类型 this：接收者是栈槽或 <c>sp+off</c>。类方法 this 在 IR 里是
    /// 对象指针（未定型整数局部、或 <c>load.*(obj)</c>），不能收成槽——
    /// 虚调用折完后几乎每个实例调用都长这样，2020–6000 都是。
    /// </summary>
    private static bool IsValueTypeThisAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IsStackOrFrameAddress(expression, definitions);

    private static bool IsPrimitiveSystemType(TypeKey type) =>
        string.Equals(type.Namespace, "System", StringComparison.Ordinal)
        && type.Name is "Boolean" or "Byte" or "SByte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double"
            or "Char" or "IntPtr" or "UIntPtr" or "Void" or "Object" or "String"
            or "ValueType" or "Enum" or "TypedReference";

    private static bool IsInterfaceDispatchName(TypeKey type) =>
        type.Name is "IEnumerator" or "IEnumerator`1" or "IDisposable"
            or "IEnumerable" or "IEnumerable`1";

    private static bool TrySlotType(
        TypeConstraint declared,
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out TypeKey type,
        out ByRefDirection direction)
    {
        type = default;
        direction = ByRefDirection.Ref;
        // 已经收成值的局部/形参不是地址。后一趟再看见 `out Hit` 形参配上 Hit 实参，
        // 会把那个值又当成新槽，多出一份 default 和半截拷贝。
        if (argument.Type is TypeConstraint.ManagedValue)
        {
            return false;
        }

        // 引用类型的 ref / out（`out List<T> items`）：帧变量恢复已经把栈槽换成了那个引用变量本身，实参就是它，不是槽地址；
        // 当成值类型槽会另铸一颗 `val List` 局部。未定型的 ManagedReference（如 `load.compound` 读回的 `ReadOnlySpan<T>`
        // 首字段指针）或经 `load.unknown` / `load.compound` / `load.compound_part` 读出的指针只要不是栈/帧地址同样不是栈槽，
        // 不能为 `ref`/`out` 另铸一颗未定义的局部（否则会截断内联本地函数里从参数结构体读出的 `out` 槽地址）。
        if (declared is TypeConstraint.ManagedByRef
            && (argument.Type is TypeConstraint.ManagedReference { Type: not null }
                || argument.Type is TypeConstraint.ManagedReference && !IsStackOrFrameAddress(argument, definitions)
                || SemanticDefinitions.Deref(argument, definitions) is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part"
                }))
        {
            return false;
        }

        // 帧变量恢复已把 `ref minX` 的槽换成了那个变量本身（float / 窄整数 / bool 局部）：AAPCS64 的地址是 64 位，
        // 更窄的标量装不下地址，不是槽。当成槽会另铸一个局部，只换到读、换不到前面的初始化（`minX = float.PositiveInfinity`）。
        if (argument.Type is TypeConstraint.Float or TypeConstraint.Integer { Width: > 0 and < 64 })
        {
            return false;
        }

        if (declared is TypeConstraint.ManagedByRef { Type: { } byRefType } byRef)
        {
            type = byRefType;
            direction = byRef.Direction;
            return true;
        }

        // metadata 没标 byref 时，大结构体仍按指针传。实参必须是帧/栈地址，
        // 不能只凭「整数/未知」——虚调用折完后普通对象实参也是未定型整数。
        if (declared is TypeConstraint.ManagedValue { Type: { } valueType }
            && !IsExcludedSystemType(valueType)
            && IsStackOrFrameAddress(argument, definitions))
        {
            type = valueType;
            return true;
        }

        // script 的 C++ 签名把 `out Hit` 写成 `Hit_o*`，会落成 ManagedReference。
        // 只在实参是栈槽地址时才收，免得把普通对象指针当成结构体槽。
        if (declared is TypeConstraint.ManagedReference { Type: { } referenceType }
            && !IsExcludedSystemType(referenceType)
            && IsStackAddress(argument, definitions))
        {
            type = referenceType;
            direction = ByRefDirection.Out;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 只排除 <c>System</c> 下的标量基元与核心引用根类（<c>Int32</c>/<c>Object</c>/<c>String</c> 等），
    /// 允许 <c>Decimal</c>、<c>Guid</c>、<c>DateTime</c>、<c>TimeSpan</c>、<c>ValueTuple</c>、<c>Span</c>、<c>Nullable</c> 等标准结构体正常按栈槽折叠。
    /// </summary>
    private static bool IsExcludedSystemType(TypeKey type) =>
        type.Namespace == "System"
        && type.Name is "Void" or "Object" or "String" or "ValueType" or "Enum"
            or "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16"
            or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double"
            or "IntPtr" or "UIntPtr" or "Array" or "Delegate" or "MulticastDelegate"
            or "Exception" or "Type" or "RuntimeTypeHandle" or "RuntimeFieldHandle" or "RuntimeMethodHandle";

    /// <summary>
    /// 类方法的 <c>this+field</c> 是实例字段地址（<c>out this.pressLocalPos</c>），
    /// 不是栈上的值类型槽。AAPCS64 的 out 结构体才走 <c>sp+off</c>。
    /// 若把对象位移收成新局部，后面的字段写回就丢了。
    /// </summary>
    private static bool IsInstanceObjectFieldAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        var offset = 0L;
        for (var depth = 0; depth < 6; depth++)
        {
            current = SemanticDefinitions.Deref(current, definitions);
            if (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                && TryConstant(binary.Right, out var extra))
            {
                offset += binary.Operator is "-" or "sub" ? -extra : extra;
                current = binary.Left;
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "add" } swapped
                && TryConstant(swapped.Left, out extra))
            {
                offset += extra;
                current = swapped.Right;
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add" or "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback",
                    Arguments.Length: >= 2
                } add)
            {
                if (TryConstant(add.Arguments[1], out extra))
                {
                    offset += extra;
                    current = add.Arguments[0];
                    continue;
                }

                if (TryConstant(add.Arguments[0], out extra))
                {
                    offset += extra;
                    current = add.Arguments[1];
                    continue;
                }
            }

            break;
        }

        if (offset < InstanceOffsetFields.ObjectHeader)
        {
            return false;
        }

        current = SemanticDefinitions.Deref(current, definitions);
        if (current is SemanticExpression.Parameter { Type: TypeConstraint.ManagedReference }
            || current.Type is TypeConstraint.ManagedReference)
        {
            return true;
        }

        // 分配出来的对象（显示类、状态机）：局部本身常还定成寄存器宽整数，定义已是 new T()。
        // `&display.hit` 传给 out 形参是堆对象的字段地址，不是栈槽。
        return current is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var definition)
            && (definition is SemanticExpression.NewObject
                || definition is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ObjectNew }
                || definition.Type is TypeConstraint.ManagedReference);
    }

    private static bool IsStackAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
            && (TryConstant(binary.Left, out _) || TryConstant(binary.Right, out _)))
        {
            // 丢失的栈分配 `0 - frameSize`（序言 `sp = Default - N` 常量折成 `0 - N`）。
            if (binary.Operator is "-" or "sub"
                && TryConstant(binary.Left, out var zero) && zero == 0
                && TryConstant(binary.Right, out var frameSize) && frameSize > 0)
            {
                return true;
            }

            // 基址需要具备栈/帧指针证据（或是未定义的 live-in 栈基址局部），不能放行已被定义成非帧值的任意整数/指针局部。
            var basis = TryConstant(binary.Right, out _) ? binary.Left : binary.Right;
            return IsStackPointerBasis(basis, definitions);
        }

        return false;
    }

    private static bool IsStackPointerBasis(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth = 0)
    {
        if (depth > 6)
        {
            return false;
        }

        if (FramePointerAddressFolding.IsFrameAddress(expression)
            || FramePointerAddressFolding.IsLostStackAllocation(expression)
            || expression is SemanticExpression.RuntimeIntrinsic { Name: "Default" })
        {
            return true;
        }

        if (expression is SemanticExpression.Unknown { Reason: var reason }
            && (reason.Contains("sp", StringComparison.OrdinalIgnoreCase)
                || reason.Contains("fp", StringComparison.OrdinalIgnoreCase)
                || reason.Contains("x29", StringComparison.OrdinalIgnoreCase)))
        {
            return true;
        }

        if (expression is SemanticExpression.Local local)
        {
            if (local.PreferredName is "sp" or "wsp" or "fp" or "x29"
                || Analyst.AddressForm.Of(local, definitions).Terms.ContainsKey(Analyst.AddressForm.FrameAtom))
            {
                return true;
            }

            if (definitions.TryGetValue(local.Id, out var def))
            {
                return def is SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } bin
                    && (TryConstant(bin.Right, out _) && IsStackPointerBasis(bin.Left, definitions, depth + 1)
                        || bin.Operator is "+" or "add" && TryConstant(bin.Left, out _) && IsStackPointerBasis(bin.Right, definitions, depth + 1)
                        || bin.Operator is "-" or "sub" && TryConstant(bin.Left, out var z) && z == 0 && TryConstant(bin.Right, out var n) && n > 0)
                    || IsStackPointerBasis(def, definitions, depth + 1);
            }

            // 无定义（live-in）的整数/指针/未知局部（如剥离序言后的栈指针基址）。
            return local.Type is TypeConstraint.Integer or TypeConstraint.NativePointer or TypeConstraint.Unknown;
        }

        return false;
    }

    private static bool IsStackOrFrameAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (IsStackAddress(expression, definitions)
            || FramePointerAddressFolding.IsLostStackAllocation(expression)
            || FramePointerAddressFolding.IsFrameAddress(expression))
        {
            return true;
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        return !ReferenceEquals(current, expression)
            && (IsStackAddress(current, definitions)
                || FramePointerAddressFolding.IsLostStackAllocation(current)
                || FramePointerAddressFolding.IsFrameAddress(current));
    }

    private static Dictionary<AddressKey, SemanticExpression> BindReplacements(
        SemanticMethod method,
        IReadOnlyList<SlotSite> slots,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup)
    {
        var nextLocal = NextLocalId(method);
        var map = new Dictionary<AddressKey, SemanticExpression>();
        foreach (var slot in slots)
        {
            var evidence = method.Parameters.FirstOrDefault()?.Evidence
                ?? (method.Blocks.Count > 0 && method.Blocks[0].Statements.Length > 0
                    ? method.Blocks[0].Statements[0].Evidence
                    : EvidenceSetEmpty(method));
            // 指向引用类型的 byref（闭合签名 `TryGetValue(key, out object value)`、`ref Vector4[] knot`）：槽里放的是一枚引用，
            // 变量（新局部或形参的值视图）就是那个引用。铸成 `val Object` 会按值类型量体积（槽起点的 8 字节读成了"前一段"），
            // 再被当成两个寄存器的聚合去取 lane；形参的值视图以前不问就一律当值：`ref Vector4[] knot` 成了 `val Vector4[]`，
            // 认数组基址的层全都认不出它（Cinemachine SplineHelpers 的元素地址、游标都散成 `Binary<Vector4[]>("+", …)`）。
            // 与降层的 CSharpView 同一条规则：数组、或 metadata 说不是值类型的，是引用。
            var valueType = ManagedArrayType.IsArray(slot.Type)
                || lookup?.IsValueType(slot.Type, method.Method.DeclaringType) == false
                    ? (TypeConstraint)new TypeConstraint.ManagedReference(slot.Type, evidence)
                    : new TypeConstraint.ManagedValue(slot.Type, evidence);
            if (slot.Start.Kind == AddressKind.Parameter
                && slot.Start.Offset == 0
                && method.Parameters.FirstOrDefault(parameter => parameter.Index == slot.Start.Id)
                    is { } parameter)
            {
                map[slot.Start] = parameter with { Type = valueType };
                continue;
            }

            // callee-saved 寄存器拷贝了值类型/byref 形参（如 `struct MoveNext` 中 `x21 = this`）：
            // 若该局部唯一指向某形参，直接绑定回原形参而非捏造未初始化的新局部（杜绝 `move>d__3#8364` 脱离 `this`）。
            if (slot.Start.Kind == AddressKind.Local
                && slot.Start.Offset == 0
                && definitions.TryGetValue(slot.Start.Id, out var localDef)
                && SemanticDefinitions.Deref(localDef, definitions) is SemanticExpression.Parameter aliasedParam
                && method.Parameters.FirstOrDefault(p => p.Index == aliasedParam.Index) is { } aliasedDeclared
                && (aliasedDeclared.Index == -1
                    || aliasedDeclared.Type is TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue))
            {
                map[slot.Start] = aliasedDeclared with { Type = valueType };
                continue;
            }

            map[slot.Start] = new SemanticExpression.Local(
                nextLocal++,
                SuggestName(slot.Type),
                valueType,
                evidence);
        }

        return map;
    }

    private static EvidenceSet EvidenceSetEmpty(SemanticMethod method) =>
        method.ReturnType.Evidence;

    private static string SuggestName(TypeKey type)
    {
        var name = type.Name;
        if (string.IsNullOrEmpty(name))
        {
            return "slot";
        }

        var trimmed = name.TrimStart('<', '_');
        if (trimmed.Length == 0)
        {
            return "slot";
        }

        return char.ToLowerInvariant(trimmed[0]) + trimmed[1..];
    }

    /// <summary>
    /// 含托管引用的值类型在栈槽上写字段之后会跟
    /// <c>Il2CppCodeGenWriteBarrier(slot+16, ref)</c>。源码里没有这句。
    /// </summary>
    private static bool IsWriteBarrierToSlot(
        SemanticStatement statement,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // 只认认出来的写屏障。目标不明的调用拿槽地址当第一个实参不说明它是屏障：对值类型局部的方法调用、
        // 往它的字段里写的运行时帮手（`write_instance_field_data(&sm, field, -1)`）都是这个样子，删了就少一句。
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "il2cpp.write_barrier",
                    Arguments.Length: >= 1 and <= 3
                } intrinsic
            })
        {
            return false;
        }

        return TryCanonicalAddress(intrinsic.Arguments[0], definitions, null, out var address)
            && TrySlot(address, replacements, out _, out _, out _);
    }

    /// <summary>
    /// 值类型形参槽从起点起被一句或连着的几句零写铺满：DigHandler.CanDig 开头的 <c>rayHit = default;</c>（44 字节的 RaycastHit）是
    /// <c>stp q, q</c> 写 [0, 32) 再一句 <c>str q</c> 写 [28, 44)。每一句单看都只盖住一段，连起来就是整颗清零：
    /// 第一句写成对形参的赋值（零值），后面几句照旧丢。写的是调用方的存储，丢了提前返回的路上 out 形参没赋值（CS0177）。
    /// </summary>
    private static (Dictionary<int, SemanticStatement> Emitted, HashSet<int> Dropped) ClearedParameters(
        SemanticBlock block,
        SlotTable replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        var emitted = new Dictionary<int, SemanticStatement>();
        var dropped = new HashSet<int>();
        for (var index = 0; index < block.Statements.Length; index++)
        {
            if (ZeroSpan(block.Statements[index], replacements, definitions, lookup, context) is not { } first
                || first.Slot.Kind != AddressKind.Parameter
                || first.Replacement.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
                || lookup?.IsValueType(valueType, context) != true
                || replacements.SizeAt(first.Slot) is not { } size)
            {
                continue;
            }

            // 连着的几句清零，先后不限（`str wzr, [x, #0x40]; stp q0, q0, [x, #0x20]; stp q0, q0, [x]`，其中单字段清零在降层可能已折成 `x.f = 0f`）：
            // 拼起来盖住整颗就是整颗清零；首句换成 `param = default(T)`，其余语句（含已折出的字段写）一并吃掉。
            var spans = new List<(long Start, long End)> { (first.Start, first.End) };
            var cursor = index + 1;
            while (cursor < block.Statements.Length
                && ZeroSpan(block.Statements[cursor], replacements, definitions, lookup, context) is { } next
                && next.Slot == first.Slot)
            {
                spans.Add((next.Start, next.End));
                cursor++;
            }

            long covered = 0;
            foreach (var (start, end) in spans.OrderBy(span => span.Start))
            {
                if (start > covered)
                {
                    break;
                }

                covered = Math.Max(covered, end);
            }

            if (covered >= size)
            {
                emitted[index] = new SemanticStatement.Assign(
                    first.Replacement,
                    new SemanticExpression.Constant(0L, first.Replacement.Type, block.Statements[index].Evidence),
                    block.Statements[index].Evidence);
                for (var other = index + 1; other < cursor; other++)
                {
                    dropped.Add(other);
                }
            }

            index = cursor - 1;
        }

        return (emitted, dropped);
    }

    private readonly record struct ZeroWrite(AddressKey Slot, SemanticExpression Replacement, long Start, long End);

    /// <summary>一句全是零常量的写落在某个槽里：槽、替换成的值、在槽里的 [起, 止)。支持尚未折叠的 store 内建以及降层已折出的值类型字段清零。</summary>
    private static ZeroWrite? ZeroSpan(
        SemanticStatement statement,
        SlotTable replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false } field,
                Value: SemanticExpression.Constant fieldConstant
            }
            && IsZero(fieldConstant)
            && lookup is not null
            && ZeroFieldWidth(field.Type, lookup, context) is > 0 and var fieldWidth)
        {
            long totalOffset = 0;
            SemanticExpression? current = field;
            for (var depth = 0; depth < 6 && current is SemanticExpression.Field { IsStatic: false, Receiver: { } recv } step; depth++)
            {
                var stepOwner = recv.Type switch
                {
                    TypeConstraint.ManagedValue { Type: var v } when lookup.IsValueType(v, context) is true => (TypeKey?)v,
                    TypeConstraint.ManagedByRef { Type: { } b } when lookup.IsValueType(b, context) is true => b,
                    _ => null
                };
                if (stepOwner is not { } owner
                    || lookup.ValueTypeInstanceFields(owner, context) is not { Length: > 0 } fields)
                {
                    return null;
                }

                long? stepOffset = null;
                foreach (var item in fields)
                {
                    if (FieldKey.SameDefinition(item.Key, step.Key))
                    {
                        stepOffset = item.Offset;
                        break;
                    }
                }

                if (stepOffset is not { } foundOffset)
                {
                    return null;
                }

                totalOffset += foundOffset;
                if (recv is SemanticExpression.Parameter)
                {
                    if (TryCanonicalAddress(recv, definitions, null, out var paramAddr)
                        && TrySlot(paramAddr, replacements, out var paramSlot, out var paramReplacement, out var paramRelative))
                    {
                        return new ZeroWrite(
                            paramSlot,
                            paramReplacement,
                            paramRelative + totalOffset,
                            paramRelative + totalOffset + fieldWidth);
                    }

                    return null;
                }

                if (recv is SemanticExpression.Field { Type: TypeConstraint.ManagedValue })
                {
                    current = recv;
                    continue;
                }

                return null;
            }

            return null;
        }

        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" } store
            || !TryStoreAddress(store, definitions, new Dictionary<int, SemanticExpression>(), out var address, out var value)
            || value is not SemanticExpression.Constant
            || !IsZero(value)
            || StoreLeftover(store) is { } leftover && !(leftover is SemanticExpression.Constant && IsZero(leftover))
            || !TrySlot(address, replacements, out var slot, out var replacement, out var relative))
        {
            return null;
        }

        var width = store.AccessWidth > 0
            ? store.AccessWidth
            : ValueBytes(value.Type) + (StoreLeftover(store) is { } second ? ValueBytes(second.Type) : 0);
        return width > 0 ? new ZeroWrite(slot, replacement, relative, relative + width) : null;
    }

    private static int? ZeroFieldWidth(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) =>
        ScalarBytes(type)
        ?? type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.ManagedValue { Type: var valueType } => lookup.UnboxedInstanceSize(valueType, context),
            _ => null
        };

    /// <summary>标量（整数 / bool / 浮点 / 枚举）的字节宽；不是标量时为空。</summary>
    private static int? ScalarBytes(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: (8 or 16 or 32 or 64) and var bits } => bits / 8,
            TypeConstraint.Float { Width: (32 or 64) and var bits } => bits / 8,
            TypeConstraint.Enum { Underlying.Width: (8 or 16 or 32 or 64) and var bits } => bits / 8,
            _ => null
        };

    private static int ValueBytes(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: >= 8 and var bits } => bits / 8,
            TypeConstraint.Float { Width: var bits } => bits / 8,
            _ => 0
        };

    private static bool TryFoldStore(
        SemanticStatement statement,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> blockDefs,
        HashSet<(AddressKey Dest, AddressKey Src)> copied,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        out SemanticStatement next,
        out bool dropped)
    {
        next = statement;
        dropped = false;
        if (statement is not SemanticStatement.StoreIntrinsic store
            || store.Name is not ("store.compound" or "store.unknown")
            || !TryStoreAddress(store, definitions, blockDefs, out var address, out var value))
        {
            return false;
        }

        if (!TrySlot(address, replacements, out var slot, out var replacement, out var relative))
        {
            if (IsInPlaceCopy(address, value, definitions, blockDefs))
            {
                dropped = true;
                return true;
            }

            return false;
        }

        if (IsInPlaceCopy(address, value, definitions, blockDefs))
        {
            dropped = true;
            return true;
        }

        // 序言把值类型槽清零。C# 局部本身就是 default(T)，写成 `local = 0`
        // 会把整数 0 送进后续 load / Add，foreach 的 Current、自定义 struct
        // 的字段读都会变成常量 0。整槽和字段清零一律丢掉。
        // 形参槽（out / ref 形参，或按引用传进来的大结构体）不是：写的是调用方的存储，是源码里的 `car = null;`
        // （CarTriggerListener：丢了它，提前返回的路上 out 形参没赋值，CS0177）。槽里是引用时这一写就是那个指针，写成
        // 形参 = null；值类型形参的整颗清零由 ClearedParameters 按铺满来认，只盖住一段的照旧丢。
        if (IsZero(value))
        {
            // 槽的值视图已按 metadata 定成引用（数组、类，见 BindReplacements）也是这一类。
            TypeKey? nulled = replacement.Type switch
            {
                // 共享泛型体里 `out T`：这个实例里 T 是引用（值类型实参各有自己的方法体）。按「判不出是不是值类型」丢掉的话，失败那条路的 `viewport = default(T)` 就没了。
                TypeConstraint.ManagedValue { Type: { } valueView }
                    when lookup?.IsValueType(valueView, context) == false || FrameVariableRecovery.IsTypeParameter(valueView) => valueView,
                TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } referenceView } => referenceView,
                _ => null
            };
            if (slot.Kind == AddressKind.Parameter
                && relative == 0
                && value is SemanticExpression.Constant
                && nulled is { } referenced)
            {
                next = new SemanticStatement.Assign(
                    replacement,
                    new SemanticExpression.Constant(null, new TypeConstraint.ManagedReference(referenced, value.Evidence), value.Evidence),
                    store.Evidence);
                return true;
            }

            dropped = true;
            return true;
        }

        if (TryOriginSlot(value, replacements, definitions, blockDefs, out var source, out var copiedValue))
        {
            if (source == slot || (relative != 0 && copied.Contains((slot, source))))
            {
                dropped = true;
                return true;
            }

            if (relative == 0)
            {
                if (!copied.Add((slot, source)))
                {
                    dropped = true;
                    return true;
                }

                next = new SemanticStatement.Assign(replacement, copiedValue, store.Evidence);
                return true;
            }
        }

        if (relative == 0)
        {
            if (IsWholeSlotValue(value, replacement, lookup, context, store.AccessWidth))
            {
                next = new SemanticStatement.Assign(replacement, value, store.Evidence);
                return true;
            }

            // 槽起点上写的整数是槽里那颗值的首个标量成员（AnimatorStateInfo 的 m_Name：`ldur q1, [src]; stp q1, q0, [out]` 之外那一路
            // 被拆成逐字段写之后，偏移 0 上那一句是 int），或者槽是 out / ref 形参（写的是调用方的存储）：都不能当溢出的垃圾丢掉
            // （spine SkeletonMecanim.GetAnimatorStateInfos 的三颗 out AnimatorStateInfo 都少了 m_Name，静默错码）。留成带位移的写，交给字段折叠。
            if (!IsZero(value)
                && store.Name == "store.unknown"
                && StoreLeftover(store) is null
                && (IsLeadingMemberValue(value, replacement, lookup, context) || slot.Kind == AddressKind.Parameter && value.Type is TypeConstraint.Integer or TypeConstraint.Float))
            {
                next = store with { Arguments = [value, replacement, Constant(0, store.Evidence)] };
                return true;
            }

            if (IsZero(value) || value.Type is TypeConstraint.Integer)
            {
                dropped = true;
                return true;
            }

            // 槽起点上写的是槽里那颗值的首成员（`UniTask<T>.Awaiter` 的槽上整颗写进它的 `task`）：照样改到槽局部上、留着写宽，
            // 落在哪个字段由后面的字段折叠按位移和宽度认。原样留成对 sp 的写的话，这格的读都已经改到局部上，这一写随后被当成没人读的溢出删掉，
            // 局部就没了初值——bdg BrickModel.Load 第二个 await 的 awaiter 槽：`GetAwaiter()` 内联成的那一写丢了之后，
            // 状态机的完成测试区往上多收了两块，整个 async 方法折不回去。
            // 要布局作证：同一格帧在别的时段还装着别的变量（编译器按生存期合并栈槽），起点上的写不一定是这颗值的。
            // UniTask 完全共享的 WhenAny 续体里 fp-32 先是 invoker 实参数组的一格（写进去的是结果缓冲的指针），后来才是按引用交给
            // 元组构造的 `int` 临时量（槽按形参定成 `T`，量不出布局）：那次指针写落到槽局部上之后，`(0, result, …)` 成了 `(result, result, …)`。
            if (store.Name == "store.unknown" && StoreLeftover(store) is null && IsLeadingMemberValue(value, replacement, lookup, context))
            {
                next = store with { Arguments = [value, replacement, Constant(0, store.Evidence)] };
                return true;
            }
        }

        if (relative != 0)
        {
            // AAPCS64 的 stp 是一次写两个相邻值。只留第一路的话，
            // `point.z` 后面的 `velocity` 就没了。
            // 第二路是 0 也是一次写（`stp x8, xzr`：后一个字清零）：以前只留第一路，后面那个字的清零就没了。宽度照原来那条写的。
            if (StoreLeftover(store) is { } leftover)
            {
                next = new SemanticStatement.StoreIntrinsic(
                    "store.compound",
                    [value, leftover, replacement, Constant(relative, store.Evidence)],
                    store.Evidence)
                {
                    AccessWidth = store.AccessWidth
                };
                return true;
            }

            next = new SemanticStatement.StoreIntrinsic(
                "store.unknown",
                [value, replacement, Constant(relative, store.Evidence)],
                store.Evidence)
            {
                AccessWidth = store.Name == "store.unknown" ? store.AccessWidth : 0
            };
            return true;
        }

        return false;
    }

    /// <summary>
    /// 写进来的值正是槽里那颗值的首成员：逐层看偏移 0 上的字段，是同一种值类型，或者字段是引用、写的也是引用。
    /// 槽的类型量不出布局（类型形参）、写的值没有类型（裸指针、溢出的寄存器）时没有凭据。
    /// </summary>
    private static bool IsLeadingMemberValue(
        SemanticExpression value,
        SemanticExpression slot,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (slot.Type is not TypeConstraint.ManagedValue { Type: var owner })
        {
            return false;
        }

        for (var depth = 0; depth < 4 && lookup?.FindInstanceField(owner, 0, context) is { Type: var member }; depth++)
        {
            if (member is TypeConstraint.ManagedReference)
            {
                return value.Type is TypeConstraint.ManagedReference;
            }

            // 首个叶子是标量（int / float / 枚举）：写的是同宽的标量就是它。
            if (ScalarBytes(member) is { } memberBytes)
            {
                return ScalarBytes(value.Type) == memberBytes;
            }

            if (member is not TypeConstraint.ManagedValue { Type: var inner })
            {
                return false;
            }

            if (value.Type is TypeConstraint.ManagedValue { Type: var written } && TypeKey.SameDefinition(written, inner))
            {
                return true;
            }

            owner = inner;
        }

        return false;
    }

    private static bool IsWholeSlotValue(
        SemanticExpression value,
        SemanticExpression slot,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int accessWidth = 0)
    {
        // 槽里装的是一枚引用（数组、类：值视图按 metadata 定成引用，见 BindReplacements）：起点上整格写进去的引用、
        // 还没定型的 64 位寄存器都是给这个变量赋值（`out Terrain terrain` 的 `str x0, [x1]`）。视图改成引用之后只认值类型视图的话，这些写全留成 store。
        if (slot.Type is TypeConstraint.ManagedReference { Type: { Name.Length: > 0 } }
            && accessWidth is 0 or 8)
        {
            // 零（null）由上面的清零那条按形参 / 局部分别处理（形参写成 `= null`）。
            return value.Type is TypeConstraint.ManagedReference
                || value.Type is TypeConstraint.Integer { Width: 64 } && value is not SemanticExpression.Constant;
        }

        if (slot.Type is not TypeConstraint.ManagedValue { Type: { } expected }
            || expected.Name.Length == 0)
        {
            return false;
        }

        return value switch
        {
            SemanticExpression.NewObject created =>
                TypeKey.SameDefinition(created.ObjectType, expected),
            _ when value.Type is TypeConstraint.ManagedValue { Type: { } actual } =>
                TypeKey.SameDefinition(actual, expected),
            // out 类参数在签名里常被收成值类型槽，写入的却是对象指针
            // （`str x0, [x1]`）。类不是值类型时，这次写就是 `param = obj`。
            // 值类型槽的偏移 0 可能是它自己的引用字段，不能这么收。
            _ when value.Type is TypeConstraint.ManagedReference { Type: { } reference }
                && TypeKey.SameDefinition(reference, expected)
                && lookup?.IsValueType(expected, context) == false =>
                true,
            // 槽里装的是引用（数组、类）：一个还没定型的 64 位寄存器整格写进去就是那个引用（`str x24, [x19]` 把 `new T[n]` 写回 `ref T[] array`，
            // 分配的结果这时还是 i64）。当成「值类型槽里的整数」丢掉的话，ref 形参的写回就没了（g3 Dreamteck ArrayUtility.Add<T>）。
            _ when value.Type is TypeConstraint.Integer { Width: 64 }
                && value is not SemanticExpression.Constant
                && (expected.Name.EndsWith("[]", StringComparison.Ordinal) || lookup?.IsValueType(expected, context) == false) =>
                true,
            _ => false
        };
    }

    /// <summary>
    /// 写回的正是从同一处读出来的那几个字节（<c>store(load(p, o), p, o)</c>；读的是第 k 条 lane 时在 <c>o + k × lane 宽</c>）。
    /// 位移要对上：同一个基址上别的位移是另一处存储（数组里 <c>arr[j] = arr[j + 1]</c> 经内部指针 <c>p = arr + 44j</c> 写成
    /// <c>store(load(p, 76), p, 32)</c>，以前只比基址，当成原地写回删了，actor-controller RaycastExt 的 RaycastHit 拷贝只剩后三个字段）。
    /// </summary>
    private static bool IsInPlaceCopy(
        AddressKey destination,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> blockDefs)
    {
        var current = Deref(value, definitions, blockDefs);
        var lane = 0L;
        while (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 1
            } part)
        {
            if (part.Arguments.Length >= 2 && TryConstant(part.Arguments[1], out var index) && index != 0)
            {
                // lane 宽不知道就说不出它在哪：不当原地写回。
                if (part.AccessWidth <= 0)
                {
                    return false;
                }

                lane += index * part.AccessWidth;
            }

            current = Deref(part.Arguments[0], definitions, blockDefs);
        }

        if (!TryLoadAddress(current, definitions, blockDefs, out var source)
            && (!TryCanonicalAddress(current, definitions, blockDefs, out source)))
        {
            return false;
        }

        return destination.Kind == source.Kind && destination.Id == source.Id && destination.Offset == source.Offset + lane;
    }

    private static bool TryOriginSlot(
        SemanticExpression value,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> blockDefs,
        out AddressKey source,
        out SemanticExpression copied)
    {
        source = default;
        copied = null!;
        var current = Deref(value, definitions, blockDefs);
        while (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 1
            } part)
        {
            current = Deref(part.Arguments[0], definitions, blockDefs);
        }

        if (TryLoadAddress(current, definitions, blockDefs, out var loaded)
            && TrySlot(loaded, replacements, out source, out copied, out _))
        {
            return true;
        }

        if (TryReplacementValue(current, replacements, out source, out copied))
        {
            return true;
        }

        return TryCanonicalAddress(current, definitions, blockDefs, out var address)
            && TrySlot(address, replacements, out source, out copied, out _);
    }

    private static bool TryReplacementValue(
        SemanticExpression value,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        out AddressKey source,
        out SemanticExpression copied)
    {
        foreach (var (key, replacement) in replacements)
        {
            if (!SameSlotValue(value, replacement))
            {
                continue;
            }

            source = key;
            copied = replacement;
            return true;
        }

        source = default;
        copied = null!;
        return false;
    }

    private static bool SameSlotValue(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            _ => false
        };

    private static void RememberAssign(
        SemanticStatement statement,
        IDictionary<int, SemanticExpression> blockDefs)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
        {
            blockDefs[local.Id] = assign.Value;
        }
    }

    private static SemanticExpression Deref(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> global,
        IReadOnlyDictionary<int, SemanticExpression>? block)
    {
        var visited = new HashSet<int>();
        while (expression is SemanticExpression.Local local && visited.Add(local.Id))
        {
            if (block is not null && block.TryGetValue(local.Id, out var fromBlock))
            {
                expression = fromBlock;
                continue;
            }

            if (global.TryGetValue(local.Id, out var fromGlobal))
            {
                expression = fromGlobal;
                continue;
            }

            break;
        }

        return expression;
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Rewrite(assign.Target, replacements, definitions, address: true, ref folded),
                Value = Rewrite(assign.Value, replacements, definitions, address: false, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, replacements, definitions, address: false, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = Rewrite(value, replacements, definitions, address: false, ref folded)
                },
            SemanticStatement.Throw thrown =>
                thrown with
                {
                    Value = Rewrite(thrown.Value, replacements, definitions, address: false, ref folded)
                },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, replacements, definitions, address: false, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteAll(store.Arguments, replacements, definitions, address: true, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticStatement> RewriteStatements(
        ImmutableArray<SemanticStatement> statements,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (statements.IsDefaultOrEmpty)
        {
            return statements;
        }

        var builder = statements.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var next = Rewrite(builder[index], replacements, definitions, ref folded);
            if (ReferenceEquals(next, builder[index]))
            {
                continue;
            }

            builder[index] = next;
            changed = true;
        }

        return changed ? builder.ToImmutable() : statements;
    }

    private static ImmutableArray<SemanticExpression> RewriteAll(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool address,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var next = Rewrite(builder[index], replacements, definitions, address, ref folded);
            if (ReferenceEquals(next, builder[index]))
            {
                continue;
            }

            builder[index] = next;
            changed = true;
        }

        return changed ? builder.ToImmutable() : expressions;
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        bool address,
        ref int folded)
    {
        if (!address && TryReplaceValue(expression, replacements, definitions) is { } replaced)
        {
            folded++;
            return replaced;
        }

        return expression switch
        {
            SemanticExpression.Call call => RewriteCall(call, replacements, definitions, ref folded),
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? Rewrite(receiver, replacements, definitions, address: false, ref folded)
                    : null
            },
            // `sp + 544` 整个不是槽（上面没换）时，它说的是别处的帧地址：不能因为 sp+0 正好有颗槽，就把里面的 sp 换成那颗值。
            SemanticExpression.Binary { Operator: "+" or "-" } frameOffset
                when frameOffset.Left is SemanticExpression.Constant && frameOffset.Right is SemanticExpression.Local { PreferredName: "sp" or "x29" }
                    || frameOffset.Right is SemanticExpression.Constant && frameOffset.Left is SemanticExpression.Local { PreferredName: "sp" or "x29" } => expression,
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, replacements, definitions, address: false, ref folded),
                Right = Rewrite(binary.Right, replacements, definitions, address: false, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, replacements, definitions, address: false, ref folded)
            },
            SemanticExpression.NewObject created => RewriteNewObject(
                created,
                replacements,
                definitions,
                ref folded),
            SemanticExpression.RuntimeIntrinsic intrinsic => RewriteIntrinsic(
                intrinsic,
                replacements,
                definitions,
                ref folded),
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, replacements, definitions, address: false, ref folded),
                Index = Rewrite(element.Index, replacements, definitions, address: false, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, replacements, definitions, address: false, ref folded) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                // ECMA-334 §12.21.5.1 (CS1628)：ref / out / in 形参不能直接被 lambda / 局部函数捕获，
                // 闭包体里的快照局部绝对不能被替换回 byref 形参本身。
                Body = RewriteStatements(
                    lambda.Body,
                    WithoutByRefParameterSlots(replacements),
                    definitions,
                    ref folded)
            },
            _ => expression
        };
    }

    private static SemanticExpression RewriteCall(
        SemanticExpression.Call call,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var receiver = call.Receiver is { } nested
            ? ReplaceIfSlot(nested, replacements, definitions, ref folded)
            : null;
        var arguments = call.Arguments;
        if (!arguments.IsDefaultOrEmpty)
        {
            var builder = arguments.ToBuilder();
            var changed = !ReferenceEquals(receiver, call.Receiver);
            for (var index = 0; index < builder.Count; index++)
            {
                var byRef = !call.ParameterTypes.IsDefaultOrEmpty
                    && index < call.ParameterTypes.Length
                    && (call.ParameterTypes[index] is TypeConstraint.ManagedByRef
                        || (call.ParameterTypes[index] is TypeConstraint.ManagedValue { Type: var callValType } && !IsExcludedSystemType(callValType)));
                var next = byRef
                    ? ReplaceIfSlot(builder[index], replacements, definitions, ref folded)
                    : Rewrite(builder[index], replacements, definitions, address: false, ref folded);
                if (ReferenceEquals(next, builder[index]))
                {
                    continue;
                }

                builder[index] = next;
                changed = true;
            }

            if (changed)
            {
                arguments = builder.ToImmutable();
            }
        }

        return !ReferenceEquals(receiver, call.Receiver) || !ReferenceEquals(arguments, call.Arguments)
            ? call with { Receiver = receiver, Arguments = arguments }
            : call;
    }

    private static SemanticExpression RewriteNewObject(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        var arguments = created.Arguments;
        if (arguments.IsDefaultOrEmpty)
        {
            return created;
        }

        var builder = arguments.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var byRef = !created.ParameterTypes.IsDefaultOrEmpty
                && index < created.ParameterTypes.Length
                && (created.ParameterTypes[index] is TypeConstraint.ManagedByRef
                    || (created.ParameterTypes[index] is TypeConstraint.ManagedValue { Type: var ctorValType } && !IsExcludedSystemType(ctorValType)));
            var next = byRef
                ? ReplaceIfSlot(builder[index], replacements, definitions, ref folded)
                : Rewrite(builder[index], replacements, definitions, address: false, ref folded);
            if (ReferenceEquals(next, builder[index]))
            {
                continue;
            }

            builder[index] = next;
            changed = true;
        }

        return changed ? created with { Arguments = builder.ToImmutable() } : created;
    }

    private static SemanticExpression RewriteIntrinsic(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (IsLoad(intrinsic.Name)
            && intrinsic.Arguments.Length >= 1
            && TryReplaceValue(intrinsic, replacements, definitions) is { } loaded)
        {
            folded++;
            return loaded;
        }

        var address = IsLoad(intrinsic.Name) || intrinsic.Name.StartsWith("ptr.", StringComparison.Ordinal);
        return intrinsic with
        {
            Arguments = RewriteAll(intrinsic.Arguments, replacements, definitions, address, ref folded)
        };
    }

    private static SemanticExpression ReplaceIfSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (TryReplaceValue(expression, replacements, definitions) is { } replaced)
        {
            folded++;
            return replaced;
        }

        return Rewrite(expression, replacements, definitions, address: false, ref folded);
    }

    private static SemanticExpression? TryReplaceValue(
        SemanticExpression expression,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // load.compound(sp, N) / load.unknown(sp, N) 的 N 是位移，不是「先对上
        // sp+0 再另算」。out 槽经常在 sp+8，调用实参是 add(sp, 8)，读回却是
        // 基址 + 立即数两个操作数。位移必须先并进地址，才能对上那个槽。
        if (TryLoadAddress(expression, definitions, null, out var loaded)
            && TrySlot(loaded, replacements, out var loadSlot, out var fromLoad, out var loadRelative))
        {
            // 从槽起点读、却比槽里的值窄（`ldp q0, q1, [entry]` 一路 16 字节，Entry 有 48）：读的是值的前一段，
            // 不是整颗值。照「值 + 位移」的读法留着，后面的整段拷贝折叠才能把几段拼回一次整体赋值。
            // `ldp` 的令牌仍是 load.compound：各路按 lane 宽解（TrackSection.GetBoundsCorners 的 `ldp s0, s1, [b]`），
            // 改名成 load.unknown 之后第一路被当成整段 8 字节的读，绑成整颗 b.center。
            var partial = loadRelative == 0
                && expression is SemanticExpression.RuntimeIntrinsic { AccessWidth: > 0 and var width }
                && replacements is SlotTable table
                && table.SizeAt(loadSlot) is { } size
                && width < size;
            return loadRelative == 0 && !partial
                ? fromLoad
                : new SemanticExpression.RuntimeIntrinsic(
                    expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" }
                        ? "load.compound"
                        : LoadUnknownTrace.Name("StackByRefFolding"),
                    [fromLoad, Constant(loadRelative, expression.Evidence)],
                    expression.Type,
                    expression.Evidence)
                {
                    AccessWidth = (expression as SemanticExpression.RuntimeIntrinsic)?.AccessWidth ?? 0
                };
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: 2
            } part
            && TryReplaceValue(part.Arguments[0], replacements, definitions) is { } inner
            && IsZeroOffset(part.Arguments[1])
            && !NarrowerThan(part, inner))
        {
            return inner;
        }

        // 值视图的局部拷贝（`defCopyRef = def`，其中 def 已不是 ManagedByRef 地址而是解引用后的值）
        // 是某一时刻的值快照，不是 byref 参数槽的地址别名。
        if (expression is SemanticExpression.Local copyLocal
            && definitions.TryGetValue(copyLocal.Id, out var copiedDef)
            && copiedDef is SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef })
        {
            return null;
        }

        if (!TryCanonicalAddress(expression, definitions, null, out var address)
            || !TrySlot(address, replacements, out _, out var replacement, out var relative)
            || relative != 0)
        {
            return null;
        }

        return replacement;
    }

    private static IReadOnlyDictionary<AddressKey, SemanticExpression> WithoutByRefParameterSlots(
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements)
    {
        var hasParameterSlot = false;
        foreach (var key in replacements.Keys)
        {
            if (key.Kind == AddressKind.Parameter)
            {
                hasParameterSlot = true;
                break;
            }
        }

        if (!hasParameterSlot)
        {
            return replacements;
        }

        var filtered = new Dictionary<AddressKey, SemanticExpression>(replacements.Count);
        foreach (var (key, value) in replacements)
        {
            if (key.Kind != AddressKind.Parameter)
            {
                filtered[key] = value;
            }
        }

        return filtered;
    }

    /// <summary>宽 w 的 lane 从更宽的值里取是位切片（<c>fmov s0, w1</c> 读的是低 4 字节），不是整颗值。</summary>
    private static bool NarrowerThan(SemanticExpression lane, SemanticExpression value) =>
        Analyst.ProposalVerifier.WidthOf(lane.Type) is > 0 and var width
        && (value.Type is TypeConstraint.ManagedValue || Analyst.ProposalVerifier.WidthOf(value.Type) > width);

    private static bool TrySlot(
        AddressKey address,
        IReadOnlyDictionary<AddressKey, SemanticExpression> replacements,
        out AddressKey slot,
        out SemanticExpression replacement,
        out long relative)
    {
        slot = default;
        replacement = null!;
        relative = 0;
        AddressKey? best = null;
        var table = replacements as SlotTable;
        foreach (var start in replacements.Keys)
        {
            if (start.Kind != address.Kind
                || start.Id != address.Id
                || start.Offset > address.Offset
                || table is not null && !table.Covers(start, address.Offset))
            {
                continue;
            }

            if (best is null || start.Offset > best.Value.Offset)
            {
                best = start;
            }
        }

        if (best is not { } chosen || !replacements.TryGetValue(chosen, out replacement))
        {
            return false;
        }

        slot = chosen;
        relative = address.Offset - chosen.Offset;
        return true;
    }

    private static bool TryStoreAddress(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression> blockDefs,
        out AddressKey address,
        out SemanticExpression value)
    {
        address = default;
        value = store.Arguments[0];
        var arguments = store.Arguments;
        return arguments.Length switch
        {
            2 => TryCanonicalAddress(arguments[1], definitions, blockDefs, out address),
            3 when TryConstant(arguments[2], out var offset)
                && TryCanonicalAddress(arguments[1], definitions, blockDefs, out var basis) =>
                Assign(basis with { Offset = basis.Offset + offset }, out address),
            3 when TryCanonicalAddress(arguments[2], definitions, blockDefs, out address) => true,
            4 when TryConstant(arguments[3], out var offset)
                && TryCanonicalAddress(arguments[2], definitions, blockDefs, out var basis) =>
                Assign(basis with { Offset = basis.Offset + offset }, out address),
            _ => false
        };

        static bool Assign(AddressKey key, out AddressKey address)
        {
            address = key;
            return true;
        }
    }

    /// <summary>
    /// <c>store.compound(v0, v1, dest, off)</c> 的第二路。三实参且第三不是
    /// 立即数位移时，第二实参也是 leftover。
    /// </summary>
    private static SemanticExpression? StoreLeftover(SemanticStatement.StoreIntrinsic store)
    {
        if (store.Name != "store.compound")
        {
            return null;
        }

        return store.Arguments.Length switch
        {
            4 => store.Arguments[1],
            3 when !TryConstant(store.Arguments[2], out _) => store.Arguments[1],
            _ => null
        };
    }

    private static bool TryLoadAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefs,
        out AddressKey address)
    {
        address = default;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments.Length: >= 1
            } load
            || !TryCanonicalAddress(load.Arguments[0], definitions, blockDefs, out var basis))
        {
            return false;
        }

        var displacement = 0L;
        if (load.Arguments.Length >= 2
            && !TryConstant(load.Arguments[1], out displacement))
        {
            return false;
        }

        address = basis with { Offset = basis.Offset + displacement };
        return true;
    }

    /// <summary>
    /// 槽地址统一剥到同一个根再记键。<c>x8 = sp + 3152</c>（sret）与
    /// <c>load.compound(sp, 3152)</c> 在大帧序言下会分别停在帧减法的前后两侧，
    /// 只 Deref 顶层局部会把同一块槽记成两个键。
    /// </summary>
    private static bool TryCanonicalAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression>? blockDefs,
        out AddressKey address)
    {
        address = default;
        if (!FrameAddresses.TryFlatten(
                expression,
                definitions,
                blockDefs,
                chaseLoads: false,
                out var root,
                out var offset))
        {
            return false;
        }

        switch (root)
        {
            case SemanticExpression.Local local:
                address = new AddressKey(AddressKind.Local, local.Id, offset);
                return true;
            case SemanticExpression.Parameter parameter:
                address = new AddressKey(AddressKind.Parameter, parameter.Index, offset);
                return true;
            default:
                return TryAddress(expression, out address);
        }
    }

    private static bool TryAddress(SemanticExpression expression, out AddressKey address)
    {
        address = default;
        switch (expression)
        {
            case SemanticExpression.Local local:
                address = new AddressKey(AddressKind.Local, local.Id, 0);
                return true;
            case SemanticExpression.Parameter parameter:
                address = new AddressKey(AddressKind.Parameter, parameter.Index, 0);
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } plus
                when TryConstant(plus.Right, out var offset) && TryAddress(plus.Left, out var left):
                address = left with { Offset = left.Offset + offset };
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } plus
                when TryConstant(plus.Left, out var offset) && TryAddress(plus.Right, out var right):
                address = right with { Offset = right.Offset + offset };
                return true;
            case SemanticExpression.Binary { Operator: "-" or "sub" } minus
                when TryConstant(minus.Right, out var offset) && TryAddress(minus.Left, out var left):
                address = left with { Offset = left.Offset - offset };
                return true;
            default:
                return false;
        }
    }

    private static bool IsLoad(string name) =>
        name is "load.unknown" or "load.compound" or "load.compound_part";

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown
        || expression is SemanticExpression.Constant
        {
            Value: null or 0 or 0L or 0UL or 0u or 0f or 0d or (int)0
        };

    private static bool IsZeroOffset(SemanticExpression expression) =>
        TryConstant(expression, out var value) && value == 0;

    private static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(expression, out value);

    private static SemanticExpression Constant(long value, EvidenceSet evidence) =>
        new SemanticExpression.Constant(
            value,
            new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            evidence);

    // 新号要越过方法里出现过的每一个局部，不只是被整体赋值的那些：只按字段写入的值类型局部
    // （`v.x = …`）、只作 out 实参的局部同样占着号，撞号会把两个变量并成一个。
    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max + 1;
    }
}
