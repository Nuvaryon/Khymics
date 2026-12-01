using System.Collections.Immutable;
using System.Text.Json;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record FrameValueLayoutFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 帧上的值类型被拆成 <c>load/store.compound(帧, 位移)</c> 时，位移是对象起点加字段偏移。
/// 只在本方法已经出现的值类型里找：字段宽度和这次访存一致、至少两次访存落在同一颗对象上、
/// 而且没有第二种类型能同样解释这些位移，才收成字段。对上两种类型时，本地模型只能从这两种里选。
/// </summary>
public static class FrameValueLayoutFolding
{
    private sealed record LayoutField(long Offset, int Width, FieldKey Key, TypeConstraint Type);

    private sealed record Placement(
        int Root,
        TypeKey Type,
        long Start,
        int Explained,
        Dictionary<long, LayoutField> Fields);

    private readonly record struct Site(int Root, long Offset, int Width, bool Store);

    public static FrameValueLayoutFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new FrameValueLayoutFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var sites = Collect(method, definitions);
        if (sites.Count < 2)
        {
            return new FrameValueLayoutFoldingResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var layouts = Layouts(method, lookup, context);
        var placements = Placements(sites, layouts);
        var chosen = Consistent(
            method,
            Choose(placements, method)
                .Where(item => sites.Any(site => site.Store && site.Root == item.Placement.Root && item.Placement.Fields.ContainsKey(site.Offset)))
                .ToList(),
            sites,
            layouts,
            definitions);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LAYOUT") == "1")
        {
            Console.Error.WriteLine(
                $"[frame-layout] {method.Method.Name} sites={sites.Count} types={layouts.Count} placements={placements.Count} chosen={chosen.Count}");
            Console.Error.WriteLine(
                "[frame-layout] 位移 " + string.Join(",", sites.Select(site => site.Offset + "/" + site.Width).Distinct().Take(24)));
            foreach (var layout in layouts.Take(12))
            {
                Console.Error.WriteLine(
                    "[frame-layout] 布局 " + layout.Key.Name + " " + string.Join(",", layout.Value.Select(field => field.Key.Name + "@" + field.Offset + "w" + field.Width)));
            }
            foreach (var placement in placements.OrderByDescending(item => item.Explained).Take(8))
            {
                Console.Error.WriteLine(
                    $"[frame-layout]   {placement.Type.FullName} @{placement.Start} n={placement.Explained} {string.Join(",", placement.Fields.Select(pair => pair.Value.Key.Name + "@" + pair.Key))}");
            }
        }
        if (chosen.Count == 0)
        {
            return new FrameValueLayoutFoldingResult(method, 0);
        }

        var receivers = new Dictionary<(int Root, string Type, long Start), SemanticExpression.Local>();
        var nextId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var plan = new Dictionary<(int Root, long Offset), (SemanticExpression.Local Receiver, LayoutField Field)>();
        foreach (var (placement, offset) in chosen)
        {
            if (!receivers.TryGetValue((placement.Root, placement.Type.FullName, placement.Start), out var receiver))
            {
                receiver = new SemanticExpression.Local(
                    nextId++,
                    null,
                    new TypeConstraint.ManagedValue(placement.Type, EvidenceSet.Empty),
                    EvidenceSet.Empty);
                receivers[(placement.Root, placement.Type.FullName, placement.Start)] = receiver;
            }

            plan[(placement.Root, offset)] = (receiver, placement.Fields[offset]);
        }

        var folded = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var updated = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => FoldLoad(expression, definitions, plan, ref folded));
                if (updated is SemanticStatement.StoreIntrinsic store
                    && TryStore(store, definitions, out var value, out var root, out var offset)
                    && plan.TryGetValue((root, offset), out var slot)
                    && ValueFits(value, slot.Field.Type))
                {
                    folded++;
                    updated = new SemanticStatement.Assign(
                        new SemanticExpression.Field(slot.Field.Key, slot.Receiver, false, slot.Field.Type, store.Evidence),
                        value,
                        store.Evidence);
                }

                statements.Add(updated);
            }

            rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LAYOUT") == "1" && folded > 0)
        {
            Console.Error.WriteLine($"[frame-layout] {method.Method.Name} folded={folded}");
        }

        return folded == 0
            ? new FrameValueLayoutFoldingResult(method, 0)
            : new FrameValueLayoutFoldingResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>
    /// 选中的一颗对象，它那段帧上的每一次访存都得落成它的字段，每一次写都得写得进去（值的类型对得上字段）。只改了读、
    /// 写没改（成对写、类型对不上的写），或者那段帧的地址交给了调用，接收者就成了没人赋值的局部，读它读到的是 default（错码：
    /// UniTask 完全共享的 GetAwaiter 里溢出的 memcpy 长度和返回缓冲指针被读成一颗没定义的 UniTask`1 的字段）。
    /// </summary>
    private static List<(Placement Placement, long Offset)> Consistent(
        SemanticMethod method,
        List<(Placement Placement, long Offset)> chosen,
        List<Site> sites,
        Dictionary<TypeKey, List<LayoutField>> layouts,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var statements = method.Blocks.SelectMany(block => block.Statements).ToList();
        var kept = new List<(Placement Placement, long Offset)>();
        foreach (var group in chosen.GroupBy(item => item.Placement))
        {
            var placement = group.Key;
            var end = placement.Start + layouts[placement.Type].Max(field => field.Offset + field.Width);
            var picked = group.Select(item => item.Offset).ToHashSet();
            if (placement.Fields.Keys.All(picked.Contains)
                && sites
                    .Where(site => site.Root == placement.Root && site.Offset < end && placement.Start < site.Offset + site.Width)
                    .All(site => placement.Fields.TryGetValue(site.Offset, out var field) && field.Width == site.Width)
                && statements.All(statement => Untouched(statement, placement, end, definitions)))
            {
                kept.AddRange(group);
            }
        }

        return kept;
    }

    /// <summary>这条语句不经别的途径碰那颗对象：写进去的值对得上字段，那段帧（或它下面的地址）没交给调用、没被存起来。</summary>
    private static bool Untouched(
        SemanticStatement statement,
        Placement placement,
        long end,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        bool Reaches(SemanticExpression address) =>
            TryAddress(address, definitions, out var root, out var offset) && root == placement.Root && offset < end;

        if (statement is SemanticStatement.StoreIntrinsic store && store.Name.StartsWith("store.", StringComparison.Ordinal))
        {
            if (TryStore(store, definitions, out var value, out var root, out var offset) && root == placement.Root)
            {
                if (offset < end && placement.Start < offset + (WidthOfStore(store) ?? 8)
                    && (!placement.Fields.TryGetValue(offset, out var field) || !ValueFits(value, field.Type)))
                {
                    return false;
                }
            }
            else
            {
                var basis = SemanticConstants.TryInt64(store.Arguments[^1], out var displacement) && store.Arguments.Length >= 3
                    ? (Address: store.Arguments[^2], Displacement: displacement)
                    : (Address: store.Arguments[^1], Displacement: 0L);
                if (TryAddress(basis.Address, definitions, out var otherRoot, out var otherOffset)
                    && otherRoot == placement.Root
                    && otherOffset + basis.Displacement < end
                    && placement.Start < otherOffset + basis.Displacement + 32)
                {
                    return false;
                }
            }

            // 存起来的值是那段帧的地址。
            return !store.Arguments.Take(store.Arguments.Length - (SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1)).Any(Reaches);
        }

        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            var handed = expression switch
            {
                SemanticExpression.Call call => [
                    .. call.Arguments,
                    .. call.Receiver is { } receiver ? [receiver] : Array.Empty<SemanticExpression>(),
                    .. call.StructureReturn is { } sret ? [sret] : Array.Empty<SemanticExpression>()
                ],
                SemanticExpression.NewObject created => created.Arguments,
                // 地址算式本身不是交出去；它流进调用时在调用的实参里认。
                SemanticExpression.RuntimeIntrinsic intrinsic
                    when !intrinsic.Name.StartsWith("load.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("ptr.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("arm64.", StringComparison.Ordinal) => intrinsic.Arguments,
                _ => []
            };
            if (handed.Any(Reaches))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>帧地址（根与 <see cref="TryFrameOffset"/> 认的一样，是帧分配局部）：沿局部定义剥 <c>±</c> 常数与 <c>ptr.add</c> / <c>ptr.subtract</c>。</summary>
    private static bool TryAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int root,
        out long offset)
    {
        root = 0;
        offset = 0;
        var current = expression;
        for (var step = 0; step < 8; step++)
        {
            switch (current)
            {
                case SemanticExpression.Binary { Operator: "-" or "sub" } difference
                    when SemanticConstants.TryInt64(difference.Right, out var subtracted):
                    offset -= subtracted;
                    current = difference.Left;
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add" } sum
                    when SemanticConstants.TryInt64(sum.Right, out var added):
                    offset += added;
                    current = sum.Left;
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add" } flipped
                    when SemanticConstants.TryInt64(flipped.Left, out var addedLeft):
                    offset += addedLeft;
                    current = flipped.Right;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var basis, var amount] }
                    when SemanticConstants.TryInt64(amount, out var moved):
                    offset += moved;
                    current = basis;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract", Arguments: [var from, var back] }
                    when SemanticConstants.TryInt64(back, out var lowered):
                    offset -= lowered;
                    current = from;
                    continue;
                case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                    if (FramePointerAddressFolding.IsLostStackAllocation(defined))
                    {
                        root = local.Id;
                        return true;
                    }

                    current = defined;
                    continue;
                default:
                    return false;
            }
        }

        return false;
    }

    private static List<(Placement Placement, long Offset)> Choose(List<Placement> placements, SemanticMethod method)
    {
        var picked = new List<(Placement Placement, long Offset)>();
        var ambiguous = new Dictionary<string, List<(Placement Placement, long Offset)>>();
        foreach (var offset in placements.SelectMany(placement => placement.Fields.Keys).Distinct())
        {
            var covering = placements.Where(placement => placement.Fields.ContainsKey(offset)).ToList();
            if (covering.Count == 0)
            {
                continue;
            }

            // 同一种类型能沿字段表滑动、把同一位移解释成不同字段时，没有唯一布局。
            var anchored = covering
                .GroupBy(placement => placement.Type.FullName, StringComparer.Ordinal)
                .Where(group => group.Select(placement => placement.Start).Distinct().Count() == 1)
                .SelectMany(group => group)
                .ToList();
            if (anchored.Count == 0)
            {
                continue;
            }

            var best = anchored.Max(placement => placement.Explained);
            var winners = anchored.Where(placement => placement.Explained == best).ToList();
            var types = winners.Select(placement => placement.Type.FullName).Distinct(StringComparer.Ordinal).ToList();
            var fields = winners.Select(placement => placement.Fields[offset].Key.Name).Distinct(StringComparer.Ordinal).ToList();
            if (types.Count == 1 && fields.Count == 1)
            {
                picked.Add((winners[0], offset));
                continue;
            }

            var key = string.Join("|", types.Order(StringComparer.Ordinal));
            if (!ambiguous.TryGetValue(key, out var group))
            {
                group = [];
                ambiguous[key] = group;
            }

            foreach (var winner in winners)
            {
                group.Add((winner, offset));
            }
        }

        return picked;
    }

    private static List<Placement> Placements(List<Site> sites, Dictionary<TypeKey, List<LayoutField>> layouts)
    {
        var placements = new List<Placement>();
        var seen = new HashSet<(int Root, string Type, long Start)>();
        foreach (var (type, fields) in layouts)
        {
            if (fields.Count < 2)
            {
                continue;
            }

            var size = fields.Max(field => field.Offset + field.Width);
            foreach (var site in sites)
            {
                foreach (var field in fields)
                {
                    if (field.Width != site.Width)
                    {
                        continue;
                    }

                    var start = site.Offset - field.Offset;
                    if (start % 4 != 0 || !seen.Add((site.Root, type.FullName, start)))
                    {
                        continue;
                    }

                    var explained = new Dictionary<long, LayoutField>();
                    foreach (var other in sites)
                    {
                        if (other.Root != site.Root)
                        {
                            continue;
                        }

                        var relative = other.Offset - start;
                        if (relative < 0 || relative >= size)
                        {
                            continue;
                        }

                        var match = fields.FirstOrDefault(candidate => candidate.Offset == relative && candidate.Width == other.Width);
                        if (match is not null)
                        {
                            explained[other.Offset] = match;
                        }
                    }

                    if (explained.Count >= 2)
                    {
                        placements.Add(new Placement(site.Root, type, start, explained.Count, explained));
                    }
                }
            }
        }

        return placements;
    }

    private static Dictionary<TypeKey, List<LayoutField>> Layouts(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var layouts = new Dictionary<TypeKey, List<LayoutField>>();
        foreach (var type in ValueTypes(method, lookup, context))
        {
            // 布局随 T 变的类型（完全共享实例、带类型形参的）：metadata 给的那份字段偏移不是运行时的，拿来对位移就是瞎猜。
            if (FullySharedGenericAbi.LayoutVariesWithShared(type, lookup, context)
                || lookup.UnboxedInstanceSize(type, context) is not int size || size <= 0 || size > 1024)
            {
                continue;
            }

            var starts = new List<(long Offset, InstanceFieldBinding Binding)>();
            if (lookup.CompleteUnboxedInstanceFields(type, context) is { Count: > 0 } complete)
            {
                starts.AddRange(complete.OrderBy(item => item.Offset));
            }
            else
            {
                string? previous = null;
                for (long offset = 0; offset < size; offset++)
                {
                    var binding = lookup.FindInstanceField(type, offset, context);
                    if (binding is null || binding.Key.Name == previous)
                    {
                        continue;
                    }

                    previous = binding.Key.Name;
                    starts.Add((offset, binding));
                }
            }

            var fields = new List<LayoutField>();
            for (var index = 0; index < starts.Count; index++)
            {
                var gap = (int)((index + 1 < starts.Count ? starts[index + 1].Offset : size) - starts[index].Offset);
                var width = WidthOf(starts[index].Binding, gap, lookup, context);
                if (width <= 0)
                {
                    continue;
                }

                fields.Add(new LayoutField(starts[index].Offset, width, starts[index].Binding.Key, starts[index].Binding.Type));
            }

            if (fields.Count >= 2)
            {
                layouts[type] = fields;
            }
        }

        return layouts;
    }

    private static int WidthOf(
        InstanceFieldBinding binding,
        int gap,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        switch (binding.Type)
        {
            case TypeConstraint.ManagedReference:
                return gap >= 8 ? 8 : 0;
            case TypeConstraint.ManagedValue { Type: { } nested }:
                if (lookup.UnboxedInstanceSize(nested, context) is int size && size > 0 && size <= gap)
                {
                    return size;
                }

                return gap;
            case TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer when integer.Width / 8 <= gap:
                return integer.Width / 8;
            case TypeConstraint.Float { Width: 32 or 64 } floating when floating.Width / 8 <= gap:
                return floating.Width / 8;
            default:
                return gap;
        }
    }

    private static List<TypeKey> ValueTypes(SemanticMethod method, IInstanceFieldLookup lookup, TypeKey context)
    {
        var found = new Dictionary<string, TypeKey>(StringComparer.Ordinal);
        void Add(TypeKey? type)
        {
            if (type is not { Name.Length: > 0 } key
                || lookup.IsValueType(key, context) != true
                || found.Count >= 40)
            {
                return;
            }

            found.TryAdd(key.FullName, key);
        }

        void Consider(TypeKey key)
        {
            Add(key);
            foreach (var argument in key.Arguments)
            {
                Consider(argument);
            }
        }

        void ConsiderType(TypeConstraint? type)
        {
            switch (type)
            {
                case TypeConstraint.ManagedValue { Type: { } value }:
                    Consider(value);
                    break;
                case TypeConstraint.ManagedReference { Type: { } reference }:
                    Consider(reference);
                    break;
            }
        }

        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            ConsiderType(expression.Type);
            if (expression is SemanticExpression.Field field)
            {
                Consider(field.Key.DeclaringType);
            }

            if (expression is SemanticExpression.Call call && call.Method is { } called)
            {
                Consider(called.DeclaringType);
            }
        }

        foreach (var parameter in method.Parameters)
        {
            ConsiderType(parameter.Type);
        }

        return found.Values.ToList();
    }

    private static List<Site> Collect(SemanticMethod method, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var sites = new List<Site>();
        var missed = 0;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load)
                {
                    continue;
                }

                if (TryAccess(load.Arguments, load.Name == "load.compound" ? 16 : 8, load.AccessWidth, load.Type, definitions, out var root, out var offset, out var width))
                {
                    sites.Add(new Site(root, offset, width, false));
                    continue;
                }

                if (load.Name == "load.compound" && missed < 3 && Environment.GetEnvironmentVariable("IL2CPP_TRACE_LAYOUT") == "1")
                {
                    missed++;
                    Console.Error.WriteLine("[frame-layout] 没对上帧 " + SemanticDump.Expression(load.Arguments.Length > 0 ? load.Arguments[0] : load));
                }
            }

            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store
                && TryStore(store, definitions, out _, out var storeRoot, out var storeOffset)
                && WidthOfStore(store) is int storeWidth)
            {
                sites.Add(new Site(storeRoot, storeOffset, storeWidth, true));
            }
        }

        return sites;
    }

    private static bool ValueFits(SemanticExpression value, TypeConstraint fieldType)
    {
        if (SemanticConstants.TryInt64(value, out var integer) && integer == 0)
        {
            return fieldType is not TypeConstraint.ManagedReference;
        }

        return value.Type switch
        {
            TypeConstraint.Integer => fieldType is TypeConstraint.Integer or TypeConstraint.Enum,
            TypeConstraint.Float => fieldType is TypeConstraint.Float,
            TypeConstraint.ManagedReference => fieldType is TypeConstraint.ManagedReference,
            TypeConstraint.ManagedValue { Type: { } left } =>
                fieldType is TypeConstraint.ManagedValue { Type: { } right } && TypeKey.SameDefinition(left, right),
            TypeConstraint.Unknown => false,
            _ => false
        };
    }

    private static SemanticExpression FoldLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Dictionary<(int Root, long Offset), (SemanticExpression.Local Receiver, LayoutField Field)> plan,
        ref int folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
            || !TryAccess(load.Arguments, load.Name == "load.compound" ? 16 : 8, load.AccessWidth, load.Type, definitions, out var root, out var offset, out _)
            || !plan.TryGetValue((root, offset), out var slot))
        {
            return expression;
        }

        folded++;
        return new SemanticExpression.Field(slot.Field.Key, slot.Receiver, false, slot.Field.Type, load.Evidence);
    }

    private static int? WidthOfStore(SemanticStatement.StoreIntrinsic store)
    {
        if (store.AccessWidth > 0)
        {
            return store.AccessWidth;
        }

        return store.Name == "store.compound" ? 16 : 8;
    }

    private static bool TryStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression value,
        out int root,
        out long offset)
    {
        value = null!;
        root = 0;
        offset = 0;
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        SemanticExpression address;
        if (SemanticConstants.TryInt64(store.Arguments[^1], out var displacement) && store.Arguments.Length >= 3)
        {
            address = store.Arguments[^2];
            value = store.Arguments[0];
            if (!TryFrameOffset(address, definitions, out root, out var basis))
            {
                return false;
            }

            offset = basis + displacement;
            return store.Arguments.Length == 3;
        }

        address = store.Arguments[^1];
        value = store.Arguments[0];
        if (!TryFrameOffset(address, definitions, out root, out offset))
        {
            return false;
        }

        return store.Arguments.Length == 2;
    }

    private static bool TryAccess(
        ImmutableArray<SemanticExpression> arguments,
        int fallbackWidth,
        int accessWidth,
        TypeConstraint type,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int root,
        out long offset,
        out int width)
    {
        root = 0;
        offset = 0;
        width = accessWidth > 0 ? accessWidth : fallbackWidth;
        if (arguments.Length is < 1 or > 2)
        {
            return false;
        }

        var displacement = 0L;
        if (arguments.Length == 2 && !SemanticConstants.TryInt64(arguments[1], out displacement))
        {
            return false;
        }

        if (!TryFrameOffset(arguments[0], definitions, out root, out var basis))
        {
            return false;
        }

        offset = basis + displacement;
        if (width <= 0)
        {
            width = type switch
            {
                TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
                TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
                _ => 0
            };
        }

        return width > 0;
    }

    private static bool TryFrameOffset(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int root,
        out long offset)
    {
        root = 0;
        offset = 0;
        var current = expression;
        for (var step = 0; step < 6; step++)
        {
            if (current is SemanticExpression.Binary { Operator: "+" } sum
                && SemanticConstants.TryInt64(sum.Right, out var right))
            {
                offset += right;
                current = sum.Left;
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "+" } flipped
                && SemanticConstants.TryInt64(flipped.Left, out var left))
            {
                offset += left;
                current = flipped.Right;
                continue;
            }

            if (current is not SemanticExpression.Local local)
            {
                return false;
            }

            if (!definitions.TryGetValue(local.Id, out var defined))
            {
                return false;
            }

            if (FramePointerAddressFolding.IsLostStackAllocation(defined))
            {
                root = local.Id;
                return true;
            }

            if (defined is SemanticExpression.Binary { Operator: "+" } add
                && SemanticConstants.TryInt64(add.Right, out var added))
            {
                offset += added;
                current = add.Left;
                continue;
            }

            current = defined;
        }

        return false;
    }
}
