using System.Collections.Immutable;
using System.Text;
using System.Text.Json;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record LeftoverSiteChoiceResult(SemanticMethod Method, int Folded);

/// <summary>
/// 每条还在的访存单独成题，不先认形状。
/// 精确命中的字段直接写上。对不上的也不丢掉：把到达定义里出现的字段表整份交给模型。
/// </summary>
public static class LeftoverSiteChoice
{
    public static LeftoverSiteChoiceResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        INamedMethodResolver? methods = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new LeftoverSiteChoiceResult(method, 0);
        }

        var recovered = ManualOpenRecovery.Apply(method, lookup, methods);
        if (recovered.Folded > 0)
        {
            method = recovered.Method;
        }

        var paired = ApplyUnassignedPairs(method, lookup);
        if (paired.Folded > 0)
        {
            method = paired.Method;
        }

        var carried = paired.Folded + recovered.Folded;

        var context = method.Method.DeclaringType;
        var types = CollectAppearingTypes(method).Values.Take(16).ToList();
        var definitions = SemanticDefinitions.Collect(method);
        var sites = new List<Site>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (TrySite(statement, lookup, definitions, out var site))
                {
                    site.Block = block;
                    site.Fields = FieldsOnBase(site, types, lookup, context, method, definitions);
                    if (site.Fields.Count > 0)
                    {
                        sites.Add(site);
                    }
                }
            }
        }

        if (sites.Count == 0)
        {
            return ApplyManual(method, lookup, carried);
        }

        var chosen = new Dictionary<Site, InstanceFieldBinding>();
        foreach (var site in sites)
        {
            if (site.Fields.Count == 1)
            {
                chosen[site] = site.Fields[0];
            }
        }

        if (chosen.Count == 0)
        {
            return ApplyManual(method, lookup, carried);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var site = chosen.Keys.FirstOrDefault(item => ReferenceEquals(item.Statement, statement));
                if (site is null || !chosen.TryGetValue(site, out var field))
                {
                    statements.Add(statement);
                    continue;
                }

                statements.Add(Rewrite(site, field, lookup, context));
                folded++;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        var current = folded == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
        return ApplyManual(current, lookup, folded + carried);
    }

    /// <summary>
    /// 字段表对不上的访存也要问。事实只有手动还原时用的那几样：
    /// 基址是不是栈、写完有没有读回来、值是不是已经存在的整颗局部、
    /// 基址是不是按类型大小在数组里前进、位移是不是数组头。
    /// </summary>
    private static LeftoverSiteChoiceResult ApplyManual(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        int already)
    {
        return ApplySpan(method, lookup, already);
    }

    /// <summary>
    /// 两个实参属于同一颗值，目标又是同类型、位移 0。
    /// 第二个实参是这颗值自己的字段，或者两个字段在字段表里接不上，
    /// 那就不是两笔独立的字段写，而是整颗赋值。
    /// </summary>
    private static LeftoverSiteChoiceResult ApplyWhole(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        int already)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var plans = new List<(SemanticStatement Store, SemanticStatement Assign, string TypeName)>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && TryWhole(store, definitions, lookup, context) is { } plan)
                {
                    plans.Add((store, plan.Assign, plan.TypeName));
                }
            }
        }

        if (plans.Count == 0)
        {
            return new LeftoverSiteChoiceResult(method, already);
        }

        var accepted = new List<(SemanticStatement Store, SemanticStatement Assign)>();
        foreach (var plan in plans)
        {
            accepted.Add((plan.Store, plan.Assign));
        }

        if (accepted.Count == 0)
        {
            return new LeftoverSiteChoiceResult(method, already);
        }

        var replacements = accepted.ToDictionary(
            plan => plan.Store,
            plan => (IReadOnlyList<SemanticStatement>)[plan.Assign]);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = already;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (!replacements.TryGetValue(statement, out var replacement))
                {
                    statements.Add(statement);
                    continue;
                }

                statements.AddRange(replacement);
                folded++;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        Console.Error.WriteLine($"[analyst] {method.Method.Name} 整颗={accepted.Count}");
        return new LeftoverSiteChoiceResult(
            SemanticReachability.KeepReachable(method, rewritten),
            folded);
    }

    private readonly record struct WholePlan(SemanticStatement Assign, string TypeName);

    private static WholePlan? TryWhole(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (store.Name != "store.compound"
            || store.Arguments.Length != 4
            || !SemanticConstants.TryInt64(store.Arguments[3], out var offset)
            || offset != 0)
        {
            return null;
        }

        var first = store.Arguments[0];
        var second = store.Arguments[1];
        var destination = Fresh(store.Arguments[2], definitions);
        if (destination.Type is not TypeConstraint.ManagedValue { Type: { } destType }
            || lookup.UnboxedInstanceSize(destType, context) is not int size
            || size <= 8
            || SourceOf(first, second, destType, lookup, context) is not { } source)
        {
            return null;
        }

        return new WholePlan(
            new SemanticStatement.Assign(destination, source, store.Evidence),
            destType.Name);
    }

    private static SemanticExpression? SourceOf(
        SemanticExpression first,
        SemanticExpression second,
        TypeKey destinationType,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (first.Type is TypeConstraint.ManagedValue { Type: { } whole }
            && SameValueType(whole, destinationType, lookup, context)
            && second is SemanticExpression.Field { Receiver: { } receiver } piece
            && SamePlace(receiver, first))
        {
            return first;
        }

        if (first is SemanticExpression.Field left
            && second is SemanticExpression.Field right
            && left.Receiver is { } shared
            && SamePlace(shared, right.Receiver)
            && shared.Type is TypeConstraint.ManagedValue { Type: { } sourceType }
            && SameValueType(sourceType, destinationType, lookup, context)
            && FieldStartOf(sourceType, left.Key.Name, lookup, context) is long leftAt
            && FieldStartOf(sourceType, right.Key.Name, lookup, context) is long rightAt
            && FieldWidth(left.Type, lookup, context) is int leftWidth
            && leftWidth > 0
            && leftAt + leftWidth != rightAt)
        {
            return shared;
        }

        return null;
    }

    private static long? FieldStartOf(
        TypeKey type,
        string name,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var size = lookup.UnboxedInstanceSize(type, context) ?? 0;
        for (var at = 0; at < size; at++)
        {
            if (lookup.FindInstanceField(type, at, context) is { } field
                && StartsAt(lookup, type, at, context, field.Key)
                && field.Key.Name == name)
            {
                return at;
            }
        }

        return null;
    }

    private static SemanticExpression Fresh(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined)
            && defined is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" })
        {
            return expression;
        }

        return expression;
    }

    private static bool SamePlace(SemanticExpression left, SemanticExpression? right) =>
        left is SemanticExpression.Local a && right is SemanticExpression.Local b && a.Id == b.Id
        || left is SemanticExpression.Parameter p && right is SemanticExpression.Parameter q && p.Index == q.Index;

    /// <summary>
    /// 一次宽访问对不上单个字段。字段表里从这次范围内开始、宽度落在这次访问里的字段，
    /// 源和目标又是同一种结构体的同位移，就是把这些字段从源抄到目标。
    /// </summary>
    private static LeftoverSiteChoiceResult ApplySpan(
        SemanticMethod method,
        IInstanceFieldLookup lookup,
        int already)
    {
        var whole = ApplyWhole(method, lookup, already);
        method = whole.Method;
        already = whole.Folded;
        var definitions = SemanticDefinitions.Collect(method);
        var context = method.Method.DeclaringType;
        var plans = new List<SpanPlan>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && TrySpan(method, store, definitions, lookup, context) is { } plan)
                {
                    plans.Add(plan);
                }
            }
        }

        if (plans.Count == 0)
        {
            return new LeftoverSiteChoiceResult(method, already);
        }

        var accepted = new List<SpanPlan>();
        foreach (var plan in plans)
        {
            accepted.Add(plan);
        }

        if (accepted.Count == 0)
        {
            return new LeftoverSiteChoiceResult(method, already);
        }

        var replacements = new Dictionary<SemanticStatement, IReadOnlyList<SemanticStatement>>();
        foreach (var plan in accepted)
        {
            replacements[plan.Store] = plan.Assigns;
            if (plan.Load is not null)
            {
                replacements[plan.Load] = [];
            }
        }

        var interiors = InteriorStores(method, accepted, definitions, lookup, context);
        if (interiors.Count > 0)
        {
            foreach (var store in interiors)
            {
                replacements[store] = [];
            }

            foreach (var load in interiors
                         .Select(store => store.Arguments[0])
                         .OfType<SemanticExpression.Local>()
                         .Select(local => LoadAssign(method, local.Id))
                         .OfType<SemanticStatement>()
                         .Distinct())
            {
                if (!UsedOutside(method, load, interiors))
                {
                    replacements[load] = [];
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = already;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (!replacements.TryGetValue(statement, out var replacement))
                {
                    statements.Add(statement);
                    continue;
                }

                statements.AddRange(replacement);
                folded++;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        Console.Error.WriteLine($"[analyst] {method.Method.Name} 宽字段={accepted.Count}");
        return new LeftoverSiteChoiceResult(
            SemanticReachability.KeepReachable(method, rewritten),
            folded);
    }

    private sealed class SpanPlan
    {
        public SemanticStatement Store { get; init; } = null!;

        public SemanticStatement? Load { get; init; }

        public string TypeName { get; init; } = "";

        public long Offset { get; init; }

        public int Width { get; init; }

        public List<InstanceFieldBinding> Fields { get; init; } = [];

        public List<SemanticStatement> Assigns { get; init; } = [];
    }

    private static List<SemanticStatement.StoreIntrinsic> InteriorStores(
        SemanticMethod method,
        List<SpanPlan> plans,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var found = new List<SemanticStatement.StoreIntrinsic>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && InsideCopiedField(store, plans, definitions, lookup, context))
                {
                    found.Add(store);
                }
            }
        }

        return found;
    }

    private static bool InsideCopiedField(
        SemanticStatement.StoreIntrinsic store,
        List<SpanPlan> plans,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (store.Name != "store.unknown"
            || store.Arguments.Length != 3
            || !SemanticConstants.TryInt64(store.Arguments[2], out var offset)
            || store.Arguments[1] is not SemanticExpression.Local destination
            || store.Arguments[0] is not SemanticExpression.Local value)
        {
            return false;
        }

        var width = store.AccessWidth;
        if (destination.Type is not TypeConstraint.ManagedValue { Type: { } type }
            || !definitions.TryGetValue(value.Id, out var defined)
            || defined is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [_, var displacement]
            }
            || !SemanticConstants.TryInt64(displacement, out var loadedOffset)
            || loadedOffset != offset
            || !TryPiece(type, offset, ref width, lookup, context, out var field))
        {
            return false;
        }

        return plans.Any(plan => plan.Assigns.Any(assign =>
            assign is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field
                {
                    Key.Name: var name,
                    Receiver: SemanticExpression.Local receiver
                }
            }
            && name == field.Key.Name
            && receiver.Id == destination.Id));
    }

    private static bool TryPiece(
        TypeKey type,
        long offset,
        ref int width,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out InstanceFieldBinding field)
    {
        field = null!;
        if (width is > 0 and < 8
            && ContainingField(type, offset, width, lookup, context) is { } known)
        {
            field = known;
            return true;
        }

        if (width > 0)
        {
            return false;
        }

        InstanceFieldBinding? found = null;
        var piece = 0;
        for (var at = Math.Max(0, offset - 16); at < offset; at++)
        {
            if (lookup.FindInstanceField(type, at, context) is not { } candidate
                || !StartsAt(lookup, type, at, context, candidate.Key))
            {
                continue;
            }

            var fieldWidth = FieldWidth(candidate.Type, lookup, context);
            var rest = at + fieldWidth - offset;
            if (rest is not (1 or 2 or 4) || at + fieldWidth <= offset)
            {
                continue;
            }

            if (found is not null)
            {
                return false;
            }

            found = candidate;
            piece = (int)rest;
        }

        if (found is null)
        {
            return false;
        }

        field = found;
        width = piece;
        return true;
    }

    private static InstanceFieldBinding? ContainingField(
        TypeKey type,
        long offset,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        for (var at = Math.Max(0, offset - 16); at < offset; at++)
        {
            if (lookup.FindInstanceField(type, at, context) is not { } field
                || !StartsAt(lookup, type, at, context, field.Key))
            {
                continue;
            }

            var fieldWidth = FieldWidth(field.Type, lookup, context);
            if (fieldWidth > width && at + fieldWidth >= offset + width)
            {
                return field;
            }
        }

        return null;
    }

    private static bool UsedOutside(
        SemanticMethod method,
        SemanticStatement load,
        List<SemanticStatement.StoreIntrinsic> interiors)
    {
        if (load is not SemanticStatement.Assign { Target: SemanticExpression.Local local })
        {
            return true;
        }

        var dropped = new HashSet<SemanticStatement>(interiors);
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (ReferenceEquals(statement, load) || dropped.Contains(statement))
                {
                    continue;
                }

                if (SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(item => item.Id == local.Id))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static SpanPlan? TrySpan(
        SemanticMethod method,
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (store.Name is not ("store.unknown" or "store.compound")
            || store.Arguments.Length != 3
            || !SemanticConstants.TryInt64(store.Arguments[2], out var offset))
        {
            return null;
        }

        var width = store.AccessWidth > 0
            ? store.AccessWidth
            : store.Name == "store.compound" ? 16 : 0;
        if (width < 8)
        {
            return null;
        }

        var origin = store.Arguments[0];
        int? loadedLocal = null;
        if (origin is SemanticExpression.Local local)
        {
            loadedLocal = local.Id;
            if (definitions.TryGetValue(local.Id, out var defined))
            {
                origin = defined;
            }
        }

        SemanticExpression? loadedBase = null;
        SemanticStatement? load = null;
        var loadedOffset = offset;
        if (origin is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var basis, var displacement]
            }
            && SemanticConstants.TryInt64(displacement, out loadedOffset))
        {
            loadedBase = basis;
            if (loadedLocal is int id)
            {
                load = LoadAssign(method, id);
                if (load is not null && UsedElsewhere(method, id, store, load))
                {
                    load = null;
                }
            }
        }

        if (loadedBase is null || loadedOffset != offset)
        {
            return null;
        }

        var source = StructAddress(loadedBase, offset, width, definitions, lookup, context);
        var target = StructAddress(store.Arguments[1], offset, width, definitions, lookup, context);
        if (source.Type is not TypeConstraint.ManagedValue { Type: { } sourceType }
            || target.Type is not TypeConstraint.ManagedValue { Type: { } targetType }
            || !SameValueType(sourceType, targetType, lookup, context)
            || lookup.UnboxedInstanceSize(sourceType, context) is not int size
            || size <= 8)
        {
            return null;
        }

        var fields = FieldsInSpan(sourceType, offset, width, lookup, context);
        if (fields.Count == 0 || !SpanCovered(fields, offset, width, lookup, context))
        {
            return null;
        }

        var evidence = store.Evidence;
        var assigns = fields.Select(field => (SemanticStatement)new SemanticStatement.Assign(
            new SemanticExpression.Field(field.Key, target, false, field.Type, evidence),
            new SemanticExpression.Field(field.Key, source, false, field.Type, evidence),
            evidence)).ToList();
        return new SpanPlan
        {
            Store = store,
            Load = load,
            TypeName = sourceType.Name,
            Offset = offset,
            Width = width,
            Fields = fields,
            Assigns = assigns
        };
    }

    private static bool SameValueType(
        TypeKey left,
        TypeKey right,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        TypeKey.SameDefinition(left, right)
        || left.Name == right.Name
            && lookup.UnboxedInstanceSize(left, context) is int size
            && lookup.UnboxedInstanceSize(right, context) == size;

    private static SemanticExpression StructAddress(
        SemanticExpression expression,
        long offset,
        int width,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var current = expression;
        if (current is SemanticExpression.Local held
            && definitions.TryGetValue(held.Id, out var defined)
            && defined is not SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" })
        {
            current = SemanticDefinitions.Deref(expression, definitions);
        }
        if (current is not SemanticExpression.Field { Receiver: { } receiver, IsStatic: false } field
            || receiver.Type is not TypeConstraint.ManagedValue { Type: { } parent }
            || !TypeKey.SameDefinition(field.Key.DeclaringType, parent)
            || lookup.UnboxedInstanceSize(parent, context) is not int size
            || size <= 8
            || lookup.FindInstanceField(parent, 0, context) is not { } first
            || first.Key.Name != field.Key.Name
            || PointedType(field.Type) is { } pointed
                && lookup.FindInstanceField(pointed, offset, context) is not null)
        {
            return current;
        }

        _ = width;
        return receiver;
    }

    private static List<InstanceFieldBinding> FieldsInSpan(
        TypeKey type,
        long offset,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var found = new List<InstanceFieldBinding>();
        var seen = new HashSet<string>();
        var end = offset + width;
        for (var at = offset; at < end; at++)
        {
            if (lookup.FindInstanceField(type, at, context) is not { } field
                || !StartsAt(lookup, type, at, context, field.Key))
            {
                continue;
            }

            var fieldWidth = FieldWidth(field.Type, lookup, context);
            if (fieldWidth <= 0 || at + fieldWidth > end + 8)
            {
                continue;
            }

            if (seen.Add(field.Key.DeclaringType.Name + "." + field.Key.Name))
            {
                found.Add(field);
            }
        }

        return found;
    }

    private static bool SpanCovered(
        List<InstanceFieldBinding> fields,
        long offset,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var end = offset + width;
        var cursor = offset;
        var leading = true;
        foreach (var field in fields)
        {
            var start = FieldStart(field, offset, end, lookup, context);
            var fieldWidth = FieldWidth(field.Type, lookup, context);
            if (start < cursor || fieldWidth <= 0)
            {
                return false;
            }

            if (!leading && start != cursor)
            {
                return false;
            }

            leading = false;
            cursor = Math.Min(end, start + fieldWidth);
        }

        return cursor == end;
    }

    private static TypeKey? PointedType(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue { Type: { } key } => key,
        _ => null
    };

    private static long FieldStart(
        InstanceFieldBinding field,
        long offset,
        long end,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        for (var at = offset; at < end; at++)
        {
            if (lookup.FindInstanceField(field.Key.DeclaringType, at, context) is { } found
                && found.Key.Name == field.Key.Name
                && StartsAt(lookup, field.Key.DeclaringType, at, context, found.Key))
            {
                return at;
            }
        }

        return end;
    }

    private static SemanticStatement? LoadAssign(SemanticMethod method, int id)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } && local.Id == id)
                {
                    return statement;
                }
            }
        }

        return null;
    }

    private static bool UsedElsewhere(
        SemanticMethod method,
        int id,
        SemanticStatement store,
        SemanticStatement load)
    {
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (ReferenceEquals(statement, store) || ReferenceEquals(statement, load))
                {
                    continue;
                }

                if (SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>().Any(local => local.Id == id))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private enum ManualKind { Spill, Element, ElementField }

    private sealed class ManualHit
    {
        public ManualKind Kind { get; init; }

        public SemanticExpression Array { get; init; } = null!;

        public SemanticExpression Index { get; init; } = null!;

        public SemanticExpression Value { get; init; } = null!;

        public InstanceFieldBinding? Field { get; init; }
    }

    private static bool StartsAt(
        IInstanceFieldLookup lookup,
        TypeKey type,
        long offset,
        TypeKey context,
        FieldKey key) =>
        offset == 0
        || lookup.FindInstanceField(type, offset - 1, context) is not { } previous
        || previous.Key != key;

    private static bool ReachesStack(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var seen = new HashSet<int>();
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                if (local.PreferredName == "sp")
                {
                    return true;
                }

                if (!seen.Add(local.Id) || !definitions.TryGetValue(local.Id, out var defined))
                {
                    return FramePointerAddressFolding.IsLostStackAllocation(current);
                }

                current = defined;
                continue;
            }

            if (FramePointerAddressFolding.IsLostStackAllocation(current))
            {
                return true;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "add" or "-" } binary)
            {
                return ReachesStack(binary.Left, definitions) || ReachesStack(binary.Right, definitions);
            }

            if (current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, _] })
            {
                current = left;
                continue;
            }

            return false;
        }

        return false;
    }

    private sealed class Site
    {
        public SemanticStatement Statement { get; init; } = null!;

        public SemanticBlock Block { get; set; } = null!;

        public bool Store { get; init; }

        public SemanticExpression Value { get; init; } = null!;

        public SemanticExpression Base { get; init; } = null!;

        public long Offset { get; init; }

        public int Width { get; init; }

        public List<InstanceFieldBinding> Fields { get; set; } = [];

        public int Question { get; set; }
    }

    private static bool TrySite(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out Site site)
    {
        site = null!;
        if (statement is SemanticStatement.StoreIntrinsic store
            && store.Name is "store.unknown" or "store.compound"
            && store.Arguments.Length == 3
            && SemanticConstants.TryInt64(store.Arguments[2], out var storeOffset)
            && TryPlace(store.Arguments[1], storeOffset, definitions, out var storeBase, out var storeAt)
            && !IsFrameBase(storeBase, definitions))
        {
            var width = WidthOf(store.AccessWidth, store.Arguments[0], lookup);
            if (width <= 0)
            {
                return false;
            }

            site = new Site
            {
                Statement = store,
                Store = true,
                Value = store.Arguments[0],
                Base = storeBase,
                Offset = storeAt,
                Width = width
            };
            return true;
        }

        if (statement is SemanticStatement.Assign
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var loadBase, var displacement]
                } load
            } assign
            && SemanticConstants.TryInt64(displacement, out var loadOffset)
            && TryPlace(loadBase, loadOffset, definitions, out var loadedBase, out var loadAt)
            && !IsFrameBase(loadedBase, definitions))
        {
            var width = load.AccessWidth > 0 ? load.AccessWidth : 0;
            if (width <= 0)
            {
                width = assign.Target.Type switch
                {
                    TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
                    TypeConstraint.Integer { Width: > 0 } integer => integer.Width / 8,
                    TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
                    _ => 0
                };
            }

            if (width <= 0)
            {
                return false;
            }

            site = new Site
            {
                Statement = assign,
                Store = false,
                Value = assign.Target,
                Base = loadedBase,
                Offset = loadAt,
                Width = width
            };
            return true;
        }

        return false;
    }

    /// <summary>
    /// 基址是本方法的栈帧（入口 sp 加减常量，或定义成那样的局部）：帧上是局部变量与 helper 对象，
    /// 不是哪个托管对象的字段——对着类布局猜字段只会把帧槽写成 <c>sp._innerException</c> 一类的假字段。
    /// </summary>
    internal static bool IsFrameBase(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var seen = new HashSet<int>();
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (FramePointerAddressFolding.IsFrameAddress(current) || current is SemanticExpression.Local { PreferredName: "sp" })
            {
                return true;
            }

            switch (current)
            {
                case SemanticExpression.Local local when seen.Add(local.Id) && definitions.TryGetValue(local.Id, out var defined):
                    current = defined;
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "-" } binary when binary.Right is SemanticExpression.Constant:
                    current = binary.Left;
                    continue;
                case SemanticExpression.Binary { Operator: "+" } binary when binary.Left is SemanticExpression.Constant:
                    current = binary.Right;
                    continue;
                // 预变址写回（stp x29, x30, [sp, #-N]!）：结果是写回后的地址。
                case SemanticExpression.RuntimeIntrinsic { Name: "arm64.store_writeback" or "arm64.address_writeback" or "ptr.add" or "arm64.add" or "arm64.sub", Arguments: [var inner, SemanticExpression.Constant] }:
                    current = inner;
                    continue;
            }

            return false;
        }

        return false;
    }

    private static int WidthOf(int accessWidth, SemanticExpression value, IInstanceFieldLookup lookup)
    {
        if (accessWidth > 0)
        {
            return accessWidth;
        }

        return value.Type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.Integer { Width: > 0 } integer => integer.Width / 8,
            TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
            TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key) ?? 0,
            _ => 0
        };
    }

    /// <summary>
    /// writeback、指针加法和负位移先收成「对象 + 有效位移」，再查字段表。
    /// 基址已经有类型时只查这个类型；查不到才看方法里出现过的其他类型。
    /// </summary>
    private static bool TryPlace(
        SemanticExpression destination,
        long displacement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression baseExpression,
        out long offset)
    {
        baseExpression = destination;
        offset = displacement;
        if (offset is >= 0 and <= 4096)
        {
            return true;
        }

        var seen = new HashSet<int>();
        for (var depth = 0; depth < 6; depth++)
        {
            var current = baseExpression;
            if (current is SemanticExpression.Local local
                && seen.Add(local.Id)
                && definitions.TryGetValue(local.Id, out var defined))
            {
                current = defined;
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Arguments: [var inner, var delta]
                } intrinsic
                && intrinsic.Name is "arm64.store_writeback" or "arm64.address_writeback" or "ptr.add" or "arm64.add" or "arm64.sub"
                && SemanticConstants.TryInt64(delta, out var extra))
            {
                offset += intrinsic.Name == "arm64.sub" ? -extra : extra;
                baseExpression = inner;
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "+" or "add", Left: var addedTo, Right: var addend }
                && SemanticConstants.TryInt64(addend, out var added))
            {
                offset += added;
                baseExpression = addedTo;
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "-", Left: var minuend, Right: var subtrahend }
                && SemanticConstants.TryInt64(subtrahend, out var subtracted))
            {
                offset -= subtracted;
                baseExpression = minuend;
                continue;
            }

            break;
        }

        return offset is >= 0 and <= 4096;
    }

    private static List<InstanceFieldBinding> FieldsOnBase(
        Site site,
        List<TypeKey> types,
        IInstanceFieldLookup lookup,
        TypeKey context,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        // 数组类型的基址上没有元数据字段：位移要么落在 Il2CppArray 头里，要么是元素区里的内部指针
        // （MeshUtility.Area 的游标 `p = points + 36; p += 8` 指着第 i 颗元素的 y）。拿方法里出现过的类型去对位移，
        // 会把它猜成某个 Vector2 的 x（`array.x`）。
        if (ManagedArrayType.IsArray(site.Base.Type))
        {
            return [];
        }

        // 基址的类型是已知的：这段字节就在这个类型里，自己的字段对不上（跨字段的宽写）也不能去别的类型里找一个位移相同的字段。
        // （擦掉的 object 不算已知。）
        if (site.Base.Type is TypeConstraint.ManagedValue { Type: var value })
        {
            // 值类型局部上的位移是未装箱的。
            return lookup.ValueTypeInstanceFields(value, context) is { } unboxed
                ? [.. unboxed
                    .Where(field => field.Offset == site.Offset && FieldWidth(field.Type, lookup, context) == site.Width && Compatible(field.Type, site.Value.Type))
                    .Select(field => new InstanceFieldBinding(field.Key, field.Type))]
                : [];
        }

        if (Owner(site.Base) is { } owner)
        {
            var own = Fields(site, [owner], lookup, context);
            if (own.Count > 0)
            {
                return own;
            }

            // 静态类型是基类、字段在派生类上：以前拿「方法里出现过的派生类」对位移（猜）。现在由类型测试证明：
            // VirtualDispatchFolding.TypeFlow 在测试成功边上把以形参为基址的读写写成 `(D)param`，访存解析按 D 解（`operation is
            // UnityWebRequestAsyncOperation` 之后的 webRequest）；没有测试证明的不解。
            if (owner is not { Namespace: "System", Name: "Object" } && !FactDbSemanticAdapters.IsBareTypeParameter(owner))
            {
                return [];
            }

            // 共享实现里擦成 object 的 T，或已经定成类型形参（<c>G g = CreateInstance&lt;G&gt;()</c>）：T 的实参只能是约束类的派生，字段就在约束类上。
            if (lookup is FactDbSemanticAdapters facts
                && Fields(site, [.. facts.ClassConstraintsInScope(method.Method)], lookup, context) is { Count: > 0 } constrained)
            {
                return constrained;
            }
        }

        // 基址自己还没有类型，但同一个指针上已经有写好的字段。
        // 声明类型沿这个指针传递；两种声明类型叠在同一指针上就不用。
        if (SamePointerType(method, site.Base, definitions) is { } proven)
        {
            var own = Fields(site, [proven], lookup, context);
            if (own.Count > 0)
            {
                return own;
            }
        }

        // 基址没有类型：以前拿「方法里出现过的类型」去对位移、唯一就写成字段（自注「这是猜的」），11-19 删掉——
        // 对照里猜错的写成了别的对象上的字段（静默错码），猜对的都有别的证据可走。
        return [];
    }

    /// <summary>
    /// 同一个局部或形参上，已经解析出来的字段属于哪一个声明类型。
    /// 只认接收者本身，以及抄写成这个局部 / 形参的那一层。出现第二种声明类型就放弃。
    /// </summary>
    private static TypeKey? SamePointerType(
        SemanticMethod method,
        SemanticExpression baseExpression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (PointerRoot(baseExpression, definitions) is not { } root)
        {
            return null;
        }

        TypeKey? found = null;
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
            {
                continue;
            }

            if (PointerRoot(receiver, definitions) is not { } fieldRoot || fieldRoot != root)
            {
                continue;
            }

            var declaring = field.Key.DeclaringType;
            if (found is not { } soFar)
            {
                found = declaring;
                continue;
            }

            if (!soFar.Equals(declaring) && !TypeKey.SameDefinition(soFar, declaring))
            {
                return null;
            }
        }

        return found;
    }

    private readonly record struct PointerRootKey(bool Parameter, int Id);

    private static PointerRootKey? PointerRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        var seen = new HashSet<int>();
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is SemanticExpression.Parameter parameter)
            {
                return new PointerRootKey(true, parameter.Index);
            }

            if (current is not SemanticExpression.Local local)
            {
                return null;
            }

            if (!seen.Add(local.Id)
                || !definitions.TryGetValue(local.Id, out var defined)
                || defined is not (SemanticExpression.Local or SemanticExpression.Parameter))
            {
                return new PointerRootKey(false, local.Id);
            }

            current = defined;
        }

        return current is SemanticExpression.Local last
            ? new PointerRootKey(false, last.Id)
            : null;
    }

    private static TypeKey? Owner(SemanticExpression expression) => expression.Type switch
    {
        TypeConstraint.ManagedReference { Type: { } type } => type,
        TypeConstraint.ManagedValue { Type: { } type } => type,
        _ => null
    };

    private static List<InstanceFieldBinding> Fields(
        Site site,
        List<TypeKey> types,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var found = new List<InstanceFieldBinding>();
        var seen = new HashSet<string>();
        foreach (var type in types)
        {
            if (lookup.FindInstanceField(type, site.Offset, context) is not { } field)
            {
                continue;
            }

            if (site.Offset > 0
                && lookup.FindInstanceField(type, site.Offset - 1, context) is { } previous
                && previous.Key == field.Key)
            {
                continue;
            }

            var width = FieldWidth(field.Type, lookup, context);
            if (width != site.Width || !Compatible(field.Type, site.Value.Type))
            {
                continue;
            }

            var name = field.Key.DeclaringType.Name + "." + field.Key.Name;
            if (seen.Add(name))
            {
                found.Add(field);
            }
        }

        return found.Take(6).ToList();
    }

    private static bool Compatible(TypeConstraint field, TypeConstraint value)
    {
        if (value is TypeConstraint.Unknown)
        {
            return true;
        }

        return (field, value) switch
        {
            (TypeConstraint.ManagedReference { Type: { } left }, TypeConstraint.ManagedReference { Type: { } right }) =>
                TypeKey.SameDefinition(left, right) || left.Name is "Object" || right.Name is "Object",
            (TypeConstraint.ManagedReference, TypeConstraint.ManagedReference) => true,
            // 宽度以指令为准（调用方已经比过访问宽和字段宽）：整数值的类型宽是推断来的（`str x8, [p, #24]` 写 ulong，x8 定成了 int）。
            (TypeConstraint.Integer, TypeConstraint.Integer) => true,
            (TypeConstraint.Float { Width: var left }, TypeConstraint.Float { Width: var right }) => left == right,
            (TypeConstraint.ManagedValue { Type: { } left }, TypeConstraint.ManagedValue { Type: { } right }) =>
                TypeKey.SameDefinition(left, right),
            (TypeConstraint.Integer, TypeConstraint.Enum) => true,
            (TypeConstraint.Enum, TypeConstraint.Integer) => true,
            _ => false
        };
    }

    private static int FieldWidth(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) => type switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        TypeConstraint.Integer { Width: > 0 } integer => integer.Width / 8,
        TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
        TypeConstraint.Enum { Underlying.Width: > 0 } enumerated => enumerated.Underlying.Width / 8,
        TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key, context) ?? 0,
        _ => 0
    };

    /// <summary>字段声明在基址静态类型的派生类上（<c>operation is UnityWebRequestAsyncOperation</c> 之后读它的 webRequest）：源码里要先转到那个类。</summary>
    private static SemanticExpression Downcast(SemanticExpression basis, TypeKey declaring, IInstanceFieldLookup lookup, TypeKey context) =>
        basis.Type is TypeConstraint.ManagedReference { Type: { } owner }
        && !TypeKey.SameDefinition(owner, declaring)
        && lookup.IsAssignableTo(owner, declaring, context) != true
        && lookup.IsAssignableTo(declaring, owner, context) == true
            ? new SemanticExpression.Unary("cast", basis, new TypeConstraint.ManagedReference(declaring, basis.Evidence), basis.Evidence)
            : basis;

    private static SemanticStatement Rewrite(Site site, InstanceFieldBinding field, IInstanceFieldLookup lookup, TypeKey context)
    {
        var access = new SemanticExpression.Field(
            field.Key,
            Downcast(site.Base, field.Key.DeclaringType, lookup, context),
            false,
            field.Type,
            site.Statement.Evidence);
        return site.Store
            ? new SemanticStatement.Assign(access, site.Value, site.Statement.Evidence)
            : site.Statement is SemanticStatement.Assign assign
                ? assign with { Value = access }
                : site.Statement;
    }

    private sealed record FieldFact(string Name, long Offset, int Width, InstanceFieldBinding Binding);

    private static List<FieldFact> FieldTable(
        TypeKey type,
        IInstanceFieldLookup lookup,
        TypeKey context,
        Dictionary<TypeKey, List<FieldFact>> cache)
    {
        if (cache.TryGetValue(type, out var cached))
        {
            return cached;
        }

        var value = lookup.IsValueType(type, context) == true;
        var size = lookup.UnboxedInstanceSize(type, context);
        var start = value || size is not null ? 0L : 16L;
        var limit = size ?? (value ? 64 : 96);
        if (!value && size is null)
        {
            limit += 16;
        }

        var found = new List<FieldFact>();
        var seen = new HashSet<string>();
        var empty = 0;
        for (var at = start; at < limit && found.Count < 8; at++)
        {
            if (lookup.FindInstanceField(type, at, context) is not { } field
                || !StartsAt(lookup, type, at, context, field.Key))
            {
                if (++empty > 16 && found.Count > 0)
                {
                    break;
                }

                continue;
            }

            empty = 0;
            var width = FieldWidth(field.Type, lookup, context);
            if (seen.Add(field.Key.Name))
            {
                found.Add(new FieldFact(field.Key.Name, at, width, field));
            }

            at += Math.Max(width, 4) - 1;
        }

        cache[type] = found;
        return found;
    }

    private static Dictionary<string, TypeKey> CollectAppearingTypes(SemanticMethod method)
    {
        var found = new Dictionary<string, TypeKey>(StringComparer.Ordinal);
        void Add(TypeConstraint? type)
        {
            TypeKey? key = type switch
            {
                TypeConstraint.ManagedValue { Type: { } value } => value,
                TypeConstraint.ManagedReference { Type: { } reference } => reference,
                _ => null
            };
            if (key is not { } named || named.Name is "Object" or "ValueType" or "Void" or "String" or "Int32")
            {
                return;
            }

            found.TryAdd(named.FullName, named);
        }

        foreach (var parameter in method.Parameters)
        {
            Add(parameter.Type);
        }

        Add(method.ReturnType);
        foreach (var expression in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            Add(expression.Type);
            if (expression is SemanticExpression.Field field)
            {
                Add(new TypeConstraint.ManagedValue(field.Key.DeclaringType, field.Evidence));
            }

            if (expression is SemanticExpression.Call { Method: { } called })
            {
                Add(new TypeConstraint.ManagedValue(called.DeclaringType, expression.Evidence));
            }
        }

        return found;
    }

    internal readonly record struct ListedField(TypeKey Type, InstanceFieldBinding Field);

    /// <summary>
    /// 本方法已经出现过的类型里，这个位移、这个宽度对得上的字段。
    /// 超过 8 个就整组不列。
    /// </summary>
    internal static List<ListedField> ExactMatches(
        SemanticMethod method,
        long offset,
        int accessWidth,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var found = new List<ListedField>();
        if (accessWidth <= 0)
        {
            return found;
        }

        foreach (var type in CollectAppearingTypes(method).Values.Take(64))
        {
            if (lookup.FindInstanceField(type, offset, context) is not { } field)
            {
                continue;
            }

            if (offset > 0
                && lookup.FindInstanceField(type, offset - 1, context) is { } previous
                && previous.Key == field.Key)
            {
                continue;
            }

            var width = FieldWidth(field.Type, lookup, context);
            if (width != accessWidth)
            {
                continue;
            }

            found.Add(new ListedField(type, field));
            if (found.Count > 8)
            {
                return [];
            }
        }

        return found;
    }

    internal static SemanticExpression? FieldFromListed(
        SemanticMethod method,
        SemanticExpression baseExpression,
        long offset,
        int accessWidth,
        string choice,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        var matches = ExactMatches(method, offset, accessWidth, lookup, context);
        if (matches.Count == 0 || string.IsNullOrWhiteSpace(choice))
        {
            return null;
        }

        var (typeName, leaf) = SplitChoice(choice.Trim());
        var hits = matches
            .Where(item => string.Equals(item.Field.Key.Name, leaf, StringComparison.Ordinal)
                && (typeName is null || TypeListed(item.Type, typeName)))
            .ToList();
        if (hits.Count != 1)
        {
            return null;
        }

        var hit = hits[0];
        return new SemanticExpression.Field(
            hit.Field.Key,
            baseExpression,
            false,
            hit.Field.Type,
            evidence);
    }

    private static (string? TypeName, string Leaf) SplitChoice(string choice)
    {
        var splitAt = choice.IndexOf("::", StringComparison.Ordinal);
        if (splitAt > 0 && splitAt < choice.Length - 2)
        {
            return (choice[..splitAt].Trim(), choice[(splitAt + 2)..].Trim());
        }

        var dot = choice.LastIndexOf('.');
        if (dot > 0 && dot < choice.Length - 1)
        {
            return (choice[..dot].Trim(), choice[(dot + 1)..].Trim());
        }

        return (null, choice);
    }

    private static bool TypeListed(TypeKey type, string name) =>
        string.Equals(type.FullName, name, StringComparison.Ordinal)
        || string.Equals(type.Name, name, StringComparison.Ordinal)
        || string.Equals(type.ToString(), name, StringComparison.Ordinal);

    private readonly record struct FlatField(string TypeName, string Name, long Offset, int Width);

    private static void CollectFlats(
        TypeKey type,
        string typeName,
        string prefix,
        long shift,
        int depth,
        IInstanceFieldLookup lookup,
        TypeKey context,
        Dictionary<TypeKey, List<FieldFact>> tables,
        List<FlatField> into)
    {
        if (depth > 1 || into.Count > 24)
        {
            return;
        }

        foreach (var field in FieldTable(type, lookup, context, tables))
        {
            if (field.Width <= 0 || into.Count > 24)
            {
                continue;
            }

            var name = prefix.Length == 0 ? field.Name : prefix + "." + field.Name;
            into.Add(new FlatField(typeName, name, shift + field.Offset, field.Width));
            if (depth == 0
                && field.Width <= 16
                && field.Binding.Type is TypeConstraint.ManagedValue { Type: { } inner })
            {
                CollectFlats(inner, typeName, name, shift + field.Offset, depth + 1, lookup, context, tables, into);
            }
        }
    }

    private static LeftoverSiteChoiceResult ApplyUnassignedPairs(
        SemanticMethod method,
        IInstanceFieldLookup lookup)
    {
        var tables = new Dictionary<TypeKey, List<FieldFact>>();
        var context = method.Method.DeclaringType;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.StoreIntrinsic store
                    && TryUnassignedPair(method, store, lookup, context, tables) is { } paired)
                {
                    statements.AddRange(paired);
                    changed = true;
                    folded++;
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new LeftoverSiteChoiceResult(method, 0)
            : new LeftoverSiteChoiceResult(SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    /// <summary>
    /// 位移丢掉的 <c>store.compound(a, b, this)</c>。声明类型上还没写过、宽度又能接上的字段若恰好是这两笔，按起点写回去。
    /// </summary>
    private static ImmutableArray<SemanticStatement>? TryUnassignedPair(
        SemanticMethod method,
        SemanticStatement.StoreIntrinsic store,
        IInstanceFieldLookup lookup,
        TypeKey context,
        Dictionary<TypeKey, List<FieldFact>> tables)
    {
        if (store.Arguments.Length != 3
            || store.Arguments[2] is not SemanticExpression.Parameter receiver)
        {
            return null;
        }

        var widths = new[] { WidthOf(0, store.Arguments[0], lookup), WidthOf(0, store.Arguments[1], lookup) };
        if (widths[0] <= 0 || widths[1] <= 0)
        {
            return null;
        }

        var assigned = new HashSet<string>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field
                    {
                        Receiver: SemanticExpression.Parameter parameter
                    } field
                }
                && string.Equals(parameter.Name, "this", StringComparison.Ordinal))
            {
                assigned.Add(field.Key.Name);
            }
        }

        var open = FieldTable(method.Method.DeclaringType, lookup, context, tables)
            .Where(field => field.Width == widths[0] || field.Width == widths[1])
            .Where(field => !assigned.Contains(field.Name))
            .OrderBy(field => field.Offset)
            .ToList();
        if (open.Count != 2 || open[0].Width != widths[0] || open[1].Width != widths[1])
        {
            return null;
        }

        if (open[1].Offset != open[0].Offset + open[0].Width)
        {
            return null;
        }

        return
        [
            new SemanticStatement.Assign(
                new SemanticExpression.Field(open[0].Binding.Key, receiver, false, open[0].Binding.Type, store.Evidence),
                store.Arguments[0],
                store.Evidence),
            new SemanticStatement.Assign(
                new SemanticExpression.Field(open[1].Binding.Key, receiver, false, open[1].Binding.Type, store.Evidence),
                store.Arguments[1],
                store.Evidence)
        ];
    }

    private static string TypeName(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key.Name,
        TypeConstraint.ManagedValue { Type: { } key } => key.Name,
        TypeConstraint.Integer => "int",
        TypeConstraint.Float => "float",
        TypeConstraint.Enum { Type: { } key } => key.Name,
        _ => "未知"
    };

    private readonly record struct OpenField(InstanceFieldBinding Field, long Offset, int Width, int Index);

    private readonly record struct ArraySite(
        SemanticStatement Statement,
        SemanticExpression.RuntimeIntrinsic? Load,
        SemanticExpression Slot,
        SemanticExpression? Value = null);

}
