using System.Collections.Immutable;
using Khymics.Decompiler.Analysis.Origins;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 由来源引擎驱动的落地（docs/ORIGIN_ENGINE.md ③ 的起步）：降层刚出来、语句与指令还一一对应时，把引擎说得清地址的内存写按**字节区间**落到存储上。
/// 目前接管的是静态存储块上的清零：<c>klass-&gt;static_fields + 位移</c> 落在值类型静态字段里的零写 / <c>memset</c>，按字段内的字节区间累积——
/// 盖满整颗就是 <c>T.f = default</c>，只盖住几个叶子就是那几个叶子清零，切进标量中间的原样留下。
///
/// 为什么不留给后面的趟：旧链里一条 32 字节的写按「起点上的那个字段」落成一次字段赋值，其余字节的清零就丢了（静默错码）；
/// 16 字节的认不出留成残留；<c>memset</c> 没有人管。三处各切一截，合不回整颗赋值（game_10 BattleData.InitLeveldata）。
/// 这里只用三样事实：地址的线性形、根的定性（静态存储块属于哪个类）、metadata 的字段布局。
/// </summary>
public static class OriginMaterialization
{
    private static readonly bool Trace = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ORIGINS") == "1";

    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null || OriginScope.Current is not { } facts || OriginScope.CurrentTypes is not { } types)
        {
            return method;
        }

        // 帧上的整块拷贝快照先转发：从快照里再拷出去的直接取自源，下面才认得出源是哪颗值。
        method = OriginSnapshotForwarding.Apply(method, facts, types, Trace);
        var resolver = new AccessPathResolver(lookup, method.Method.DeclaringType);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var output = new List<SemanticStatement>(block.Statements.Length);
            var pending = new List<Zeroing>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (ZeroedStatic(statement, facts, types) is var (field, start, width))
                {
                    var zeroing = pending.Find(item => FieldKey.SameDefinition(item.Field.Key, field.Key));
                    if (zeroing is null)
                    {
                        pending.Add(zeroing = new Zeroing(field));
                    }

                    zeroing.Ranges.Add((start, start + width));
                    zeroing.Originals.Add(statement);
                    continue;
                }

                if (pending.Count > 0 && Interferes(statement))
                {
                    changed |= Flush(pending, output, resolver, lookup, method);
                }

                if (CopiedStatic(statement, facts, types, resolver, lookup, method) is { } copied)
                {
                    output.Add(copied);
                    changed = true;
                    continue;
                }

                output.Add(statement);
            }

            changed |= Flush(pending, output, resolver, lookup, method);
            if (changed)
            {
                rewritten[block.Id] = block with { Statements = [.. output] };
            }
        }

        return rewritten.Count == 0
            ? method
            : AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block)));
    }

    /// <summary>对一个值类型静态字段的清零：字段、已经写成零的字节区间、原来的语句（落不成时原样放回）。</summary>
    private sealed class Zeroing(InstanceFieldBinding field)
    {
        public InstanceFieldBinding Field { get; } = field;

        public List<(long Start, long End)> Ranges { get; } = [];

        public List<SemanticStatement> Originals { get; } = [];
    }

    /// <summary>
    /// 这条语句是不是往某个值类型静态字段里写零：全零的 <c>store.*</c>（按访存点问引擎地址）或 <c>memset(地址, 0, n)</c>。
    /// 给出字段、字段内的起点和字节数。
    /// </summary>
    private static (InstanceFieldBinding Field, long Start, long Width)? ZeroedStatic(SemanticStatement statement, OriginFacts facts, OriginTypes types)
    {
        LinearForm? address;
        long width;
        switch (statement)
        {
            case SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store:
            {
                var values = store.ValueCount > 0 && store.ValueCount < store.Arguments.Length
                    ? store.ValueCount
                    : store.Arguments.Length - (store.Arguments.Length >= 3 && store.Arguments[^1] is SemanticExpression.Constant ? 2 : 1);
                if (values <= 0 || !store.Arguments.Take(values).All(IsZero) || SiteOf(store.Evidence, facts) is not { } site || site.Size <= 0)
                {
                    return null;
                }

                address = site.Address;
                width = site.Size;
                break;
            }

            case SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memset", Arguments: [var target, var filled, var length] }
            } when IsZero(filled) && SemanticConstants.TryInt64(length, out var bytes) && bytes > 0:
                address = OriginScope.FormOf(target);
                width = bytes;
                break;
            default:
                return null;
        }

        if (address is null
            || facts.Classify(address) is not { Kind: AddressKind.Rooted } rooted
            || types.TypeOf(rooted.Base) is not { Runtime: RuntimeKind.StaticStorage, Subject: { } holder }
            || types.StaticFieldCovering(holder, rooted.Offset) is not var (field, inner)
            || field.Type is not TypeConstraint.ManagedValue)
        {
            return null;
        }

        return (field, inner, width);
    }

    /// <summary>
    /// <c>memcpy(目的, 源, n)</c> 的一头或两头是静态存储块里一颗正好 n 字节的值（整个值类型静态字段，或它里面的一个值类型字段）：
    /// 那一头换成这颗值的存储本身（值类型左值出现在地址位置上就是它的存储，和帧上的值类型局部同一约定）；两头都是就是一次赋值。
    /// 另一头在帧上的，等帧变量恢复出局部之后由整块拷贝的折叠收成赋值——这里先把静态这一头钉成字段，不让它再被当成「0 号静态字段 + 位移」。
    /// </summary>
    private static SemanticStatement? CopiedStatic(
        SemanticStatement statement,
        OriginFacts facts,
        OriginTypes types,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        SemanticMethod method)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic { Name: "call.memcpy" or "call.memmove", Arguments: [var target, var source, var length] } copy
            } expression
            || !SemanticConstants.TryInt64(length, out var size)
            || size is <= 0 or > int.MaxValue)
        {
            return null;
        }

        var to = StaticValue(target, (int)size, facts, types, resolver, lookup, method, copy.Evidence);
        var from = StaticValue(source, (int)size, facts, types, resolver, lookup, method, copy.Evidence);
        if (Trace)
        {
            // 只读：每次整块拷贝两头的地址按来源是什么（落不成的看这里缺哪个事实）。
            string Side(SemanticExpression operand) =>
                OriginScope.FormOf(operand) is { } form
                    ? $"{facts.Describe(form)} [{(facts.Classify(form) is { Kind: AddressKind.Rooted } rooted ? types.TypeOf(rooted.Base).ToString() : facts.Classify(form).Kind.ToString())}]"
                    : "?";
            Console.Error.WriteLine($"[origin-copy] {method.Method.Name} {size} 字节：目的 {Side(target)} ← 源 {Side(source)}");
        }

        if (to is null && from is null)
        {
            return null;
        }

        if (to is { Type: TypeConstraint.ManagedValue { Type: var targetType } }
            && from is { Type: TypeConstraint.ManagedValue { Type: var sourceType } }
            && TypeKey.SameDefinition(targetType, sourceType)
            && targetType.Equals(sourceType))
        {
            if (Trace)
            {
                Console.Error.WriteLine($"[origin-land] {method.Method} 两颗值的存储之间整块拷贝 {size} 字节 → 赋值");
            }

            return new SemanticStatement.Assign(to, from, copy.Evidence);
        }

        if (Trace)
        {
            Console.Error.WriteLine($"[origin-land] {method.Method} memcpy 的{(to is not null ? "目的" : "源")}是一颗 {size} 字节的值的存储（静态字段 / 按地址传入的形参）");
        }

        return expression with { Value = copy with { Arguments = [to ?? target, from ?? source, length] } };
    }

    /// <summary>地址表达式指着静态存储块里一颗正好 <paramref name="size"/> 字节的值类型的值：给出它的存储（静态字段，或往里的字段链）。</summary>
    private static SemanticExpression? StaticValue(
        SemanticExpression address,
        int size,
        OriginFacts facts,
        OriginTypes types,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        SemanticMethod method,
        EvidenceSet evidence)
    {
        if (OriginScope.FormOf(address) is not { } form || facts.Classify(form) is not { Kind: AddressKind.Rooted } rooted)
        {
            return null;
        }

        // 按地址传入的值类型形参（AAPCS64 B.4 的调用方拷贝）：整颗就是形参本身，里面正好 size 字节的值类型字段按布局取。
        if (types.TypeOf(rooted.Base) is { Runtime: RuntimeKind.ValuePointer, Subject: { } pointee }
            && types.ParameterOf(rooted.Base) is { Type: TypeConstraint.ManagedValue declared } parameter)
        {
            if (rooted.Offset == 0 && lookup.UnboxedInstanceSize(pointee, method.Method.DeclaringType) == size)
            {
                return new SemanticExpression.Parameter(parameter.Index, parameter.Name, declared, evidence);
            }

            var pointer = new SemanticExpression.Parameter(parameter.Index, parameter.Name, new TypeConstraint.ManagedByRef(pointee, evidence), evidence);
            resolver.AccessBytes = size;
            try
            {
                return resolver.Resolve(new LinearAddress(pointer, [], rooted.Offset), new TypeConstraint.Unknown(evidence), evidence, out _)
                    is { Type: TypeConstraint.ManagedValue { Type: var member } } inValue
                    && lookup.UnboxedInstanceSize(member, method.Method.DeclaringType) == size
                        ? inValue
                        : null;
            }
            finally
            {
                resolver.AccessBytes = 0;
            }
        }

        if (types.TypeOf(rooted.Base) is not { Runtime: RuntimeKind.StaticStorage, Subject: { } holder }
            || types.StaticFieldCovering(holder, rooted.Offset) is not var (field, inner)
            || field.Type is not TypeConstraint.ManagedValue { Type: var owner })
        {
            return null;
        }

        var storage = new SemanticExpression.Field(field.Key, null, true, field.Type, evidence);
        if (inner == 0 && lookup.UnboxedInstanceSize(owner, method.Method.DeclaringType) == size)
        {
            return storage;
        }

        // 往里：字段内位移上正好一颗 size 字节的值类型字段。
        resolver.AccessBytes = size;
        try
        {
            return resolver.Resolve(new LinearAddress(storage, [], inner), new TypeConstraint.Unknown(evidence), evidence, out _)
                is { Type: TypeConstraint.ManagedValue { Type: var nested } } inside
                && lookup.UnboxedInstanceSize(nested, method.Method.DeclaringType) == size
                    ? inside
                    : null;
        }
        finally
        {
            resolver.AccessBytes = 0;
        }
    }

    /// <summary>语句的证据里的指令地址上正好一个写访存点。</summary>
    private static MemorySite? SiteOf(EvidenceSet evidence, OriginFacts facts)
    {
        MemorySite? found = null;
        foreach (var item in evidence.Items)
        {
            if (item.SourceKind != EvidenceSourceKind.Instruction || item.AddressStart is not { } address)
            {
                continue;
            }

            foreach (var site in facts.SitesAt(address))
            {
                if (!site.IsStore)
                {
                    continue;
                }

                if (found is not null && !ReferenceEquals(found, site))
                {
                    return null;
                }

                found = site;
            }
        }

        return found;
    }

    /// <summary>
    /// 累积着的清零遇到这条语句要不要先落地：只有给局部赋纯算术值、或读运行时结构（klass / 静态存储块的指针）的赋值不碍事；
    /// 别的语句（读内存、调用、写、分支）都可能看到写了一半的字段，先把已经写的落下去。
    /// </summary>
    private static bool Interferes(SemanticStatement statement)
    {
        if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value })
        {
            return true;
        }

        foreach (var node in SemanticExpressionWalk.All(value))
        {
            switch (node)
            {
                case SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                    or SemanticExpression.Binary or SemanticExpression.Unary:
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: var name } when name.StartsWith("metadata.", StringComparison.Ordinal):
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound" } load
                    when OriginScope.KindOf(load) is { Runtime: not null }:
                    continue;
                default:
                    return true;
            }
        }

        return false;
    }

    private static bool Flush(
        List<Zeroing> pending,
        List<SemanticStatement> output,
        AccessPathResolver resolver,
        IInstanceFieldLookup lookup,
        SemanticMethod method)
    {
        var changed = false;
        foreach (var zeroing in pending)
        {
            if (Landed(zeroing, resolver, lookup, method) is { } landed)
            {
                output.AddRange(landed);
                changed = true;
            }
            else
            {
                output.AddRange(zeroing.Originals);
            }
        }

        pending.Clear();
        return changed;
    }

    /// <summary>
    /// 把累积的零字节区间落成赋值：盖满整颗值（空档只能是填充）→ <c>T.f = default</c>；否则每段区间里的叶子字段各清零。
    /// 区间切进标量中间、布局量不出时为 null（原样放回）。
    /// </summary>
    private static List<SemanticStatement>? Landed(Zeroing zeroing, AccessPathResolver resolver, IInstanceFieldLookup lookup, SemanticMethod method)
    {
        if (zeroing.Field.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || lookup.UnboxedInstanceSize(owner, method.Method.DeclaringType) is not (> 0 and var size))
        {
            return null;
        }

        var evidence = zeroing.Originals[^1].Evidence;
        var storage = new SemanticExpression.Field(zeroing.Field.Key, null, true, zeroing.Field.Type, evidence);
        var merged = Merged(zeroing.Ranges);
        if (merged.Any(range => range.Start < 0 || range.End > size))
        {
            return null;
        }

        if (Covers(merged, owner, size, resolver))
        {
            if (Trace)
            {
                Console.Error.WriteLine($"[origin-land] {method.Method} 静态字段 {zeroing.Field.Key.Name} 整颗清零（{zeroing.Originals.Count} 条写，{size} 字节）");
            }

            return [new SemanticStatement.Assign(storage, new SemanticExpression.RuntimeIntrinsic("Default", [], zeroing.Field.Type, evidence), evidence)];
        }

        var statements = new List<SemanticStatement>();
        foreach (var (start, end) in merged)
        {
            if (end - start > int.MaxValue || resolver.LeavesInSpan(owner, start, (int)(end - start)) is not { Count: > 0 } leaves)
            {
                return null;
            }

            foreach (var chain in leaves)
            {
                SemanticExpression target = storage;
                foreach (var step in chain)
                {
                    target = new SemanticExpression.Field(step.Key, target, false, step.Type, evidence);
                }

                statements.Add(new SemanticStatement.Assign(target, ZeroOf(target.Type, evidence), evidence));
            }
        }

        if (Trace)
        {
            Console.Error.WriteLine($"[origin-land] {method.Method} 静态字段 {zeroing.Field.Key.Name} 清零 {statements.Count} 个叶子（{zeroing.Originals.Count} 条写）");
        }

        return statements;
    }

    private static List<(long Start, long End)> Merged(List<(long Start, long End)> ranges)
    {
        var merged = new List<(long Start, long End)>();
        foreach (var range in ranges.OrderBy(range => range.Start))
        {
            if (merged.Count > 0 && range.Start <= merged[^1].End)
            {
                merged[^1] = (merged[^1].Start, Math.Max(merged[^1].End, range.End));
            }
            else
            {
                merged.Add(range);
            }
        }

        return merged;
    }

    /// <summary>零区间合起来盖住了整颗值：没盖到的字节都是布局里的填充。</summary>
    private static bool Covers(List<(long Start, long End)> merged, TypeKey owner, int size, AccessPathResolver resolver)
    {
        long at = 0;
        foreach (var (start, end) in merged)
        {
            if (start > at && !resolver.IsPadding(owner, at, start))
            {
                return false;
            }

            at = Math.Max(at, end);
        }

        return at >= size || resolver.IsPadding(owner, at, size);
    }

    private static SemanticExpression ZeroOf(TypeConstraint type, EvidenceSet evidence) => type switch
    {
        TypeConstraint.Float => HfaValuePacking.Zero(type, evidence),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => new SemanticExpression.Constant(null, type, evidence),
        TypeConstraint.ManagedValue => new SemanticExpression.RuntimeIntrinsic("Default", [], type, evidence),
        _ => new SemanticExpression.Constant(0L, type, evidence)
    };

    private static bool IsZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant
        && (constant.Value is null
            || SemanticConstants.TryInt64(constant, out var bits) && bits == 0
            || constant.Value is System.Numerics.BigInteger { IsZero: true }
            || constant.Value is UInt128 wide && wide == UInt128.Zero
            || constant.Value is Int128 signed && signed == Int128.Zero);
}
