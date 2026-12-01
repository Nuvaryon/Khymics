using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record NestedValueFieldFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 偏移落在值类型字段内部的读写：<c>ldr x8, [this, #120]</c>，而 <c>this</c> 上 112 处是
/// 24 字节的结构体字段 <c>price</c>——源码是 <c>this.price.hiddenValue</c>。
///
/// 按字段起点查表只认字段开头，这类访问留成 <c>load.unknown(this, 120)</c> /
/// <c>store.unknown(v, this, 120)</c>。这里先问「哪个值类型字段包住了这个偏移」，再在那个
/// 字段的类型里按相对偏移找子字段，可以递归几层。只有子字段起点正好对上、宿主类型已知
/// 时才折；对不上就原样留下。宽 SIMD 从同构尾巴中间起读时绑到起点字段，
/// <c>load.compound_part</c> 再按相邻关系拆。与 Unity / metadata 版本无关。
/// </summary>
public static class NestedValueFieldFolding
{
    private const int MaximumDepth = 4;

    /// <summary><c>IL2CPP_TRACE_LANEDROP=1</c>：一次写收成了字段赋值，按指令宽度盖住的叶子里却有没写到的（<c>[store-drop]</c>，只打印）。</summary>
    private static readonly bool TraceLaneDrop = Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANEDROP") == "1";

    public static NestedValueFieldFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new NestedValueFieldFoldingResult(method, 0);
        }

        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        var stability = new Lazy<SemanticValueStability>(() => new SemanticValueStability(method));
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        AccessPathFolding.ComputedStoreSlicer? slicer = null;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (IsEmptyStructZero(statement, lookup, context)
                    || IsRedundantPaddingZero(
                        statement,
                        method,
                        block,
                        index,
                        lookup,
                        context,
                        definitions))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (TryNestedPairStore(statement, lookup, context, definitions, stability, block.Id, index) is { } pair)
                {
                    folded += 2;
                    changed = true;
                    statements.Add(pair.First);
                    statements.Add(pair.Second);
                    continue;
                }

                if (TryWideHeadCopy(statement, lookup, context) is { } wide)
                {
                    folded++;
                    changed = true;
                    // x0:x1 的另一半（偏移 8 起的字段）紧挨着从同一颗值拷过来：两句合起来就是整颗赋值。
                    if (statements.Count > 0
                        && IsTailCopy(statements[^1], wide.Target, wide.Source, wide.Width, lookup, context))
                    {
                        statements[^1] = wide.Whole;
                        continue;
                    }

                    if (index + 1 < block.Statements.Length
                        && IsTailCopy(block.Statements[index + 1], wide.Target, wide.Source, wide.Width, lookup, context))
                    {
                        statements.Add(wide.Whole);
                        index++;
                        continue;
                    }

                    statements.AddRange(wide.Pieces);
                    continue;
                }

                var next = RewriteStatement(statement, lookup, context, definitions, stability, block.Id, index, ref folded);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
                if (TraceLaneDrop
                    && statement is SemanticStatement.StoreIntrinsic traced
                    && next is SemanticStatement.Assign
                    && (slicer ??= new AccessPathFolding.ComputedStoreSlicer(method, lookup, null)).Unwritten(traced, block, index, [next]) is { Count: > 0 } dropped)
                {
                    Console.Error.WriteLine($"[store-drop] {method.Method}\t{traced.Name}/{traced.AccessWidth}\t{string.Join(",", dropped)}\tnested:{traced.Arguments[0].Type.GetType().Name}");
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? new NestedValueFieldFoldingResult(method, 0)
            : new NestedValueFieldFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticExpression StableDeref(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Lazy<SemanticValueStability> stability,
        int blockId,
        int statementIndex)
    {
        var current = expression;
        HashSet<int>? visited = null;
        while (current is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined)
            && (visited ??= []).Add(local.Id)
            && stability.Value.IsStableAt(local.Id, defined, blockId, statementIndex))
        {
            current = defined;
        }

        return current;
    }

    private static SemanticStatement RewriteStatement(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Lazy<SemanticValueStability> stability,
        int blockId,
        int statementIndex,
        ref int folded)
    {
        if (TryNestedStore(statement, lookup, context, definitions, out var target, out var value, out var evidence))
        {
            folded++;
            return new SemanticStatement.Assign(
                target,
                RewriteExpression(value, lookup, context, definitions, stability, blockId, statementIndex, ref folded),
                evidence);
        }

        if (TryDrillStructAssign(statement, lookup, context, definitions) is { } drilled)
        {
            folded++;
            return drilled;
        }

        var count = folded;
        var rewritten = SemanticExpressionRewrite.Statement(
            statement,
            expression => RewriteLoad(expression, lookup, context, definitions, stability, blockId, statementIndex, ref count));
        folded = count;
        return rewritten;
    }

    private static SemanticExpression RewriteLoad(
        SemanticExpression current,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Lazy<SemanticValueStability> stability,
        int blockId,
        int statementIndex,
        ref int folded)
    {
        if (TryPackedLaneField(current, lookup, context, definitions, stability, blockId, statementIndex) is { } lane)
        {
            folded++;
            return lane;
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var address, var displacement]
            } load
            && SemanticConstants.TryInt64(displacement, out var offset)
            && TryNestedField(address, offset, ObservedWidth(load), lookup, context, definitions, load.Evidence, isLoad: true) is { } field)
        {
            folded++;
            return field;
        }

        // 单实参零位移读（`load.unknown(val)`，如 FrameVariableRecovery.WideCopies 对偏移 0 省略了位移参数）：
        // 仅当读宽明确且不是整颗同型值解引用时，按偏移 0 解出子字段（如 Nullable<Vector3>.hasValue）。
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var zeroAddress]
            } zeroLoad
            && ObservedWidth(zeroLoad) is > 0 and var zeroWidth
            && !(zeroAddress.Type is TypeConstraint.ManagedValue { Type: var addrVal }
                && zeroLoad.Type is TypeConstraint.ManagedValue { Type: var loadVal }
                && TypeKey.SameDefinition(addrVal, loadVal))
            && TryNestedField(zeroAddress, 0, zeroWidth, lookup, context, definitions, zeroLoad.Evidence, isLoad: true) is { } zeroField)
        {
            folded++;
            return zeroField;
        }

        return current;
    }

    /// <summary>
    /// SIMD 寄存器上的 <c>load.compound_part(v, i)</c>：底座已经是字段时，
    /// lane i 就是紧挨着的同构字段；底座还是宽 <c>load.compound</c> 时，
    /// 先按同构尾巴绑到起点字段再偏 i 个。
    /// 局部必须在本句处定义仍稳定（按需经 <see cref="SemanticValueStability"/> 校验），避免在源值类型或内存被改写后重读字段。
    /// </summary>
    private static SemanticExpression? TryPackedLaneField(
        SemanticExpression current,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Lazy<SemanticValueStability> stability,
        int blockId,
        int statementIndex)
    {
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var aggregate, var lane]
            }
            || !SemanticConstants.TryInt64(lane, out var index)
            || index is < 0 or > 7)
        {
            return null;
        }

        var host = StableDeref(aggregate, definitions, stability, blockId, statementIndex);
        if (host is SemanticExpression.Field field)
        {
            return AdjacentField(field, (int)index, lookup, context, current.Evidence);
        }

        if (host is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments: [var address, var displacement]
            }
            && SemanticConstants.TryInt64(displacement, out var offset)
            && TryNestedField(address, offset, ObservedWidth(host), lookup, context, definitions, current.Evidence)
                is SemanticExpression.Field start)
        {
            return AdjacentField(start, (int)index, lookup, context, current.Evidence);
        }

        return null;
    }

    private static SemanticExpression? AdjacentField(
        SemanticExpression.Field field,
        int index,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (index == 0 && HomogeneousLaneSize(field.Type) is not null)
        {
            return field;
        }

        if (index <= 0 || HomogeneousLaneSize(field.Type) is null)
        {
            return null;
        }

        var adjacent = field.IsStatic
            ? null
            : lookup.FindAdjacentInstanceField(
                field.Key.DeclaringType,
                field.Key.Name,
                index,
                context);
        if (adjacent is null || !SameHomogeneousKind(field.Type, adjacent.Type))
        {
            return null;
        }

        return new SemanticExpression.Field(
            adjacent.Key,
            field.Receiver,
            field.IsStatic,
            adjacent.Type,
            evidence);
    }

    /// <summary>
    /// 成对写 <c>stp q1, q0, [this, #192]</c>：两个寄存器都写进内存，第二路落在 <c>[addr + 一路宽]</c>。两路各自正好落在一个同宽字段上时
    /// 两路都写（ProFlareElement 的构造：ElementTint 取常量池的 (1, 1, 1, 0.33)，紧挨着的 SubElementColor_Start 取广播的 Color.white）。
    /// 以前第二路是一颗结构体就被当成「旁边无关的寄存器」丢掉，SubElementColor_Start 的初值整个没了。
    /// </summary>
    private static (SemanticStatement.Assign First, SemanticStatement.Assign Second)? TryNestedPairStore(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Lazy<SemanticValueStability> stability,
        int blockId,
        int statementIndex)
    {
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.compound",
                Arguments: [var value, var leftover, var address, var displacement],
                AccessWidth: > 0 and var width
            } store
            || width % 2 != 0
            || !SemanticConstants.TryInt64(displacement, out var offset))
        {
            return null;
        }

        var lane = width / 2;
        if (TryNestedField(address, offset, lane, lookup, context, definitions, store.Evidence) is not SemanticExpression.Field low
            || Whole(low, value) is var first && StoredBytes(first.Type) != lane
            || TryNestedField(address, offset + lane, lane, lookup, context, definitions, store.Evidence) is not SemanticExpression.Field high
            || Whole(high, leftover) is var second && StoredBytes(second.Type) != lane)
        {
            return null;
        }

        int? StoredBytes(TypeConstraint type) =>
            type is TypeConstraint.ManagedValue { Type: var key } ? lookup.UnboxedInstanceSize(key, context) : WidthOf(type);

        // 写进去的值本身就是外层那颗值类型（DebugAnalyticsLog 的 `stp x0, x8, [this, #Timestamp]`，x0 是 get_Now() 返回的整颗 DateTime）：
        // 目标是整颗字段。单字段结构体的首字段与它同宽，按宽度钻进去会写成 `Timestamp._dateData = now`。
        static SemanticExpression.Field Whole(SemanticExpression.Field field, SemanticExpression stored) =>
            field.Receiver is SemanticExpression.Field { Type: TypeConstraint.ManagedValue { Type: var parentType } } parent
            && stored.Type is TypeConstraint.ManagedValue { Type: var storedType }
            && TypeKey.SameDefinition(parentType, storedType)
                ? Whole(parent, stored)
                : field;

        var folded = 0;
        return (
            new SemanticStatement.Assign(first, RewriteExpression(value, lookup, context, definitions, stability, blockId, statementIndex, ref folded), store.Evidence),
            new SemanticStatement.Assign(second, RewriteExpression(leftover, lookup, context, definitions, stability, blockId, statementIndex, ref folded), store.Evidence));
    }

    private static bool TryNestedStore(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression target,
        out SemanticExpression value,
        out EvidenceSet evidence)
    {
        target = null!;
        value = null!;
        evidence = default!;
        if (statement is not SemanticStatement.StoreIntrinsic store)
        {
            return false;
        }

        SemanticExpression address;
        SemanticExpression displacement;
        switch (store.Name, store.Arguments.Length)
        {
            case ("store.unknown", 3):
                value = store.Arguments[0];
                address = store.Arguments[1];
                displacement = store.Arguments[2];
                break;
            // 一对 q 寄存器（总宽超过 16 字节，每路 16 字节）：一路装不下另一路的值，第二路是一次真写。只写第一路会把它静默丢掉
            // （JSONNode.ValueEnumerator：`stp q1, q0, [x0, #0x20]` 的 q0 是 m_Array 的前 16 字节，以前只剩 `m_Object._current.value = null`）。
            case ("store.compound", 4) when store.AccessWidth <= 16 && IsUnrelatedCompoundLeftover(store.Arguments[1], definitions):
                value = store.Arguments[0];
                address = store.Arguments[2];
                displacement = store.Arguments[3];
                break;
            case ("store.compound", 3):
                value = store.Arguments[0];
                address = store.Arguments[1];
                displacement = store.Arguments[2];
                break;
            default:
                return false;
        }

        evidence = store.Evidence;
        return SemanticConstants.TryInt64(displacement, out var offset)
            && TryNestedField(
                address,
                offset,
                store.AccessWidth > 0 ? store.AccessWidth : WidthOf(value.Type),
                lookup,
                context,
                definitions,
                evidence) is { } field
            && !SpillsPast(field, value, address, offset, store.AccessWidth, lookup, context, definitions)
            && !(store.Name == "store.compound"
                && store.AccessWidth > 0
                && field.Type is TypeConstraint.ManagedValue { Type: var fieldValType }
                && value.Type is not TypeConstraint.ManagedValue
                && value is not SemanticExpression.Constant
                && lookup.UnboxedInstanceSize(fieldValType, context) is { } fieldValSize
                && fieldValSize > store.AccessWidth)
            && (target = field) is not null;
    }

    /// <summary>
    /// 这次写比落到的字段宽，寄存器里多出来的字节又是值的一部分、落在宿主里紧跟着的字段上：不是这个字段的赋值。
    /// <c>stur q1, [x19, #0x18]</c> 把四条 lane 写进相邻的两颗 Vector2（g2 TerrainGLBExporter.BuildExportArea 的 UvMin、UvMax），收成 <c>UvMin = …</c>
    /// 就把后两条静默丢了。整条留着，语义阶段末尾按叶子切的那一趟（<see cref="AccessPathFolding.SliceLeftoverStores"/>）接着认。
    /// 值类型的值只到它自己的体积为止（<c>str q0</c> 写一颗 12 字节的 Vector3，第 4 条 lane 不是它的）；多出来的字节全落在填充上的照旧。
    /// </summary>
    private static bool SpillsPast(
        SemanticExpression field,
        SemanticExpression value,
        SemanticExpression address,
        long offset,
        int written,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var landed = field.Type is TypeConstraint.ManagedValue { Type: var nested } ? lookup.UnboxedInstanceSize(nested, context) : WidthOf(field.Type);
        var carried = value.Type is TypeConstraint.ManagedValue { Type: var whole } ? Math.Min(lookup.UnboxedInstanceSize(whole, context) ?? written, written) : written;
        if (landed is not (> 0 and var bytes)
            || carried <= bytes
            || OwnerOf(SemanticDefinitions.Deref(address, definitions), lookup, context) is not { } owner)
        {
            return false;
        }

        for (var at = offset + bytes; at < offset + written; at++)
        {
            if (lookup.FindInstanceField(owner, at, context) is not null || lookup.FindEnclosingValueField(owner, at, out _, context) is not null)
            {
                return true;
            }
        }

        return false;
    }

    private static SemanticExpression RewriteExpression(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        Lazy<SemanticValueStability> stability,
        int blockId,
        int statementIndex,
        ref int folded)
    {
        var count = folded;
        var result = SemanticExpressionRewrite.Expression(
            expression,
            current => RewriteLoad(current, lookup, context, definitions, stability, blockId, statementIndex, ref count));
        folded = count;
        return result;
    }

    /// <summary>
    /// 宿主类型已知、偏移不是任何字段起点、却落在某个值类型字段之内：
    /// 递归进那个字段，直到相对偏移正好是某个子字段的起点。
    /// </summary>
    private static SemanticExpression? TryNestedField(
        SemanticExpression receiver,
        long offset,
        int? accessWidth,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        EvidenceSet evidence,
        bool isLoad = false)
    {
        var original = receiver;
        var resolved = SemanticDefinitions.Deref(receiver, definitions);
        // 指针常位移加法（如 `x21 = ptr.add(324, this)` 之上再 `load.unknown(x21, 56)`）绝不能忽略常位移而直接把
        // `ptr.add(324, this)` 当成 offset=0 的宿主接收者（否则会静默错解成 `this+56` 字段并产生 `this.f324.f56` 错码）。
        // 剥开全部常位移并累加到 offset；若是动态指针加法（偏移非常量），则不猜测宿主字段。
        for (var peel = 0; peel < 8; peel++)
        {
            if (TryPeelPointerAdd(resolved, out var innerBase, out var delta, out var isDynamicAdd))
            {
                if (isDynamicAdd)
                {
                    return null;
                }

                offset += delta;
                original = innerBase;
                resolved = SemanticDefinitions.Deref(innerBase, definitions);
                continue;
            }

            break;
        }

        // klass 指针（TypeInfo 槽的值）上的位移是 Il2CppClass 的字段（vtable、static_fields、rgctx……），不是这个类型的 C# 实例字段。
        // IR 把 `metadata.type:T` 定成 ref T，按实例字段表一查，static_fields（0xb8）就解成了恰好在那个位移上的实例字段
        // （LTDescr.callback 里写 newVect 的静态存储基址成了 `LTDescr.spriteRen`）。UnknownLoadFolding 早就按这条不变量拦着。
        if (RuntimeStructureQueries.IsTypeInfoOperand(resolved, definitions))
        {
            return null;
        }

        if (OwnerOf(resolved, lookup, context) is not { } owner)
        {
            return null;
        }

        // 局部的到达定义经常是 new T() 或一次调用。类型从那次定义上取，
        // 字段仍挂在局部 / 参数上。把接收者换成分配或调用会把同一次求值再做一遍，
        // 源码里只有一个对象。与 Unity / metadata 版本无关。
        receiver = (resolved is SemanticExpression.NewObject or SemanticExpression.Call
                || resolved is SemanticExpression.RuntimeIntrinsic { Name: var called } && called.StartsWith("call.", StringComparison.Ordinal))
            && original is SemanticExpression.Local or SemanticExpression.Parameter
            ? original
            : resolved;

        if (lookup.FindInstanceField(owner, offset, context) is { } exact)
        {
            return BindExactField(exact, receiver, accessWidth, lookup, context, evidence, owner, offset, isLoad: isLoad);
        }

        var current = receiver;
        var currentOwner = owner;
        var remaining = offset;
        for (var depth = 0; depth < MaximumDepth; depth++)
        {
            if (lookup.FindEnclosingValueField(currentOwner, remaining, out var start, context) is not { } enclosing
                || enclosing.Type is not TypeConstraint.ManagedValue { Type: { } innerType })
            {
                return null;
            }

            current = new SemanticExpression.Field(enclosing.Key, current, false, enclosing.Type, evidence);
            currentOwner = innerType;
            remaining -= start;
            if (lookup.FindInstanceField(currentOwner, remaining, context) is { } leaf)
            {
                // 读写宽度若比叶子字段宽（一次搬两个字段），这不是单个字段的访问。
                // 但 remaining==0 且宽度仍罩得住这颗值类型时，源码是整颗嵌套结构体
                // （ldp 读 Settings / TaaSettings），留给 compound_part 拆分量。
                // 从结构体中间的同构标量起读一整颗 SIMD（TaaSettings.sharpen
                // 起的 16 字节、两条相邻引用的 ldp），或 8 字节寄存器宽读跨过枚举/标量与紧邻字段时，
                // 绑到起点字段并保留 WideAccessEvidence 供 RegisterWordFieldFolding 拆出后续字段。
                if (accessWidth is { } width && StoredBytes(lookup, leaf.Type, context) is { } leafWidth && width > leafWidth)
                {
                    if (PromotedWithoutOverlap(
                            lookup,
                            currentOwner,
                            remaining,
                            width,
                            leaf.Type,
                            leafWidth,
                            context))
                    {
                        return new SemanticExpression.Field(leaf.Key, current, false, leaf.Type, evidence);
                    }

                    if (remaining == 0 && FitsEnclosing(lookup, currentOwner, width, context))
                    {
                        return current;
                    }

                    return CoversHomogeneousTail(lookup, currentOwner, remaining, width, context)
                        || (isLoad && width == 8)
                        ? new SemanticExpression.Field(leaf.Key, current, false, leaf.Type, WideAccessEvidence.Tag(evidence, width, remaining))
                        : null;
                }

                return new SemanticExpression.Field(leaf.Key, current, false, leaf.Type, evidence);
            }

            if (remaining == 0 && FitsEnclosing(lookup, currentOwner, accessWidth, context))
            {
                return current;
            }
        }

        return null;
    }

    private static bool TryPeelPointerAdd(
        SemanticExpression expression,
        out SemanticExpression innerBase,
        out long delta,
        out bool isDynamic)
    {
        innerBase = expression;
        delta = 0;
        isDynamic = false;
        SemanticExpression left;
        SemanticExpression right;
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var a, var b] }:
                left = a;
                right = b;
                break;
            case SemanticExpression.Binary { Operator: "+" } sum:
                left = sum.Left;
                right = sum.Right;
                break;
            default:
                return false;
        }

        if (SemanticConstants.TryInt64(left, out var leftConst) && right is not SemanticExpression.Constant)
        {
            innerBase = right;
            delta = leftConst;
            return true;
        }

        if (SemanticConstants.TryInt64(right, out var rightConst) && left is not SemanticExpression.Constant)
        {
            innerBase = left;
            delta = rightConst;
            return true;
        }

        isDynamic = true;
        return true;
    }

    /// <summary>
    /// 早一趟已经把 <c>str w</c> 收成 <c>settings = 2</c>。结构体比这次写大，
    /// 或只有一个同宽标量时，源码写的是 0 号字段（<c>fxaaSettings.preset</c>）。
    /// 枚举的 <c>value__</c> 不是源码字段。整颗 <c>new Settings(...)</c> 不拆。
    /// </summary>
    private static SemanticStatement? TryDrillStructAssign(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field
                {
                    IsStatic: false,
                    Type: TypeConstraint.ManagedValue { Type: { } inner }
                } field
            } assign
            || assign.Value.Type is TypeConstraint.ManagedValue { Type: { } valueType }
                && TypeKey.SameDefinition(valueType, inner)
            // 值就是这个值类型的一次构造（定型可能被别的趟标成了引用）：整颗赋值，不是写 0 号字段。
            || assign.Value is SemanticExpression.NewObject { ObjectType: var constructed }
                && TypeKey.SameDefinition(constructed, inner)
            // 值是一次调用的结果、调用返回的就是这个值类型：写了多宽看值是怎么来的，不看局部此刻挂着的类型——
            // `x0 = e.get_Current()` 的调用已经定成 KeyValuePair（x0:x1 两格返回），局部还挂着共享代码里的 `ref T`（8 字节），
            // 按它量就成了「只写了首字段」，`<>2__current = e.Current` 钻成 `<>2__current.key = …`，value 那半丢了。
            || SemanticDefinitions.Deref(assign.Value, definitions) is { Type: TypeConstraint.ManagedValue { Type: { } produced } }
                && TypeKey.SameDefinition(produced, inner)
            || lookup.FindInstanceField(inner, 0, context) is not { } head
            || head.Key.Name == "value__"
            || !AccessStopsAtHead(lookup, head, inner, WidthOf(assign.Value.Type), context))
        {
            return null;
        }

        var written = BoolBits(assign.Value, head.Type);
        return assign with
        {
            Target = new SemanticExpression.Field(
                head.Key,
                field,
                false,
                head.Type,
                assign.Evidence),
            Value = written
        };
    }

    private sealed record WideHeadCopy(
        SemanticExpression Target,
        SemanticExpression Source,
        int Width,
        SemanticStatement Whole,
        ImmutableArray<SemanticStatement> Pieces);

    /// <summary>
    /// 9–16 字节的非 HFA 值类型 X 经 x0:x1 写进同类型的存储 S：x0 那次写在降层被收成整颗赋值 <c>S = x0</c>，
    /// x0 随后被宽读折叠收成 X 的首字段（读宽 8、起点 0 记在证据里，<see cref="WideAccessEvidence"/>）。这次写搬的是 X 的
    /// [0, 8)：首字段之后、8 字节之内的字段也在里面。sanandreas PedManager 构造里 FocusPointParameters
    /// （bool hasRevealRadius、float revealRadius、float timeToKeepRevealingAfterRemoved）以前钻成了
    /// <c>S.hasRevealRadius = X.hasRevealRadius</c>，revealRadius 丢了。这里给出整颗写和 [0, 8) 里逐字段的写。
    /// </summary>
    private static WideHeadCopy? TryWideHeadCopy(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Type: TypeConstraint.ManagedValue { Type: { } inner } } target,
                Value: SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: { Type: TypeConstraint.ManagedValue { Type: { } sourceType } } source
                } head
            } assign
            || !TypeKey.SameDefinition(inner, sourceType)
            || WideAccessEvidence.Read(head.Evidence) is not { Width: var width, Offset: 0 }
            || StoredBytes(lookup, head.Type, context) is not { } headBytes
            || headBytes >= width
            || lookup.FindInstanceField(inner, 0, context) is not { } first
            || first.Key.Name != head.Key.Name
            || lookup.UnboxedInstanceSize(inner, context) is not { } size)
        {
            return null;
        }

        var whole = assign with { Value = source };
        if (width >= size)
        {
            return new WideHeadCopy(target, source, width, whole, [whole]);
        }

        if (lookup.ValueTypeInstanceFields(inner, context) is not { Length: > 0 } fields)
        {
            return null;
        }

        var pieces = ImmutableArray.CreateBuilder<SemanticStatement>();
        foreach (var field in fields.OrderBy(field => field.Offset))
        {
            if (StoredBytes(lookup, field.Type, context) is not { } bytes)
            {
                return null;
            }

            if (field.Offset + bytes > width)
            {
                // 跨在这次写的边上的字段说不清写了哪几个字节。
                if (field.Offset < width)
                {
                    return null;
                }

                continue;
            }

            pieces.Add(new SemanticStatement.Assign(
                new SemanticExpression.Field(field.Key, target, false, field.Type, assign.Evidence),
                new SemanticExpression.Field(field.Key, source, false, field.Type, head.Evidence),
                assign.Evidence));
        }

        return new WideHeadCopy(target, source, width, whole, pieces.ToImmutable());
    }

    /// <summary>
    /// <c>S.f = X.f</c>：从同一颗值把首段之后剩下的全部字段拷过来（f 起点就是首段的宽、之后再没有别的字段），
    /// 与首段那次写合起来正好是整颗 X。
    /// </summary>
    private static bool IsTailCopy(
        SemanticStatement statement,
        SemanticExpression target,
        SemanticExpression source,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        statement is SemanticStatement.Assign
        {
            Target: SemanticExpression.Field { IsStatic: false, Receiver: { } tailOwner } tailTarget,
            Value: SemanticExpression.Field { IsStatic: false, Receiver: { } tailSource } tailValue
        }
        && tailTarget.Key.Name == tailValue.Key.Name
        && SemanticDefinitions.StructurallyEqual(tailOwner, target)
        && SemanticDefinitions.StructurallyEqual(tailSource, source)
        && target.Type is TypeConstraint.ManagedValue { Type: { } owner }
        && lookup.FindInstanceField(owner, width, context) is { } tail
        && tail.Key.Name == tailTarget.Key.Name
        && lookup.ValueTypeInstanceFields(owner, context) is { } fields
        && fields.All(field => field.Offset <= width);

    private static SemanticExpression BoolBits(SemanticExpression value, TypeConstraint fieldType)
    {
        if (fieldType is not TypeConstraint.Integer { Width: <= 8 }
            || value is not SemanticExpression.Constant constant
            || !IsIntegerZero(constant) && !IsIntegerOne(constant))
        {
            return value;
        }

        var flag = !IsIntegerZero(constant);
        return constant with
        {
            Value = flag ? 1 : 0,
            Type = fieldType
        };
    }

    private static bool FitsEnclosing(
        IInstanceFieldLookup lookup,
        TypeKey owner,
        int? accessWidth,
        TypeKey context) =>
        lookup.UnboxedInstanceSize(owner, context) is { } size
        && size > 0
        && (accessWidth is null || accessWidth <= size);

    private static SemanticExpression? BindExactField(
        InstanceFieldBinding start,
        SemanticExpression receiver,
        int? accessWidth,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        TypeKey owner,
        long fieldOffset,
        int depth = 0,
        bool isLoad = false)
    {
        // 4 字节的 str 打在一颗更大的结构体起点上时，源码是它的 0 号字段
        // （Settings.mode / FxaaSettings.preset），不是整颗结构体。
        // 访问宽度盖住整颗时才保留结构体本身。2020–6000 的字段都内嵌，与 metadata 版本无关。
        if (depth < MaximumDepth
            && start.Type is TypeConstraint.ManagedValue { Type: { } inner }
            && lookup.FindInstanceField(inner, 0, context) is { } head
            && head.Key.Name != "value__"
            && AccessStopsAtHead(lookup, head, inner, accessWidth, context))
        {
            var parent = new SemanticExpression.Field(
                start.Key,
                receiver,
                false,
                start.Type,
                evidence);
            return BindExactField(head, parent, accessWidth, lookup, context, evidence, inner, 0, depth + 1, isLoad);
        }

        if (start.Type is TypeConstraint.ManagedValue { Type: { } whole }
            && (FitsEnclosing(lookup, whole, accessWidth, context)
                || (!isLoad
                    && accessWidth is { } storeWidth
                    && lookup.UnboxedInstanceSize(whole, context) is > 0 and var wholeSize
                    && storeWidth >= wholeSize)))
        {
            return new SemanticExpression.Field(start.Key, receiver, false, start.Type, evidence);
        }

        if (accessWidth is { } width && StoredBytes(lookup, start.Type, context) is { } leafWidth && width > leafWidth)
        {
            var promoted = PromotedWithoutOverlap(lookup, owner, fieldOffset, width, start.Type, leafWidth, context);
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANE") == "1" && start.Key.Name == "hasValue")
            {
                Console.Error.WriteLine($"[has] bind width={width} promoted={promoted}");
            }

            if (promoted)
            {
                return new SemanticExpression.Field(start.Key, receiver, false, start.Type, evidence);
            }

            return depth > 0 && isLoad && width == 8
                ? new SemanticExpression.Field(start.Key, receiver, false, start.Type, WideAccessEvidence.Tag(evidence, width, fieldOffset))
                : null;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANE") == "1" && start.Key.Name == "hasValue")
        {
            Console.Error.WriteLine($"[has] exact-return width={accessWidth?.ToString() ?? "-"}");
        }

        return new SemanticExpression.Field(start.Key, receiver, false, start.Type, evidence);
    }

    private static TypeKey? OwnerOf(
        SemanticExpression receiver,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (ManagedOwner(receiver.Type) is { } typed && !IsOpenTypeParameter(typed))
        {
            return typed;
        }

        if (receiver is SemanticExpression.Field field)
        {
            foreach (var name in FieldNameCandidates(field.Key.Name))
            {
                foreach (var search in new TypeKey?[] { context, field.Key.DeclaringType })
                {
                    if (search is { } owner
                        && ClosedFieldType(lookup, owner, name, context) is { } fromField)
                    {
                        return fromField;
                    }
                }
            }
        }

        if (receiver is SemanticExpression.Call call)
        {
            foreach (var name in FieldNameCandidates(PropertyStem(call.Method?.Name ?? call.DisplayName)))
            {
                foreach (var search in new TypeKey?[]
                {
                    context,
                    call.Method?.DeclaringType,
                    call.Receiver is { } recv ? ManagedOwner(recv.Type) : null
                })
                {
                    if (search is { } owner
                        && ClosedFieldType(lookup, owner, name, context) is { } closed)
                    {
                        return closed;
                    }
                }
            }
        }

        return SharedGenericUseFolding.ConcreteWitness(ManagedOwner(receiver.Type));
    }

    private static TypeKey? ClosedFieldType(
        IInstanceFieldLookup lookup,
        TypeKey owner,
        string fieldName,
        TypeKey context)
    {
        if (string.IsNullOrEmpty(fieldName)
            || lookup.FindInstanceFieldByName(owner, fieldName, context) is not { Type: var bound }
            || ManagedOwner(bound) is not { } closed
            || IsOpenTypeParameter(closed))
        {
            return null;
        }

        return closed;
    }

    /// <summary>
    /// 自动属性后备字段 <c>&lt;X&gt;k__BackingField</c> 在 metadata 里也可能只登记成
    /// <c>X</c>；反过来 get_X / 局部名 <c>X</c> 也要能对上后备字段。
    /// 两种名字都问一遍；这是编译器约定，与 Unity 版本无关。
    /// </summary>
    private static IEnumerable<string> FieldNameCandidates(string name)
    {
        yield return name;
        if (CompilerGeneratedNames.TryStripBackingField(name, out var property)
            && property != name)
        {
            yield return property;
        }
        else if (name.Length > 0
            && name[0] != '<'
            && name.IndexOf('>') < 0)
        {
            yield return "<" + name + ">k__BackingField";
        }
    }

    private static string PropertyStem(string name)
    {
        var tail = name;
        var dot = name.LastIndexOf('.');
        if (dot >= 0 && dot + 1 < name.Length)
        {
            tail = name[(dot + 1)..];
        }

        return tail.StartsWith("get_", StringComparison.Ordinal) && tail.Length > 4
            ? tail[4..]
            : tail;
    }

    private static TypeKey? ManagedOwner(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } reference } => reference,
        TypeConstraint.ManagedValue { Type: { } value } => value,
        _ => null
    };

    private static bool IsOpenTypeParameter(TypeKey key) =>
        key.Assembly.Length == 0
        && key.Namespace.Length == 0
        && (key.Name == "T"
            || key.Name.StartsWith("T", StringComparison.Ordinal)
                && int.TryParse(key.Name.AsSpan(1), out _));

    /// <summary>
    /// 指令带了字节宽度时用它。<c>ldp x</c> 的结果类型经常还是 Unknown，
    /// 只看类型会把 8 字节整段收成起点上那个 1 字节字段。
    /// </summary>
    private static int? ObservedWidth(SemanticExpression access) =>
        access is SemanticExpression.RuntimeIntrinsic intrinsic && intrinsic.AccessWidth > 0
            ? intrinsic.AccessWidth
            : WidthOf(access.Type);

    /// <summary>
    /// AAPCS64 把 bool / byte 零扩展进 w 寄存器：访问宽度是 4，字段仍是 1 字节。
    /// 16 字节 SIMD 罩住两个字段仍拒绝。x 寄存器的 8 字节若盖住后面的字段，
    /// 那不是零扩展，是把两段拼在一个寄存器里，不能收成起点字段。
    /// </summary>
    private static bool IsIntegerRegisterPromotion(int accessWidth, TypeConstraint leaf, int leafWidth) =>
        leaf is TypeConstraint.Integer
        && leafWidth is 1 or 2 or 4
        && accessWidth is 4 or 8;

    private static bool PromotedWithoutOverlap(
        IInstanceFieldLookup lookup,
        TypeKey owner,
        long fieldOffset,
        int accessWidth,
        TypeConstraint leaf,
        int leafWidth,
        TypeKey context)
    {
        if (!IsIntegerRegisterPromotion(accessWidth, leaf, leafWidth))
        {
            return false;
        }

        if (accessWidth <= 4)
        {
            return true;
        }

        for (var at = fieldOffset + 1; at < fieldOffset + accessWidth; at++)
        {
            if (lookup.FindInstanceField(owner, at, context) is not null)
            {
                return false;
            }
        }

        return true;
    }

    private static int? WidthOf(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: > 0 and <= 8 } => 1,
        TypeConstraint.Integer { Width: > 8 } integer => integer.Width / 8,
        TypeConstraint.Enum { Underlying: { } underlying } => WidthOf(underlying),
        TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        _ => null
    };

    /// <summary>
    /// 这次写正好停在 <paramref name="head"/> 上：宽度与字段相同，或 bool/byte
    /// 被零扩展进 w/x 寄存器（内存仍是 1 或 2 字节）。比字段更宽的
    /// <c>str x</c> / <c>str q</c> 不在这里拆，否则会丢掉后面的字节。
    /// </summary>
    private static bool AccessStopsAtHead(
        IInstanceFieldLookup lookup,
        InstanceFieldBinding head,
        TypeKey owner,
        int? accessWidth,
        TypeKey context)
    {
        if (accessWidth is not { } width || width <= 0)
        {
            return false;
        }

        if (StoredBytes(lookup, head.Type, context) is { } bytes)
        {
            if (width == bytes)
            {
                return true;
            }

            // 窄首字段被零扩展进 w/x 寄存器：只有这颗值类型的大小已知且比写宽大、写宽盖住的其余字节里
            // 也没有别的字段起点时，才是只写了首字段。`str x` 打满 8 字节的 Nullable<float>（hasValue@0、
            // value@4）是整颗写，钻成 hasValue 会把 value 丢掉。
            return bytes is 1 or 2
                && width is 4 or 8
                && head.Type is TypeConstraint.Integer
                && lookup.UnboxedInstanceSize(owner, context) is { } ownerSize
                && ownerSize > width
                && !Enumerable.Range(bytes, width - bytes)
                    .Any(offset => lookup.FindInstanceField(owner, offset, context) is not null);
        }

        return head.Type is TypeConstraint.ManagedValue { Type: { } nested }
            && lookup.UnboxedInstanceSize(nested, context) is { } size
            && width < size;
    }

    private static int? StoredBytes(
        IInstanceFieldLookup lookup,
        TypeConstraint type,
        TypeKey context)
    {
        if (WidthOf(type) is { } scalar)
        {
            return scalar;
        }

        // 枚举有时被收成托管值类型，体积仍是底层整数（1/2/4/8）。
        return type is TypeConstraint.ManagedValue { Type: { } key }
            && lookup.UnboxedInstanceSize(key, context) is { } size
            && size is > 0 and <= 8
            ? size
            : null;
    }

    /// <summary>
    /// 没有实例字段的值类型（<c>struct Settings { }</c>，体积 1）被写成 0。
    /// 位里没有字段，这次写不改变任何值。
    /// </summary>
    private static bool IsEmptyStructZero(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field
                {
                    Type: TypeConstraint.ManagedValue { Type: { } key }
                },
                Value: var value
            }
            || !IsIntegerZero(value)
            || lookup.UnboxedInstanceSize(key, context) is not int size
            || size is < 1 or > 8
            || lookup.FindInstanceField(key, 0, context) is not null)
        {
            return false;
        }

        return lookup.FindEnclosingValueField(key, 0, out _, context) is null;
    }

    /// <summary>
    /// <c>stur wzr, [obj, #unaligned]</c>：零写进对齐填充，并可能盖住下一个字段的
    /// 头一个字节。填充不影响值；被盖住的字段若在这条写之后又整字段写过，这次
    /// 非对齐清零就是多余的。纯填充（碰不到任何字段）同样丢掉。
    /// </summary>
    private static bool IsRedundantPaddingZero(
        SemanticStatement statement,
        SemanticMethod method,
        SemanticBlock block,
        int index,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: [var value, var address, var displacement]
            }
            || !IsIntegerZero(value)
            || !SemanticConstants.TryInt64(displacement, out var offset)
            || WidthOf(value.Type) is not { } width
            || width is < 1 or > 8)
        {
            return false;
        }

        var resolved = SemanticDefinitions.Deref(address, definitions);
        if (OwnerOf(resolved, lookup, context) is not { } owner)
        {
            return false;
        }

        if (FieldCovering(lookup, owner, offset, context) is not null)
        {
            return false;
        }

        for (var delta = 1; delta < width; delta++)
        {
            if (FieldCovering(lookup, owner, offset + delta, context) is not { } field)
            {
                continue;
            }

            if (!LaterStoreCovers(method, block, index, address, field))
            {
                return false;
            }
        }

        return true;
    }

    private readonly record struct FieldSite(long Offset, int Size);

    private static FieldSite? FieldCovering(
        IInstanceFieldLookup lookup,
        TypeKey owner,
        long offset,
        TypeKey context)
    {
        for (var back = 0; back < 8; back++)
        {
            if (FieldStartingAt(lookup, owner, offset - back, context, 0) is { } site
                && site.Size > back)
            {
                return site;
            }
        }

        return null;
    }

    private static FieldSite? FieldStartingAt(
        IInstanceFieldLookup lookup,
        TypeKey owner,
        long offset,
        TypeKey context,
        int depth)
    {
        if (depth > MaximumDepth || offset < 0)
        {
            return null;
        }

        if (lookup.FindInstanceField(owner, offset, context) is { } exact)
        {
            if (exact.Type is TypeConstraint.ManagedValue { Type: { } inner }
                && FieldStartingAt(lookup, inner, 0, context, depth + 1) is { } head)
            {
                return head with { Offset = offset };
            }

            return StoredBytes(lookup, exact.Type, context) is { } size
                ? new FieldSite(offset, size)
                : null;
        }

        if (lookup.FindEnclosingValueField(owner, offset, out var start, context) is not
            {
                Type: TypeConstraint.ManagedValue { Type: { } innerType }
            })
        {
            return null;
        }

        return FieldStartingAt(lookup, innerType, offset - start, context, depth + 1) is { } nested
            ? nested with { Offset = start + nested.Offset }
            : null;
    }

    private static bool LaterStoreCovers(
        SemanticMethod method,
        SemanticBlock block,
        int index,
        SemanticExpression address,
        FieldSite field)
    {
        if (StoreAfter(block.Statements, index + 1, address, field))
        {
            return true;
        }

        var seen = new HashSet<int> { block.Id };
        var pending = new Queue<int>();
        EnqueueUnconditional(block, seen, pending);
        var blocks = method.Blocks.ToDictionary(item => item.Id);
        while (pending.Count > 0)
        {
            var next = pending.Dequeue();
            if (!blocks.TryGetValue(next, out var successor))
            {
                continue;
            }

            if (StoreAfter(successor.Statements, 0, address, field))
            {
                return true;
            }

            EnqueueUnconditional(successor, seen, pending);
        }

        return false;
    }

    private static void EnqueueUnconditional(
        SemanticBlock block,
        HashSet<int> seen,
        Queue<int> pending)
    {
        if (block.Statements.Length == 0
            || block.Statements[^1] is not SemanticStatement.Branch branch
            || !seen.Add(branch.TargetBlock))
        {
            return;
        }

        pending.Enqueue(branch.TargetBlock);
    }

    private static bool StoreAfter(
        ImmutableArray<SemanticStatement> statements,
        int start,
        SemanticExpression address,
        FieldSite field)
    {
        for (var index = start; index < statements.Length; index++)
        {
            if (statements[index] is not SemanticStatement.StoreIntrinsic
                {
                    Name: "store.unknown",
                    Arguments: [var value, var stored, var displacement]
                }
                || !SemanticConstants.TryInt64(displacement, out var offset)
                || offset != field.Offset
                || !SameAddress(address, stored)
                || WidthOf(value.Type) is not { } width
                || width < field.Size)
            {
                continue;
            }

            return true;
        }

        return false;
    }

    private static bool SameAddress(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) => first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            _ => false
        };

    private static bool IsIntegerOne(SemanticExpression value)
    {
        if (value is not SemanticExpression.Constant { Value: { } raw }
            || value.Type is not TypeConstraint.Integer)
        {
            return false;
        }

        return raw switch
        {
            byte or sbyte or short or ushort or int or uint or long => Convert.ToInt64(raw) == 1,
            ulong unsigned => unsigned == 1,
            _ => false
        };
    }

    private static bool IsIntegerZero(SemanticExpression value)
    {
        if (value is not SemanticExpression.Constant { Value: { } raw }
            || value.Type is not TypeConstraint.Integer)
        {
            return false;
        }

        return raw switch
        {
            byte or sbyte or short or ushort or int or uint or long => Convert.ToInt64(raw) == 0,
            ulong unsigned => unsigned == 0,
            _ => false
        };
    }

    /// <summary>
    /// 从 <paramref name="start"/> 起的连续同构字段（同宽 float / 同宽整数 /
    /// 指针）能否罩住这次 SIMD 访问。结构体末尾的对齐填充算进去——
    /// AAPCS64 的 q 寄存器总是 16 字节。
    /// </summary>
    private static bool CoversHomogeneousTail(
        IInstanceFieldLookup lookup,
        TypeKey owner,
        long start,
        int width,
        TypeKey context)
    {
        if (width <= 0
            || start < 0
            || lookup.FindInstanceField(owner, start, context) is not { } first
            || HomogeneousLaneSize(first.Type) is not { } lane)
        {
            return false;
        }

        var covered = 0;
        var at = start;
        var size = lookup.UnboxedInstanceSize(owner, context);
        while (covered < width)
        {
            if (size is { } end && at >= end)
            {
                return covered > 0;
            }

            if (lookup.FindInstanceField(owner, at, context) is not { } field
                || HomogeneousLaneSize(field.Type) is not { } step
                || step != lane)
            {
                return false;
            }

            covered += step;
            at += step;
        }

        return true;
    }

    /// <summary>
    /// <c>stp</c> 第二路常是旁边还活着的引用 / 另一颗结构体，不是相邻字段。
    /// 第二路也是标量时交给 store 折叠拆成一对分量，这里不抢。
    /// </summary>
    private static bool IsUnrelatedCompoundLeftover(
        SemanticExpression leftover,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var lane = SemanticDefinitions.Deref(leftover, definitions);
        return lane.Type is TypeConstraint.ManagedReference
            or TypeConstraint.NativePointer
            or TypeConstraint.ManagedValue
            || lane is SemanticExpression.Unknown
            || lane is SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d or null };
    }

    private static int? HomogeneousLaneSize(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
        TypeConstraint.Float => 4,
        TypeConstraint.Integer { Width: >= 8 } integer => integer.Width / 8,
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
        _ => null
    };

    private static bool SameHomogeneousKind(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.Float && right is TypeConstraint.Float
        || left is TypeConstraint.Integer { Width: var leftBits }
            && right is TypeConstraint.Integer { Width: var rightBits }
            && leftBits == rightBits
            && leftBits >= 8
        || left is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            && right is TypeConstraint.ManagedReference or TypeConstraint.NativePointer;
}
