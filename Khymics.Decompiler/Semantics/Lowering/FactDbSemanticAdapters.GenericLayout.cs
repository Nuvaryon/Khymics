using System.Collections.Concurrent;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 泛型值类型实例（<c>Nullable&lt;int&gt;</c>、<c>KeyValuePair&lt;string, int&gt;</c>）的字段布局。
///
/// metadata 的 <c>fieldOffsets</c> / <c>typeDefinitionSizes</c> 只有开放定义那一份——<c>T</c> 按指针宽度排，
/// <c>Nullable&lt;T&gt;.value</c> 记在 8。实例化成 <c>int?</c> 后 value 实际在 4、整颗 8 字节；按定义表去嵌套解
/// <c>obj + 48</c>，会把紧挨着的下一个字段错认成 <c>AdLoadingTime.value</c>。
///
/// 运行时是 <c>FieldLayout::LayoutFields</c> 顺序布局（il2cpp 源码 <c>vm/FieldLayout.cpp</c>，2020–6000 没变）：
/// 按声明顺序，每个字段对齐到自身对齐量，总体积再对齐到最大对齐量。这里按同一规则，把 <c>T</c> 换成实参再算一遍。
/// 任何一个字段的大小 / 对齐量算不出来就整体放弃，宁可留 intrinsic 也不发错名字。
/// </summary>
public sealed partial class FactDbSemanticAdapters
{
    private sealed record GenericLayoutField(FieldDefinition Field, long Offset, long Size, TypeConstraint Type)
    {
        public TypeConstraint? StorageType { get; init; }
    }

    /// <param name="ActualSize">
    /// 不补尾部对齐的数据体积（il2cpp <c>Il2CppClass::actualSize</c>）：最后一个字段的末尾。子类从这里接着排。
    /// </param>
    private sealed record GenericValueLayoutInfo(
        TypeDefinition Definition,
        ImmutableArray<GenericLayoutField> Fields,
        long Size,
        long Alignment,
        long ActualSize);

    private sealed class LayoutVisitState
    {
        public readonly HashSet<TypeKey> ActiveValueLayouts = [];
        public readonly HashSet<TypeKey> ActiveClassLayouts = [];
        public readonly HashSet<(int Definition, TypeKey Arguments)> ActiveClassInstances = [];
        public readonly HashSet<(int Definition, TypeKey Arguments)> ActiveStaticInstances = [];
        public readonly HashSet<int> ActiveActualSizes = [];
        public readonly HashSet<int> ActiveReferenceOffsets = [];
        public bool DepthOrCycleHit;
        /// <summary>
        /// 仅由 <c>RuntimeSpecializer</c>（<c>ShapeOf</c>）按引用实例化（<c>T = object</c>）量度泛型值类型时置位：
        /// 允许在 FGS 方法内把无 <c>struct</c> 约束的裸类型形参及 <c>__Il2CppFullySharedGenericType</c> 按指针宽量度，
        /// 同时绝不污染会话级 <see cref="_genericLayouts"/> 缓存，且仍严格拒绝带 <c>struct</c> 约束的定义/形参（如 <c>Nullable&lt;T&gt;</c>）。
        /// </summary>
        public bool AllowFgsReferenceInstantiation { get; init; }
    }

    private ILookup<int, ImmutableArray<int>>? _instantiations;
    private readonly ConcurrentDictionary<TypeKey, GenericValueLayoutInfo?> _genericLayouts = new();
    private readonly ConcurrentDictionary<TypeKey, GenericValueLayoutInfo?> _genericClassLayouts = new();
    private readonly ConcurrentDictionary<(int Definition, TypeKey Arguments), GenericValueLayoutInfo?> _classInstanceLayouts = new();
    private readonly ConcurrentDictionary<(int Definition, TypeKey Arguments), GenericValueLayoutInfo?> _genericStaticLayouts = new();
    private readonly ConcurrentDictionary<int, long?> _actualInstanceSizes = new();
    private readonly ConcurrentDictionary<int, int> _genericParameterCounts = new();
    private readonly ConcurrentDictionary<int, IReadOnlyDictionary<int, long>?> _referenceInstanceOffsets = new();
    private readonly ConcurrentDictionary<(int Queried, TypeKey Owner), ImmutableArray<GenericValueLayoutInfo>> _argumentDependentAncestors = new();
    private int _referenceLayoutsTraced;

    private const int MaximumLayoutDepth = 16;

    private GenericValueLayoutInfo? GenericValueLayout(
        TypeKey constructed,
        int depth = 0,
        bool allowOpenTypeParameterAsReference = false,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        if (depth >= MaximumLayoutDepth)
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        // script.json 一侧的键把实参写在名字里（`Enumerator<object>`、命名空间 `System.Collections.Generic.List`），
        // 先拆成 GenericArguments 形式。
        if (!constructed.IsConstructed && !TryParsePrintedGeneric(constructed, out constructed))
        {
            return null;
        }

        // 值特化体里写成本方法类型形参的类型，布局按这份实例的实参算（只在最外层问：嵌套着算的那份要保持定义视图）。
        if (depth == 0 && BodyInstanceOf(constructed) is { } closed)
        {
            return InstanceViewLayout(constructed, closed, value: true);
        }

        // 打印形的实参（只有短名）：正是这份实例体自己的实参的，先换成它在 metadata 里的类型（体内的对应是确定的，按名字找可能撞上别的类型）；
        // 照原键算得出就照原键（按名字认得出的实参，字段类型本来就报成认出来的那个类型）；算不出（同名的类型不止一个）再按全程序的实参表认回来算。
        var scoped = Canonical(constructed, bodyOnly: true);
        return GenericValueLayoutCore(scoped, depth, allowOpenTypeParameterAsReference, visit)
            ?? (Canonical(scoped) is var canonical && !canonical.Equals(scoped)
                ? GenericValueLayoutCore(canonical, depth, allowOpenTypeParameterAsReference, visit)
                : null);
    }

    private GenericValueLayoutInfo? GenericValueLayoutCore(
        TypeKey constructed,
        int depth,
        bool allowOpenTypeParameterAsReference = false,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();

        // 含裸类型形参或按 FGS 引用实例化口径计算时，绝不跨上下文复用或污染会话级缓存。
        if (allowOpenTypeParameterAsReference && (visit.AllowFgsReferenceInstantiation || ContainsTypeParameter(constructed)))
        {
            return ComputeGenericValueLayout(constructed, depth, allowOpenTypeParameterAsReference: true, visit);
        }

        if (_genericLayouts.TryGetValue(constructed, out var cached))
        {
            return cached;
        }

        if (!visit.ActiveValueLayouts.Add(constructed))
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        var savedHit = visit.DepthOrCycleHit;
        visit.DepthOrCycleHit = false;
        GenericValueLayoutInfo? computed;
        bool incomplete;
        try
        {
            computed = ComputeGenericValueLayout(constructed, depth, allowOpenTypeParameterAsReference: false, visit);
            incomplete = visit.DepthOrCycleHit;
        }
        finally
        {
            visit.ActiveValueLayouts.Remove(constructed);
            visit.DepthOrCycleHit = savedHit || visit.DepthOrCycleHit;
        }

        // 仅在真正触及递归深度上限或环时跳过缓存 null：确定算不出的类型立刻缓存 null，
        // 既避免深层嵌套泛型退化为指数重算，又防止深层截断污染会话级缓存。
        if (computed is not null || !incomplete)
        {
            _genericLayouts.TryAdd(constructed, computed);
        }

        return computed;
    }

    /// <summary>
    /// 闭泛型类（<c>TweenerCore&lt;Vector3, Vector3, SpiralOptions&gt;</c>）的实例字段布局。
    /// 定义表按 T = 指针宽度排；<c>T1</c> 收成 Vector3 之后 startValue 变宽，后面的
    /// <c>plugOptions</c> 整段后移。il2cpp <c>FieldLayout::LayoutFields</c> 先放下父类
    /// 再按声明顺序排本类字段。算不出来就整份放弃。
    /// </summary>
    private GenericValueLayoutInfo? GenericClassLayout(
        TypeKey constructed,
        int depth = 0,
        bool allowOpenTypeParameterAsReference = false,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        if (depth >= MaximumLayoutDepth)
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        if (!constructed.IsConstructed && !TryParsePrintedGeneric(constructed, out constructed))
        {
            return null;
        }

        if (depth == 0 && BodyInstanceOf(constructed) is { } closed)
        {
            return InstanceViewLayout(constructed, closed, value: false);
        }

        // 类的布局照原键算；算不出（实参按名字认不出）时位移与体积按认回来的键算，字段类型仍按原键的拼法报——
        // 类的字段里常有它自己的嵌套类型（`Entry[] buckets`），拼法到处拿来比是不是同一个类型，换成全名的拼法会被当成另一个类型。
        return GenericClassLayoutCore(constructed, depth, allowOpenTypeParameterAsReference, visit)
            ?? (Canonical(constructed) is var canonical && !canonical.Equals(constructed) ? InstanceViewLayout(constructed, canonical, value: false) : null);
    }

    private GenericValueLayoutInfo? GenericClassLayoutCore(
        TypeKey constructed,
        int depth,
        bool allowOpenTypeParameterAsReference = false,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        if (allowOpenTypeParameterAsReference && ContainsTypeParameter(constructed))
        {
            return ComputeGenericClassLayout(constructed, depth, allowOpenTypeParameterAsReference: true, visit);
        }

        if (_genericClassLayouts.TryGetValue(constructed, out var cached))
        {
            return cached;
        }

        if (!visit.ActiveClassLayouts.Add(constructed))
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        var savedHit = visit.DepthOrCycleHit;
        visit.DepthOrCycleHit = false;
        GenericValueLayoutInfo? computed;
        bool incomplete;
        try
        {
            computed = ComputeGenericClassLayout(constructed, depth, allowOpenTypeParameterAsReference: false, visit);
            incomplete = visit.DepthOrCycleHit;
        }
        finally
        {
            visit.ActiveClassLayouts.Remove(constructed);
            visit.DepthOrCycleHit = savedHit || visit.DepthOrCycleHit;
        }

        if (computed is not null || !incomplete)
        {
            _genericClassLayouts.TryAdd(constructed, computed);
        }

        return computed;
    }

    private GenericValueLayoutInfo? ComputeGenericClassLayout(
        TypeKey constructed,
        int depth,
        bool allowOpenTypeParameterAsReference,
        LayoutVisitState visit)
    {
        if (UniqueClassDefinition(constructed.Definition, constructed.Arguments.Length) is not { } definition
            || (GenericArity(definition.Name) is var arity
                && arity > 0
                && arity != constructed.Arguments.Length
                && GenericParameterCount(definition) != constructed.Arguments.Length))
        {
            return null;
        }

        return ClassInstanceLayout(definition, constructed.Arguments, depth, 0, allowOpenTypeParameterAsReference, visit) is { Fields.Length: > 0 } layout
            ? layout
            : null;
    }

    /// <summary>
    /// 闭泛型类 / 泛型结构体的普通静态字段布局（il2cpp <c>vm/Class.cpp:LayoutFieldsLocked</c> →
    /// <c>FieldLayout::LayoutStaticFields</c> / <c>LayoutFields(0, 0, 1, 0, staticFieldTypes)</c>，Unity 2020–6000 一致）：
    /// metadata 只有开放定义表（把 T 按 8 字节指针排）；实例化成值类型实参（如 <c>EncryptTypeBase&lt;byte, byte, object&gt;</c>）后，
    /// 运行时从偏移 0 起按声明顺序、以各实参类型的真实大小和对齐量顺序排布非 ThreadStatic 的静态字段。
    /// 任一静态字段无法确定具体尺寸 / 对齐量时整份放弃返回 null。
    /// </summary>
    private GenericValueLayoutInfo? GenericStaticLayout(
        TypeDefinition definition,
        TypeKey owner,
        TypeKey? contextDeclaringType)
    {
        var arity = GenericParameterCount(definition);
        if (arity <= 0
            || ClosedArgumentsForStatic(definition, arity, owner, contextDeclaringType) is not { IsDefaultOrEmpty: false } arguments)
        {
            return null;
        }

        return StaticInstanceLayout(definition, arguments, depth: 0);
    }

    private ImmutableArray<TypeKey> ClosedArgumentsForStatic(
        TypeDefinition definition,
        int arity,
        TypeKey owner,
        TypeKey? contextDeclaringType)
    {
        ImmutableArray<TypeKey> TryExtractClosed(TypeKey candidate)
        {
            var normalized = candidate.IsConstructed
                ? candidate
                : TryParsePrintedGeneric(candidate, out var parsed)
                    ? parsed
                    : candidate;
            if (!normalized.IsConstructed)
            {
                return default;
            }

            if (BodyInstanceOf(normalized) is { } closedBody)
            {
                normalized = closedBody;
            }

            var scoped = Canonical(normalized, bodyOnly: true);
            if (scoped.Arguments.Length == arity
                && !scoped.Arguments.Any(arg => ContainsTypeParameter(arg) || FullySharedGenericAbi.IsFullySharedGenericType(arg)))
            {
                return scoped.Arguments;
            }

            var canonical = Canonical(scoped);
            if (canonical.Arguments.Length == arity
                && !canonical.Arguments.Any(arg => ContainsTypeParameter(arg) || FullySharedGenericAbi.IsFullySharedGenericType(arg)))
            {
                return canonical.Arguments;
            }

            return default;
        }

        if (TryExtractClosed(owner) is { IsDefaultOrEmpty: false } fromOwner)
        {
            return fromOwner;
        }

        var defKey = DeclaringTypeKey(definition);
        if (_bodyInstance is { Class: { IsDefaultOrEmpty: false } bodyArgs }
            && bodyArgs.Length == arity
            && (TypeKey.SameDefinition(defKey, owner)
                || (contextDeclaringType is { } bodyCtx && TypeKey.SameDefinition(defKey, bodyCtx))))
        {
            return bodyArgs;
        }

        if (contextDeclaringType is { } ctx)
        {
            var parsedCtx = ctx.IsConstructed
                ? ctx
                : TryParsePrintedGeneric(ctx, out var pc)
                    ? pc
                    : ctx;
            if (parsedCtx.IsConstructed && TypeKey.SameDefinition(defKey, parsedCtx))
            {
                return TryExtractClosed(parsedCtx);
            }
        }

        return default;
    }

    private GenericValueLayoutInfo? StaticInstanceLayout(
        TypeDefinition definition,
        ImmutableArray<TypeKey> arguments,
        int depth,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        if (depth >= MaximumLayoutDepth)
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        if (arguments.IsDefaultOrEmpty)
        {
            return null;
        }

        var cacheKey = (definition.Index, new TypeKey(string.Empty, string.Empty, string.Empty, arguments));
        if (_genericStaticLayouts.TryGetValue(cacheKey, out var cached))
        {
            return cached;
        }

        if (!visit.ActiveStaticInstances.Add(cacheKey))
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        var savedHit = visit.DepthOrCycleHit;
        visit.DepthOrCycleHit = false;
        var fields = ImmutableArray.CreateBuilder<GenericLayoutField>();
        var offset = 0L;
        var alignment = 1L;
        var valid = true;
        bool incomplete;
        try
        {
            for (var fieldIndex = definition.Fields.Start; fieldIndex < definition.Fields.End; fieldIndex++)
            {
                if (!_facts.Fields.TryGetValue(fieldIndex, out var field)
                    || !OccupiesStaticStorage(field.Value)
                    || (field.Value.Offset is { } stored && Il2CppFieldOffsets.IsThreadLocalStatic(stored))
                    || (CustomAttributes is not null
                        && field.Value.Token is { } token
                        && token != 0
                        && CustomAttributes.IsThreadStatic(definition.Index, token)))
                {
                    continue;
                }

                if (field.Value.TypeIndex is not { } typeIndex
                    || SizeAlignOfType(typeIndex, arguments, depth, allowOpenTypeParameterAsReference: false, visit) is not var (size, align, type))
                {
                    valid = false;
                    break;
                }

                offset = AlignUp(offset, align);
                fields.Add(new GenericLayoutField(field.Value, offset, size, type));
                offset += Math.Max(size, 1);
                alignment = Math.Max(alignment, align);
            }

            incomplete = visit.DepthOrCycleHit;
        }
        finally
        {
            visit.ActiveStaticInstances.Remove(cacheKey);
            visit.DepthOrCycleHit = savedHit || visit.DepthOrCycleHit;
        }

        var computed = valid && fields.Count > 0
            ? new GenericValueLayoutInfo(
                definition,
                fields.ToImmutable(),
                AlignUp(offset, alignment),
                alignment,
                offset)
            : null;
        if (computed is not null || !incomplete)
        {
            _genericStaticLayouts.TryAdd(cacheKey, computed);
        }

        return computed;
    }

    /// <summary>
    /// 类定义带的类型形参个数，含从外层抄来的：IL 里嵌套类型把外层的形参重新声明一遍，名字上的反引号只数自己新加的
    /// （<c>Dictionary`2.Enumerator</c> 是 2，<c>Outer`1.Inner`2</c> 是 3）。编译器给泛型类里的迭代器 / 闭包生成的嵌套类
    /// （<c>SplinePath`1.&lt;GetEnumerator&gt;d__7</c>）名字上没有反引号，一样是泛型定义。
    /// </summary>
    private int GenericParameterCount(TypeDefinition definition)
    {
        if (_genericParameterCounts.TryGetValue(definition.Index, out var cached))
        {
            return cached;
        }

        var count = 0;
        var hops = 0;
        for (var current = definition; current is not null && hops++ < 16;)
        {
            count += GenericArity(current.Name);
            current = current.DeclaringTypeIndex is { } outer && _facts.Types.TryGetValue(outer, out var fact)
                ? fact.Value
                : null;
        }

        _genericParameterCounts.TryAdd(definition.Index, count);
        return count;
    }

    /// <summary>
    /// 父类实例：定义 + 闭实参。父类 spec 是 GENERICINST（<c>class ChangeEvent&lt;T&gt; : EventBase&lt;ChangeEvent&lt;T&gt;&gt;</c>）时
    /// 把里面的形参换成本类实参——运行时父类是那个实例，体积按它自己的布局算，不是泛型定义表里那份。
    /// <c>Known</c> 为假：有父类但实参收不拢；<c>Definition</c> 为空且 <c>Known</c> 为真：没有父类（System.Object、接口）。
    /// </summary>
    private (TypeDefinition? Definition, ImmutableArray<TypeKey> Arguments, bool Known) ParentInstance(
        TypeDefinition definition,
        ImmutableArray<TypeKey> arguments)
    {
        if (definition.ParentTypeSpecIndex is { } spec
            && _facts.TypeModels.TryGetValue(spec, out var model)
            && model.Value.Kind == 0x15)
        {
            return (model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex) is { } genericIndex
                && _facts.Types.TryGetValue(genericIndex, out var generic)
                && !model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty
                && CloseArgumentIndices(model.Value.GenericArgumentTypeIndices, arguments.IsDefault ? [] : arguments) is { } closed
                    ? (generic.Value, closed, true)
                    : (null, [], false);
        }

        if (NextParentTypeIndex(definition) is not { } parentIndex)
        {
            return (null, [], true);
        }

        return _facts.Types.TryGetValue(parentIndex, out var parent)
            ? (parent.Value, [], GenericParameterCount(parent.Value) == 0)
            : (null, [], false);
    }

    /// <summary>
    /// 类实例的 <c>instance_size</c> 与 <c>actualSize</c>（il2cpp <c>Class::LayoutFieldsLocked</c>）。非泛型类的体积在
    /// typeDefinitionSizes 里是事实；泛型实例运行时按实参重新布局，这里照同一套规则算。算不出来返回 null。
    /// </summary>
    private (long Size, long Actual)? ClassInstanceExtent(
        TypeDefinition definition,
        ImmutableArray<TypeKey> arguments,
        int depth,
        int chain,
        bool allowOpenTypeParameterAsReference,
        LayoutVisitState visit)
    {
        if (chain >= 32)
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        if (IsValueType(definition))
        {
            return null;
        }

        if (GenericParameterCount(definition) > 0)
        {
            return ClassInstanceLayout(definition, arguments, depth, chain, allowOpenTypeParameterAsReference, visit) is { } layout
                ? (layout.Size, layout.ActualSize)
                : null;
        }

        return InstanceSizeOf(definition) is { } size
            ? (size, ActualInstanceSize(definition, chain, visit) ?? size)
            : null;
    }

    /// <summary>
    /// 泛型类实例（定义 + 闭实参）的字段布局，照 il2cpp <c>Class::LayoutFieldsLocked</c>：父类实例的 actualSize（不补尾部
    /// 对齐，Clang ABI 下父类尾部的填充会被子类字段用掉）交给 <c>FieldLayout::LayoutFields</c>，本类字段从那里按各自对齐量
    /// 接着排（2020–6000 同一套）。没有自己的实例字段时 <c>Fields</c> 为空，体积仍然算数——子类从这里接着排。
    /// 父类或任何一个字段量不出来就整份放弃。
    /// </summary>
    private GenericValueLayoutInfo? ClassInstanceLayout(
        TypeDefinition definition,
        ImmutableArray<TypeKey> arguments,
        int depth,
        int chain,
        bool allowOpenTypeParameterAsReference = false,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        if (depth >= MaximumLayoutDepth || chain >= 32)
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        if (arguments.IsDefaultOrEmpty)
        {
            return null;
        }

        if (allowOpenTypeParameterAsReference && arguments.Any(argument => ContainsTypeParameter(argument)))
        {
            return ComputeClassInstanceLayout(definition, arguments, depth, chain, allowOpenTypeParameterAsReference: true, visit);
        }

        var cacheKey = (definition.Index, new TypeKey(string.Empty, string.Empty, string.Empty, arguments));
        if (_classInstanceLayouts.TryGetValue(cacheKey, out var cached))
        {
            return cached;
        }

        if (!visit.ActiveClassInstances.Add(cacheKey))
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        // 字段类型绕回自己时不重入；仅在真正触及深度上限或环时跳过缓存 null。
        var savedHit = visit.DepthOrCycleHit;
        visit.DepthOrCycleHit = false;
        GenericValueLayoutInfo? computed;
        bool incomplete;
        try
        {
            computed = ComputeClassInstanceLayout(definition, arguments, depth, chain, allowOpenTypeParameterAsReference: false, visit);
            incomplete = visit.DepthOrCycleHit;
        }
        finally
        {
            visit.ActiveClassInstances.Remove(cacheKey);
            visit.DepthOrCycleHit = savedHit || visit.DepthOrCycleHit;
        }

        if (computed is not null || !incomplete)
        {
            _classInstanceLayouts.TryAdd(cacheKey, computed);
        }

        return computed;
    }

    private GenericValueLayoutInfo? ComputeClassInstanceLayout(
        TypeDefinition definition,
        ImmutableArray<TypeKey> arguments,
        int depth,
        int chain,
        bool allowOpenTypeParameterAsReference,
        LayoutVisitState visit)
    {
        var allowOpen = allowOpenTypeParameterAsReference && !HasValueTypeConstraintOnDefinition(definition);
        var parentSize = ObjectHeaderBytes();
        var parentActual = parentSize;
        var parent = ParentInstance(definition, arguments);
        if (!parent.Known)
        {
            return null;
        }

        if (parent.Definition is { } parentDefinition)
        {
            if (ClassInstanceExtent(parentDefinition, parent.Arguments, depth, chain + 1, allowOpen, visit) is not var (size, actual))
            {
                return null;
            }

            parentSize = size;
            parentActual = actual;
        }

        var fields = ImmutableArray.CreateBuilder<GenericLayoutField>();
        var offset = parentActual;
        var alignment = (long)TargetPointerSize;
        for (var fieldIndex = definition.Fields.Start; fieldIndex < definition.Fields.End; fieldIndex++)
        {
            if (!_facts.Fields.TryGetValue(fieldIndex, out var field)
                || IsStaticField(field.Value))
            {
                continue;
            }

            // 同值类型那条：同样整份放弃（见上）。
            if (field.Value.TypeIndex is not { } typeIndex
                || SizeAlignOfType(typeIndex, arguments, depth, allowOpen, visit) is not var (size, align, type))
            {
                return null;
            }

            offset = AlignUp(offset, align);
            fields.Add(new GenericLayoutField(field.Value, offset, size, type));
            offset += Math.Max(size, 1);
            alignment = Math.Max(alignment, align);
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_GLAYOUT") == "1")
        {
            Console.Error.WriteLine($"[glayout] {DeclaringTypeKey(definition).FullName}<{string.Join(",", arguments.Select(argument => argument.Name))}> parent={parentActual}: {string.Join(" ", fields.Select(field => $"{field.Field.Name}@{field.Offset}/{field.Size}(定义表 {field.Field.Offset})"))}");
        }

        return new GenericValueLayoutInfo(
            definition,
            fields.ToImmutable(),
            Math.Max(parentSize, AlignUp(offset, alignment)),
            alignment,
            offset);
    }

    /// <summary>
    /// 非泛型类的实际数据体积（il2cpp <c>Il2CppClass::actualSize</c>）：父类实例的实际体积与本类各实例字段的末尾
    /// （位移 + max(大小, 1)）取大，不补尾部对齐；根是对象头。父类是泛型实例（<c>class Foo : Base&lt;int&gt;</c>）时
    /// 按那个实例的布局。字段大小算不出时返回 null，调用方退回对齐过的 instance_size。
    /// </summary>
    private long? ActualInstanceSize(TypeDefinition definition, int chain, LayoutVisitState visit)
    {
        if (_actualInstanceSizes.TryGetValue(definition.Index, out var cached))
        {
            return cached;
        }

        if (!visit.ActiveActualSizes.Add(definition.Index))
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        var savedHit = visit.DepthOrCycleHit;
        visit.DepthOrCycleHit = false;
        long? computed;
        bool incomplete;
        try
        {
            computed = ComputeActualInstanceSize(definition, chain, visit);
            incomplete = visit.DepthOrCycleHit;
        }
        finally
        {
            visit.ActiveActualSizes.Remove(definition.Index);
            visit.DepthOrCycleHit = savedHit || visit.DepthOrCycleHit;
        }

        if (computed is not null || !incomplete)
        {
            _actualInstanceSizes.TryAdd(definition.Index, computed);
        }

        return computed;
    }

    private long? ComputeActualInstanceSize(TypeDefinition definition, int chain, LayoutVisitState visit)
    {
        var actual = ObjectHeaderBytes();
        var parent = ParentInstance(definition, []);
        if (!parent.Known)
        {
            return null;
        }

        if (parent.Definition is { } parentDefinition)
        {
            if (ClassInstanceExtent(parentDefinition, parent.Arguments, 0, chain + 1, false, visit) is not var (_, parentActual))
            {
                return null;
            }

            actual = parentActual;
        }

        for (var fieldIndex = definition.Fields.Start; fieldIndex < definition.Fields.End; fieldIndex++)
        {
            if (!_facts.Fields.TryGetValue(fieldIndex, out var field) || IsStaticField(field.Value))
            {
                continue;
            }

            if (field.Value.Offset is not { } stored
                || stored < 0
                || field.Value.TypeIndex is not { } fieldType
                || SizeAlignOfType(fieldType, [], 0, false, visit) is not var (size, _, _))
            {
                return null;
            }

            actual = Math.Max(actual, stored + Math.Max(size, 1));
        }

        return actual;
    }

    /// <summary>
    /// 泛型定义（类或值类型）的实例字段在「类型形参全是引用类型」的实例里的位移（字段下标 → 位移）。metadata 的 fieldOffsets
    /// 对泛型定义整列是占位：il2cpp <c>LayoutFieldsLocked</c> 对 <c>Class::IsGeneric</c> 直接返回，每个实例各自布局。只拿到定义
    /// （共享实现里的 this、没写实参的键）时，引用共享的那个实例就是这份。算不出来返回 null。
    /// </summary>
    private IReadOnlyDictionary<int, long>? ReferenceInstanceOffsets(TypeDefinition definition, LayoutVisitState? visit = null)
    {
        if (_referenceInstanceOffsets.TryGetValue(definition.Index, out var cached))
        {
            return cached;
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_GLAYOUT") == "census"
            && Interlocked.CompareExchange(ref _referenceLayoutsTraced, 1, 0) == 0)
        {
            TraceReferenceLayouts();
        }

        visit ??= new LayoutVisitState();
        if (!visit.ActiveReferenceOffsets.Add(definition.Index))
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        var savedHit = visit.DepthOrCycleHit;
        visit.DepthOrCycleHit = false;
        IReadOnlyDictionary<int, long>? offsets = null;
        bool incomplete;
        try
        {
            if (GenericParameterCount(definition) is > 0 and var count)
            {
                ImmutableArray<TypeKey> arguments = [.. Enumerable.Repeat(new TypeKey(CoreLibAssemblyName(), "System", "Object"), count)];
                if (!IsValueType(definition))
                {
                    offsets = ClassInstanceLayout(definition, arguments, 0, 0, false, visit)?.Fields
                        .ToDictionary(field => field.Field.Index, field => field.Offset);
                }
                else if (ValueInstanceLayout(definition, arguments, 0, false, visit) is { } layout)
                {
                    // 值类型的表按装箱口径记（含对象头）时，这里也照那个口径给：调用方按表的口径加减头。
                    var header = ObjectHeaderBytes();
                    var shift = ValueTypeOffsetsAreBoxed(definition, header) ? header : 0;
                    offsets = layout.Fields.ToDictionary(field => field.Field.Index, field => field.Offset + shift);
                }
            }

            incomplete = visit.DepthOrCycleHit;
        }
        finally
        {
            visit.ActiveReferenceOffsets.Remove(definition.Index);
            visit.DepthOrCycleHit = savedHit || visit.DepthOrCycleHit;
        }

        if (offsets is not null || !incomplete)
        {
            _referenceInstanceOffsets.TryAdd(definition.Index, offsets);
        }

        return offsets;
    }

    /// <summary>
    /// 实例字段布局随类型实参变化的闭泛型类型（类或值类型）：实参里有不能证明是引用类型的（值类型、未知），定义上那一份
    /// 引用共享实例的位移就对不上。返回按 il2cpp <c>FieldLayout::LayoutFields</c> 重排的实例布局（值类型的位移是未装箱的）；
    /// 实参全是引用类型、不是闭泛型类型、或布局算不出时返回 null。
    /// </summary>
    private GenericValueLayoutInfo? ArgumentDependentLayout(TypeKey key)
    {
        if (!key.IsConstructed && !TryParsePrintedGeneric(key, out key))
        {
            return null;
        }

        if (AreReferenceArguments(key.Arguments))
        {
            return null;
        }

        return (GenericClassLayout(key) ?? GenericValueLayout(key)) is { Fields.Length: > 0 } layout ? layout : null;
    }

    /// <summary>
    /// <c>IL2CPP_TRACE_GLAYOUT=census</c>：把每个泛型类定义的引用共享实例布局打出来（<c>字段@位移/体积(粗排位移)</c>），
    /// 拿去和机器码里自动属性访问器读写的位移对账（<c>tools/layoutcheck.py</c>）。换新输入时先跑一遍。
    /// </summary>
    private void TraceReferenceLayouts()
    {
        foreach (var (index, fact) in _facts.Types.OrderBy(pair => pair.Key))
        {
            var definition = fact.Value;
            if (GenericParameterCount(definition) is not (> 0 and var count))
            {
                continue;
            }

            var instanceFields = Enumerable.Range(definition.Fields.Start, Math.Max(0, definition.Fields.End - definition.Fields.Start))
                .Count(fieldIndex => _facts.Fields.TryGetValue(fieldIndex, out var field) && !IsStaticField(field.Value));
            if (instanceFields == 0)
            {
                continue;
            }

            // 值类型的位移按未装箱的打（访问器里 this 指向值本身），粗排那份按表的口径换算过来。
            var value = IsValueType(definition);
            var shift = value && ValueTypeOffsetsAreBoxed(definition, ObjectHeaderBytes()) ? ObjectHeaderBytes() : 0;
            ImmutableArray<TypeKey> arguments = [.. Enumerable.Repeat(new TypeKey(CoreLibAssemblyName(), "System", "Object"), count)];
            var layout = value ? ValueInstanceLayout(definition, arguments, 0) : ClassInstanceLayout(definition, arguments, 0, 0);
            Console.Error.WriteLine(
                $"[glcensus]\t{definition.AssemblyName}\t{DeclaringTypeKey(definition).FullName}\t{count}\t"
                + (layout is null
                    ? "?"
                    : string.Join(" ", layout.Fields.Select(field => $"{field.Field.Name}@{field.Offset}/{field.Size}({(field.Field.Offset is { } coarse ? (coarse - shift).ToString() : "-")})"))));
        }
    }

    /// <summary>实参都能证明是引用类型：这个实例的布局就是引用共享的那一份（<see cref="ReferenceInstanceOffsets"/>）。</summary>
    private bool AreReferenceArguments(ImmutableArray<TypeKey> arguments) =>
        arguments.All(argument => SizeAlignOfKey(argument, EvidenceSet.Empty, 0) is { Type: TypeConstraint.ManagedReference });

    /// <summary>
    /// <paramref name="queried"/> 的祖先里布局随实参变的泛型实例（<c>AxisControl : InputControl&lt;float&gt;</c> 的
    /// <c>InputControl&lt;float&gt;</c>），从近到远。这些层的字段不在引用共享那份布局的位移上，要按各自的实例布局认。
    /// </summary>
    private ImmutableArray<GenericValueLayoutInfo> ArgumentDependentAncestors(TypeDefinition queried, TypeKey owner)
    {
        owner = PrintedGenericTypeKeys.Normalize(owner);
        var cacheKey = (queried.Index, owner.IsConstructed ? owner : default);
        if (_argumentDependentAncestors.TryGetValue(cacheKey, out var cached))
        {
            return cached;
        }

        var found = ImmutableArray.CreateBuilder<GenericValueLayoutInfo>();
        foreach (var link in TypeChainIndices(queried.Index).Skip(1))
        {
            if (_facts.Types.TryGetValue(link, out var ancestor)
                && GenericParameterCount(ancestor.Value) > 0
                && ClosedGenericArguments(queried, ancestor.Value, owner) is { Length: > 0 } closed
                && !AreReferenceArguments(closed)
                && ClassInstanceLayout(ancestor.Value, closed, 0, 0) is { Fields.Length: > 0 } layout)
            {
                found.Add(layout);
            }
        }

        var result = found.ToImmutable();
        _argumentDependentAncestors.TryAdd(cacheKey, result);
        return result;
    }

    /// <summary>
    /// 位移落在某个布局随实参变的祖先自己的字段区间里时，那一层说了算：<paramref name="layout"/> 是那一层的实例布局，
    /// 返回起点正好对上的字段（落在字段内部时为空）。不在任何这样的祖先里时 <paramref name="layout"/> 为空，调用方照定义表找。
    /// </summary>
    private GenericLayoutField? ArgumentDependentAncestorField(
        TypeDefinition queried,
        TypeKey owner,
        long offset,
        out GenericValueLayoutInfo? layout)
    {
        layout = null;
        foreach (var ancestor in ArgumentDependentAncestors(queried, owner))
        {
            if (offset >= ancestor.Fields[0].Offset && offset < ancestor.ActualSize)
            {
                layout = ancestor;
                return ancestor.Fields.FirstOrDefault(field => field.Offset == offset);
            }
        }

        return null;
    }

    private TypeDefinition? UniqueClassDefinition(TypeKey definitionKey, int arity)
    {
        if (arity > 0 && definitionKey.Name.IndexOf('`') < 0)
        {
            var spelled = definitionKey with { Name = $"{definitionKey.Name}`{arity}" };
            if (TypeDefinitionFor(spelled) is { } spelledIndex
                && _facts.Types.TryGetValue(spelledIndex, out var spelledFact)
                && string.Equals(spelledFact.Value.Name, spelled.Name, StringComparison.Ordinal))
            {
                return IsValueType(spelledFact.Value) ? null : spelledFact.Value;
            }
        }

        TypeDefinition? definition = null;
        if (TypeDefinitionFor(definitionKey) is { } index
            && !IsAmbiguousTypeName(definitionKey)
            && _facts.Types.TryGetValue(index, out var exact))
        {
            definition = exact.Value;
        }

        definition ??= MatchUniqueType(definitionKey);
        definition = OfArity(definition, definitionKey, arity);
        return definition is { } found && !IsValueType(found) ? found : null;
    }

    /// <summary><see cref="DefinitionOfArity"/> 的定义版：<paramref name="definitionKey"/> 是去掉实参之后的键，实参个数另给。</summary>
    private TypeDefinition? OfArity(TypeDefinition? found, TypeKey definitionKey, int arity) =>
        DefinitionOfArity(found?.Index, definitionKey, arity) is { } index
            ? index == found?.Index ? found : _facts.Types.TryGetValue(index, out var fact) ? fact.Value : null
            : null;

    private GenericValueLayoutInfo? ComputeGenericValueLayout(
        TypeKey constructed,
        int depth,
        bool allowOpenTypeParameterAsReference,
        LayoutVisitState visit)
    {
        // 嵌套泛型结构体（List<T>.Enumerator）的名字没有反引号，形参继承外层容器：不按名字核对实参个数，
        // 每个 VAR 的位置必须落在实参表内（SizeAlignOfType 里查）。定义按 TypesMatching 的全部拼法找，
        // 必须唯一（Namespace 位写外层时 Dictionary / HashSet 的 Enumerator 不会撞进来）。
        if (UniqueValueTypeDefinition(constructed.Definition, constructed.Arguments.Length) is not { } definition
            || (constructed.Arguments.Length > 0 && GenericParameterCount(definition) == 0)
            || (GenericArity(definition.Name) is var arity
                && arity > 0
                && arity != constructed.Arguments.Length
                && GenericParameterCount(definition) != constructed.Arguments.Length))
        {
            return null;
        }

        return ValueInstanceLayout(definition, WithInstantiatedArguments(constructed, definition).Arguments, depth, allowOpenTypeParameterAsReference, visit);
    }

    /// <summary>泛型值类型实例（定义 + 闭实参）的字段布局：从 0 起按声明顺序排，位移是未装箱的。</summary>
    private GenericValueLayoutInfo? ValueInstanceLayout(
        TypeDefinition definition,
        ImmutableArray<TypeKey> arguments,
        int depth,
        bool allowOpenTypeParameterAsReference = false,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        var allowOpen = allowOpenTypeParameterAsReference && !HasValueTypeConstraintOnDefinition(definition);
        var fields = ImmutableArray.CreateBuilder<GenericLayoutField>();
        var pack = definition.PackingSize;
        var isExplicit = definition.IsExplicitLayout;
        var headerBytes = ObjectHeaderBytes();
        var isBoxed = isExplicit && ValueTypeOffsetsAreBoxed(definition, headerBytes);
        var offset = 0L;
        var maxEnd = 0L;
        var alignment = 1L;
        for (var fieldIndex = definition.Fields.Start; fieldIndex < definition.Fields.End; fieldIndex++)
        {
            if (!_facts.Fields.TryGetValue(fieldIndex, out var field)
                || IsStaticField(field.Value))
            {
                continue;
            }

            // 算不出的字段 ⇒ 整份放弃：截断会给出错误的 Size/Alignment，
            // 调用方（值类型大小 / ABI 分类）拿到错的比拿不到更糟（实测 1 个测试回归）。
            if (field.Value.TypeIndex is not { } typeIndex
                || SizeAlignOfType(typeIndex, arguments, depth, allowOpen, visit) is not var (size, align, type))
            {
                return null;
            }

            var fieldAlign = pack > 0 ? Math.Min(align, pack) : align;
            long fieldOffset;
            if (isExplicit && field.Value.Offset is { } rawOff && rawOff >= 0)
            {
                fieldOffset = isBoxed ? rawOff - headerBytes : rawOff;
            }
            else
            {
                fieldOffset = AlignUp(offset, fieldAlign);
            }

            fields.Add(new GenericLayoutField(field.Value, fieldOffset, size, type));
            var fieldEnd = fieldOffset + Math.Max(size, 1);
            if (!isExplicit)
            {
                offset = fieldEnd;
            }

            maxEnd = Math.Max(maxEnd, fieldEnd);
            alignment = Math.Max(alignment, fieldAlign);
        }

        // 空泛型结构体（如 `struct Tag<T> {}`、`struct DefaultComparer<T> {}`）：IL2CPP 实际尺寸为 (1, 1)，
        // 返回 null 会导致所有外层包裹结构体（如 ValueTuple<Tag<T>, int>）整体布局失败。
        if (fields.Count == 0)
        {
            return new GenericValueLayoutInfo(definition, [], 1, 1, 1);
        }

        var finalOffset = isExplicit ? maxEnd : offset;
        if (definition.InlineArrayLength is { } inlineLen and > 1 && fields.Count == 1)
        {
            var stride = Math.Max(1, AlignUp(finalOffset, alignment));
            finalOffset = checked(stride * inlineLen);
        }

        return new GenericValueLayoutInfo(
            definition,
            fields.ToImmutable(),
            Math.Max(1, AlignUp(finalOffset, alignment)),
            alignment,
            finalOffset);
    }

    /// <summary>
    /// 唯一对得上的值类型定义。先按 <c>TypeDefinitionFor</c> 的精确拼法（短名撞车时拒绝），再退到
    /// <see cref="MatchUniqueType"/>（认 script.json 的 <c>Outer.Inner</c>、去掉反引号的外层名等拼法）。
    /// </summary>
    private TypeDefinition? UniqueValueTypeDefinition(TypeKey definitionKey, int arity)
    {
        // `System.Nullable`（静态类）与 `System.Nullable`1`（结构体）同名：带实参时先按 metadata 的反引号拼法找。
        if (arity > 0 && definitionKey.Name.IndexOf('`') < 0)
        {
            var spelled = definitionKey with { Name = $"{definitionKey.Name}`{arity}" };
            if (TypeDefinitionFor(spelled) is { } spelledIndex
                && _facts.Types.TryGetValue(spelledIndex, out var spelledFact)
                && string.Equals(spelledFact.Value.Name, spelled.Name, StringComparison.Ordinal))
            {
                return IsValueType(spelledFact.Value) ? spelledFact.Value : null;
            }
        }

        TypeDefinition? definition = null;
        if (TypeDefinitionFor(definitionKey) is { } index
            && !IsAmbiguousTypeName(definitionKey)
            && _facts.Types.TryGetValue(index, out var exact))
        {
            definition = exact.Value;
        }

        definition ??= MatchUniqueType(definitionKey);
        definition = OfArity(definition, definitionKey, arity);
        return definition is { } found && IsValueType(found) ? found : null;
    }

    /// <summary>
    /// <c>Enumerator&lt;object&gt;</c> / <c>KeyValuePair&lt;string, int&gt;</c> 这种把实参写进名字的键，拆成带
    /// <see cref="TypeKey.GenericArguments"/> 的形式。拆不出来（不是泛型写法、实参认不出）返回 false。
    /// </summary>
    private static bool TryParsePrintedGeneric(TypeKey printed, out TypeKey constructed) =>
        PrintedGenericTypeKeys.TryParse(printed, out constructed);

    /// <summary>
    /// 泛型实例键（带实参或名字里写着 <c>&lt;…&gt;</c>）对应的唯一类型定义。引用类型的泛型实例
    /// （<c>List&lt;T&gt;</c> 本身）算不出值类型布局，值类型性要回到定义上看。
    /// </summary>
    private TypeDefinition? TryParsePrintedGenericDefinition(TypeKey key)
    {
        var constructed = key;
        if (!constructed.IsConstructed && !TryParsePrintedGeneric(constructed, out constructed))
        {
            return null;
        }

        // 先拿带实参的键去认：元数在键上，`ValueTuple<…四个…>` 说的是 ValueTuple`4。去掉实参再按名字找（下面），同名不同元数的
        // （非泛型的 System.ValueTuple、别处嵌着的同名类型）先把候选占了，按元数再筛已经筛不回来。
        if (TypesMatching(constructed, contextDeclaringType: null) is [var sized] && GenericParameterCount(sized) == constructed.Arguments.Length)
        {
            return sized;
        }

        var types = TypesMatching(constructed.Definition, contextDeclaringType: null);
        if (types.Length == 0 && !string.IsNullOrEmpty(constructed.Assembly))
        {
            types = TypesMatching(constructed.Definition with { Assembly = string.Empty }, contextDeclaringType: null);
        }

        // script.json 的嵌套写法 `List.Enumerator<object>`：要的是外层 List`1 里那个叫 Enumerator 的嵌套类型，
        // 不是外层本身——按 arity 过滤会把 List`1 挑出来，枚举器就被当成了引用类型。
        var nested = constructed.Definition.Name.Split('.', StringSplitOptions.RemoveEmptyEntries);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_FRAME") == "1")
        {
            Console.Error.WriteLine($"[frame] 泛型定义 {key} → {constructed.Definition} 匹配={string.Join(",", types.Select(type => type.Namespace + "." + type.Name + (type.DeclaringTypeIndex is { } d ? "@" + TypeKeyFor(d)?.Name : string.Empty)))}");
        }

        if (nested.Length >= 2)
        {
            var inner = PrintedGenericTypeKeys.StripArity(nested[^1]);
            var outer = PrintedGenericTypeKeys.StripArity(nested[^2]);
            var innerMatches = types
                .Where(type => string.Equals(PrintedGenericTypeKeys.StripArity(type.Name), inner, StringComparison.Ordinal)
                    && type.DeclaringTypeIndex is { } declaringIndex
                    && TypeKeyFor(declaringIndex) is { } declaring
                    && string.Equals(PrintedGenericTypeKeys.StripArity(declaring.Name), outer, StringComparison.Ordinal))
                .ToArray();
            if (innerMatches.Length == 1)
            {
                return innerMatches[0];
            }

            var sizedInner = innerMatches
                .Where(type => GenericParameterCount(type) == constructed.Arguments.Length)
                .ToArray();
            if (sizedInner.Length == 1)
            {
                return sizedInner[0];
            }
        }

        // `System.Nullable`（静态类）与 `System.Nullable`1` 同名不同 arity：带实参的键只认 arity 对得上的那个。
        // 嵌套泛型结构体（List<T>.Enumerator）名字没有反引号，arity 继承外层，不能按 arity 过滤。
        var byArity = types.Where(type => GenericArity(type.Name) == constructed.Arguments.Length
            || GenericParameterCount(type) == constructed.Arguments.Length).ToArray();
        if (byArity.Length == 1)
        {
            return byArity[0];
        }

        return types.Length == 1 ? types[0] : null;
    }

    /// <summary>带 GenericArguments，或名字末尾写着一组 <c>&lt;…&gt;</c> 实参。</summary>
    private static bool LooksGeneric(TypeKey key) => PrintedGenericTypeKeys.LooksGeneric(key);

    private static long AlignUp(long value, long alignment) =>
        alignment <= 1 ? value : (value + alignment - 1) / alignment * alignment;

    /// <summary><c>Nullable`1</c> → 1；没有反引号后缀 → 0。</summary>
    private static int GenericArity(string name)
    {
        var tick = name.LastIndexOf('`');
        return tick >= 0 && int.TryParse(name[(tick + 1)..], out var arity) ? arity : 0;
    }

    /// <summary>types 表里某一项在给定实参下的（体积、对齐量、类型约束）。</summary>
    private (long Size, long Alignment, TypeConstraint Type)? SizeAlignOfType(
        int typeIndex,
        ImmutableArray<TypeKey> arguments,
        int depth,
        bool allowOpenTypeParameterAsReference = false,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        if (depth >= MaximumLayoutDepth)
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        if (!_facts.TypeModels.TryGetValue(typeIndex, out var fact)
            || !fact.CanRewrite)
        {
            return null;
        }

        var model = fact.Value;
        var evidence = fact.Evidence;
        var ptrSize = TargetPointerSize;

        // C# 11 ref 字段（如 Span<T>._reference / ByReference<T>）：Il2CppType.byref=1 且 Kind 常为 VAR/VALUETYPE。
        // 无论 T 是什么值类型（如 Matrix4x4），ref 字段在实例中恒占 1 枚指针宽度，绝不能展开为 T 的值体积！
        if (model.ByRef && model.Kind != 0x10)
        {
            TypeConstraint targetType;
            if (model.Kind == 0x13
                && TypeParameterPosition(model) is { } refPos
                && refPos >= 0
                && refPos < arguments.Length)
            {
                var argKey = arguments[refPos];
                targetType = SizeAlignOfKey(argKey, evidence, depth + 1, allowOpenTypeParameterAsReference, visit)?.Type
                    ?? new TypeConstraint.ManagedReference(argKey, evidence);
            }
            else if (model.Kind == 0x15
                && InstantiatedTypeKeyWithSubstitution(model, arguments, evidence, depth) is { } refNested)
            {
                targetType = model.GenericDefinitionIndex is { } gd && IsValueType(gd)
                    ? new TypeConstraint.ManagedValue(refNested, evidence)
                    : new TypeConstraint.ManagedReference(refNested, evidence);
            }
            else
            {
                targetType = ResolveType(typeIndex);
            }

            return (ptrSize, ptrSize, WrapByRef(targetType, model.Attributes, evidence));
        }

        switch (model.Kind)
        {
            case 0x02 or 0x04 or 0x05:
                return (1, 1, ResolveType(typeIndex));
            case 0x03 or 0x06 or 0x07:
                return (2, 2, ResolveType(typeIndex));
            case 0x08 or 0x09 or 0x0C:
                return (4, 4, ResolveType(typeIndex));
            case 0x0A or 0x0B or 0x0D:
                return (8, 8, ResolveType(typeIndex));
            case 0x18 or 0x19:
                return (ptrSize, ptrSize, ResolveType(typeIndex));
            case 0x16:
                return (ptrSize * 3, ptrSize, ResolveType(typeIndex));
            case 0x14 or 0x1D:
                return (ptrSize, ptrSize,
                    SubstitutedArrayType(model, arguments, evidence, depth) ?? ResolveType(typeIndex));
            case 0x0F:
                return (ptrSize, ptrSize,
                    SubstitutedPointerType(model, arguments, evidence, depth) ?? ResolveType(typeIndex));
            case 0x1F or 0x20:
                // CMOD_REQD / CMOD_OPT（如 volatile 字段）：透传底层元素类型布局。
                return model.ElementTypeIndex is { } modElem
                    ? SizeAlignOfType(modElem, arguments, depth + 1, allowOpenTypeParameterAsReference, visit)
                    : null;
            case 0x0E or 0x10 or 0x12 or 0x1B or 0x1C:
                return (ptrSize, ptrSize, ResolveType(typeIndex));
            case 0x11:
                return model.TypeDefinitionIndex is { } valueDefinition
                    ? SizeAlignOfValueDefinition(valueDefinition, ResolveType(typeIndex), depth, visit)
                    : null;
            case 0x13:
                // 泛型形参：先找到它是第几个 T，再换成实参。
                if (TypeParameterPosition(model) is not { } position
                    || position < 0
                    || position >= arguments.Length)
                {
                    return null;
                }

                return SizeAlignOfKey(arguments[position], evidence, depth + 1, allowOpenTypeParameterAsReference, visit);
            case 0x15:
                // 嵌套的泛型实例（Dictionary<K,V>.Entry 里的 KeyValuePair<K,V>）：实参里可能还有 VAR，先代换。
                if (InstantiatedTypeKeyWithSubstitution(model, arguments, evidence, depth) is not { } nested)
                {
                    return null;
                }

                if (model.GenericDefinitionIndex is { } genericDefinition && IsValueType(genericDefinition))
                {
                    return GenericValueLayout(nested, depth + 1, allowOpenTypeParameterAsReference, visit) is { } layout
                        ? (layout.Size, layout.Alignment, new TypeConstraint.ManagedValue(nested, evidence))
                        : null;
                }

                return (ptrSize, ptrSize, new TypeConstraint.ManagedReference(nested, evidence));
            default:
                return null;
        }
    }

    /// <summary>
    /// 数组（ECMA-335 SZARRAY / ARRAY）的元素按实参代换，维数不变：<c>Box&lt;T&gt;.items</c> 的 <c>T[]</c>
    /// 在 <c>Box&lt;S&gt;</c> 里是 <c>S[]</c>。元素不是 VAR / 泛型实例时返回 null（照原样解析）。
    /// </summary>
    private TypeConstraint? SubstitutedArrayType(
        TypeModel model,
        ImmutableArray<TypeKey> arguments,
        EvidenceSet evidence,
        int depth,
        ImmutableArray<TypeKey> methodArguments = default)
    {
        if (model.ElementTypeIndex is not { } elementIndex
            || !_facts.TypeModels.TryGetValue(elementIndex, out var element)
            || !MentionsTypeParameter(element.Value, 0))
        {
            return null;
        }

        if (SubstitutedKey(elementIndex, arguments, evidence, depth + 1, methodArguments) is not { } closed)
        {
            return null;
        }

        var rank = model.Kind == 0x1D ? 1 : Math.Max(model.ArrayRank, 2);
        return new TypeConstraint.ManagedReference(closed with { Name = closed.Name + ManagedArrayType.RankSuffix(rank) }, evidence);
    }

    /// <summary>非托管指针（<c>IL2CPP_TYPE_PTR = 0x0F</c>）的元素按实参代换：<c>UnsafeList&lt;T&gt;.Ptr</c> 的 <c>T*</c> 在 <c>&lt;int&gt;</c> 里是 <c>int*</c>。</summary>
    private TypeConstraint? SubstitutedPointerType(
        TypeModel model,
        ImmutableArray<TypeKey> arguments,
        EvidenceSet evidence,
        int depth,
        ImmutableArray<TypeKey> methodArguments = default)
    {
        if (model.ElementTypeIndex is not { } elementIndex
            || !_facts.TypeModels.TryGetValue(elementIndex, out var element))
        {
            return null;
        }

        if (element.Value.Kind is 0x1F or 0x20 && element.Value.ElementTypeIndex is not null)
        {
            return SubstitutedPointerType(element.Value, arguments, evidence, depth + 1, methodArguments);
        }

        TypeConstraint? target = element.Value.Kind switch
        {
            0x13 when TypeParameterPosition(element.Value) is { } position
                && position >= 0
                && position < arguments.Length =>
                    SizeAlignOfKey(arguments[position], evidence, depth + 1)?.Type
                    ?? new TypeConstraint.ManagedValue(arguments[position], evidence),
            0x1E when !methodArguments.IsDefaultOrEmpty
                && TypeParameterPosition(element.Value) is { } methodPos
                && methodPos >= 0
                && methodPos < methodArguments.Length =>
                    SizeAlignOfKey(methodArguments[methodPos], evidence, depth + 1)?.Type
                    ?? new TypeConstraint.ManagedValue(methodArguments[methodPos], evidence),
            0x15 when InstantiatedTypeKeyWithSubstitution(element.Value, arguments, evidence, depth + 1, methodArguments) is { } nested =>
                new TypeConstraint.ManagedValue(nested, evidence),
            0x0F => SubstitutedPointerType(element.Value, arguments, evidence, depth + 1, methodArguments),
            _ => null
        };
        return target is not null ? new TypeConstraint.NativePointer(target, MemoryRegion.UnknownHeap, evidence) : null;
    }

    private TypeKey? InstantiatedTypeKeyWithSubstitution(
        TypeModel model,
        ImmutableArray<TypeKey> arguments,
        EvidenceSet evidence,
        int depth,
        ImmutableArray<TypeKey> methodArguments = default)
    {
        if (TypeKeyFor(model.GenericDefinitionIndex ?? model.TypeDefinitionIndex) is not { } definition
            || model.GenericArgumentTypeIndices.IsDefaultOrEmpty)
        {
            return null;
        }

        var substituted = ImmutableArray.CreateBuilder<TypeKey>(model.GenericArgumentTypeIndices.Length);
        foreach (var argumentIndex in model.GenericArgumentTypeIndices)
        {
            if (!_facts.TypeModels.TryGetValue(argumentIndex, out var argument))
            {
                return null;
            }

            // VAR 是声明类型的第几个形参，MVAR 是方法自己的第几个形参（Il2CppGenericParameter.num）。
            // 没给方法实参时 MVAR 照原样解析（共享方法体自己的 T）。
            if (argument.Value.Kind == 0x13
                || argument.Value.Kind == 0x1E && !methodArguments.IsDefaultOrEmpty)
            {
                var scope = argument.Value.Kind == 0x13 ? arguments : methodArguments;
                if (TypeParameterPosition(argument.Value) is not { } position
                    || position < 0
                    || position >= scope.Length)
                {
                    return null;
                }

                substituted.Add(scope[position]);
                continue;
            }

            // 实参自己是泛型实例或数组（List<T[]>、IEnumerable<IGrouping<TKey, TSource>>）：里面的 VAR / MVAR 逐层代换。
            if (argument.Value.Kind is 0x15 or 0x14 or 0x1D or 0x0F
                && SubstitutedKey(argumentIndex, arguments, evidence, depth + 1, methodArguments) is { } nested)
            {
                substituted.Add(nested);
                continue;
            }

            if (ManagedArrayType.KeyOf(ResolveType(argumentIndex, evidence, depth + 1)) is not { } key)
            {
                return null;
            }

            substituted.Add(key);
        }

        return definition with { GenericArguments = substituted.ToImmutable() };
    }

    /// <summary>
    /// 签名类型树上的代换：VAR 换声明类型实参、MVAR 换方法实参，GENERICINST 的实参与 SZARRAY / ARRAY / PTR 的元素逐层递归
    /// （<c>T[]</c>、<c>T[][]</c>、<c>T*</c>、<c>List&lt;T[]&gt;</c>）；其余类型照原样解析成键。缺实参时为空。
    /// </summary>
    private TypeKey? SubstitutedKey(
        int typeIndex,
        ImmutableArray<TypeKey> arguments,
        EvidenceSet evidence,
        int depth,
        ImmutableArray<TypeKey> methodArguments)
    {
        if (depth > 8 || !_facts.TypeModels.TryGetValue(typeIndex, out var model))
        {
            return null;
        }

        switch (model.Value.Kind)
        {
            case 0x13:
            {
                return !arguments.IsDefaultOrEmpty
                    && TypeParameterPosition(model.Value) is { } position
                    && position >= 0
                    && position < arguments.Length
                        ? arguments[position]
                        : null;
            }

            case 0x1E:
            {
                if (methodArguments.IsDefaultOrEmpty)
                {
                    return ManagedArrayType.KeyOf(ResolveType(typeIndex, evidence, depth + 1));
                }

                return TypeParameterPosition(model.Value) is { } position
                    && position >= 0
                    && position < methodArguments.Length
                        ? methodArguments[position]
                        : null;
            }

            case 0x15:
                return InstantiatedTypeKeyWithSubstitution(model.Value, arguments, evidence, depth, methodArguments);
            case 0x14 or 0x1D:
                return model.Value.ElementTypeIndex is { } element
                    && SubstitutedKey(element, arguments, evidence, depth + 1, methodArguments) is { } closed
                        ? closed with
                        {
                            Name = closed.Name + ManagedArrayType.RankSuffix(model.Value.Kind == 0x1D ? 1 : Math.Max(model.Value.ArrayRank, 2))
                        }
                        : null;
            case 0x0F:
                return model.Value.ElementTypeIndex is { } pointee
                    && SubstitutedKey(pointee, arguments, evidence, depth + 1, methodArguments) is { } closedPointee
                        ? closedPointee with { Name = closedPointee.Name + "*" }
                        : null;
            case 0x1F or 0x20:
                return model.Value.ElementTypeIndex is { } modElem
                    ? SubstitutedKey(modElem, arguments, evidence, depth + 1, methodArguments)
                    : null;
            default:
                return ManagedArrayType.KeyOf(ResolveType(typeIndex, evidence, depth + 1));
        }
    }

    /// <summary>键里（构造实参、数组元素，递归）还有没代换的类型形参。</summary>
    private static bool ContainsTypeParameter(TypeKey key, int depth = 0) =>
        IsBareTypeParameter(key)
        || depth < 8
            && (ManagedArrayType.RankOf(key.Name) is var rank and >= 1
                    && ContainsTypeParameter(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] }, depth + 1)
                || key.Arguments.Any(argument => ContainsTypeParameter(argument, depth + 1)));

    /// <summary>实参键的（体积、对齐量、类型约束）：基元按宽度，引用按指针，结构体按定义算。</summary>
    private (long Size, long Alignment, TypeConstraint Type)? SizeAlignOfKey(
        TypeKey key,
        EvidenceSet evidence,
        int depth,
        bool allowOpenTypeParameterAsReference = false,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        if (depth >= MaximumLayoutDepth)
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        var ptrSize = TargetPointerSize;

        // 数组实参（`ValueTuple<int, RewardClass[]>`）是一枚引用。名字对不上任何类型定义，以前量不出就整份布局放弃，字段退回定义表：两个字段都成了第一个实参。
        if (ManagedArrayType.RankOf(key.Name) > 0)
        {
            return (ptrSize, ptrSize, new TypeConstraint.ManagedReference(key, evidence));
        }

        // IL2CPP 共享枚举泛型占位类型（按底层整数宽度共享同一份原生实现，不在 metadata TypeDefinition 表中）：
        // 必须排在 IsReferenceLayoutTypeParameter 之前——否则 Assembly/Namespace 为空的 ByteEnum 会被误判成 8 字节引用类型形参，
        // 导致 Nullable<ByteEnum> 算成 16 字节而非 2 字节，吞掉栈上紧邻的局部变量。
        if (!key.IsConstructed && SharedGenericPlaceholders.EnumUnderlying(key) is { } underlying)
        {
            var bytes = underlying.Width / 8;
            return (bytes, bytes, new TypeConstraint.Integer(underlying.Width, underlying.Signedness, evidence));
        }

        // 仅在泛型布局查询显式允许（引用共享体或 RuntimeSpecializer 按 T = object 特化，且当前定义与形参均无 struct 约束，
        // 且裸名是作用域形参或不对应任何已知类型定义）时，将作用域内的无约束裸类型形参 T 视为指针宽度引用；
        // IsLayoutBound / AreReferenceArguments / SubstitutedType / 值特化体 / 非泛型方法绝不进入此分支。
        if (allowOpenTypeParameterAsReference && IsReferenceLayoutTypeParameter(key, visit.AllowFgsReferenceInstantiation))
        {
            return (ptrSize, ptrSize, new TypeConstraint.ManagedReference(key, evidence));
        }

        if (string.Equals(key.Namespace, "System", StringComparison.Ordinal) && !key.IsConstructed)
        {
            switch (key.Name)
            {
                case "Boolean":
                    return (1, 1, new TypeConstraint.Integer(1, Signedness.Unsigned, evidence));
                case "Byte":
                    return (1, 1, new TypeConstraint.Integer(8, Signedness.Unsigned, evidence));
                case "SByte":
                    return (1, 1, new TypeConstraint.Integer(8, Signedness.Signed, evidence));
                case "Char":
                    return (2, 2, new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, true));
                case "Int16":
                    return (2, 2, new TypeConstraint.Integer(16, Signedness.Signed, evidence));
                case "UInt16":
                    return (2, 2, new TypeConstraint.Integer(16, Signedness.Unsigned, evidence));
                case "Int32":
                    return (4, 4, new TypeConstraint.Integer(32, Signedness.Signed, evidence));
                case "UInt32":
                    return (4, 4, new TypeConstraint.Integer(32, Signedness.Unsigned, evidence));
                case "Int64":
                    return (8, 8, new TypeConstraint.Integer(64, Signedness.Signed, evidence));
                case "UInt64":
                    return (8, 8, new TypeConstraint.Integer(64, Signedness.Unsigned, evidence));
                case "Single":
                    return (4, 4, new TypeConstraint.Float(32, evidence));
                case "Double":
                    return (8, 8, new TypeConstraint.Float(64, evidence));
                case "IntPtr":
                case "UIntPtr":
                    return (ptrSize, ptrSize, ByRefParameterAccessFolding.TryPrimitiveView(key, evidence, ptrSize)!);
                case "String" or "Object":
                    return (ptrSize, ptrSize, new TypeConstraint.ManagedReference(key, evidence));
            }
        }

        if (key.IsConstructed)
        {
            // script.json 打印形拆出来的实参（`List.Enumerator<KeyValuePair<object, object>>` 里的 KeyValuePair）没有命名空间、
            // 也没有反引号 arity：精确拼法找不到时按 arity 拼写 / 唯一匹配再找一次值类型定义——找不到就当引用，
            // 会把 16 字节的 KeyValuePair 量成 8，整颗枚举器少 8 字节。
            var valueDefinition = TypeDefinitionFor(key) is { } constructedDefinition && !IsAmbiguousTypeName(key.Definition) && IsValueType(constructedDefinition)
                || UniqueValueTypeDefinition(key.Definition, key.Arguments.Length) is not null;
            if (valueDefinition && GenericValueLayout(key, depth + 1, allowOpenTypeParameterAsReference, visit) is { } layout)
            {
                return (layout.Size, layout.Alignment, new TypeConstraint.ManagedValue(key, evidence));
            }

            // 唯一匹配没给出布局（找不到定义，或找到的是同名的非泛型类型）：看叫这个名字、带这个元数的全部定义。
            if (SizeAlignOfShortGenericName(key, evidence, depth, out var named, allowOpenTypeParameterAsReference, visit))
            {
                return named;
            }

            return valueDefinition
                ? null
                : (ptrSize, ptrSize, new TypeConstraint.ManagedReference(key, evidence));
        }

        if (TypeDefinitionFor(key) is not { } index
            || IsAmbiguousTypeName(key)
            || !_facts.Types.TryGetValue(index, out var definition))
        {
            return SizeAlignOfShortName(key, evidence, depth, visit);
        }

        if (!IsValueType(definition.Value))
        {
            return (ptrSize, ptrSize, new TypeConstraint.ManagedReference(key, evidence));
        }

        return SizeAlignOfValueDefinition(index, new TypeConstraint.ManagedValue(key, evidence), depth, visit);
    }

    /// <summary>
    /// 打印形的实参只有简单名（<c>Nullable&lt;Color&gt;</c>），叫这个名字的定义又不止一个时，这个泛型定义在 metadata 里实际有的实例说了算：
    /// sa 实例化过的只有 <c>Nullable&lt;UnityEngine.Color&gt;</c>，System.Drawing.Color 没当过它的实参。量不出来时整颗值退回定义的体积（16，实际 20），
    /// 帧上这颗值的尾部就成了别的东西（调用前清零的 0）。
    /// </summary>
    private TypeKey WithInstantiatedArguments(TypeKey constructed, TypeDefinition definition)
    {
        var instantiations = _instantiations;
        if (instantiations is null)
        {
            var built = _facts.TypeModels.Values
                .Where(model => model.Value.GenericDefinitionIndex is not null && !model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty)
                .ToLookup(model => model.Value.GenericDefinitionIndex!.Value, model => model.Value.GenericArgumentTypeIndices);
            instantiations = Interlocked.CompareExchange(ref _instantiations, built, null) ?? built;
        }

        var arguments = constructed.Arguments;
        for (var position = 0; position < arguments.Length; position++)
        {
            if (arguments[position] is not { IsConstructed: false } argument
                || !string.IsNullOrEmpty(argument.Namespace)
                || TypesNamedLike(argument) is not { Length: > 1 } named)
            {
                continue;
            }

            var used = instantiations[definition.Index]
                .Select(instance => position < instance.Length && _facts.TypeModels.TryGetValue(instance[position], out var model) ? model.Value.TypeDefinitionIndex : null)
                .OfType<int>()
                .Distinct()
                .Where(index => named.Any(candidate => candidate.Index == index))
                .ToArray();
            if (used is [var exact] && _facts.Types.TryGetValue(exact, out var fact))
            {
                arguments = arguments.SetItem(position, DeclaringTypeKey(fact.Value));
            }
        }

        return arguments == constructed.Arguments ? constructed : constructed with { GenericArguments = arguments };
    }

    /// <summary>
    /// 只有方法表时打印形的实参不带命名空间（<c>Nullable&lt;Vector3&gt;</c> 的 Vector3）或只写外层（<c>Enumerator&lt;int, DeadBody.BoneInfo&gt;</c>）。叫这个名字的定义可能不止一个（引擎的和游戏自己的），
    /// 布局只要大小和对齐：都对得上就有答案。量不出来的话整颗 Nullable 判不成值类型，同名的静态类 System.Nullable 顶上来，帧上的 16 字节只剩 8。
    /// </summary>
    private (long Size, long Alignment, TypeConstraint Type)? SizeAlignOfShortName(
        TypeKey key,
        EvidenceSet evidence,
        int depth,
        LayoutVisitState visit)
    {
        (long Size, long Alignment, TypeConstraint Type)? agreed = null;
        var ptrSize = TargetPointerSize;
        foreach (var candidate in TypesNamedLike(key))
        {
            var measured = IsValueType(candidate)
                ? SizeAlignOfValueDefinition(candidate.Index, new TypeConstraint.ManagedValue(key, evidence), depth, visit)
                : (ptrSize, ptrSize, new TypeConstraint.ManagedReference(key, evidence));
            if (measured is not { } size
                || agreed is { } earlier && (earlier.Size != size.Size || earlier.Alignment != size.Alignment || earlier.Type.GetType() != size.Type.GetType()))
            {
                return null;
            }

            agreed = size;
        }

        return agreed;
    }

    /// <summary>
    /// 打印形的构造实参只有简单名，叫这个名字、带这个元数的定义不止一个（mscorlib 里 <c>Mono.ValueTuple`2</c> 与 <c>System.ValueTuple`2</c>）：
    /// 唯一匹配找不到。和非泛型的简单名同理（<see cref="SizeAlignOfShortName"/>），布局只要大小和对齐——候选全是值类型、按这组实参
    /// 排出来的体积和对齐都一样，或全是引用类型，就有答案；值类型引用类型都有、排不出来、排得不一样，就是不知道（结果为 null，
    /// 外层整份布局放弃）。以前这里一律当成一枚引用：16 字节的 <c>(T1, T2)</c> 量成 8，<c>List&lt;(Action, object)&gt;.Enumerator</c>
    /// 少 8 字节，帧上那颗枚举器盖不住 <c>_current.Item2</c>，留成帧上的裸读。没有候选时返回 false，照旧按引用。
    /// </summary>
    private bool SizeAlignOfShortGenericName(
        TypeKey key,
        EvidenceSet evidence,
        int depth,
        out (long Size, long Alignment, TypeConstraint Type)? measured,
        bool allowOpenTypeParameterAsReference = false,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        measured = null;
        var definition = key.Definition;
        var spelled = definition.Name.Contains('`', StringComparison.Ordinal)
            ? []
            : TypesNamedLike(definition with { Name = $"{definition.Name}`{key.Arguments.Length}" });
        // 嵌套在泛型外层里的类型自己的名字上没有元数（`Dictionary.Enumerator<…>`）：按连同外层的形参个数对。
        var candidates = spelled.Length > 0
            ? spelled
            : [.. TypesNamedLike(definition).Where(type => GenericParameterCount(type) == key.Arguments.Length)];
        if (candidates.Length == 0)
        {
            return false;
        }

        var ptrSize = TargetPointerSize;
        foreach (var candidate in candidates)
        {
            (long Size, long Alignment, TypeConstraint Type)? size = !IsValueType(candidate)
                ? (ptrSize, ptrSize, new TypeConstraint.ManagedReference(key, evidence))
                : ValueInstanceLayout(candidate, key.Arguments, depth + 1, allowOpenTypeParameterAsReference, visit) is { } layout
                    ? (layout.Size, layout.Alignment, new TypeConstraint.ManagedValue(key, evidence))
                    : null;
            if (size is not { } found
                || measured is { } earlier
                    && (earlier.Size != found.Size || earlier.Alignment != found.Alignment || earlier.Type.GetType() != found.Type.GetType()))
            {
                measured = null;
                return true;
            }

            measured = found;
        }

        return true;
    }

    /// <summary>
    /// 非泛型值类型定义的体积与对齐量。体积来自 typeDefinitionSizes（去掉对象头），对齐量按字段递归取最大。
    /// 枚举按底层整数。
    /// </summary>
    private (long Size, long Alignment, TypeConstraint Type)? SizeAlignOfValueDefinition(
        int definitionIndex,
        TypeConstraint type,
        int depth,
        LayoutVisitState? visit = null)
    {
        visit ??= new LayoutVisitState();
        if (depth >= MaximumLayoutDepth)
        {
            visit.DepthOrCycleHit = true;
            return null;
        }

        if (!_facts.Types.TryGetValue(definitionIndex, out var fact))
        {
            return null;
        }

        var definition = fact.Value;
        if (type is TypeConstraint.Enum { Underlying: { } underlying })
        {
            var width = Math.Max(1, underlying.Width / 8);
            return (width, width, type);
        }

        if (IsEnumDefinition(definition))
        {
            // 枚举的底层类型是 value__ 字段。
            for (var fieldIndex = definition.Fields.Start; fieldIndex < definition.Fields.End; fieldIndex++)
            {
                if (_facts.Fields.TryGetValue(fieldIndex, out var field)
                    && !IsStaticField(field.Value)
                    && field.Value.TypeIndex is { } valueType
                    && SizeAlignOfType(valueType, [], depth + 1, false, visit) is var (size, align, _))
                {
                    return (size, align, type);
                }
            }

            return null;
        }

        var key = DeclaringTypeKey(definition);
        if (UnboxedInstanceSize(key) is not { } unboxed || unboxed <= 0)
        {
            return null;
        }

        var pack = CustomAttributes?.GetStructLayout(definition.Index) is { Pack: > 0 } slPack
            ? slPack.Pack
            : definition.PackingSize;
        if (definition.IsExplicitLayout && pack == 0 && definition.InstanceSize is > 0)
        {
            // libil2cpp Class::LayoutFieldsLocked 对非泛型 TYPE_ATTRIBUTE_EXPLICIT_LAYOUT 跳过 FieldLayout::LayoutFields，
            // 且 il2cpp.exe 生成的显式布局联合体在未显式指定 Pack 时按 #pragma pack(push, tp, 1) 排布，minimumAlignment 保持为 1。
            return (unboxed, 1, type);
        }

        var alignment = 1L;
        var any = false;
        for (var fieldIndex = definition.Fields.Start; fieldIndex < definition.Fields.End; fieldIndex++)
        {
            if (!_facts.Fields.TryGetValue(fieldIndex, out var field) || IsStaticField(field.Value))
            {
                continue;
            }

            if (field.Value.TypeIndex is not { } fieldType
                || SizeAlignOfType(fieldType, [], depth + 1, false, visit) is not var (_, fieldAlign, _))
            {
                return null;
            }

            alignment = Math.Max(alignment, pack > 0 ? Math.Min(fieldAlign, pack) : fieldAlign);
            any = true;
        }

        if (!any)
        {
            return (unboxed, Math.Min(unboxed, pack > 0 ? pack : TargetPointerSize), type);
        }

        return (unboxed, alignment, type);
    }

    private bool IsEnumDefinition(TypeDefinition definition) => IsEnumType(definition);

    /// <summary>
    /// 方法的 metadata 返回类型，类型形参按 <paramref name="method"/> 的声明类型实参代换
    /// （<see cref="IMethodReturnTypeLookup"/>）。
    /// </summary>
    public TypeConstraint? MethodReturnType(MethodKey method)
    {
        if (SignatureDefinition(method, out method) is not { } found
            || found.Value.ReturnTypeIndex is not { } returnIndex
            || !_facts.TypeModels.TryGetValue(returnIndex, out var model))
        {
            return null;
        }

        return InSignaturePosition(SubstitutedType(returnIndex, model, method, model.Evidence.Union(found.Evidence)), model.Value);
    }

    /// <summary>
    /// 签名位（形参、返回）上的类型：按引用的那一位（ECMA-335 II.23.2.10 Param / II.23.2.11 RetType 的 BYREF）代换的是被引用的类型，
    /// 位本身仍是一枚地址。返回位上丢了这一层，<c>ref T Data</c> 在 <c>SharedStatic&lt;TypeIndex&gt;</c> 上就成了「返回一颗 TypeIndex」，
    /// 经返回地址的写被当成对临时值的赋值。
    /// </summary>
    private static TypeConstraint? InSignaturePosition(TypeConstraint? type, TypeModel position) =>
        type is not null && position.Kind != 0x10 && position.ByRef
            ? WrapByRef(type, position.Attributes, type.Evidence)
            : type;

    /// <inheritdoc cref="IMethodReturnTypeLookup.MethodReturnTypeInScope"/>
    public TypeConstraint? MethodReturnTypeInScope(MethodKey method) =>
        SignatureDefinition(method, out method) is { } found
        && found.Value.ReturnTypeIndex is { } returnIndex
        && _facts.TypeModels.TryGetValue(returnIndex, out var model)
            ? InSignaturePosition(SubstitutedType(returnIndex, model, method, model.Evidence.Union(found.Evidence), parametersInScope: true), model.Value)
            : null;

    public TypeKey? DeclaredReturnParameter(MethodKey method) =>
        SignatureDefinition(method, out _) is { } found
        && found.Value.ReturnTypeIndex is { } index
        && _facts.TypeModels.TryGetValue(index, out var model)
        && model.CanRewrite && model.Value.Kind is 0x13 or 0x1E
        && TypeParameterPosition(model.Value) is >= 0
        && InSignaturePosition(ResolveType(index, model.Evidence.Union(found.Evidence)), model.Value)
            is TypeConstraint.ManagedReference { Type: { } parameter }
            ? parameter
            : null;

    /// <inheritdoc cref="IMethodReturnTypeLookup.ClosedSupertype"/>
    public TypeKey? ClosedSupertype(TypeKey type, TypeKey definition)
    {
        var closed = PrintedGenericTypeKeys.Normalize(type);
        if (Supertypes(closed) is not { } supertypes)
        {
            return null;
        }

        TypeKey? found = null;
        foreach (var super in supertypes)
        {
            if (!super.IsConstructed || !TypeKey.SameDefinition(super, definition)
                || !string.IsNullOrEmpty(definition.Assembly) && !string.IsNullOrEmpty(super.Assembly)
                    && !TypeKey.SameAssemblyOrCoreLib(super.Assembly, definition.Assembly))
            {
                continue;
            }

            if (found is { } seen && !SameInstantiation(seen, super, requireIdentity: true))
            {
                return null;
            }

            found = super;
        }

        return found;
    }

    /// <inheritdoc cref="IMethodReturnTypeLookup.MethodParameterTypes"/>
    public ImmutableArray<TypeConstraint>? MethodParameterTypes(MethodKey method) => ParameterTypes(method, parametersInScope: false);

    /// <inheritdoc cref="IMethodReturnTypeLookup.MethodParameterTypesInScope"/>
    public ImmutableArray<TypeConstraint>? MethodParameterTypesInScope(MethodKey method) => ParameterTypes(method, parametersInScope: true);

    /// <inheritdoc cref="IMethodReturnTypeLookup.MethodIsStatic"/>
    public bool? MethodIsStatic(MethodKey method) =>
        SignatureDefinition(method, out _)?.Value.IsStatic;

    private ImmutableArray<TypeConstraint>? ParameterTypes(MethodKey method, bool parametersInScope)
    {
        if (SignatureDefinition(method, out method) is not { } found)
        {
            return null;
        }

        return ParameterTypes(method, found, parametersInScope);
    }

    private ImmutableArray<TypeConstraint>? ParameterTypes(MethodKey method, ProvenFact<MethodDefinition> found,
        bool parametersInScope)
    {
        // 没有形参的方法形参表是默认值：那是「一个形参也没有」，不是「不知道」。metadata 说有形参而表缺着才是签名不全。
        if (found.Value.ParameterTypeIndices.IsDefault && found.Value.Parameters.Count > 0)
        {
            return null;
        }

        var indices = found.Value.ParameterTypeIndices.IsDefault ? [] : found.Value.ParameterTypeIndices;
        if (indices.Length != found.Value.Parameters.Count) return null;

        var builder = ImmutableArray.CreateBuilder<TypeConstraint>(indices.Length);
        for (var slot = 0; slot < indices.Length; slot++)
        {
            var index = indices[slot];
            if (!_facts.TypeModels.TryGetValue(index, out var model) || !model.CanRewrite
                || SubstitutedType(index, model, method, model.Evidence.Union(found.Evidence), parametersInScope, suppressOpenArrayTypeParameters: !parametersInScope) is not { } type)
            {
                return null;
            }

            builder.Add(RefineParameterByRefDirection(found.Value, slot, index, InSignaturePosition(type, model.Value)!));
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 签名里的一个类型，类型形参按 <paramref name="method"/> 代换：VAR 换声明类型实参、MVAR 换方法类型实参、
    /// GENERICINST 里的 VAR 先代换；其余照原样解析。实参不够代换时为空。
    /// </summary>
    /// <param name="parametersInScope">
    /// 实参里的类型形参（<c>T</c>）是正在反编译的那个泛型定义自己的：共享实现里 <c>method-&gt;klass</c> 是
    /// <c>C&lt;T&gt;</c>，它的 RGCTX 按 T 膨胀，顺链拿到的 <c>D&lt;T&gt;</c> 再按 T 膨胀——T 在源码里可写，代换结果照收。
    /// </param>
    private TypeConstraint? SubstitutedType(int typeIndex, ProvenFact<TypeModel> model, MethodKey method, EvidenceSet evidence, bool parametersInScope = false, int depth = 0, bool suppressOpenArrayTypeParameters = false)
    {
        if (depth >= 32)
        {
            return ResolveType(typeIndex, evidence);
        }

        var arguments = method.DeclaringType.Arguments;
        switch (model.Value.Kind)
        {
            case 0x13:
                // 直接是 T：换成对应实参。
                if (arguments.IsDefaultOrEmpty
                    || TypeParameterPosition(model.Value) is not { } position
                    || position < 0
                    || position >= arguments.Length)
                {
                    return null;
                }

                return InScopeParameter(arguments[position], parametersInScope, evidence)
                    ?? SizeAlignOfKey(arguments[position], evidence, 0)?.Type
                    ?? InScopeInstance(arguments[position], parametersInScope, evidence);
            case 0x1E:
            {
                // 方法自己的类型形参（MVAR：GetComponent<T>() 的 T）：换成调用点的方法类型实参。
                var methodArguments = method.Arguments;
                if (methodArguments.IsDefaultOrEmpty
                    || TypeParameterPosition(model.Value) is not { } methodPosition
                    || methodPosition < 0
                    || methodPosition >= methodArguments.Length)
                {
                    return null;
                }

                return InScopeParameter(methodArguments[methodPosition], parametersInScope, evidence)
                    ?? SizeAlignOfKey(methodArguments[methodPosition], evidence, 0)?.Type
                    ?? InScopeInstance(methodArguments[methodPosition], parametersInScope, evidence);
            }
            case 0x15:
            {
                // 嵌套 / 相关的泛型实例（Enumerator<T>、ToList<TSource> 的 List<TSource>）：实参里的 VAR / MVAR 先代换。
                if (InstantiatedTypeKeyWithSubstitution(model.Value, arguments, evidence, 0, method.Arguments) is not { } key
                    || (!parametersInScope && key.Arguments.Any(argument => IsUnboundTypeParameterKey(argument))))
                {
                    return null;
                }

                var definition = model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex;
                return definition is { } index && IsValueType(index)
                    ? new TypeConstraint.ManagedValue(key, evidence)
                    : new TypeConstraint.ManagedReference(key, evidence);
            }

            case 0x14 or 0x1D:
                // 数组：元素按实参递归代换（T[] GetComponentsInChildren<T>(bool) 的 <Text> 实例返回 Text[]）。
                // 代换不了时照原样解析。代换出来还带类型形参、又不在作用域里时为空（与 VAR / GENERICINST 两支同一口径）：照原样给出定义里的 `T[]`
                // 就把被调方的占位当成了调用方的 T——ICollection<KeyValuePair<TKey, TValue>>.CopyTo 的形参成了 `T[]`，发射写成 `(T[])((object)array)`，运行时必抛。
                if (SubstitutedKey(typeIndex, arguments, evidence, 0, method.Arguments) is not { } array)
                {
                    return ResolveType(typeIndex, evidence);
                }

                return parametersInScope
                    || !ContainsTypeParameter(array)
                    || (!suppressOpenArrayTypeParameters && arguments.IsDefaultOrEmpty && method.Arguments.IsDefaultOrEmpty)
                    ? new TypeConstraint.ManagedReference(array, evidence)
                    : null;

            case 0x0F:
                return SubstitutedPointerType(model.Value, arguments, evidence, 0, method.Arguments)
                    ?? ResolveType(typeIndex, evidence);

            case 0x10:
                return model.Value.ElementTypeIndex is { } byRefElement
                    && byRefElement != typeIndex
                    && _facts.TypeModels.TryGetValue(byRefElement, out var byRefModel)
                    ? SubstitutedType(byRefElement, byRefModel, method, evidence, parametersInScope, depth + 1, suppressOpenArrayTypeParameters) is { } innerByRef
                        ? WrapByRef(innerByRef, model.Value.Attributes, evidence)
                        : null
                    : ResolveType(typeIndex, evidence);

            case 0x1F or 0x20:
                return model.Value.ElementTypeIndex is { } modElement
                    && modElement != typeIndex
                    && _facts.TypeModels.TryGetValue(modElement, out var modModel)
                    ? SubstitutedType(modElement, modModel, method, evidence, parametersInScope, depth + 1, suppressOpenArrayTypeParameters)
                    : ResolveType(typeIndex, evidence);

            default:
                return ResolveType(typeIndex, evidence);
        }
    }

    /// <inheritdoc cref="IMethodReturnTypeLookup.MethodReturnTypeDefinition"/>
    public TypeKey? MethodReturnTypeDefinition(MethodKey method)
    {
        if (SignatureDefinition(method, out _) is not { } found
            || found.Value.ReturnTypeIndex is not { } returnIndex
            || !_facts.TypeModels.TryGetValue(returnIndex, out var model))
        {
            return null;
        }

        return TypeKeyFor(model.Value.Kind == 0x15
            ? model.Value.GenericDefinitionIndex ?? model.Value.TypeDefinitionIndex
            : model.Value.TypeDefinitionIndex);
    }

    /// <inheritdoc cref="IMethodReturnTypeLookup.FixedReturnType"/>
    public TypeConstraint? FixedReturnType(MethodKey method) =>
        SignatureDefinition(method, out _) is { } found
        && found.Value.ReturnTypeIndex is { } returnIndex
        && _facts.TypeModels.TryGetValue(returnIndex, out var model)
        && !MentionsTypeParameter(model.Value, 0)
            ? ResolveType(returnIndex, model.Evidence.Union(found.Evidence))
            : null;

    /// <inheritdoc cref="IMethodReturnTypeLookup.ReturnTypeVariesWithInstance"/>
    public bool ReturnTypeVariesWithInstance(MethodKey method) =>
        SignatureDefinition(method, out _) is { } found
        && found.Value.ReturnTypeIndex is { } returnIndex
        && MentionsTypeParameter(returnIndex, 0);

    /// <summary>VAR/MVAR 本身，或泛型实例的实参、数组 / 指针 / 自定义修饰符的元素里有 VAR/MVAR。</summary>
    private bool MentionsTypeParameter(int typeIndex, int depth) =>
        depth < 64
        && _facts.TypeModels.TryGetValue(typeIndex, out var model)
        && model.Value.Kind switch
        {
            0x13 or 0x1E => true,
            0x15 => !model.Value.GenericArgumentTypeIndices.IsDefaultOrEmpty
                && model.Value.GenericArgumentTypeIndices.Any(argument => MentionsTypeParameter(argument, depth + 1)),
            0x0F or 0x10 or 0x14 or 0x1D or 0x1F or 0x20 => model.Value.ElementTypeIndex is { } element && MentionsTypeParameter(element, depth + 1),
            _ => false
        };

    /// <summary>先保留作用域内的形参身份，避免按全局简单名误绑定到同名值类型。</summary>
    private TypeConstraint? InScopeParameter(TypeKey argument, bool parametersInScope, EvidenceSet evidence) =>
        parametersInScope && IsBareTypeParameter(argument)
            && (TypeParameterSlot(argument) is not null || IsScopedGenericParameter(argument))
            ? new TypeConstraint.ManagedReference(argument, evidence)
            : null;

    /// <summary>实参是含调用方类型形参的泛型实例（<c>ValueTuple&lt;int, T1, T2&gt;</c>）：体积量不出，是值类型还是引用按定义说。</summary>
    private TypeConstraint? InScopeInstance(TypeKey argument, bool parametersInScope, EvidenceSet evidence) =>
        parametersInScope
        && argument.IsConstructed
        && TypeDefinitionFor(argument) is { } index
        && _facts.Types.TryGetValue(index, out var definition)
            ? IsValueType(definition.Value)
                ? new TypeConstraint.ManagedValue(argument, evidence)
                : new TypeConstraint.ManagedReference(argument, evidence)
            : null;

    private bool IsUnboundTypeParameterKey(TypeKey key, int depth = 0)
    {
        if (depth > 16)
        {
            return false;
        }

        if (TypeParameterSlot(key) is not null)
        {
            return true;
        }

        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            if (IsUnboundTypeParameterKey(key with { Name = key.Name[..^suffix.Length] }, depth + 1))
            {
                return true;
            }
        }

        if (key.IsConstructed)
        {
            foreach (var argument in key.Arguments)
            {
                if (IsUnboundTypeParameterKey(argument, depth + 1))
                {
                    return true;
                }
            }
        }

        return false;
    }

    /// <summary>实例化布局里落在该偏移起点上的字段；不在任何字段起点上就是 <see langword="null"/>。</summary>
    private InstanceFieldBinding? BindGenericInstanceField(TypeKey constructed, long offset)
    {
        if ((GenericValueLayout(constructed, allowOpenTypeParameterAsReference: true)
                ?? GenericClassLayout(constructed, allowOpenTypeParameterAsReference: true)) is not { } layout)
        {
            return null;
        }

        foreach (var field in layout.Fields)
        {
            if (field.Offset == offset)
            {
                // 布局随实参变的实例：键的声明类型带着这个实例（接收者的类型怎么写就怎么记）。后面的趟拿字段键的声明类型再来问
                // 相邻字段 / 下一格是什么的时候，问到的才是这个实例的布局——只记定义的话落到引用共享那份上，
                // `stp w8, w9, [this, #16]` 的第二路（<>2__current@20）在那份布局里没有字段，被当成无关的值丢掉。
                var declaring = AreReferenceArguments(PrintedGenericTypeKeys.Normalize(constructed).Arguments)
                    ? DeclaringTypeKey(layout.Definition)
                    : constructed;
                return new InstanceFieldBinding(
                    new FieldKey(declaring, field.Field.Name, field.Field.Token),
                    field.Type) { StorageType = field.StorageType };
            }
        }

        // 本类字段区间之前的是父类实例的字段（值类型没有继承）。
        return !IsValueType(layout.Definition) && offset < layout.Fields[0].Offset
            ? BindInheritedInstanceField(layout.Definition, offset, PrintedGenericTypeKeys.Normalize(constructed))
            : null;
    }
}
