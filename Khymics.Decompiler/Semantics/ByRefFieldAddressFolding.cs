using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ByRefFieldAddressFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 byref 实参上的 <c>obj + field_offset</c> 收成字段。
///
/// <c>Mathf.SmoothDamp(..., ref this.scrapeVolumeVel, ...)</c> 在 ARM64 上是
/// 把字段地址放进寄存器。源码里是 <c>ref</c> 字段，不是 <c>this + 84</c>。
/// 只在形参已标成 <see cref="TypeConstraint.ManagedByRef"/>、且偏移能唯一对上
/// 实例字段时才折。
///
/// 按引用返回的方法（签名的返回类型带 byref，<c>ref T NextNode =&gt; ref nextNode</c>）的返回值是同一种位置：<c>add x0, x0, #0x10; ret</c>
/// 返回的是那个字段的地址。IR 里按引用的位置上放的是存储本身（字段、数组元素），发射层写 <c>ref</c>。
/// </summary>
public static class ByRefFieldAddressFolding
{
    public static ByRefFieldAddressFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new ByRefFieldAddressFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var globalDependents = BuildGlobalDependents(definitions);
        var cursors = ArrayAddressing.CollectByteCursors(method);
        var readOnlyAddressLocals = ValueFieldAddressLocals(
            method,
            method.Method.DeclaringType,
            definitions,
            lookup);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var retypedLocals = new Dictionary<int, TypeConstraint?>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            // 同块到达定义：尾部拆开后的多赋值局部（如各臂各自 `x3 = ptr.add(off, this); SetProperty(..., x3, ...)`）
            // 不在全局单定义表里，但调用前就在本块刚赋值，按同块到达定义可精确解回 ref 字段。
            // 用轻量叠加视图共享全局 definitions，避免在万块巨型方法上逐块克隆整张表并 O(N²) 扫描失效项。
            var blockDefinitions = new BlockDefinitionOverlay(definitions, globalDependents);
            foreach (var statement in block.Statements)
            {
                var next = Rewrite(
                    statement,
                    method.Method.DeclaringType,
                    blockDefinitions,
                    lookup,
                    cursors,
                    ref folded);
                if (method.ReturnType is TypeConstraint.ManagedByRef { Type: { } returnedReferent }
                    && next is SemanticStatement.Return { Value: { } address } returned
                    && ReferencedStorage(address, returnedReferent, method.Method.DeclaringType, blockDefinitions, lookup, cursors) is { } storage)
                {
                    next = returned with { Value = storage };
                    folded++;
                }

                var beforeValueAddress = next;
                next = RewriteValueFieldAddress(
                    next,
                    method.Method.DeclaringType,
                    definitions,
                    lookup,
                    readOnlyAddressLocals,
                    ref folded);
                if (!ReferenceEquals(next, beforeValueAddress)
                    && next is SemanticStatement.Assign { Target: SemanticExpression.Local retypedTarget })
                {
                    if (!retypedLocals.TryGetValue(retypedTarget.Id, out var existingType))
                    {
                        retypedLocals[retypedTarget.Id] = retypedTarget.Type;
                    }
                    else if (existingType is not null
                        && !(existingType is TypeConstraint.ManagedValue a
                            && retypedTarget.Type is TypeConstraint.ManagedValue b
                            && TypeKey.SameDefinition(a.Type, b.Type)))
                    {
                        retypedLocals[retypedTarget.Id] = null;
                    }
                }

                blockDefinitions.Update(next);
                changed |= !ReferenceEquals(next, statement);
                statements.Add(next);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        if (folded == 0)
        {
            return new ByRefFieldAddressFoldingResult(method, 0);
        }

        var updated = SemanticReachability.KeepReachable(method, rewritten);
        var consistentRetypes = retypedLocals
            .Where(pair => pair.Value is not null)
            .ToDictionary(pair => pair.Key, pair => pair.Value!);
        if (consistentRetypes.Count > 0)
        {
            // 把已从「对象内部指针（ref Owner）」改写成「值类型字段拷贝（val FieldType）」的局部在所有使用点同步更新类型，
            // 避免后续按使用点类型查布局的引擎（如 AccessPathFolding）误把 `val FieldType` 上的偏移解成 `ref Owner` 的字段。
            var retypedBlocks = new Dictionary<int, SemanticBlock>();
            foreach (var block in updated.Blocks)
            {
                var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
                var blockChanged = false;
                foreach (var statement in block.Statements)
                {
                    var synced = SemanticExpressionRewrite.Statement(
                        statement,
                        expr => expr is SemanticExpression.Local loc && consistentRetypes.TryGetValue(loc.Id, out var newType)
                            ? loc with { Type = newType }
                            : expr);
                    blockChanged |= !ReferenceEquals(synced, statement);
                    statements.Add(synced);
                }

                if (blockChanged)
                {
                    retypedBlocks[block.Id] = block with { Statements = statements.ToImmutable() };
                }
            }

            if (retypedBlocks.Count > 0)
            {
                updated = SemanticReachability.KeepReachable(updated, retypedBlocks);
            }
        }

        return new ByRefFieldAddressFoldingResult(updated, folded);
    }

    private static Dictionary<int, List<int>> BuildGlobalDependents(IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var dependents = new Dictionary<int, List<int>>();
        foreach (var (key, expr) in definitions)
        {
            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                if (node is SemanticExpression.Local loc && loc.Id != key)
                {
                    if (!dependents.TryGetValue(loc.Id, out var list))
                    {
                        dependents[loc.Id] = list = [];
                    }

                    list.Add(key);
                }
            }
        }

        return dependents;
    }

    private sealed class BlockDefinitionOverlay(
        IReadOnlyDictionary<int, SemanticExpression> globalDefinitions,
        IReadOnlyDictionary<int, List<int>> globalDependents) : IReadOnlyDictionary<int, SemanticExpression>
    {
        private readonly Dictionary<int, SemanticExpression> _overrides = [];
        private readonly HashSet<int> _invalidated = [];
        private readonly Dictionary<int, HashSet<int>> _localDependents = [];
        private readonly Dictionary<int, List<int>> _localDepsOf = [];

        public void Update(SemanticStatement statement)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                return;
            }

            // 仅失效依赖 target.Id 的既有映射，保持与全量扫描严格等价但摊还 O(1)。
            if (globalDependents.TryGetValue(target.Id, out var gDeps))
            {
                foreach (var key in gDeps)
                {
                    if (key != target.Id && !_overrides.ContainsKey(key))
                    {
                        _invalidated.Add(key);
                    }
                }
            }

            if (_localDependents.TryGetValue(target.Id, out var lDeps))
            {
                foreach (var key in lDeps.ToArray())
                {
                    if (key != target.Id)
                    {
                        RemoveOverride(key);
                        _invalidated.Add(key);
                    }
                }
            }

            RemoveOverride(target.Id);
            if (UsesLocal(value, target.Id))
            {
                _invalidated.Add(target.Id);
                return;
            }

            _invalidated.Remove(target.Id);
            _overrides[target.Id] = value;
            var used = new List<int>();
            foreach (var node in SemanticExpressionWalk.All(value))
            {
                if (node is SemanticExpression.Local loc && loc.Id != target.Id)
                {
                    used.Add(loc.Id);
                    if (!_localDependents.TryGetValue(loc.Id, out var set))
                    {
                        _localDependents[loc.Id] = set = [];
                    }

                    set.Add(target.Id);
                }
            }

            if (used.Count > 0)
            {
                _localDepsOf[target.Id] = used;
            }
        }

        private void RemoveOverride(int key)
        {
            if (!_overrides.Remove(key))
            {
                return;
            }

            if (_localDepsOf.Remove(key, out var used))
            {
                foreach (var dep in used)
                {
                    if (_localDependents.TryGetValue(dep, out var set))
                    {
                        set.Remove(key);
                    }
                }
            }
        }

        public bool TryGetValue(int key, out SemanticExpression value)
        {
            if (_overrides.TryGetValue(key, out value!))
            {
                return true;
            }

            if (_invalidated.Contains(key))
            {
                value = null!;
                return false;
            }

            return globalDefinitions.TryGetValue(key, out value!);
        }

        public bool ContainsKey(int key) =>
            _overrides.ContainsKey(key) || (!_invalidated.Contains(key) && globalDefinitions.ContainsKey(key));

        public SemanticExpression this[int key] =>
            TryGetValue(key, out var value) ? value : throw new KeyNotFoundException();

        public IEnumerable<int> Keys =>
            _overrides.Keys.Concat(globalDefinitions.Keys.Where(k => !_overrides.ContainsKey(k) && !_invalidated.Contains(k)));

        public IEnumerable<SemanticExpression> Values =>
            Keys.Select(k => this[k]);

        public int Count =>
            _overrides.Count + globalDefinitions.Keys.Count(k => !_overrides.ContainsKey(k) && !_invalidated.Contains(k));

        public IEnumerator<KeyValuePair<int, SemanticExpression>> GetEnumerator() =>
            Keys.Select(k => new KeyValuePair<int, SemanticExpression>(k, this[k])).GetEnumerator();

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    private static bool UsesLocal(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Local loc && loc.Id == localId);

    /// <summary>
    /// <c>local = &amp;obj.field</c>，字段是值类型（<c>Nullable&lt;T&gt;</c> 最常见：
    /// <c>ldrb w8, [x19, #136]!</c> 读 hasValue 时把字段地址留在 x19，后面 <c>.Value</c> 经它读），
    /// 且该局部只被"读穿"（作 load 基址或字段接收者），从不写穿、不外传——那它就等价于按值抄一份
    /// 字段：<c>double? d = obj.Revenue;</c>。写穿或外传的仍是 byref，不动。
    /// </summary>
    private static SemanticStatement RewriteValueFieldAddress(
        SemanticStatement statement,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlySet<int> readOnlyAddressLocals,
        ref int folded)
    {
        if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign
            || !readOnlyAddressLocals.Contains(local.Id)
            || !IsAddressForm(assign.Value)
            || !TryField(assign.Value, context, definitions, lookup, out var field)
            || field.Type is not TypeConstraint.ManagedValue { Type: { } fieldType }
            || string.IsNullOrEmpty(fieldType.Name))
        {
            return statement;
        }

        folded++;
        return assign with
        {
            Target = local with { Type = field.Type },
            Value = field
        };
    }

    /// <summary>按 .NET 的通用约定不改 this 的实例方法：属性取值、ToString / Equals / GetHashCode / CompareTo / GetValueOrDefault。</summary>
    internal static bool IsReadOnlyInstanceMethod(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var member = name.LastIndexOf('.') is var dot && dot >= 0 ? name[(dot + 1)..] : name;
        return member.StartsWith("get_", StringComparison.Ordinal)
            || member is "GetValueOrDefault" or "Equals" or "GetHashCode" or "ToString" or "CompareTo";
    }

    private static bool IsAddressForm(SemanticExpression expression) =>
        Peel(expression) is SemanticExpression.RuntimeIntrinsic
        {
            Name: "ptr.add" or "arm64.add" or WritebackFolding.AddressWriteback
        }
        or SemanticExpression.Binary { Operator: "+" or "add" };

    /// <summary>
    /// 每次赋值都是"值类型字段的地址"、其余出现全是 load 基址或字段接收者的局部。出现在 store 的
    /// 地址位、调用实参、返回值、别的赋值右边或算术里的，都算外传/写穿，不在集合里。
    /// 同一局部在 if/else 两臂各取一次地址（两个 <c>is</c> 分支各读一次 <c>Revenue</c>）是常态，
    /// 所以不要求单赋值，只要求每次赋值都合格。
    /// </summary>
    private static HashSet<int> ValueFieldAddressLocals(
        SemanticMethod method,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup)
    {
        var disqualified = new HashSet<int>();
        var escaped = new HashSet<int>();
        var readThrough = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local target } assign:
                        if (!IsAddressForm(assign.Value)
                            || !TryField(assign.Value, context, definitions, lookup, out var field)
                            || field.Type is not TypeConstraint.ManagedValue { Type: { Name.Length: > 0 } })
                        {
                            disqualified.Add(target.Id);
                        }

                        // 右边本身若是裸局部（`b = a`）就是外传；否则按表达式树分类。
                        if (Peel(assign.Value) is SemanticExpression.Local copied)
                        {
                            escaped.Add(copied.Id);
                        }
                        else
                        {
                            Classify(assign.Value, isBase: false, escaped, readThrough);
                        }

                        break;
                    case SemanticStatement.Assign assign:
                        Classify(assign.Target, isBase: false, escaped, readThrough);
                        Classify(assign.Value, isBase: false, escaped, readThrough);
                        break;
                    case SemanticStatement.StoreIntrinsic store:
                        foreach (var argument in store.Arguments)
                        {
                            Classify(argument, isBase: false, escaped, readThrough);
                        }

                        break;
                    default:
                        foreach (var expression in SemanticExpressionWalk.All(statement).Take(1))
                        {
                            Classify(expression, isBase: false, escaped, readThrough);
                        }

                        break;
                }
            }
        }

        // 读穿到字段外面（`x23 = &this._min; ldr d3, [x23, #0x10]` 读的是后面的 _max）：这颗局部是对象里的一个内部指针，不是这个字段的拷贝。
        // 16 字节的余量是从字段里面起读、多带出的尾巴（`ldr q` 读 12 字节的 Vector3，第 4 条 lane 没人用）；起点就在字段外面的读是读兄弟字段
        // （DOTween Vector2Plugin.SetRelativeEndValue：`x8 = &t.startValue; ldp d1, d0, [x8]` 拆成两次读，第二次在 +8，是 t.endValue）。
        foreach (var load in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.RuntimeIntrinsic>())
        {
            if (load is { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local address, var displacement] }
                && SemanticConstants.TryInt64(displacement, out var offset)
                && definitions.TryGetValue(address.Id, out var defined)
                && TryField(defined, context, definitions, lookup, out var field)
                && field.Type is TypeConstraint.ManagedValue { Type: { } fieldType }
                && lookup.UnboxedInstanceSize(fieldType) is { } size
                && (offset < 0 || offset >= size || offset + Math.Max(load.AccessWidth, 1) > Math.Max(size, 16)))
            {
                disqualified.Add(address.Id);
            }
        }

        return readThrough
            .Where(id => !escaped.Contains(id) && !disqualified.Contains(id))
            .ToHashSet();
    }

    private static void Classify(
        SemanticExpression? expression,
        bool isBase,
        HashSet<int> escaped,
        HashSet<int> readThrough)
    {
        switch (expression)
        {
            case null:
                return;
            case SemanticExpression.Local local:
                (isBase ? readThrough : escaped).Add(local.Id);
                return;
            case SemanticExpression.Unary unary:
                Classify(unary.Operand, isBase, escaped, readThrough);
                return;
            case SemanticExpression.Field field:
                Classify(field.Receiver, isBase: true, escaped, readThrough);
                return;
            case SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 1 } load
                when load.Name.StartsWith("load.", StringComparison.Ordinal):
                Classify(load.Arguments[0], isBase: true, escaped, readThrough);
                foreach (var argument in load.Arguments.Skip(1))
                {
                    Classify(argument, isBase: false, escaped, readThrough);
                }

                return;
            case SemanticExpression.Binary binary:
                Classify(binary.Left, isBase: false, escaped, readThrough);
                Classify(binary.Right, isBase: false, escaped, readThrough);
                return;
            // 值类型上的只读实例方法（`x.get_Value()` / `x.GetValueOrDefault()`）以 ref this 传地址，
            // 但不改写 this，对副本调用结果一样。别的实例方法可能改写 this，算外传。
            case SemanticExpression.Call { Receiver: { } receiver } call
                when IsReadOnlyInstanceMethod(call):
                Classify(receiver, isBase: true, escaped, readThrough);
                foreach (var argument in call.Arguments)
                {
                    Classify(argument, isBase: false, escaped, readThrough);
                }

                return;
            default:
                // 调用实参 / 接收者、非 load 的 intrinsic、分配实参、lambda 体：局部一律算外传。
                foreach (var child in SemanticExpressionWalk.All(expression).Skip(1))
                {
                    if (child is SemanticExpression.Local nested)
                    {
                        escaped.Add(nested.Id);
                    }
                }

                return;
        }
    }

    /// <summary>
    /// 整棵表达式自底向上逐个看：实参里套着的调用（<c>Foo(Bar(ref x))</c>）、构造（<c>new ConfinerOven(in m_OriginalPath, …)</c>）、lambda 体里的都算。
    /// 以前只看语句顶层就是调用的那一种，构造与嵌套调用的 <c>this + 8</c> 一直留成 <c>Binary("+", this, 8)</c>。
    /// </summary>
    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        ref int folded)
    {
        if (statement is not (SemanticStatement.Assign or SemanticStatement.Expression or SemanticStatement.Return { Value: not null }))
        {
            return statement;
        }

        var count = 0;
        var next = SemanticExpressionMap.MapReads(statement, node => node switch
        {
            SemanticExpression.Call call => RewriteCall(call, context, definitions, lookup, cursors, ref count),
            SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false, Members.IsDefault: true } created =>
                RewriteConstruction(created, context, definitions, lookup, cursors, ref count),
            _ => node
        });
        folded += count;
        return count == 0 ? statement : next;
    }

    /// <summary>构造的实参与调用同一套：形参是 byref、实参是字段 / 元素的地址时就是那个存储。</summary>
    private static SemanticExpression RewriteConstruction(
        SemanticExpression.NewObject created,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        ref int folded)
    {
        var (arguments, types, changed) = RewriteArguments(created.Arguments, created.ParameterTypes, created.Evidence, context, definitions, lookup, cursors, ref folded);
        return changed ? created with { Arguments = arguments, ParameterTypes = types } : created;
    }

    private static SemanticExpression RewriteCall(
        SemanticExpression.Call call,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        ref int folded)
    {
        // 值类型实例方法的 this 是指针：`bytes[i].ToString("x2")` 编成 ldelema + call，clang 直接把元素地址
        // （il2cpp_array_addr：arr + 32 + i × 元素宽）交过去。接收者是数组元素地址、元素就是方法的声明类型时，
        // 它就是那个元素——C# 的 arr[i].M() 本来就原地作用于元素，可变的方法也一样。
        if (call.Receiver is { } receiver
            && call.Method is { DeclaringType: var declaring }
            && ArrayAddressing.TrySlot(receiver, 0, definitions, lookup, context, out var array, out var slot, out var fieldOffset, out var element, cursors)
            && fieldOffset == 0
            && ArrayAddressing.ElementKey(element) is { } elementKey
            && TypeKey.SameDefinition(elementKey, declaring))
        {
            folded++;
            call = call with { Receiver = new SemanticExpression.ArrayElement(array, slot, element, receiver.Evidence) };
        }

        // 同理，交过去的 this 是值类型字段的地址（`value.resource.IsAllocated`：栈上 StyleValue 的 +8 是 GCHandle resource，
        // 曾写成 `CallUnknown("get_IsAllocated", (long)value + 8)`）：接收者就是那个字段，类型要正好是方法的声明类型。
        else if (call.Receiver is { } fieldReceiver
            && call.Method is { DeclaringType: var valueDeclaring }
            && IsAddressForm(fieldReceiver)
            && lookup.IsValueType(valueDeclaring, context) == true
            && ReferencedStorage(fieldReceiver, valueDeclaring, context, definitions, lookup, cursors) is { } storage)
        {
            folded++;
            call = call with { Receiver = storage };
        }

        if (call.Arguments.IsDefaultOrEmpty)
        {
            return call;
        }

        var (rewrittenArguments, rewrittenTypes, rewrote) = RewriteArguments(call.Arguments, call.ParameterTypes, call.Evidence, context, definitions, lookup, cursors, ref folded);
        return rewrote
            ? call with
            {
                Arguments = rewrittenArguments,
                ParameterTypes = rewrittenTypes
            }
            : call;
    }

    private static (ImmutableArray<SemanticExpression> Arguments, ImmutableArray<TypeConstraint> Types, bool Changed) RewriteArguments(
        ImmutableArray<SemanticExpression> arguments,
        ImmutableArray<TypeConstraint> parameterTypes,
        EvidenceSet evidence,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        ref int folded)
    {
        var builder = arguments.ToBuilder();
        var types = parameterTypes.IsDefault
            ? ImmutableArray.CreateBuilder<TypeConstraint>()
            : parameterTypes.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var declared = index < types.Count ? types[index] : null;
            var alreadyByRef = declared is TypeConstraint.ManagedByRef;
            if (!alreadyByRef && !CanPassFieldAddress(declared))
            {
                continue;
            }

            // `ref arr[i]`：形参已是 byref、实参是数组元素地址（arr + 32 + i × 元素宽，元素类型与形参引的同一个），
            // 源码就是那个元素（SplinePoint.AreDifferent(ref a, ref spline.points[index])、Make2D(ref points[i])）。
            if (alreadyByRef
                && declared is TypeConstraint.ManagedByRef { Type: { } referent }
                && ArrayAddressing.TrySlot(builder[index], 0, definitions, lookup, context, out var elementArray, out var elementIndex, out var elementOffset, out var elementType, cursors)
                && elementOffset == 0
                && ArrayAddressing.ElementKey(elementType) is { } referencedElement
                && TypeKey.SameDefinition(referencedElement, referent))
            {
                builder[index] = new SemanticExpression.ArrayElement(elementArray, elementIndex, elementType, builder[index].Evidence);
                folded++;
                changed = true;
                continue;
            }

            // `ref arr[i].f`：值类型元素里某个字段的地址（arr + 32 + i × 元素宽 + 字段偏移），形参引的就是那个字段的类型
            // （iTween.ColorUpdate 的 `Mathf.SmoothDamp(…, ref colors[2].r, …)` 是 `add x0, arr, #0x40`，.g / .b / .a 再各加 4；
            // 以前写成 `ref (float)ToPointer(Binary<Color[]>("+", array, 64))`）。字段可以嵌几层，只认位移上正好一个、类型对得上的那个。
            if (alreadyByRef
                && declared is TypeConstraint.ManagedByRef { Type: { } fieldReferent }
                && ArrayAddressing.TrySlot(builder[index], 0, definitions, lookup, context, out var ownerArray, out var ownerIndex, out var withinElement, out var ownerElement, cursors)
                && ArrayAddressing.ElementKey(ownerElement) is { } ownerKey
                && lookup.IsValueType(ownerKey, context) == true
                && ElementField(
                    new SemanticExpression.ArrayElement(ownerArray, ownerIndex, ownerElement, builder[index].Evidence),
                    ownerKey,
                    withinElement,
                    fieldReferent,
                    lookup,
                    context) is { } elementField)
            {
                builder[index] = elementField;
                folded++;
                changed = true;
                continue;
            }

            // `ref v.x`：形参引的是 T，实参却是一颗结构体 S 本身——S 的地址就是它偏移 0 那个字段的地址，S 的首字段链上有 T 时
            // 交的就是那个字段（trench LeanSmooth.damp(Vector3 …, ref Vector3 currentVelocity, …) 逐分量调 float 版，
            // .y、.z 是 +4、+8 已经收成字段，.x 没有位移，写成了 `ref (float)currentVelocity`）。
            if (alreadyByRef
                && declared is TypeConstraint.ManagedByRef { Type: { } wanted }
                && LeadingFieldOfReferent(builder[index], wanted, context, lookup) is { } leading)
            {
                builder[index] = leading;
                folded++;
                changed = true;
                continue;
            }

            if (!TryField(
                    builder[index],
                    context,
                    definitions,
                    lookup,
                    out var field))
            {
                continue;
            }

            builder[index] = field;
            if (!alreadyByRef)
            {
                while (types.Count < builder.Count)
                {
                    types.Add(new TypeConstraint.Unknown(evidence));
                }

                types[index] = new TypeConstraint.ManagedByRef(
                    Referent(field),
                    evidence);
            }

            folded++;
            changed = true;
        }

        return (builder.ToImmutable(), types.ToImmutable(), changed);
    }

    /// <summary>
    /// 形参还没标成 byref，但实参是 <c>obj + fieldOff</c> 且结果类型仍是对象本身。
    /// 那是字段地址，不是另一个对象。<c>Array.Resize(ref slot, n)</c> 就是这个形状。
    /// 已经是数值形参的不改，避免把算出来的整数收成引用。
    /// </summary>
    private static bool CanPassFieldAddress(TypeConstraint? declared) =>
        declared is null
            or TypeConstraint.Unknown
            or TypeConstraint.ManagedReference
            or TypeConstraint.NativePointer
            or TypeConstraint.Integer;

    /// <summary>沿 <paramref name="argument"/> 的结构体类型偏移 0 的字段往里走，走到类型恰是 <paramref name="wanted"/> 的那一层；走不到为 null。</summary>
    private static SemanticExpression.Field? LeadingFieldOfReferent(
        SemanticExpression argument,
        TypeKey wanted,
        TypeKey context,
        IInstanceFieldLookup lookup)
    {
        TypeKey? start = argument switch
        {
            // 值类型实例方法的 this 是指向这颗值的指针（ECMA-335 I.8.6.1.5：值类型方法的 this 是托管指针）。
            SemanticExpression.Parameter { Index: -1 } when context is { Name.Length: > 0 } && lookup.IsValueType(context, context) == true => context,
            { Type: TypeConstraint.ManagedValue { Type: var value } } => value,
            { Type: TypeConstraint.ManagedByRef { Type: { } referenced } } => referenced,
            _ => null
        };
        if (start is not { } owner || TypeKey.SameDefinition(owner, wanted))
        {
            return null;
        }

        var current = argument;
        for (var depth = 0; depth < 4; depth++)
        {
            if (lookup.FindInstanceField(owner, 0, context) is not { } binding)
            {
                return null;
            }

            var field = new SemanticExpression.Field(binding.Key, current, false, binding.Type, argument.Evidence);
            if (IsReferent(binding.Type, wanted))
            {
                return field;
            }

            if (binding.Type is not TypeConstraint.ManagedValue { Type: var inner })
            {
                return null;
            }

            owner = inner;
            current = field;
        }

        return null;
    }

    /// <summary>
    /// 按引用的位置（<c>ref</c> 返回值）上的地址说的是哪处存储，引的类型是 <paramref name="referent"/>：数组元素、值类型元素里的字段、
    /// 对象 / 结构体里位移正好对上的字段（落在内嵌结构体的起点时沿首字段走到类型对得上的那一层）。<c>ref</c> 要求类型完全一致，
    /// 类型对不上的不认（null，地址照旧留着）。
    /// </summary>
    private static SemanticExpression? ReferencedStorage(
        SemanticExpression address,
        TypeKey referent,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors)
    {
        // 返回位上的值套着一层按签名定型的 abi.return_cast：按引用返回时里面就是那枚地址。
        while (address is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var cast] })
        {
            address = cast;
        }

        if (address is SemanticExpression.Field or SemanticExpression.ArrayElement)
        {
            return null;
        }

        if (ArrayAddressing.TrySlot(address, 0, definitions, lookup, context, out var array, out var index, out var within, out var elementType, cursors)
            && ArrayAddressing.ElementKey(elementType) is { } elementKey)
        {
            var element = new SemanticExpression.ArrayElement(array, index, elementType, address.Evidence);
            if (within == 0 && TypeKey.SameDefinition(elementKey, referent))
            {
                return element;
            }

            return lookup.IsValueType(elementKey, context) == true
                ? ElementField(element, elementKey, within, referent, lookup, context)
                : null;
        }

        if (LeadingFieldOfReferent(address, referent, context, lookup) is { } leading)
        {
            return leading;
        }

        if (!TryField(address, context, definitions, lookup, out var field, referent))
        {
            return null;
        }

        return IsReferent(field.Type, referent)
            ? field
            : LeadingFieldOfReferent(field, referent, context, lookup);
    }

    /// <summary>
    /// 字段的类型恰是 ref 引的那个类型（ref 要求类型完全一致：值类型 / 引用 / 枚举比类型定义，基元按 ECMA-335 的元素类型比宽度和有无符号）。
    /// </summary>
    private static bool IsReferent(TypeConstraint type, TypeKey wanted) => type switch
    {
        TypeConstraint.ManagedValue { Type: var key } => TypeKey.SameDefinition(key, wanted),
        TypeConstraint.ManagedReference { Type: { } key } => TypeKey.SameDefinition(key, wanted),
        TypeConstraint.Enum { Type: var key } => TypeKey.SameDefinition(key, wanted),
        TypeConstraint.Float { Width: 32 } => wanted is { Namespace: "System", Name: "Single" },
        TypeConstraint.Float { Width: 64 } => wanted is { Namespace: "System", Name: "Double" },
        TypeConstraint.Integer { Width: 1 } => wanted is { Namespace: "System", Name: "Boolean" },
        TypeConstraint.Integer { IsCharacter: true } => wanted is { Namespace: "System", Name: "Char" },
        TypeConstraint.Integer { Width: var bits, Signedness: var sign } => wanted.Namespace == "System"
            && (bits, wanted.Name) switch
            {
                (8, "SByte") or (16, "Int16") or (32, "Int32") or (64, "Int64" or "IntPtr") => sign != Signedness.Unsigned,
                (8, "Byte") or (16, "UInt16") or (32, "UInt32") or (64, "UInt64" or "UIntPtr") => sign != Signedness.Signed,
                _ => false
            },
        _ => false
    };

    /// <summary>
    /// 值类型元素 <paramref name="element"/> 里位移 <paramref name="within"/> 处、类型正是 <paramref name="referent"/> 的那个字段（可以嵌几层：
    /// <c>arr[i].f</c>、<c>arr[i].a.b</c>）。整颗落在 <c>[within, within + 体积)</c> 里的字段原样给出，所以引的是结构体时停在那一层。
    /// </summary>
    private static SemanticExpression? ElementField(
        SemanticExpression element,
        TypeKey elementType,
        long within,
        TypeKey referent,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (within < 0
            || lookup.UnboxedInstanceSize(referent, context) is not (> 0 and var width)
            || new AccessPathResolver(lookup, context).PiecesInSpan(elementType, within, width) is not [{ Path.Count: > 0 } piece]
            || piece.Offset != within
            || !IsReferent(piece.Path[^1].Type, referent, width))
        {
            return null;
        }

        var current = element;
        foreach (var step in piece.Path)
        {
            current = new SemanticExpression.Field(step.Key, current, false, step.Type, element.Evidence);
        }

        return current;
    }

    /// <summary>字段的类型就是形参引的那个：值 / 引用 / 枚举类型按定义比，基元按宽度和种类比（float 是 Single、int 是 Int32……）。</summary>
    private static bool IsReferent(TypeConstraint fieldType, TypeKey referent, int referentBytes) =>
        fieldType switch
        {
            TypeConstraint.ManagedValue { Type: var key } => TypeKey.SameDefinition(key, referent),
            TypeConstraint.ManagedReference { Type: { } key } => TypeKey.SameDefinition(key, referent),
            TypeConstraint.Enum { Type: var key } => TypeKey.SameDefinition(key, referent),
            TypeConstraint.Float { Width: var bits } => referent.Namespace == "System" && referent.Name is "Single" or "Double" && bits == referentBytes * 8,
            TypeConstraint.Integer { Width: 1 } => referent is { Namespace: "System", Name: "Boolean" },
            TypeConstraint.Integer { Width: var bits } => referent.Namespace == "System"
                && referent.Name is not ("Single" or "Double" or "Boolean")
                && bits == referentBytes * 8,
            _ => false
        };

    private static TypeKey? Referent(SemanticExpression.Field field) =>
        field.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: var key } => key,
            TypeConstraint.ManagedByRef { Type: { } key } => key,
            _ => null
        };

    private static bool TryField(
        SemanticExpression argument,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        out SemanticExpression.Field field,
        TypeKey? referent = null)
    {
        field = default!;
        var current = Peel(argument);
        var offset = 0L;
        // 结构化后的局部不是 SSA：`a = b + 8; b = a - 8` 顺着定义会绕回来。
        var visited = new HashSet<int>();
        while ((current is not SemanticExpression.Local seen || visited.Add(seen.Id))
            && (TryPeelOffset(current, out var inner, out var extra)
                || TryPeelOffset(SemanticDefinitions.Deref(current, definitions), out inner, out extra)))
        {
            current = inner;
            offset += extra;
        }

        var resolved = Peel(SemanticDefinitions.Deref(current, definitions));
        // 对象的字段在对象头之后；值类型（值类型方法的 this、按引用拿着的结构体）没有头，字段从 0 起——位移 0 是这颗值自己的地址，
        // 引的是它还是它的首字段要看引的类型（LeadingFieldOfReferent），这里只认正的位移。
        if (OwnerType(resolved, definitions, context) is not { } owner
            || offset < (lookup.IsValueType(owner, context) == true ? 1 : 16))
        {
            return false;
        }

        // 接收者只在定义是"透明"的（形参 / 字段 / 局部拷贝）时才用定义本身；定义是 new T() / 调用时保留局部，
        // 否则每处 `&display.hit` 都会复制一次分配。
        var receiver = resolved is SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.Local
            ? resolved
            : Peel(current);
        if (FieldAt(owner, offset, receiver, lookup, context, argument.Evidence, 0, referent) is not { } found)
        {
            return false;
        }

        field = found;
        return true;
    }

    /// <summary>
    /// 位移正好是某个字段的起点：宿主自己的字段，或者落在内嵌值类型字段里面、正好是里层某个字段的起点（Cinemachine ConfinerOven
    /// 的 <c>Execute(ref m_Cache.maxCandidate, …)</c>：this + 144 在结构体字段 m_Cache 里面）。以前只查顶层，按引用交出的这种地址
    /// 留成写回残留、发射成 <c>ref (List&lt;…&gt;)obj</c>（CS1510）。同一位移上几层都起于此时给最外层，按引用的位置再按被引用类型往里挑。
    /// </summary>
    private static SemanticExpression.Field? FieldAt(
        TypeKey owner,
        long offset,
        SemanticExpression receiver,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        int depth,
        TypeKey? referent = null)
    {
        if (lookup.FindInstanceField(owner, offset, context) is { } binding)
        {
            return new SemanticExpression.Field(binding.Key, receiver, false, binding.Type, evidence);
        }

        // 显式布局的联合：同一位移上几个重叠成员（UIElements StyleValue 的 number / length / color / resource 都在 +8）。按引用的位置知道引的是什么类型，
        // 类型正好对得上的唯一那个就是它（`value.resource.IsAllocated`）。
        if (referent is { } wanted
            && lookup.InstanceFieldsAt(owner, offset, context) is { Count: >= 2 } overlapping
            && overlapping.Where(member => IsReferent(member.Type, wanted)).ToList() is [var chosen])
        {
            return new SemanticExpression.Field(chosen.Key, receiver, false, chosen.Type, evidence);
        }

        // 值类型字段里层的位移按未装箱布局（从这颗值的起点算）。
        return depth < 4
            && lookup.FindEnclosingValueField(owner, offset, out var start, context) is { Type: TypeConstraint.ManagedValue { Type: var nested } } enclosing
            && offset > start
                ? FieldAt(nested, offset - start, new SemanticExpression.Field(enclosing.Key, receiver, false, enclosing.Type, evidence), lookup, context, evidence, depth + 1, referent)
                : null;
    }

    private static SemanticExpression Peel(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4 && expression is SemanticExpression.Unary unary; depth++)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static bool TryPeelOffset(
        SemanticExpression expression,
        out SemanticExpression owner,
        out long offset)
    {
        owner = expression;
        offset = 0;
        expression = Peel(expression);
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when SemanticConstants.TryInt64(binary.Right, out offset):
                owner = binary.Left;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when SemanticConstants.TryInt64(binary.Left, out offset):
                owner = binary.Right;
                return true;
            // `ldrb w8, [x19, #136]!` 的写回基址就是 x19 + 136：读 Nullable<T> 的 hasValue 顺手把字段地址留在寄存器里。
            // 写也一样（`str x0, [x19, #80]!` 写完 _anchors，`Array.Resize(ref _anchors, n)` 接着用这个地址）。
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                Arguments.Length: >= 2
            } add when SemanticConstants.TryInt64(add.Arguments[1], out offset):
                owner = add.Arguments[0];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } swapped when SemanticConstants.TryInt64(swapped.Arguments[0], out offset):
                owner = swapped.Arguments[1];
                return true;
            default:
                return false;
        }
    }

    private static TypeKey? OwnerType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? context)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current switch
        {
            SemanticExpression.Parameter { Index: -1 } when context is { Name.Length: > 0 } =>
                context,
            { Type: TypeConstraint.ManagedReference { Type: { } type } } => type,
            { Type: TypeConstraint.ManagedValue { Type: var type } } => type,
            _ => context is { Name.Length: > 0 }
                && current is SemanticExpression.Parameter { Index: -1 }
                    ? context
                    : null
        };
    }
}
