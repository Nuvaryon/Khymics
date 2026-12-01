using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record AddressPhiLoadFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// clang 把 <c>c ? a.f : b.g</c> 合成「各臂只算地址、汇合后取一次值」：前驱里 <c>p = &amp;a.f</c> / <c>p = &amp;b.g</c>，
/// 汇合块里 <c>load(p)</c>（LLVM InstCombine 把 φ(load a, load b) 收成 load(φ(a, b))）。地址的 φ 对不上任何字段，
/// 这次读就只能留成一条访存。
///
/// 反过来做：每条臂在算出地址处各读一次，写进同一个新局部；汇合块里读这个局部。之后字段折叠把各臂的读落到字段上。
/// 合法的前提与那次折叠相同：汇合块的每个前驱都只跳到汇合块，并在里面给 p 赋一个地址（基址 + 常量位移，
/// 不引用 p 自己）；从这次赋值到汇合块里的读之间没有写内存的语句（写、调用），汇合块也不在读之前改 p。
/// 中间有写的那条路径，读改放在它进汇合块前的最后一个前驱末尾（地址到那里不变时）。
/// 栈上的地址交给栈帧到达定义，不在这里动。
/// </summary>
public static class AddressPhiLoadFolding
{
    /// <summary>IL2CPP_TRACE_ADDRPHI=1：列读不搬回各臂的地址 φ（这些读随后会被当字段值，读的时机可能提前到地址算出来的地方）。</summary>
    private static readonly bool TraceMissed = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ADDRPHI") == "1";

    /// <param name="staticFields">
    /// <c>Il2CppClass::static_fields</c> 的位移：类的静态存储块（<c>klass-&gt;static_fields + off</c>）同样是一块对象上的存储，
    /// <c>c ? Cls._countryCode : ""</c> 那一臂的地址就是它。不知道时不认这种臂。
    /// </param>
    /// <param name="layout">
    /// 值类型元素数组的步长要靠它量（<c>Vector3[]</c> 的元素宽 12）：没有它，<c>c ? controlPoints[0].a : wps[i - 1]</c>（DOTween CatmullRomDecoder.GetPoint）
    /// 那一臂的元素地址认不出，两臂汇合后的成对读一直留成访存。
    /// </param>
    public static AddressPhiLoadFoldingResult Apply(SemanticMethod method, long? staticFields = null, IInstanceFieldLookup? layout = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        return ApplyCore(method, staticFields, layout);
    }

    private static AddressPhiLoadFoldingResult ApplyCore(SemanticMethod method, long? staticFields, IInstanceFieldLookup? layout)
    {
        // 地址 φ 若处处就是另一颗对象 φ 加同一个常量，先改写成那样：读不必挪，字段折叠直接认得出。
        var rebased = LockstepAddressRebasing.Apply(method);
        if (rebased.Rebased > 0)
        {
            var rest = Apply(rebased.Method, staticFields, layout);
            return rest with { Folded = rest.Folded + rebased.Rebased };
        }

        // 多赋值地址局部每条定义都是托管基址 + 同一个常量位移且仅作访存基址：直接把公共位移提到访存点，零读写移动。
        var factored = LockstepAddressRebasing.FactorCommonDisplacement(method);
        if (factored.Factored > 0)
        {
            var rest = Apply(factored.Method, staticFields, layout);
            return rest with { Folded = rest.Folded + factored.Factored };
        }

        var offsets = SplitConstantOffsetLoads(method);
        if (offsets.Folded > 0)
        {
            var rest = Apply(offsets.Method, staticFields, layout);
            return rest with { Folded = rest.Folded + offsets.Folded };
        }

        // 单块内的条件地址选择（csel(c, &a.f, &b.g) 或对齐 orr(base, c ? 0 : 4)）：读分配进 select、写/读改写拆成条件分支。
        var selectedAddresses = SelectAddressSplitting.Apply(method);
        if (selectedAddresses.Split > 0)
        {
            var rest = Apply(selectedAddresses.Method, staticFields, layout);
            return rest with { Folded = rest.Folded + selectedAddresses.Split };
        }

        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var nextLocal = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        var assignedParameters = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Parameter>()
            .Select(parameter => parameter.Index)
            .ToHashSet();
        if (SplitSharedWriteTail(method, blocks, predecessors, definitions, staticFields, assignedParameters, layout) is { } unshared)
        {
            return Apply(unshared, staticFields, layout);
        }

        if (SplitAddressPhiStores(method, blocks, predecessors, definitions, staticFields, assignedParameters, nextLocal, layout) is { } stores)
        {
            var rest = Apply(stores.Method, staticFields, layout);
            return rest with { Folded = rest.Folded + stores.Folded };
        }

        var plans = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
        var insertions = new Dictionary<(int Block, int Index), List<SemanticStatement>>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var precedingManagedWrites = new List<SemanticExpression>();
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                foreach (var load in SemanticExpressionWalk.All(statement)
                             .OfType<SemanticExpression.RuntimeIntrinsic>()
                             .Where(IsScalarLoad)
                             .ToArray())
                {
                    if (TraceMissed
                        && !plans.ContainsKey(load)
                        && load.Arguments[0] is SemanticExpression.Local missed
                        && !definitions.ContainsKey(missed.Id)
                        && ArmDefinitions(block.Id, predecessors, blocks, missed.Id, Displacement(load), definitions, staticFields, assignedParameters, out var missedWhy, load.Type, layout, method.Method.DeclaringType) is null)
                    {
                        var allAddresses = method.Blocks.SelectMany(item => item.Statements).OfType<SemanticStatement.Assign>()
                            .Where(assign => assign.Target is SemanticExpression.Local { Id: var id } && id == missed.Id)
                            .Select(assign => assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or WritebackFolding.AddressWriteback } || assign.Value is SemanticExpression.Binary { Operator: "+" } ? "addr" : assign.Value.GetType().Name)
                            .ToArray();
                        Console.Error.WriteLine($"[addrphi-missed] {method.Method} B{block.Id} {missed.Id} defs={string.Join(",", allAddresses)} why={missedWhy}");
                    }

                    if (plans.ContainsKey(load)
                        || CallCompletesBefore(statement, load)
                        || !TryPhiPointer(block, index, load.Arguments[0], Displacement(load), definitions, out var pointer, out var totalDisplacement)
                        || !PointerUnmodifiedBefore(block, index, pointer.Id)
                        || ArmDefinitions(block.Id, predecessors, blocks, pointer.Id, totalDisplacement, definitions, staticFields, assignedParameters, out _, load.Type, layout, method.Method.DeclaringType) is not { Count: >= 2 } arms
                        || MayAliasPrecedingWrites(precedingManagedWrites, arms, totalDisplacement, load.Type, definitions, staticFields, layout, method.Method.DeclaringType))
                    {
                        continue;
                    }

                    // 汇合处的字段名是降层对着 φ 地址猜的（load.field_candidate）：各臂的读按各自的确切地址重新解。
                    var read = load.Name == "load.unknown" ? load : load with { Name = "load.unknown" };
                    if (totalDisplacement != Displacement(load))
                    {
                        read = WithDisplacement(read, totalDisplacement);
                    }

                    var target = new SemanticExpression.Local(nextLocal++, null, load.Type, load.Evidence);
                    foreach (var (arm, at, address) in arms)
                    {
                        if (!insertions.TryGetValue((arm, at), out var list))
                        {
                            insertions[(arm, at)] = list = [];
                        }

                        list.Add(new SemanticStatement.Assign(
                            target,
                            LoadAt(read, address, definitions),
                            load.Evidence));
                    }

                    plans[load] = target;
                    folded++;
                }

                if (WritesMemory(statement))
                {
                    // 仅当写语句是纯托管字段 / 数组元素写（不含调用或未建模存储）时记录下来，
                    // 后续同一块里对不重叠字段 / 不兼容值类型数组元素的地址 φ 读仍可安全搬回各臂（ECMA-335 堆别名不变量）。
                    if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement } managedWrite
                        && !SemanticExpressionWalk.All(managedWrite.Value).Any(MayWriteInExpression)
                        && !SemanticExpressionWalk.All(managedWrite.Target).Any(MayWriteInExpression))
                    {
                        precedingManagedWrites.Add(managedWrite.Target);
                        continue;
                    }

                    break;
                }
            }
        }

        if (folded == 0)
        {
            return new AddressPhiLoadFoldingResult(method, 0);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var arm in insertions.Keys.Select(key => key.Block).Distinct())
        {
            var original = blocks[arm];
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>();
            if (insertions.TryGetValue((arm, -1), out var leading))
            {
                builder.AddRange(leading);
            }

            for (var index = 0; index < original.Statements.Length; index++)
            {
                builder.Add(original.Statements[index]);
                if (insertions.TryGetValue((arm, index), out var added))
                {
                    builder.AddRange(added);
                }
            }

            rewritten[arm] = new SemanticBlock(original.Id, builder.ToImmutable(), original.ExceptionSuccessors);
        }

        var withLoads = SemanticReachability.KeepReachable(method, rewritten);
        return new AddressPhiLoadFoldingResult(SemanticReachability.ReplaceByReference(withLoads, plans), folded);
    }

    private static bool MayWriteInExpression(SemanticExpression expression) =>
        expression is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
            or SemanticExpression.Await or SemanticExpression.Lambda or SemanticExpression.StackAlloc
        || expression is SemanticExpression.RuntimeIntrinsic { Name: var name }
            && (name.StartsWith("call.", StringComparison.Ordinal) || name.StartsWith("store.", StringComparison.Ordinal));

    /// <summary>
    /// 判定本块先前已发生的托管写（字段或数组元素）是否可能与任一 φ 臂的读位置重叠。
    /// 仅当能依据 ECMA-335 类型/偏移不变量证明完全不相交时返回 <see langword="false"/>：
    /// 1) 写的是数组元素而臂读的是对象字段（或反之）；
    /// 2) 写的是值类型数组 <c>T1[]</c> 的元素（或其子字段区间 <c>[wStart, wEnd)</c>），臂读的是不同值类型数组 <c>T2[]</c>，
    ///    或是同一值类型 <c>T1[]</c> 内互不重叠的字节区间 <c>[rStart, rEnd)</c>（如写 <c>a.x</c>@[0,4) 改不到读 <c>a.y</c>@[4,8)）。
    /// </summary>
    private static bool MayAliasPrecedingWrites(
        List<SemanticExpression> precedingWrites,
        List<(int Block, int Index, SemanticExpression Address)> arms,
        long totalDisplacement,
        TypeConstraint loadType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long? staticFields,
        IInstanceFieldLookup? layout,
        TypeKey context)
    {
        if (precedingWrites.Count == 0)
        {
            return false;
        }

        var readSize = ScalarByteWidth(loadType);
        foreach (var written in precedingWrites)
        {
            var writtenArray = TryDescribeArrayElementWrite(written, layout, context);
            foreach (var (_, _, armAddress) in arms)
            {
                if (!AreProvablyDisjoint(written, writtenArray, armAddress, totalDisplacement, readSize, definitions, staticFields, layout, context))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private readonly record struct ArrayElementWriteInfo(TypeKey ElementType, long? ByteStart, long? ByteEnd);

    private static ArrayElementWriteInfo? TryDescribeArrayElementWrite(
        SemanticExpression target,
        IInstanceFieldLookup? layout,
        TypeKey context)
    {
        var path = new List<FieldKey>();
        var current = target;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } field)
        {
            path.Add(field.Key);
            current = receiver;
        }

        if (current is not SemanticExpression.ArrayElement element
            || !ManagedArrayType.TryElement(element.Array.Type, out var elemConstraint))
        {
            return null;
        }

        var elemKey = elemConstraint switch
        {
            TypeConstraint.ManagedValue { Type: var v } => v,
            TypeConstraint.ManagedReference { Type: { } r } when layout?.IsValueType(r, context) is true => r,
            _ => (TypeKey?)null
        };
        if (elemKey is not { } valueElem)
        {
            return null;
        }

        if (path.Count == 0 || layout is null)
        {
            return new ArrayElementWriteInfo(valueElem, null, null);
        }

        path.Reverse();
        var owner = valueElem;
        long offset = 0;
        for (var i = 0; i < path.Count; i++)
        {
            var fields = layout.CompleteUnboxedInstanceFields(owner, context);
            if (fields is null)
            {
                return new ArrayElementWriteInfo(valueElem, null, null);
            }

            long? fieldOff = null;
            InstanceFieldBinding? binding = null;
            foreach (var entry in fields)
            {
                if (string.Equals(entry.Field.Key.Name, path[i].Name, StringComparison.Ordinal))
                {
                    fieldOff = entry.Offset;
                    binding = entry.Field;
                    break;
                }
            }

            if (binding is null || fieldOff is not { } unboxedOffset)
            {
                return new ArrayElementWriteInfo(valueElem, null, null);
            }

            offset += unboxedOffset;
            if (i == path.Count - 1)
            {
                var width = ScalarByteWidth(binding.Type);
                return width > 0
                    ? new ArrayElementWriteInfo(valueElem, offset, offset + width)
                    : new ArrayElementWriteInfo(valueElem, null, null);
            }

            if (binding.Type is TypeConstraint.ManagedValue { Type: var nextVal })
            {
                owner = nextVal;
            }
            else if (binding.Type is TypeConstraint.ManagedReference { Type: { } nextRef } && layout.IsValueType(nextRef, context) is true)
            {
                owner = nextRef;
            }
            else
            {
                return new ArrayElementWriteInfo(valueElem, null, null);
            }
        }

        return new ArrayElementWriteInfo(valueElem, null, null);
    }

    private static bool AreProvablyDisjoint(
        SemanticExpression written,
        ArrayElementWriteInfo? writtenArray,
        SemanticExpression armAddress,
        long totalDisplacement,
        long readSize,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long? staticFields,
        IInstanceFieldLookup? layout,
        TypeKey context,
        int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        // 条件地址选择 `ssa.select(c, a, b)`（或指向它的单赋值局部）：两臂地址均与该写不相交才整体不相交。
        var resolvedArm = armAddress is SemanticExpression.Local armLocal
            && definitions.TryGetValue(armLocal.Id, out var armDef)
            && armDef is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" }
                ? armDef
                : armAddress;
        if (resolvedArm is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var armTrue, var armFalse] })
        {
            return AreProvablyDisjoint(written, writtenArray, armTrue, totalDisplacement, readSize, definitions, staticFields, layout, context, depth + 1)
                && AreProvablyDisjoint(written, writtenArray, armFalse, totalDisplacement, readSize, definitions, staticFields, layout, context, depth + 1);
        }

        // 字符串字面量槽是只读常量内存：任何堆写都不可能与之别名。
        if (resolvedArm is SemanticExpression.Constant
            {
                Value: string,
                Type: TypeConstraint.ManagedReference { Type: { Name: "String", Namespace: "System" } }
            })
        {
            return true;
        }

        if (ArrayAddressing.TrySlot(armAddress, totalDisplacement, definitions, layout, context, out _, out _, out var armFieldOffset, out var armElementType))
        {
            // 写的是对象/静态字段，读的是数组元素：托管堆类别不相交。
            if (writtenArray is null && IsPureNonArrayFieldWrite(written))
            {
                return true;
            }

            if (writtenArray is not { } wInfo)
            {
                return false;
            }

            var armValueKey = armElementType switch
            {
                TypeConstraint.ManagedValue { Type: var v } => v,
                TypeConstraint.ManagedReference { Type: { } r } when layout?.IsValueType(r, context) is true => r,
                _ => (TypeKey?)null
            };
            if (armValueKey is not { } aKey)
            {
                return false;
            }

            // 两种不同值类型数组（如 ControlPoint[] vs Vector3[]）永不别名。
            if (!TypeKey.SameDefinition(wInfo.ElementType, aKey))
            {
                return true;
            }

            // 同一值类型数组内，读写子字段的字节区间互不重叠（如 [0, 4) vs [4, 8)）。
            return wInfo.ByteStart is { } ws
                && wInfo.ByteEnd is { } we
                && readSize > 0
                && (armFieldOffset >= we || armFieldOffset + readSize <= ws);
        }

        // 写的是数组元素（含 object[] 等引用类型数组），臂读的是对象/静态字段地址：ECMA-335 托管堆类别不相交。
        if ((writtenArray is not null || !IsPureNonArrayFieldWrite(written))
            && IsFieldAddress(armAddress, definitions, staticFields))
        {
            return true;
        }

        // 写的是对象/静态字段，臂读的也是对象/静态字段：依据 ECMA-335 类型系统与字段偏移判定非别名。
        if (writtenArray is null
            && TryDescribeFieldWrite(written, layout, context, out var writeField)
            && TryDescribeFieldAddress(armAddress, totalDisplacement, definitions, staticFields, out var armField))
        {
            if (writeField.IsStatic != armField.IsStatic)
            {
                return true;
            }

            if (writeField.IsStatic)
            {
                if (!TypeKey.SameDefinition(writeField.Owner, armField.Owner))
                {
                    return true;
                }

                return writeField.ByteStart is { } sws
                    && writeField.ByteEnd is { } swe
                    && readSize > 0
                    && (armField.Offset >= swe || armField.Offset + readSize <= sws);
            }

            if (layout is not null
                && layout.IsValueType(writeField.Owner, context) == false
                && layout.IsValueType(armField.Owner, context) == false
                && layout.FindInstanceField(armField.Owner, armField.Offset, context) is not null)
            {
                // 两个不具继承关系的引用类实例字段（如 TEdge.WindCnt vs Clipper.m_SubjFillType）在托管堆上永不别名。
                if (layout.IsAssignableTo(writeField.Owner, armField.Owner, context) == false
                    && layout.IsAssignableTo(armField.Owner, writeField.Owner, context) == false)
                {
                    return true;
                }

                // 同类（或继承链）内互不重叠的字段字节区间（如 offset 108..112 vs offset 24..28）永不别名。
                if (writeField.ByteStart is { } iws
                    && writeField.ByteEnd is { } iwe
                    && readSize > 0
                    && (armField.Offset >= iwe || armField.Offset + readSize <= iws))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private readonly record struct FieldWriteInfo(bool IsStatic, TypeKey Owner, long? ByteStart, long? ByteEnd);

    private readonly record struct FieldAddressInfo(bool IsStatic, TypeKey Owner, long Offset);

    private static bool TryDescribeFieldWrite(
        SemanticExpression written,
        IInstanceFieldLookup? layout,
        TypeKey context,
        out FieldWriteInfo info)
    {
        info = default;
        var path = new List<SemanticExpression.Field>();
        var current = written;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver } f)
        {
            path.Add(f);
            current = receiver;
        }

        if (current is SemanticExpression.Field { IsStatic: true } staticField)
        {
            info = new FieldWriteInfo(true, staticField.Key.DeclaringType, null, null);
            return true;
        }

        if (path.Count == 0 || current is SemanticExpression.ArrayElement)
        {
            return false;
        }

        if (current.Type is not TypeConstraint.ManagedReference { Type: { } refOwner }
            || layout?.IsValueType(refOwner, context) is true)
        {
            return false;
        }

        var outermost = path[^1];
        var ownerClass = outermost.Key.DeclaringType;
        long? byteStart = null;
        long? byteEnd = null;
        if (layout?.InstanceFieldOffset(outermost.Key) is { } start)
        {
            if (path.Count == 1)
            {
                var width = ScalarByteWidth(outermost.Type);
                if (width <= 0 && outermost.Type is TypeConstraint.ManagedValue { Type: var valKey })
                {
                    width = layout.UnboxedInstanceSize(valKey, context) ?? 0;
                }

                if (width > 0)
                {
                    byteStart = start;
                    byteEnd = start + width;
                }
            }
            else if (outermost.Type is TypeConstraint.ManagedValue { Type: var outerVal }
                && layout.UnboxedInstanceSize(outerVal, context) is { } outerSize
                && outerSize > 0)
            {
                byteStart = start;
                byteEnd = start + outerSize;
            }
        }

        info = new FieldWriteInfo(false, ownerClass, byteStart, byteEnd);
        return true;
    }

    private static bool TryDescribeFieldAddress(
        SemanticExpression address,
        long totalDisplacement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long? staticFields,
        out FieldAddressInfo info)
    {
        info = default;
        var offset = totalDisplacement;
        var current = address;
        for (var step = 0; step < 6; step++)
        {
            if (current is SemanticExpression.Local loc && definitions.TryGetValue(loc.Id, out var def))
            {
                current = def;
                continue;
            }

            if (TryPeelConstantAddressOffset(current, out var inner, out var delta))
            {
                offset += delta;
                current = inner;
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic { Name: WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback, Arguments: [var wbFirst, var wbSecond] })
            {
                if (SemanticConstants.TryInt64(wbFirst, out var wbDelta1))
                {
                    offset += wbDelta1;
                    current = wbSecond;
                    continue;
                }

                if (SemanticConstants.TryInt64(wbSecond, out var wbDelta2))
                {
                    offset += wbDelta2;
                    current = wbFirst;
                    continue;
                }
            }

            break;
        }

        if (staticFields is { } storage
            && current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var klass, var at] }
            && SemanticConstants.TryInt64(at, out var atOff)
            && atOff == storage)
        {
            var resolvedKlass = klass is SemanticExpression.Local { Id: var kId } && definitions.TryGetValue(kId, out var kDef)
                ? kDef
                : klass;
            if (resolvedKlass.Type is TypeConstraint.ManagedReference { Type: { } staticOwner })
            {
                info = new FieldAddressInfo(true, staticOwner, offset);
                return true;
            }
        }

        if (current is (SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Field)
            && current is not SemanticExpression.Local { PreferredName: "sp" or "x29" }
            && current.Type is TypeConstraint.ManagedReference { Type: { } instanceOwner })
        {
            info = new FieldAddressInfo(false, instanceOwner, offset);
            return true;
        }

        return false;
    }

    private static bool IsPureNonArrayFieldWrite(SemanticExpression written)
    {
        var current = written;
        while (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            current = receiver;
        }

        return current is not SemanticExpression.ArrayElement;
    }

    private static long ScalarByteWidth(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Float { Width: var bits } when bits > 0 => Math.Max(1, bits / 8),
            TypeConstraint.Integer { Width: var bits } when bits > 0 => Math.Max(1, (bits + 7) / 8),
            TypeConstraint.Enum { Underlying.Width: var bits } when bits > 0 => Math.Max(1, bits / 8),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
            _ => 0
        };

    /// <summary>
    /// 解析读的基址是否为汇合点 φ 局部（直接是 φ，或是本块先前语句用 <c>ptr.add(C, phi)</c> / <c>phi + C</c>
    /// 算出的单赋值常位移包装——clang 读结构体前几个字段时常先把 <c>phi + 32</c>、<c>phi + 36</c> 放进临时寄存器再无位移加载）。
    /// </summary>
    private static bool TryPhiPointer(
        SemanticBlock block,
        int useIndex,
        SemanticExpression rawBase,
        long initialDisplacement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Local pointer,
        out long totalDisplacement)
    {
        pointer = null!;
        totalDisplacement = initialDisplacement;
        var current = rawBase;
        for (var step = 0; step < 6; step++)
        {
            // 先直接剥离内联的常位移包装（SingleUseForwardSubstitution 常在 AddressPhiLoadFolding 前
            // 已把 `x9 = ptr.add(32, phi); load(x9)` 合并为 `load(ptr.add(32, phi))`）。
            if (TryPeelConstantAddressOffset(current, out var inner, out var delta))
            {
                totalDisplacement += delta;
                current = inner;
                continue;
            }

            if (current is not SemanticExpression.Local local)
            {
                return false;
            }

            // 优先查本块当前读之前的最近一次赋值：即使该局部在方法别处还有赋值（因而不在全局单赋值 definitions 表中），
            // 只要在本块读前刚由 `ptr.add(C, phi)` 定义过，它在读处就不是 φ 本身，而是常位移包装。
            SemanticExpression? localDef = null;
            for (var i = useIndex - 1; i >= 0; i--)
            {
                if (block.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var rhs }
                    && id == local.Id)
                {
                    localDef = rhs;
                    break;
                }
            }

            if (localDef is null)
            {
                if (!definitions.ContainsKey(local.Id))
                {
                    pointer = local;
                    return true;
                }

                return false;
            }

            if (TryPeelConstantAddressOffset(localDef, out inner, out delta))
            {
                totalDisplacement += delta;
                current = inner;
                continue;
            }

            if (localDef is SemanticExpression.Local copy)
            {
                current = copy;
                continue;
            }

            return false;
        }

        return false;
    }

    private static bool TryPeelConstantAddressOffset(
        SemanticExpression expression,
        out SemanticExpression inner,
        out long delta)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] })
        {
            if (SemanticConstants.TryInt64(first, out delta))
            {
                inner = second;
                return true;
            }

            if (SemanticConstants.TryInt64(second, out delta))
            {
                inner = first;
                return true;
            }
        }
        else if (expression is SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right })
        {
            if (SemanticConstants.TryInt64(left, out delta))
            {
                inner = right;
                return true;
            }

            if (SemanticConstants.TryInt64(right, out delta))
            {
                inner = left;
                return true;
            }
        }

        inner = null!;
        delta = 0;
        return false;
    }

    private static SemanticExpression.RuntimeIntrinsic WithDisplacement(
        SemanticExpression.RuntimeIntrinsic load,
        long displacement)
    {
        var offsetExpr = new SemanticExpression.Constant(
            displacement,
            new TypeConstraint.Integer(64, Signedness.Unknown, load.Evidence),
            load.Evidence);
        return load.Arguments.Length >= 2
            ? load with { Arguments = load.Arguments.SetItem(1, offsetExpr) }
            : load with { Arguments = load.Arguments.Add(offsetExpr) };
    }

    /// <summary>
    /// clang 把各臂上的一次写并到汇合之后（SimplifyCFG 把相同的写沉到汇合块：内联的 <c>ctrl1[i][axis] = value</c>，Vector4 的索引器
    /// 各 case 写一个字段，合成「各臂只算字段地址、汇合后写一次」，Cinemachine SplineHelpers）：写是汇合块的第一句，地址是 φ。
    /// 反做：把这句写放回每个前驱的末尾（无条件跳进汇合块之前）——对每条路径都是同一时刻执行，不要求值是纯的；
    /// 地址换成这条路唯一到达的那一臂的地址（<see cref="IsArmAddress"/>、<see cref="IsStableAddress"/>），后面的写折叠才落得到字段上。
    /// 值不是局部 / 常量时：纯的、操作数在汇合块的直接支配者末尾就已定、从那里到汇合块之间各路都不改时，在那里先算进一个新局部
    /// （源码里右值本就先于索引器求值），各臂写这个局部；否则把值原样抄进各前驱（仍只在走到的那一条路上执行一次）。
    /// </summary>
    private static (SemanticMethod Method, int Folded)? SplitAddressPhiStores(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long? staticFields,
        IReadOnlySet<int> assignedParameters,
        int nextLocal,
        IInstanceFieldLookup? layout)
    {
        SemanticDominators? dominators = null;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        Dictionary<int, int>? uses = null;
        foreach (var candidate in method.Blocks)
        {
            // 写之前只有给它算右值的纯临时量（单赋值、只用一次：LLVM 把右值拆成几步，`v3' = v3 * 2f; store(v3' - v4, p)`）：
            // 代回写的值里，求值时刻不变；写成了汇合块第一句再按下面拆。
            var join = candidate;
            if (join.Statements is [SemanticStatement.Assign, ..])
            {
                uses ??= LocalUses(method);
                if (InlineTemporaryPrefix(join, definitions, uses) is { } inlined)
                {
                    join = inlined;
                }
            }

            if (join.Statements is not [SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } store, ..]
                || rewritten.ContainsKey(join.Id)
                || AsyncAwaitPlan.StoreDestinationIndex(store) is not { } destination
                || store.Arguments[destination] is not SemanticExpression.Local pointer
                || definitions.ContainsKey(pointer.Id)
                || !predecessors.TryGetValue(join.Id, out var incoming)
                || incoming.Distinct().Count() < 2)
            {
                continue;
            }

            var displacement = destination + 1 < store.Arguments.Length
                && SemanticConstants.TryInt64(store.Arguments[destination + 1], out var known)
                    ? known
                    : 0;
            var routes = new List<(int Entry, SemanticExpression Address)>();
            var objectAddress = false;
            foreach (var entry in incoming.Distinct())
            {
                if (rewritten.ContainsKey(entry)
                    || blocks[entry].Statements is not [.., SemanticStatement.Branch { TargetBlock: var into }]
                    || into != join.Id
                    || UniqueReachingAddress(entry, pointer.Id) is not var (address, after)
                    || MentionsThroughDefinitions(address, pointer.Id, definitions)
                    || !UnchangedAlong(address, after)
                    || !IsArmAddress(address, displacement, definitions, staticFields, layout, method.Method.DeclaringType, ref objectAddress))
                {
                    routes.Clear();
                    break;
                }

                routes.Add((entry, address));
            }

            if (routes.Count < 2 || !objectAddress)
            {
                continue;
            }

            // 值：局部 / 常量照用；纯的复合式在直接支配者末尾先算一次（操作数到汇合块之间不变）；否则各前驱各抄一份。
            dominators ??= SemanticDominators.Compute(method);
            var values = store.Arguments[..destination];
            var hoisted = new List<SemanticStatement>();
            int? hoist = null;
            if (dominators.ImmediateDominator(join.Id) is { } head
                && blocks.TryGetValue(head, out var headBlock)
                && headBlock.Statements is [.., SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch]
                && !rewritten.ContainsKey(head))
            {
                hoist = head;
            }

            var region = hoist is { } top ? RegionBetween(top, join.Id) : null;
            var stored = values.Select(value =>
            {
                if (value is SemanticExpression.Local or SemanticExpression.Constant or SemanticExpression.Parameter
                    || hoist is null
                    || !IsPureValue(value)
                    || region is null
                    || SemanticExpressionWalk.All(value).Any(node =>
                        node is SemanticExpression.Local { Id: var id } && AssignedIn(region, id)
                        || node is SemanticExpression.Parameter { Index: var index } && ParameterAssignedIn(region, index)))
                {
                    return value;
                }

                var temporary = new SemanticExpression.Local(nextLocal++, null, value.Type, value.Evidence);
                hoisted.Add(new SemanticStatement.Assign(temporary, value, value.Evidence));
                return temporary;
            }).ToImmutableArray();
            if (hoisted.Count > 0)
            {
                var original = rewritten.GetValueOrDefault(hoist!.Value) ?? blocks[hoist.Value];
                rewritten[hoist.Value] = original with { Statements = original.Statements.InsertRange(original.Statements.Length - 1, hoisted) };
            }

            foreach (var (entry, address) in routes)
            {
                var original = rewritten.GetValueOrDefault(entry) ?? blocks[entry];
                var moved = store with
                {
                    Arguments = [.. stored, address, .. store.Arguments[(destination + 1)..]]
                };
                rewritten[entry] = original with { Statements = original.Statements.Insert(original.Statements.Length - 1, moved) };
            }

            rewritten[join.Id] = join with { Statements = join.Statements.RemoveAt(0) };
            folded++;
        }

        return folded == 0 ? null : (SemanticReachability.KeepReachable(method, rewritten), folded);

        // 这个前驱只经一条直线链到达的那次给 p 的赋值（沿唯一前驱往上走，块里最后一次赋值）：赋的地址（臂里先算的局部按 InArm 代回），
        // 以及从那次赋值之后到前驱末尾执行的语句（写挪到前驱末尾，地址要在这一段里不变）。
        (SemanticExpression Address, List<SemanticStatement> After)? UniqueReachingAddress(int entry, int local)
        {
            var current = entry;
            var visited = new HashSet<int>();
            var after = new List<SemanticStatement>();
            while (visited.Add(current) && blocks.TryGetValue(current, out var block))
            {
                for (var index = block.Statements.Length - 1; index >= 0; index--)
                {
                    if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned }, Value: var value }
                        && assigned == local)
                    {
                        after.AddRange(block.Statements[(index + 1)..]);
                        return (InArm(value, block, index, definitions), after);
                    }
                }

                after.AddRange(block.Statements);
                if (!predecessors.TryGetValue(current, out var above) || above.Distinct().Count() != 1)
                {
                    return null;
                }

                current = above[0];
            }

            return null;
        }

        // 地址里用到的局部 / 形参在这一段里没被赋值，地址也不读内存（读内存的地址交给 IsStableAddress 那套更严的判据）。
        bool UnchangedAlong(SemanticExpression address, List<SemanticStatement> after)
        {
            var nodes = SemanticExpressionWalk.All(address).ToList();
            if (nodes.Exists(node => node is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant
                    or SemanticExpression.Binary or SemanticExpression.Unary)
                    && node is not SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "ptr.subtract" or WritebackFolding.AddressWriteback }))
            {
                return IsStableAddress(address, definitions, assignedParameters);
            }

            var locals = nodes.OfType<SemanticExpression.Local>().Select(item => item.Id).ToHashSet();
            var parameters = nodes.OfType<SemanticExpression.Parameter>().Select(item => item.Index).ToHashSet();
            return !after.Any(statement => statement switch
            {
                SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } => locals.Contains(assigned),
                SemanticStatement.Assign { Target: SemanticExpression.Parameter { Index: var assigned } } => parameters.Contains(assigned),
                _ => false
            });
        }

        // 从 top 到 bottom 之间的块（不含两端）：从 bottom 的前驱往回走、到 top 为止。
        HashSet<int>? RegionBetween(int top, int bottom)
        {
            var region = new HashSet<int>();
            var pending = new Stack<int>(predecessors.GetValueOrDefault(bottom) ?? []);
            while (pending.TryPop(out var current))
            {
                if (current == top || current == bottom || !region.Add(current))
                {
                    continue;
                }

                if (region.Count > 256)
                {
                    return null;
                }

                foreach (var above in predecessors.GetValueOrDefault(current) ?? [])
                {
                    pending.Push(above);
                }
            }

            return region;
        }

        bool AssignedIn(HashSet<int> region, int local) =>
            region.Any(id => blocks[id].Statements.Any(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } && assigned == local));

        bool ParameterAssignedIn(HashSet<int> region, int parameter) =>
            region.Any(id => blocks[id].Statements.Any(statement =>
                statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter { Index: var assigned } } && assigned == parameter));
    }

    /// <summary>每个局部被读的次数（赋值目标不算）。</summary>
    private static Dictionary<int, int> LocalUses(SemanticMethod method)
    {
        var uses = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            var target = (statement as SemanticStatement.Assign)?.Target;
            foreach (var local in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.Local>())
            {
                if (!ReferenceEquals(local, target))
                {
                    uses[local.Id] = uses.GetValueOrDefault(local.Id) + 1;
                }
            }
        }

        return uses;
    }

    /// <summary>
    /// 块开头一串纯标量局部赋值再接一次写：
    /// 逆向求写语句在这段前缀内的传递数据依赖闭包——闭包内每条都必须是全方法单赋值、单使用的纯临时量（如 LLVM 拆开的
    /// <c>v3' = v3 * 2f; store(v3' - v4, p)</c>），其余与写无数据依赖的纯标量更新（如循环归纳步进 <c>t3212 = t3212 + 1</c>）
    /// 既不读写内存也不改变写或其临时量的操作数，按 Bernstein 条件可安全留在写之后执行；把闭包依次代进写、删掉临时量，写成为第一句。
    /// </summary>
    private static SemanticBlock? InlineTemporaryPrefix(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, int> uses)
    {
        var storeIndex = -1;
        SemanticStatement.StoreIntrinsic? store = null;
        for (var index = 0; index < block.Statements.Length; index++)
        {
            switch (block.Statements[index])
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                    when IsPureValue(value):
                    continue;
                case SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound" } found when index > 0:
                    storeIndex = index;
                    store = found;
                    break;
                default:
                    return null;
            }

            break;
        }

        if (store is null)
        {
            return null;
        }

        var needed = SemanticExpressionWalk.All(store)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var inlinedIndices = new bool[storeIndex];
        for (var index = storeIndex - 1; index >= 0; index--)
        {
            var assign = (SemanticStatement.Assign)block.Statements[index];
            var targetId = ((SemanticExpression.Local)assign.Target).Id;
            if (!needed.Contains(targetId))
            {
                continue;
            }

            if (!definitions.ContainsKey(targetId) || uses.GetValueOrDefault(targetId) != 1)
            {
                return null;
            }

            inlinedIndices[index] = true;
            needed.Remove(targetId);
            foreach (var local in SemanticExpressionWalk.All(assign.Value).OfType<SemanticExpression.Local>())
            {
                needed.Add(local.Id);
            }
        }

        var substitutions = new Dictionary<int, SemanticExpression>();
        var kept = new List<SemanticStatement>();
        for (var index = 0; index < storeIndex; index++)
        {
            var assign = (SemanticStatement.Assign)block.Statements[index];
            if (inlinedIndices[index])
            {
                var targetId = ((SemanticExpression.Local)assign.Target).Id;
                substitutions[targetId] = Substitute(assign.Value);
            }
            else
            {
                // 留在后面的纯语句不能读取任何已被删掉的内联临时量。
                if (SemanticExpressionWalk.All(assign.Value).OfType<SemanticExpression.Local>().Any(local => substitutions.ContainsKey(local.Id)))
                {
                    return null;
                }

                kept.Add(assign);
            }
        }

        var replaced = (SemanticStatement.StoreIntrinsic)SemanticExpressionMap.Map(store, node =>
            node is SemanticExpression.Local { Id: var id } && substitutions.TryGetValue(id, out var inlined) ? inlined : node);
        return block with { Statements = [replaced, .. kept, .. block.Statements[(storeIndex + 1)..]] };

        SemanticExpression Substitute(SemanticExpression value) =>
            SemanticExpressionMap.Map(value, node =>
                node is SemanticExpression.Local { Id: var id } && substitutions.TryGetValue(id, out var inlined) ? inlined : node);
    }

    /// <summary>只由局部、形参、常量和算术 / 比较 / 转换组成，不读写内存、不调用：在哪一点算结果都一样（操作数不变的前提下）。</summary>
    private static bool IsPureValue(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node is SemanticExpression.Local
            or SemanticExpression.Parameter
            or SemanticExpression.Constant
            or SemanticExpression.Binary
            or SemanticExpression.Unary);

    /// <summary>
    /// 读之前有写的那个前驱是几条臂共用的尾巴（clang 把 <c>SaveData(x); return x.f + 1;</c> 的调用并到一处，地址在各臂里算好：cd SubLevelSO.GetCurrentLevel）：
    /// 读只能放在写之后，而那里地址还是 φ。把这段尾巴抄回各臂，各臂才有自己的末尾可以读；否则这次读随后会被当成字段值，时机提前到调用之前。
    /// </summary>
    private static SemanticMethod? SplitSharedWriteTail(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long? staticFields,
        IReadOnlySet<int> assignedParameters,
        IInstanceFieldLookup? layout)
    {
        const int MaxSharedTail = 6;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                foreach (var load in SemanticExpressionWalk.All(statement).OfType<SemanticExpression.RuntimeIntrinsic>().Where(IsScalarLoad))
                {
                    if (CallCompletesBefore(statement, load)
                        || load.Arguments[0] is not SemanticExpression.Local pointer
                        || definitions.ContainsKey(pointer.Id)
                        || !QuietBefore(block, index, pointer.Id)
                        || !predecessors.TryGetValue(block.Id, out var incoming)
                        || ArmDefinitions(block.Id, predecessors, blocks, pointer.Id, Displacement(load), definitions, staticFields, assignedParameters, out _, layout: layout, context: method.Method.DeclaringType) is not null)
                    {
                        continue;
                    }

                    foreach (var entry in incoming.Distinct())
                    {
                        // 调用结束基本块：尾巴和汇合块之间常隔着只有一句跳转的块。
                        var tailId = entry;
                        var seenTail = new HashSet<int> { tailId };
                        while (blocks.TryGetValue(tailId, out var tailCursor)
                               && tailCursor.Statements is [SemanticStatement.Branch]
                               && predecessors.TryGetValue(tailId, out var above)
                               && above.Distinct().Count() == 1
                               && seenTail.Add(above[0]))
                        {
                            tailId = above[0];
                        }

                        if (!blocks.TryGetValue(tailId, out var tail)
                            || tail.Statements is not [.., SemanticStatement.Branch]
                            || !blocks.TryGetValue(entry, out var entryBlock)
                            || entryBlock.Statements is not [.., SemanticStatement.Branch { TargetBlock: var next }]
                            || next != block.Id
                            || tail.Statements.Length > MaxSharedTail + 1
                            || !tail.ExceptionSuccessors.IsDefaultOrEmpty
                            || !tail.Statements.Any(WritesMemory)
                            || tail.Statements.Any(item => item is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } && assigned == pointer.Id)
                            || !predecessors.TryGetValue(tailId, out var arms)
                            || arms.Distinct().Count() < 2
                            || arms.Any(arm => blocks[arm].Statements is not [.., SemanticStatement.Branch { TargetBlock: var into }] || into != tailId))
                        {
                            continue;
                        }

                        var rewritten = new Dictionary<int, SemanticBlock>();
                        foreach (var arm in arms.Distinct())
                        {
                            var original = blocks[arm];
                            rewritten[arm] = new SemanticBlock(
                                arm,
                                [.. original.Statements[..^1], .. tail.Statements[..^1], new SemanticStatement.Branch(block.Id, tail.Statements[^1].Evidence)],
                                original.ExceptionSuccessors);
                        }

                        var split = SemanticReachability.KeepReachable(method, rewritten);
                        if (ArmDefinitions(
                                block.Id,
                                SemanticFlow.Predecessors(split),
                                split.Blocks.ToDictionary(item => item.Id),
                                pointer.Id,
                                Displacement(load),
                                SemanticDefinitions.Collect(split),
                                staticFields,
                                assignedParameters,
                                out _,
                                layout: layout,
                                context: method.Method.DeclaringType) is not null)
                        {
                            return split;
                        }
                    }
                }

                if (WritesMemory(statement))
                {
                    break;
                }
            }
        }

        return null;
    }

    /// <summary>
    /// clang 把 <c>c ? Cls.a : Cls.b</c>（同一块存储上只差位移的两个字段）写成「两臂各给位移赋一个常数、汇合后
    /// <c>ldr x, [statics, x_off]</c>」（VoodooTuneSandboxDebugScreen.Start：<c>num = draft ? 16 : 8</c>）：位移是 φ 不是 csel，
    /// 按选择拆读的那几趟看不见，读剩成 <c>load.unknown(statics, num)</c>。位移的两次赋值都是常数、分别被同一个条件分支的
    /// 两臂支配，读被分支块支配、不被任一臂支配，条件只读写一次的局部 / 形参 / 常量（到读处还是同一个值）时，
    /// 位移就是 <c>c ? k1 : k2</c>：读写成 <c>c ? load(base, k1) : load(base, k2)</c>，各自再按字段解。
    /// </summary>
    private static AddressPhiLoadFoldingResult SplitConstantOffsetLoads(SemanticMethod method)
    {
        var sites = new Dictionary<int, List<(int Block, SemanticExpression Value)>>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!sites.TryGetValue(target.Id, out var list))
                    {
                        sites[target.Id] = list = [];
                    }

                    list.Add((block.Id, value));
                }
            }
        }

        var candidates = sites
            .Where(entry => entry.Value is [(_, SemanticExpression.Constant first), (_, SemanticExpression.Constant second)]
                && SemanticConstants.TryInt64(first, out var low)
                && SemanticConstants.TryInt64(second, out var high)
                && low != high)
            .ToDictionary(entry => entry.Key, entry => entry.Value);
        if (candidates.Count == 0)
        {
            return new AddressPhiLoadFoldingResult(method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        SemanticDominators? dominators = null;
        var plans = new Dictionary<SemanticExpression, SemanticExpression>(ReferenceEqualityComparer.Instance);
        foreach (var block in method.Blocks)
        {
            foreach (var load in block.Statements
                         .SelectMany(SemanticExpressionWalk.All)
                         .OfType<SemanticExpression.RuntimeIntrinsic>()
                         .Where(intrinsic => intrinsic is
                         {
                             Name: "load.unknown",
                             AccessWidth: > 0 and <= 8,
                             Arguments: [_, SemanticExpression.Local]
                         }))
            {
                var offset = (SemanticExpression.Local)load.Arguments[1];
                if (plans.ContainsKey(load) || !candidates.TryGetValue(offset.Id, out var assigned))
                {
                    continue;
                }

                dominators ??= SemanticDominators.Compute(method);
                foreach (var head in method.Blocks)
                {
                    if (head.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                        || branch.TrueBlock == branch.FalseBlock
                        || !dominators.Dominates(head.Id, block.Id)
                        || dominators.Dominates(branch.TrueBlock, block.Id)
                        || dominators.Dominates(branch.FalseBlock, block.Id)
                        || !IsStableCondition(branch.Condition, definitions))
                    {
                        continue;
                    }

                    var (whenTrue, whenFalse) = dominators.Dominates(branch.TrueBlock, assigned[0].Block)
                        && dominators.Dominates(branch.FalseBlock, assigned[1].Block)
                            ? (assigned[0].Value, assigned[1].Value)
                            : dominators.Dominates(branch.TrueBlock, assigned[1].Block)
                                && dominators.Dominates(branch.FalseBlock, assigned[0].Block)
                                    ? (assigned[1].Value, assigned[0].Value)
                                    : (null, null);
                    if (whenTrue is null || whenFalse is null)
                    {
                        continue;
                    }

                    // 指针宽的读（i64 / 未定型）多半是引用：两臂各自解成字段后才知道是什么类型，选择本身先不定型，
                    // 不然发射时两臂都被转成 long（`c ? (long)ToPointer(StringComparer.OrdinalIgnoreCase) : …`）。
                    plans[load] = new SemanticExpression.RuntimeIntrinsic(
                        "ssa.select",
                        [
                            branch.Condition,
                            load with { Arguments = load.Arguments.SetItem(1, whenTrue) },
                            load with { Arguments = load.Arguments.SetItem(1, whenFalse) }
                        ],
                        load.Type is TypeConstraint.Integer { Width: 64 } or TypeConstraint.Unknown
                            ? new TypeConstraint.Unknown(load.Evidence)
                            : load.Type,
                        load.Evidence);
                    break;
                }
            }
        }

        return plans.Count == 0
            ? new AddressPhiLoadFoldingResult(method, 0)
            : new AddressPhiLoadFoldingResult(SemanticReachability.ReplaceByReference(method, plans), plans.Count);
    }

    /// <summary>条件到读处还是同一个值：只由写一次的局部、形参、常量和纯运算组成，不读内存、不调用。</summary>
    private static bool IsStableCondition(SemanticExpression condition, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticExpressionWalk.All(condition).All(item => item switch
        {
            SemanticExpression.Local local => definitions.ContainsKey(local.Id),
            SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Binary or SemanticExpression.Unary => true,
            _ => false
        });

    private static bool IsScalarLoad(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic is { AccessWidth: > 0 and <= 8, Arguments.Length: 1 or 2 }
        && intrinsic.Name == "load.unknown"
        && (intrinsic.Arguments.Length == 1 || intrinsic.Arguments[1] is SemanticExpression.Constant);

    private static long Displacement(SemanticExpression.RuntimeIntrinsic load) =>
        load.Arguments.Length == 2 && SemanticConstants.TryInt64(load.Arguments[1], out var displacement) ? displacement : 0;

    /// <summary>
    /// 从读所在的块的每个前驱往回走：途经的块不给 p 赋值就继续往上；碰到给 p 赋值的块，最后那次赋值就是一条臂——
    /// 赋的必须是臂上就能读的地址（<see cref="IsArmAddress"/>；不引用 p，不是栈地址）。赋值之后到汇合前不写内存时，
    /// 读放在赋值处（插在第 Index 句之后）。
    /// 中间有写时（clang 把字段地址留在 callee-saved 寄存器里跨调用复用：<c>ldr x0, [x23, #0x10]!; bl IsNullOrEmpty; …; ldr x2, [x23]</c>，
    /// 即 <c>IsNullOrEmpty(f) ? "" : f</c>），读只能放在这个前驱的末尾：要求它只经这一条臂到达、无条件跳到汇合块，
    /// 地址到那里还是同一个值（<see cref="IsStableAddress"/>）。
    /// 走回读所在的块（循环）、走到入口还没碰到赋值、任何一处对不上，整体不做。至少一条臂是对象上的地址：
    /// 全是字面量槽的 φ 由 UnknownLoadFolding 整体收。
    /// </summary>
    private static List<(int Block, int Index, SemanticExpression Address)>? ArmDefinitions(
        int join,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int pointer,
        long displacement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long? staticFields,
        IReadOnlySet<int> assignedParameters,
        out string? missedWhy,
        TypeConstraint? loadType = null,
        IInstanceFieldLookup? layout = null,
        TypeKey context = default)
    {
        missedWhy = null;
        if (!predecessors.TryGetValue(join, out var incoming) || incoming.Count == 0)
        {
            return null;
        }

        var arms = new List<(int Block, int Index, SemanticExpression Address)>();
        var placed = new HashSet<(int, int)>();
        var objectAddress = false;
        foreach (var entry in incoming.Distinct())
        {
            if (Reaching(entry, out var reason) is not { } reaching)
            {
                missedWhy = reason;
                return null;
            }

            var (reached, written) = reaching;
            if (written)
            {
                if (reached is not [var (_, _, address)]
                    || !IsStableAddress(address, definitions, assignedParameters)
                    || blocks[entry].Statements is not [.., SemanticStatement.Branch { TargetBlock: var target }]
                    || target != join)
                {
                    missedWhy = TraceMissed ? $"B{entry}: 赋值之后写过内存，又不是单臂直跳的稳定地址（臂 {reached.Count}）" : null;
                    return null;
                }

                reached = [(entry, blocks[entry].Statements.Length - 2, address)];
            }

            foreach (var arm in reached)
            {
                if (placed.Add((arm.Block, arm.Index)))
                {
                    arms.Add(arm);
                }
            }
        }

        return objectAddress ? arms : null;

        // 一个前驱的到达定义：各条臂，以及赋值之后到这个前驱末尾之间有没有可能与之别名的写内存语句。
        // 支持嵌套/链式地址 φ（如 `a?.b?.c?.field ?? ""` 形成的 `p = q` 而 `q` 自身也是地址 φ）：
        // 沿 `p <- q` 继续向 `q` 的各叶臂回溯并记录途经的全部内存写，按路径环集合防循环游标误折。
        (List<(int Block, int Index, SemanticExpression Address)> Arms, bool Written)? Reaching(int start, out string? why)
        {
            why = null;
            var found = new List<(int Block, int Index, SemanticExpression Address)>();
            var opaqueWrite = false;
            var managedWrites = new List<SemanticExpression>();
            var visited = new HashSet<(int Block, int Local)>();
            var work = new Stack<(int Block, int Local, int SearchUpTo, ImmutableHashSet<int> PathLocals)>();
            work.Push((start, pointer, int.MaxValue, ImmutableHashSet.Create(pointer)));

            void RecordWrites(IEnumerable<SemanticStatement> stmts)
            {
                if (opaqueWrite)
                {
                    return;
                }

                foreach (var st in stmts)
                {
                    if (!WritesMemory(st))
                    {
                        continue;
                    }

                    if (st is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement } managed
                        && !SemanticExpressionWalk.All(managed.Value).Any(MayWriteInExpression)
                        && !SemanticExpressionWalk.All(managed.Target).Any(MayWriteInExpression))
                    {
                        managedWrites.Add(managed.Target);
                    }
                    else if (IsNonMutatingRuntimeStatement(st))
                    {
                        // 仅分配新对象/数组、装箱或类型检查（box / isinst / castclass / array_new / object_new / metadata_init）：
                        // 不改写任何已有托管对象的字段或只读字面量。
                        continue;
                    }
                    else
                    {
                        opaqueWrite = true;
                        break;
                    }
                }
            }

            while (work.Count > 0)
            {
                var (id, trackedLocal, searchUpTo, pathLocals) = work.Pop();
                if (id == join || !blocks.TryGetValue(id, out var arm))
                {
                    why = TraceMissed ? $"B{start}: 往回走到了汇合块自己或不存在的 B{id}" : null;
                    return null;
                }

                var scanEnd = Math.Min(searchUpTo, arm.Statements.Length - 1);
                if (scanEnd == arm.Statements.Length - 1 && !visited.Add((id, trackedLocal)))
                {
                    continue;
                }

                var at = -1;
                for (var index = scanEnd; index >= 0; index--)
                {
                    if (arm.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } && assigned == trackedLocal)
                    {
                        at = index;
                        break;
                    }
                }

                if (at < 0)
                {
                    if (!predecessors.TryGetValue(id, out var above) || above.Count == 0)
                    {
                        why = TraceMissed ? $"B{start}: 往回走到没有语句前驱的 B{id}（落地点 / 入口）还没碰到赋值" : null;
                        return null;
                    }

                    RecordWrites(arm.Statements.Take(scanEnd + 1));
                    foreach (var predecessor in above)
                    {
                        work.Push((predecessor, trackedLocal, int.MaxValue, pathLocals));
                    }

                    continue;
                }

                if (arm.Statements[at] is not SemanticStatement.Assign { Value: var armValue })
                {
                    why = TraceMissed ? $"B{id}: 认不出的地址 {SemanticDump.Statement(arm.Statements[at])}" : null;
                    return null;
                }

                var address = InArm(armValue, arm, at, definitions);
                if (MentionsThroughDefinitions(address, pointer, definitions)
                    || (trackedLocal != pointer && MentionsThroughDefinitions(address, trackedLocal, definitions)))
                {
                    why = TraceMissed ? $"B{id}: 地址形成循环引用 {SemanticDump.Statement(arm.Statements[at])}" : null;
                    return null;
                }

                if (IsArmAddress(address, displacement, definitions, staticFields, layout, context, ref objectAddress))
                {
                    if (at + 1 <= scanEnd)
                    {
                        RecordWrites(arm.Statements.Skip(at + 1).Take(scanEnd - at));
                    }

                    found.Add((id, at, address));
                    continue;
                }

                // 链式地址 φ：`trackedLocal = nextLocal`（`nextLocal` 自身也是多赋值局部且不在当前路径环中）→
                // 继续回溯 `nextLocal` 的各叶臂（同块前序或前驱块），并把 `at+1..scanEnd` 间的写纳入别名检查。
                var unwrappedNext = address;
                while (unwrappedNext is SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var innerExpr })
                {
                    unwrappedNext = innerExpr;
                }

                if (unwrappedNext is SemanticExpression.Local { Id: var nextLocal }
                    && !definitions.ContainsKey(nextLocal)
                    && !pathLocals.Contains(nextLocal)
                    && pathLocals.Count < 8)
                {
                    if (at + 1 <= scanEnd)
                    {
                        RecordWrites(arm.Statements.Skip(at + 1).Take(scanEnd - at));
                    }

                    var nextPath = pathLocals.Add(nextLocal);
                    if (at > 0)
                    {
                        work.Push((id, nextLocal, at - 1, nextPath));
                    }
                    else
                    {
                        if (!predecessors.TryGetValue(id, out var above) || above.Count == 0)
                        {
                            why = TraceMissed ? $"B{id}: 链式地址 φ 无前驱 {SemanticDump.Statement(arm.Statements[at])}" : null;
                            return null;
                        }

                        foreach (var predecessor in above)
                        {
                            work.Push((predecessor, nextLocal, int.MaxValue, nextPath));
                        }
                    }

                    continue;
                }

                why = TraceMissed ? $"B{id}: 认不出的地址 {SemanticDump.Statement(arm.Statements[at])}" : null;
                return null;
            }

            var written = opaqueWrite
                || (managedWrites.Count > 0
                    && (loadType is null
                        || MayAliasPrecedingWrites(managedWrites, found, displacement, loadType, definitions, staticFields, layout, context)));
            return (found, written);
        }
    }

    /// <summary>
    /// 这一臂的地址经单赋值的定义链读到 p 自己：循环游标的递推（回边上 <c>p = p'</c>、<c>p' = writeback(p, 12)</c>），不是 <c>c ? a.f : b.g</c>。
    /// 把读拆到回边上就成了「这一圈末尾先读好下一格」，循环收不成按下标的样子（g3 MeshUtility.ToOBJString 的 <c>z = v[i].z</c>）。
    /// </summary>
    private static bool MentionsThroughDefinitions(
        SemanticExpression address,
        int pointer,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<SemanticExpression>([address]);
        while (pending.TryPop(out var current))
        {
            foreach (var local in SemanticExpressionWalk.All(current).OfType<SemanticExpression.Local>())
            {
                if (local.Id == pointer)
                {
                    return true;
                }

                if (seen.Add(local.Id) && definitions.TryGetValue(local.Id, out var defined))
                {
                    pending.Push(defined);
                }
            }
        }

        return false;
    }

    /// <summary>
    /// 几路地址一起成 φ（<c>x8 = base; x9 = x8 + 4; x10 = x8 + 8</c>，另一臂各算各的）：这一臂的算式里用到的另一颗 φ，就是这一臂前面给它赋的值。
    /// </summary>
    private static SemanticExpression InArm(
        SemanticExpression address,
        SemanticBlock arm,
        int at,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var earlier = arm.Statements.Take(at)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local local && !definitions.ContainsKey(local.Id))
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.Last().Value);
        return earlier.Count == 0 || !SemanticExpressionWalk.All(address).Any(node => node is SemanticExpression.Local { Id: var id } && earlier.ContainsKey(id))
            ? address
            : SemanticExpressionMap.Map(address, node => node is SemanticExpression.Local { Id: var id } && earlier.TryGetValue(id, out var value) ? value : node);
    }

    /// <summary>
    /// 地址到臂之后的某一点还是同一个值：只由没被再赋值的形参、常量、写一次的局部和地址运算组成，自己不读内存
    /// （写一次的局部在赋值处就定了值，不管它是怎么算出来的）。
    /// </summary>
    private static bool IsStableAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlySet<int> assignedParameters) =>
        SemanticExpressionWalk.All(address).All(item => item switch
        {
            SemanticExpression.Local local => definitions.ContainsKey(local.Id),
            SemanticExpression.Parameter parameter => !assignedParameters.Contains(parameter.Index),
            // 值类型局部（如 await 返回的 ValueTuple）本身在栈帧上，其字段读只依赖该局部自身，不受臂内堆写/调用影响。
            SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } } => true,
            SemanticExpression.Constant
                or SemanticExpression.Binary { Operator: "+" or "-" or "==" or "!=" or "eq" or "ne" or "<" or "<=" or ">" or ">=" or "&" or "|" or "^" }
                or SemanticExpression.Unary { Operator: "!" or "cast" or "truncate" or "zero_extend" or "sign_extend" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback or "ssa.select" or "cselect" } => true,
            SemanticExpression.RuntimeIntrinsic { Name: var name } when name.StartsWith("arm64.condition.", StringComparison.Ordinal) => true,
            _ => false
        });

    /// <summary>
    /// 臂上算出、在臂上就能读的地址：对象字段（<see cref="IsFieldAddress"/>）；数组元素
    /// （<c>il2cpp_array_addr</c>：<c>arr + 32 + i * size</c>，<c>c ? a.f : arr[i]</c>）；或字串字面量的 usage 槽地址——
    /// 降层把经 GOT 取到的槽地址直接写成字串常量，位移 0 的读就是那个字面量（<c>c ? "-1" : a.f</c>；
    /// UnknownLoadFolding 按同一约定收）。在这几种之间按条件选（<c>select</c>）也算。
    /// <paramref name="objectAddress"/> 记是否见到对象上的地址（字段或元素）。
    /// </summary>
    private static bool IsArmAddress(
        SemanticExpression address,
        long displacement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long? staticFields,
        IInstanceFieldLookup? layout,
        TypeKey context,
        ref bool objectAddress,
        int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        switch (address)
        {
            case SemanticExpression.Constant
            {
                Value: string,
                Type: TypeConstraint.ManagedReference { Type: { Name: "String", Namespace: "System" } }
            }:
                return displacement == 0;
            case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined)
                && defined is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" } or SemanticExpression.Constant:
                return IsArmAddress(defined, displacement, definitions, staticFields, layout, context, ref objectAddress, depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }:
                return IsArmAddress(whenTrue, displacement, definitions, staticFields, layout, context, ref objectAddress, depth + 1)
                    && IsArmAddress(whenFalse, displacement, definitions, staticFields, layout, context, ref objectAddress, depth + 1);
        }

        if (IsFieldAddress(address, definitions, staticFields)
            || ArrayAddressing.TrySlot(address, displacement, definitions, layout, context, out _, out _, out _, out _)
            || IsArrayElementAddress(address, definitions))
        {
            objectAddress = true;
            return true;
        }

        // 拆箱交回的数据指针（`UnBox(obj[, klass])`）：盒子里那颗值的地址，读它就是读拆出来的值。iTween.RotateUpdate 的
        // `isLocal = args.Contains("islocal") ? (bool)args["islocal"] : Defaults.isLocal`：一臂是它、一臂是静态字段地址，汇合后 `ldrb` 一次。
        // 数据指针加常量是拆出来那颗值的一个字段（iTween.ColorFrom：`(Color)args["color"]` 那一臂是 `UnBox + 12` 即 `.a`，
        // `(float)args["a"]` 那一臂是数据指针本身，汇合后 `ldr s` 一次）。
        if (UnboxedDataOffset(address, definitions) is { } inside && inside + displacement >= 0)
        {
            objectAddress = true;
            return true;
        }

        // ref / out 托管引用形参（位移 0）：多条分支各选不同 out 形参汇合写回（如 `typeName = ...` vs `assemblyName = ...` 尾合并成一条 store.unknown(val, phi)）。
        if (displacement == 0
            && address is SemanticExpression.Parameter byRefParam
            && (byRefParam.Type is TypeConstraint.ManagedByRef || ByRefParameterAccessFolding.IsByRef(byRefParam)))
        {
            objectAddress = true;
            return true;
        }

        // 混合「对象/字段地址 + 栈槽地址」的汇合（如完全共享泛型 ToString/Equals 里一臂取 &this.field、另一臂取栈临时槽 &temp）：
        // 不把 objectAddress 置 true，保证纯栈地址 φ 仍留给栈帧到达定义处理；只要另一臂是对象地址，就拆回各臂各自折叠。
        if (FramePointerAddressFolding.TryOffsetFromLostFrame(address, definitions, out _))
        {
            return true;
        }

        // rodata 表里的一格（`switch` 收成的常量表：常数基址 + 下标 << k）：读搬到臂上才看得见那条越界检查。
        return displacement == 0
            && address is SemanticExpression.Binary { Operator: "+" } table
            && (table.Left, table.Right) is (SemanticExpression.Constant, SemanticExpression.Binary { Operator: "<<", Right: SemanticExpression.Constant })
                or (SemanticExpression.Binary { Operator: "<<", Right: SemanticExpression.Constant }, SemanticExpression.Constant);
    }

    /// <summary>
    /// 臂上的地址是 <c>select(c, &amp;a.f, &amp;b.g)</c>（csel 先选好两个字段地址）时，读也按同一个条件选：
    /// <c>c ? a.f : b.g</c>，只求值被选中的那一侧。
    /// </summary>
    private static SemanticExpression LoadAt(
        SemanticExpression.RuntimeIntrinsic load,
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth = 0)
    {
        var resolved = address is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined)
            ? defined
            : address;
        return depth <= 4
            && resolved is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            } select
                ? select with
                {
                    Arguments = [
                        condition,
                        LoadAt(load, whenTrue, definitions, depth + 1),
                        LoadAt(load, whenFalse, definitions, depth + 1)
                    ],
                    Type = load.Type
                }
                : load with { Arguments = load.Arguments.SetItem(0, address) };
    }

    /// <summary>
    /// 地址是拆箱交回的数据指针（或单赋值局部里的它）加常量时那个常量：读它就是读拆出来那颗值在这个位移上的一段。
    /// </summary>
    private static long? UnboxedDataOffset(SemanticExpression address, IReadOnlyDictionary<int, SemanticExpression> definitions, int depth = 0)
    {
        if (depth > 4)
        {
            return null;
        }

        switch (address is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var defined) ? defined : address)
        {
            case SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.Unbox, Arguments.Length: > 0 }:
                return 0;
            case SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }:
                return SemanticConstants.TryInt64(left, out var leading)
                    ? UnboxedDataOffset(right, definitions, depth + 1) + leading
                    : SemanticConstants.TryInt64(right, out var trailing)
                        ? UnboxedDataOffset(left, definitions, depth + 1) + trailing
                        : null;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var basis, var step] } when SemanticConstants.TryInt64(step, out var added):
                return UnboxedDataOffset(basis, definitions, depth + 1) + added;
            default:
                return null;
        }
    }

    /// <summary>
    /// 托管数组元素地址：<c>ptr.add(offset, arr)</c> 或 <c>arr + offset</c>（其中一侧是托管数组，另一侧不是栈帧基址）。
    /// 当下标仍是循环字节游标（如 <c>x21 = 32, 40, …</c>）时，<see cref="ArrayAddressing.TrySlot"/> 尚未能算出下标表达式，
    /// 但这依然是一条有效的托管堆数组元素地址，搬回臂上后再由数组/循环折叠落成 <c>arr[i]</c>。
    /// </summary>
    private static bool IsArrayElementAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        switch (address)
        {
            case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                return IsArrayElementAddress(defined, definitions, depth + 1);
            case SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }:
                return IsArrayWithOffset(left, right, definitions) || IsArrayWithOffset(right, left, definitions);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                Arguments: [var left, var right]
            }:
                return IsArrayWithOffset(left, right, definitions) || IsArrayWithOffset(right, left, definitions);
            default:
                return false;
        }

        static bool IsArrayWithOffset(
            SemanticExpression arrayCandidate,
            SemanticExpression offsetCandidate,
            IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            var resolvedArray = arrayCandidate is SemanticExpression.Local { Id: var id } && defs.TryGetValue(id, out var def)
                ? def
                : arrayCandidate;
            return ManagedArrayType.TryElement(resolvedArray.Type, out _)
                && offsetCandidate is not SemanticExpression.Local { PreferredName: "sp" or "x29" }
                && offsetCandidate.Type is not (TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.ManagedValue);
        }
    }

    /// <summary>
    /// 对象上的「基址 + 常量」（含 <c>arm64.address_writeback</c>、<c>ptr.add</c>，或单赋值局部里的这种式子），
    /// 或在两个这种地址之间按条件选（<c>select</c>）；栈地址不算。
    /// </summary>
    private static bool IsFieldAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long? staticFields,
        int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        switch (address)
        {
            case SemanticExpression.Local local when definitions.TryGetValue(local.Id, out var defined):
                return IsFieldAddress(defined, definitions, staticFields, depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [_, var whenTrue, var whenFalse] }:
                return IsFieldAddress(whenTrue, definitions, staticFields, depth + 1)
                    && IsFieldAddress(whenFalse, definitions, staticFields, depth + 1);
            case SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right }:
                return right is SemanticExpression.Constant ? IsObjectBase(left) : left is SemanticExpression.Constant && IsObjectBase(right);
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback, Arguments: [var left, var right] }:
                return right is SemanticExpression.Constant ? IsObjectBase(left) : left is SemanticExpression.Constant && IsObjectBase(right);
            case SemanticExpression.Field { Type: TypeConstraint.ManagedValue }:
                return true;
            default:
                // 静态存储块开头的字段（`Vector3.zeroVector` 在位移 0）：地址就是存储块本身。
                return IsStaticStorage(address);
        }

        bool IsObjectBase(SemanticExpression basis) =>
            basis is SemanticExpression.Parameter or SemanticExpression.Local or SemanticExpression.Field
            && basis is not SemanticExpression.Local { PreferredName: "sp" or "x29" }
            && basis.Type is not TypeConstraint.Integer
            || IsStaticStorage(basis);

        // 类的静态存储块：`load.unknown(klass, static_fields)`（或单赋值成它的局部），klass（或其单赋值定义）是托管类型的类指针。
        bool IsStaticStorage(SemanticExpression basis) =>
            staticFields is { } storage
            && (basis is SemanticExpression.Local { Id: var id } && definitions.TryGetValue(id, out var loaded) ? loaded : basis)
                is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments: [var klass, var at]
                }
            && (klass.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue
                || klass is SemanticExpression.Local { Id: var klassId }
                    && definitions.TryGetValue(klassId, out var klassDef)
                    && klassDef.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedValue)
            && SemanticConstants.TryInt64(at, out var offset)
            && offset == storage;
    }

    /// <summary>汇合块里读之前：不写内存，也不改 p。</summary>
    private static bool PointerUnmodifiedBefore(SemanticBlock block, int index, int pointer)
    {
        for (var at = 0; at < index; at++)
        {
            if (block.Statements[at] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } }
                && assigned == pointer)
            {
                return false;
            }
        }

        return true;
    }

    private static bool QuietBefore(SemanticBlock block, int index, int pointer)
    {
        for (var at = 0; at < index; at++)
        {
            var statement = block.Statements[at];
            if (WritesMemory(statement)
                || statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var assigned } } && assigned == pointer)
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 按求值顺序（接收者、实参从左到右，调用在它的实参都算完之后才执行），读之前语句里已经有调用执行完：
    /// 那次调用可能改写内存，各臂提前读到的就不一定是同一个值，不动。读本身是某次调用的实参时不算。
    /// </summary>
    private static bool CallCompletesBefore(SemanticStatement statement, SemanticExpression load)
    {
        var reached = false;
        var called = false;
        foreach (var root in SemanticExpressionWalk.Roots(statement))
        {
            if (Visit(root))
            {
                break;
            }
        }

        return !reached || called;

        bool Visit(SemanticExpression node)
        {
            if (ReferenceEquals(node, load))
            {
                reached = true;
                return true;
            }

            foreach (var child in SemanticExpressionWalk.Children(node))
            {
                if (Visit(child))
                {
                    return true;
                }
            }

            called |= node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.Lambda
                || node is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.StartsWith("call.", StringComparison.Ordinal);
            return false;
        }
    }

    private static bool IsNonMutatingRuntimeStatement(SemanticStatement statement) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
            && SemanticExpressionWalk.All(value).All(node => node is not SemanticExpression.Call
                && node is not SemanticExpression.NewObject
                && (node is not SemanticExpression.RuntimeIntrinsic intrinsic
                    || (!intrinsic.Name.StartsWith("call.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("store.", StringComparison.Ordinal)
                        && !intrinsic.Name.StartsWith("il2cpp.", StringComparison.Ordinal))
                    || intrinsic.Operation is RuntimeOperation.Box
                        or RuntimeOperation.IsInst
                        or RuntimeOperation.CastClass
                        or RuntimeOperation.IsAssignableFrom
                        or RuntimeOperation.ObjectNew
                        or RuntimeOperation.ArrayNew
                        or RuntimeOperation.MetadataInit));

    private static bool WritesMemory(SemanticStatement statement) =>
        statement is SemanticStatement.StoreIntrinsic or SemanticStatement.Throw or SemanticStatement.MemoryFence
        || statement is SemanticStatement.Assign { Target: not SemanticExpression.Local }
        || statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.ManagedByRef } }
        || SemanticExpressionWalk.All(statement).Any(item =>
            item is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray
                or SemanticExpression.Await or SemanticExpression.StackAlloc
            || item is SemanticExpression.RuntimeIntrinsic { Name: var name }
                && (name.StartsWith("call.", StringComparison.Ordinal)
                    || name.StartsWith("store.", StringComparison.Ordinal)
                    || name.StartsWith("il2cpp.", StringComparison.Ordinal)));
}
