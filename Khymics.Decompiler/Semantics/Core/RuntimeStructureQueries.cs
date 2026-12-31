using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 跨语义折叠趟复用的 IL2CPP 运行时结构、ABI 布局与 metadata usage 纯查询。
/// 不持任何方法级或线程级可变状态，规则仅依赖 ARM64/AAPCS64、ECMA-335 与画像位移（Unity 2020–6000 通用）。
/// </summary>
internal static class RuntimeStructureQueries
{
    /// <summary>
    /// 64 位 <c>Il2CppString.length</c>：紧跟 <c>Il2CppObject</c>。不是数组
    /// <c>max_length</c> 的 24。
    /// </summary>
    public const int StringLengthOffset = 16;

    public static int StringLengthOffsetFor(int pointerSize = 8) => 2 * pointerSize;

    internal static bool IsLoad(string name) =>
        name is "load.unknown" or "load.compound";

    internal static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(expression, out value);

    internal static int TypeByteWidth(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Float { Width: var bits } => bits / 8,
            TypeConstraint.Integer { Width: var bits } => bits / 8,
            _ => 0
        };

    /// <summary>
    /// 类型的自然字节宽度（值类型按未装箱布局，枚举缺尺寸时退到 <c>value__</c>）。
    /// </summary>
    internal static int? ValueByteSize(
        TypeConstraint type,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pointerSize = 8) => type switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer => pointerSize == 4 ? 4 : 8,
        TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key, context)
            ?? (lookup.ValueTypeInstanceFields(key, context) is { Length: 1 } enumFields && enumFields[0].Key.Name == "value__"
                ? ValueByteSize(enumFields[0].Type, lookup, context, pointerSize)
                : null),
        TypeConstraint.Integer { Width: > 0 and var bits } => (bits + 7) / 8,
        TypeConstraint.Float { Width: > 0 and var bits } => bits / 8,
        TypeConstraint.Enum { Underlying.Width: > 0 and var bits } => (bits + 7) / 8,
        _ => null
    };

    internal static bool IsKlassPointerDisplacement(IInstanceFieldLookup lookup, long offset)
    {
        if (lookup is not IStaticFieldLookup layout)
        {
            return false;
        }

        return offset == layout.StaticFieldsDisplacement
            || offset == layout.ClassRgctxDataDisplacement
            || offset == layout.CastClassDisplacement
            || offset == layout.TypeHierarchyDisplacement
            || offset == layout.TypeHierarchyDepthDisplacement
            || offset == layout.MethodInfoKlassDisplacement
            || offset == layout.MethodInfoRgctxDataDisplacement
            || offset == layout.InterfaceOffsetsCountDisplacement
            || offset == layout.InterfaceOffsetsDisplacement
            || offset == layout.VtableDisplacement
            || offset == layout.ClassStackSlotSizeDisplacement
            || offset == layout.ClassInstanceSizeDisplacement
            || offset == layout.ClassFieldsDisplacement
            || offset == layout.ClassByvalArgDisplacement
            || offset == layout.ClassValueTypeWordDisplacement;
    }

    internal static bool IsKlassPointer(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return ObjectHeaderLoad.Is(current)
            || IsTypeInfoOperand(current, definitions);
    }

    internal static bool IsStaticFieldsPointer(
        SemanticExpression expression,
        long staticFields,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && IsLoad(intrinsic.Name)
            && intrinsic.Arguments.Length >= 2
            && TryConstant(intrinsic.Arguments[1], out var displacement)
            && displacement == staticFields
            && IsTypeInfoOperand(intrinsic.Arguments[0], definitions);
    }

    /// <summary>
    /// 基址是不是 <c>klass-&gt;static_fields</c>：TypeInfo 槽那条，或共享泛型的
    /// <c>runtime.methodinfo → klass → rgctx_data[i] → static_fields</c>。
    /// 有 RGCTX 槽时宿主是槽里的类型（<c>&lt;&gt;c.&lt;&gt;9</c> 那种），不是当前
    /// 方法的声明类型。没有槽、或槽对不上，才退回声明类型。
    /// </summary>
    internal static TypeKey? TryStaticStorageOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        TypeKey? context)
    {
        if (lookup.StaticFieldsDisplacement is not { } staticFields)
        {
            return null;
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !IsLoad(intrinsic.Name)
            || intrinsic.Arguments.Length < 2
            || !TryConstant(intrinsic.Arguments[1], out var displacement)
            || displacement != staticFields)
        {
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STATICS") == "1")
            {
                var bailShape = current switch
                {
                    SemanticExpression.RuntimeIntrinsic bailIntrinsic =>
                        $"{bailIntrinsic.Name} args={bailIntrinsic.Arguments.Length}"
                        + $" arg1={(bailIntrinsic.Arguments.Length > 1 ? DescribeStaticsNode(bailIntrinsic.Arguments[1]) : "-")}",
                    _ => current.GetType().Name,
                };
                Console.Error.WriteLine(
                    $"[statics-bail] want={staticFields} got={bailShape}"
                    + $" arg0={DescribeStaticsNode(expression)}");
            }

            return null;
        }

        var klass = PeelTypeInfoSlot(intrinsic.Arguments[0], definitions);
        var owner = TryRgctxSlotStaticOwner(klass, definitions, lookup, context)
            ?? LoadOwnerAnalysis.OwnerType(klass, definitions, context)
            ?? TryMethodInfoKlassOwner(klass, definitions, lookup, context);
        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STATICS") == "1")
        {
            Console.Error.WriteLine(
                $"[statics] disp={displacement} arg0={DescribeStaticsNode(intrinsic.Arguments[0])}"
                + $" klass={DescribeStaticsNode(klass)} klassType={SemanticDump.Type(klass.Type)} owner={owner?.ToString() ?? "null"}/{owner?.Arguments.Length}"
                + $" context={context?.ToString() ?? "null"}");
        }

        return owner;
    }

    /// <summary>
    /// 剥 <c>il2cpp_rgctx_data(InitializedTypeInfo(method-&gt;klass)-&gt;rgctx_data, i)</c>。
    /// 类表槽对得上就用槽里的类型当静态宿主。lowering 常把整条链标成声明类型，
    /// <see cref="LoadOwnerAnalysis.OwnerType"/> 会先收成声明类，必须在那之前认槽。
    /// 对不上就不要退回声明类型——槽里明明是别的类。
    /// </summary>
    private static TypeKey? TryRgctxSlotStaticOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        TypeKey? context)
    {
        if (context is not { Name.Length: > 0 } owner
            || !TryPeelRgctxSlot(
                SemanticDefinitions.Deref(expression, definitions),
                definitions,
                lookup,
                out _,
                out var slotIndex,
                out var classTable)
            || !classTable)
        {
            return null;
        }

        return lookup.FindClassRgctxSlot(owner, slotIndex) is { Type: { } slotType }
            ? slotType
            : null;
    }

    /// <summary>
    /// 没有 RGCTX 槽时：<c>method-&gt;klass-&gt;static_fields</c> 的宿主就是当前
    /// 方法的声明类型。
    /// </summary>
    private static TypeKey? TryMethodInfoKlassOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        TypeKey? context)
    {
        if (context is not { Name.Length: > 0 } owner
            || lookup.MethodInfoKlassDisplacement is not { } methodInfoKlass)
        {
            return null;
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        if (MatchLoadDisplacement(current, definitions, methodInfoKlass, out var methodInfo))
        {
            current = methodInfo;
        }

        return IsRuntimeMethodInfo(current, definitions) ? owner : null;
    }

    private static bool TryPeelRgctxSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup lookup,
        out SemanticExpression klassOrMethod,
        out int slotIndex,
        out bool classTable)
    {
        klassOrMethod = expression;
        slotIndex = 0;
        classTable = false;
        if (lookup.PointerSize is not { } pointer
            || pointer <= 0
            || !MatchLoad(expression, definitions, out var table, out var slot)
            || slot < 0
            || slot % pointer != 0
            || slot / pointer >= 4096)
        {
            return false;
        }

        if (!MatchLoad(table, definitions, out var inner, out var rgctx)
            || (rgctx != lookup.ClassRgctxDataDisplacement
                && rgctx != lookup.MethodInfoRgctxDataDisplacement))
        {
            return false;
        }

        slotIndex = checked((int)(slot / pointer));
        classTable = lookup.ClassRgctxDataDisplacement is { } classOffset
            && rgctx == classOffset;
        var methodTable = lookup.MethodInfoRgctxDataDisplacement is { } methodOffset
            && rgctx == methodOffset;
        if (classTable && methodTable)
        {
            classTable = lookup.MethodInfoKlassDisplacement is { } klass
                && MatchLoadDisplacement(inner, definitions, klass, out _);
        }

        klassOrMethod = SemanticDefinitions.Deref(inner, definitions);
        return true;
    }

    private static bool MatchLoadDisplacement(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long displacement,
        out SemanticExpression inner)
    {
        inner = expression;
        return MatchLoad(expression, definitions, out inner, out var found)
            && found == displacement;
    }

    private static bool MatchLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression inner,
        out long displacement)
    {
        inner = expression;
        displacement = 0;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !IsLoad(intrinsic.Name)
            || intrinsic.Arguments.Length < 1)
        {
            return false;
        }

        if (intrinsic.Arguments.Length >= 2
            && !TryConstant(intrinsic.Arguments[1], out displacement))
        {
            return false;
        }

        // `load(address_writeback(method, klassOff))` 就是 `method->klass`。
        // 一实参的普通 load 仍然不是字段读，只有这条 MethodInfo 地址才放行。
        if (TryMethodInfoKlassAddress(intrinsic.Arguments[0], definitions, out var methodInfo, out var added))
        {
            inner = methodInfo;
            displacement += added;
            return true;
        }

        if (intrinsic.Arguments.Length < 2)
        {
            return false;
        }

        inner = intrinsic.Arguments[0];
        return true;
    }

    private static bool TryMethodInfoKlassAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression methodInfo,
        out long displacement)
    {
        methodInfo = expression;
        displacement = 0;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.address_writeback",
                Arguments.Length: >= 2
            } writeback
            || !TryConstant(writeback.Arguments[1], out displacement)
            || !IsRuntimeMethodInfo(writeback.Arguments[0], definitions))
        {
            return false;
        }

        methodInfo = writeback.Arguments[0];
        return true;
    }

    internal static bool IsRuntimeMethodInfo(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal);
    }

    private static string DescribeStaticsNode(SemanticExpression expression) => expression switch
    {
        SemanticExpression.RuntimeIntrinsic intrinsic =>
            $"I[{intrinsic.Name}]args={intrinsic.Arguments.Length}",
        SemanticExpression.Local local => $"L#{local.Id}",
        SemanticExpression.Field field => $"F[{field.Key.Name}]",
        SemanticExpression.Constant => "const",
        _ => expression.GetType().Name
    };

    /// <summary>
    /// TypeInfo 槽已经是 klass 指针。<c>load.unknown(typeof(T))</c> 是对槽多出来的
    /// 一层 ldr，源码里没有这次访存。
    /// </summary>
    internal static SemanticExpression PeelTypeInfoSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var inner]
                }
                || !IsTypeInfoOperand(inner, definitions))
            {
                break;
            }

            current = SemanticDefinitions.Deref(inner, definitions);
        }

        return current;
    }

    internal static bool IsTypeInfoOperand(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var inner]
                })
            {
                break;
            }

            current = SemanticDefinitions.Deref(inner, definitions);
        }

        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("typeof:", StringComparison.Ordinal)
                || FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                    intrinsic.Name,
                    out _,
                    out _));
    }

    /// <summary>这枚值就是某个方法 usage（<c>metadata.method:…</c>）：一枚 <c>MethodInfo*</c>，不是它类型格里写的那个泛型实参的对象。</summary>
    internal static bool IsMethodUsageValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && name.StartsWith("metadata.method:", StringComparison.Ordinal);

    /// <summary>
    /// usage 槽里的 <c>MethodInfo*</c>。不能当下标基址：
    /// <c>array.get(Array.Empty`1, 3)</c> 其实是
    /// <c>method-&gt;rgctx_data</c>（64 位元素区 32 + 3×8 = 56）。
    /// </summary>
    internal static bool IsMethodInfoOperand(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        for (var depth = 0; depth < 4; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments: [var inner]
                })
            {
                break;
            }

            current = SemanticDefinitions.Deref(inner, definitions);
        }

        return current is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("metadata.method:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("runtime.methodinfo", StringComparison.Ordinal));
    }

    internal static TypeKey? TypeInfoOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!IsTypeInfoOperand(expression, definitions))
        {
            return null;
        }

        var current = PeelTypeInfoSlot(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic)
        {
            return null;
        }

        if (FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out var assembly,
                out var fullName))
        {
            // usage 的名字只写得下泛型定义；这次用的是哪个实例（Il2CppType 的 GENERICINST 实参）降层记在结点的类型上。
            // klass 按实例各有一个，静态存储也各有一份：只认定义，<c>C&lt;A&gt;.f</c> 与 <c>C&lt;B&gt;.f</c> 就写成了同一个变量。
            var named = FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName);
            return named is { } definition
                && intrinsic.Type is TypeConstraint.ManagedReference { Type: { IsConstructed: true } instance }
                && TypeKey.SameDefinition(instance, definition)
                    ? instance
                    : named;
        }

        const string typeofPrefix = "typeof:";
        return intrinsic.Name.StartsWith(typeofPrefix, StringComparison.Ordinal)
            ? FactDbVirtualDispatchResolver.TypeKeyFromFullName(
                "",
                intrinsic.Name[typeofPrefix.Length..])
            : null;
    }

    /// <summary>
    /// 一维标量数组的元素指针：<c>p = arr + 32; value = *p; p += sizeof(T)</c>。
    /// 64 位 <c>Il2CppArray.vector</c> 从 2020 到 6000 都在 32。步长必须等于元素宽度，
    /// 避免把结构体首字段的窄读收成整个元素。
    /// 游标也可以只是字节位移（<c>off = 32; … arr + off …; off += 4</c>），用到的地方才加上数组：
    /// 地址是「一维数组 + 那颗位移游标」时数组取地址里的那一侧。
    /// </summary>
    /// <param name="offset">
    /// 访存位移。clang 常把游标起点放在下一个元素（<c>p = arr + 34</c>）再按负位移读（<c>[p, #-2]</c>）：
    /// 元素下标 = 配对计数 + (Origin − 32 + offset) / Stride，必须整除。
    /// </param>
    internal static SemanticExpression? TryScalarCursorElement(
        SemanticExpression address,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        long offset = 0)
    {
        if (cursors is null
            || CursorAddress(address, cursors) is not var (cursor, array)
            || !ManagedArrayType.TryElement(array.Type, out var element)
            || ElementByteSize(element) is not { } size
            || size != cursor.Stride
            || ManagedArrayType.RankOf(array.Type) != 1)
        {
            return null;
        }

        var delta = cursor.Origin - ManagedArrayType.VectorOffset + offset;
        if (delta % cursor.Stride != 0)
        {
            return null;
        }

        var shift = delta / cursor.Stride;
        if (cursor.IndexId is { } pairedId)
        {
            SemanticExpression paired = new SemanticExpression.Local(
                pairedId,
                "i",
                new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                evidence);
            var shifted = shift == 0
                ? paired
                : new SemanticExpression.Binary(
                    shift > 0 ? "+" : "-",
                    paired,
                    new SemanticExpression.Constant(
                        Math.Abs(shift),
                        new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                        evidence),
                    paired.Type,
                    evidence);
            return new SemanticExpression.ArrayElement(array, shifted, element, evidence);
        }

        // 没有配对计数：游标是地址（数组 + 起点 + k×步长），(游标 − 起点) / 步长 只是地址除以步长，
        // 说不出第几个元素。
        return null;
    }

    private static (ArrayByteCursor Cursor, SemanticExpression Array)? CursorAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors)
    {
        if (address is SemanticExpression.Local local)
        {
            return cursors.TryGetValue(local.Id, out var pointer) && pointer.Array is { } array
                ? (pointer, array)
                : null;
        }

        if ((address switch
            {
                SemanticExpression.Binary { Operator: "+" } sum => (sum.Left, sum.Right),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var first, var second] } => (first, second),
                _ => ((SemanticExpression, SemanticExpression)?)null
            }) is not var (left, right))
        {
            return null;
        }

        foreach (var (offset, basis) in new[] { (left, right), (right, left) })
        {
            if (offset is SemanticExpression.Local cursorLocal
                && cursors.TryGetValue(cursorLocal.Id, out var displacement)
                && displacement.Array is null
                && ManagedArrayType.RankOf(basis.Type) == 1)
            {
                return (displacement, basis);
            }
        }

        return null;
    }

    private static int? ElementByteSize(TypeConstraint element) => element switch
    {
        TypeConstraint.Integer { Width: 1 or 8 } => 1,
        TypeConstraint.Integer { Width: 16 } => 2,
        TypeConstraint.Integer { Width: 32 } => 4,
        TypeConstraint.Integer { Width: 64 } => 8,
        TypeConstraint.Float { Width: 32 } => 4,
        TypeConstraint.Float { Width: <= 64 } => 8,
        TypeConstraint.ManagedReference => 8,
        _ => null
    };

    /// <summary>
    /// 按值传、不超过 16 字节的结构体形参（签名里不是 ref / out / in）：AAPCS64 把它的字节装在寄存器里，降层按「首寄存器即整值」写成整颗形参。
    /// 拿它当访存基址，是经它首个寄存器字（第一个字段里的那枚指针）去读，不是读它自己的字段。
    /// 超过 16 字节的按值形参由调用方传副本的地址，经它的读才是副本的字段；值类型方法的 this 也是地址。
    /// </summary>
    internal static bool IsRegisterPassedValue(SemanticExpression expression, IInstanceFieldLookup? lookup, TypeKey? context) =>
        expression is SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedValue { Type: { } passed } } parameter
        && !ByRefParameterAccessFolding.IsByRef(parameter)
        && lookup is not null
        && lookup.IsValueType(passed, context) == true
        && lookup.UnboxedInstanceSize(passed, context) is > 0 and <= 16;

    /// <summary>
    /// 结构体比一颗引用大时，对它的地址做无位移 <c>ldr</c> 是首字段。
    /// 2020–6000 的值类型字段都内嵌在宿主里，首字段偏移是 0。
    /// 首字段不是引用（<c>Vector3.x</c> 这种标量）时不拆。
    /// </summary>
    internal static SemanticExpression? TryStructHeadReference(
        SemanticExpression receiver,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (receiver.Type is not TypeConstraint.ManagedValue
            || Analysis.Origins.OriginScope.IsRegisterHeldValue(receiver))
        {
            return null;
        }

        if (StructHeadBinding(receiver, lookup, context) is not { } head)
        {
            return null;
        }

        return new SemanticExpression.Field(
            head.Key,
            receiver,
            false,
            head.Type,
            evidence);
    }

    /// <summary>
    /// 局部的到达定义若是「从结构体地址取出的首个引用」，后续位移属于那颗引用，
    /// 不是结构体自己的字段。SSA 声明还可能停在结构体上。
    /// </summary>
    internal static TypeKey? StructHeadOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var current = expression;
        var peeledLoad = false;
        for (var depth = 0; depth < 4; depth++)
        {
            current = SemanticDefinitions.Deref(current, definitions);
            // 只认「从结构体字段地址读出来」。栈槽上的合成地址不是这次 ldr。
            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments: [SemanticExpression.Field basis]
                })
            {
                peeledLoad = true;
                current = basis;
                continue;
            }

            break;
        }

        if (!peeledLoad)
        {
            return null;
        }

        return StructHeadBinding(current, lookup, context)?.Type is TypeConstraint.ManagedReference { Type: { } head }
            ? head
            : null;
    }

    internal static InstanceFieldBinding? StructHeadBinding(
        SemanticExpression receiver,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (receiver.Type is not TypeConstraint.ManagedValue { Type: { } structType })
        {
            return null;
        }

        if (lookup.FindInstanceField(structType, 0, context) is not { } head
            || head.Type is not TypeConstraint.ManagedReference)
        {
            return null;
        }

        var continues = lookup.FindInstanceField(structType, 8, context) is not null
            || lookup.FindAdjacentInstanceField(structType, head.Key.Name, 1, context) is not null;
        return continues ? head : null;
    }

    /// <summary>
    /// ABI 上 <c>ref int</c> / <c>ref string</c> / <c>ref int[]</c> 都是指针。对这类槽做无位移
    /// <c>ldr</c> 就是读那个参数，不能按值类型 0 号字段去猜。
    /// 带字段的结构体 byref 仍走偏移表。
    /// </summary>
    internal static bool IsScalarByRefSlot(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Parameter parameter)
        {
            return false;
        }

        return parameter.Type switch
        {
            TypeConstraint.ManagedByRef { Type: var byRefKey } =>
                byRefKey is null || IsByRefDerefElement(byRefKey.Value),
            TypeConstraint.ManagedValue { Type: { } valueKey } =>
                IsByRefDerefElement(valueKey)
                && (!SemanticLayoutHelper.IsIntPtrType(parameter.Type)
                    || ByRefParameterAccessFolding.IsByRef(parameter)),
            _ => false
        };
    }

    /// <summary>
    /// <c>ref/out</c> 槽里装得下的东西：标量，以及数组（<c>T[]</c>）。
    /// </summary>
    internal static bool IsByRefDerefElement(TypeKey key) =>
        IsScalarByRefElement(key) || ManagedArrayType.IsArray(key);

    /// <summary>
    /// 带字段的值类型槽：无位移的 8 字节 str 仍要拆成分量，不能整槽赋值。
    /// 标量 <c>val Int32</c> / <c>val String</c> 不是这种槽。
    /// </summary>
    internal static bool IsStructuredManagedValue(SemanticExpression expression) =>
        expression.Type is TypeConstraint.ManagedValue { Type: { } key }
        && !IsScalarByRefElement(key);

    private static bool IsScalarByRefElement(TypeKey key) =>
        key.Namespace is "System"
            && key.Name is "String" or "Object" or "Boolean" or "Char"
                or "Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32"
                or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr"
                or "Decimal"
        || key.Name is "String" or "Object"
        || IsUnboundTypeParameter(key);

    /// <summary>
    /// 共享泛型方法里的开放形参键 <c>T</c> / <c>T1</c>（空程序集、空命名空间）。
    /// </summary>
    internal static bool IsUnboundTypeParameter(TypeKey key)
    {
        if (!string.IsNullOrEmpty(key.Assembly)
            || !string.IsNullOrEmpty(key.Namespace)
            || key.IsConstructed
            || key.Name.Length == 0
            || key.Name[0] != 'T')
        {
            return false;
        }

        var start = key.Name.Length >= 2 && key.Name[1] == 'M' ? 2 : 1;
        for (var index = start; index < key.Name.Length; index++)
        {
            if (!char.IsDigit(key.Name[index]))
            {
                return false;
            }
        }

        return true;
    }

    internal static TypeKey? StringTypeOf(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (IsSystemString(current.Type))
        {
            return TypeKeyOfReference(current.Type);
        }

        return IsSystemString(expression.Type) ? TypeKeyOfReference(expression.Type) : null;
    }

    private static bool IsSystemString(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key }
        && key.Namespace == "System"
        && key.Name == "String";

    private static TypeKey? TypeKeyOfReference(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference { Type: { } key } ? key : null;

    /// <summary>
    /// <c>ldr klass, [obj]; cmp klass, [defaults, #string_class]</c> 是密封类型的
    /// <c>obj is string</c>。值类型的 <c>klass == typeof(T)</c> 同样是精确匹配
    /// （值类型没有子类），也收成 <c>obj is T</c>。接口检查走 isinst，不进这里。
    /// 非密封引用类型的精确 klass 比较不是 <c>is</c>（子类会被拒），保持原样。
    /// </summary>
    internal static SemanticExpression? TrySealedKlassTest(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? staticLookup,
        IInstanceFieldLookup lookup)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" } binary)
        {
            return null;
        }

        var equal = binary.Operator is "==" or "eq";
        if (!TryKlassOperand(binary.Left, binary.Right, definitions, staticLookup, lookup, out var obj, out var type)
            && !TryKlassOperand(binary.Right, binary.Left, definitions, staticLookup, lookup, out obj, out type))
        {
            return null;
        }

        var cast = new SemanticExpression.Unary(
            "as",
            obj,
            new TypeConstraint.ManagedReference(type, expression.Evidence),
            expression.Evidence);
        return new SemanticExpression.Binary(
            equal ? "!=" : "==",
            cast,
            new SemanticExpression.Constant(null, cast.Type, expression.Evidence),
            binary.Type,
            expression.Evidence);
    }

    private static bool TryKlassOperand(
        SemanticExpression klassSide,
        SemanticExpression classSide,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? staticLookup,
        IInstanceFieldLookup lookup,
        out SemanticExpression obj,
        out TypeKey type)
    {
        obj = null!;
        type = default;
        if (!TryDefaultsClass(classSide, definitions, staticLookup, out type)
            && !TryValueTypeToken(classSide, definitions, lookup, out type))
        {
            return false;
        }

        var klassLoad = SemanticDefinitions.Deref(klassSide, definitions);
        if (klassLoad is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var basis, ..] arguments
            }
            || arguments.Length > 2
            || (arguments.Length == 2 && !(TryConstant(arguments[1], out var klassOffset) && klassOffset == 0))
            || basis is SemanticExpression.Constant)
        {
            return false;
        }

        obj = basis;
        return true;
    }

    internal static bool TryDefaultsClass(
        SemanticExpression classSide,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? staticLookup,
        out TypeKey type)
    {
        type = default;
        var classLoad = SemanticDefinitions.Deref(classSide, definitions);
        if (staticLookup is null)
        {
            return false;
        }

        // 运行时结构推断已经把 il2cpp_defaults 的槽读收成了 metadata.type：类型正是 defaults 表里的某个 *_class 时同样认。
        if (RuntimeStructureFolding.IsDefaultsClassToken(classLoad, staticLookup, out var defaultsType))
        {
            type = defaultsType;
            return true;
        }

        // *_class 槽是 8 字节类指针：宽度已知却不是 8 字节、或者按浮点读的，是位移碰巧对上的常量。
        if (classLoad is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var defaults, var displacement]
            } load
            || load.AccessWidth is > 0 and not 8
            || load.Type is TypeConstraint.Float
            || !TryConstant(displacement, out var offset)
            || staticLookup.DefaultsClassAt(offset) is not { } found
            || !IsConstantAddressLoad(defaults, definitions))
        {
            return false;
        }

        type = found;
        return true;
    }

    /// <summary>
    /// <c>load(il2cpp_defaults, object_class / exception_class)</c> 是那个运行时类。
    /// 基址经常是 GOT 上的 <c>load(page, off)</c>，不是立刻数。位移只认画像。
    /// <c>string_class</c> 后面还要读 <c>static_fields</c>，留着给那条链。
    /// </summary>
    internal static SemanticExpression? TryDefaultsClassToken(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? staticLookup)
    {
        if (!TryDefaultsClass(expression, definitions, staticLookup, out var type)
            || type.Namespace != "System"
            || type.Name is not ("Object" or "Exception"))
        {
            return null;
        }

        var fullName = $"{type.Namespace}.{type.Name}";
        var name = string.IsNullOrEmpty(type.Assembly)
            ? $"metadata.type::{fullName}"
            : $"metadata.type:{type.Assembly}:{fullName}";
        return new SemanticExpression.RuntimeIntrinsic(
            name,
            [],
            new TypeConstraint.ManagedReference(type, expression.Evidence),
            expression.Evidence) { UsageType = type };
    }

    /// <summary>
    /// <c>klass == typeof(T)</c>，T 是值类型。metadata 27–39 的 TypeInfo 槽
    /// 都会落成 <c>metadata.type:</c> / <c>typeof:</c>，不依赖某个 Unity 版本的位移。
    /// </summary>
    private static bool TryValueTypeToken(
        SemanticExpression classSide,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        out TypeKey type)
    {
        type = default;
        var current = SemanticDefinitions.Deref(classSide, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic intrinsic
            || !FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out var assembly,
                out var fullName)
            || ManagedArrayType.RankOf(fullName) != 0
            || FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName) is not { } found
            || lookup.IsValueType(found) != true)
        {
            return false;
        }

        type = found;
        return true;
    }

    private static bool IsConstantAddressLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return IsAddressConstant(current)
            || current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments: [var page, ..]
            }
            && IsAddressConstant(page);
    }

    /// <summary>
    /// 镜像里的地址常量是整数（adrp 页、GOT 槽）。字符串字面量也是 <c>Constant</c>，但那是一个托管对象。
    /// </summary>
    private static bool IsAddressConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: byte or sbyte or short or ushort or int or uint or long or ulong } constant
        && constant.Type is not (TypeConstraint.ManagedReference or TypeConstraint.ManagedValue or TypeConstraint.ManagedByRef);

    internal static SemanticExpression? TryUsageSlot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        bool usedAsDataPointer,
        string? coreLib = null)
    {
        if (lookup is not IUsageAddressLookup usages
            || expression is not SemanticExpression.RuntimeIntrinsic load
            || !IsLoad(load.Name)
            || !TryUsageAddress(load, definitions, lookup, out var address)
            || usages.FindUsageAt(address) is not { } binding)
        {
            return null;
        }

        // Method / MethodInfo 槽是函数指针。结果若马上当对象再 ldr 字段，
        // 是 page+klassOff 撞上 usage 表，不是源码里的方法组。
        if (usedAsDataPointer
            && binding.Kind is MetadataUsageKind.Method or MetadataUsageKind.RuntimeGenericContext)
        {
            return null;
        }

        coreLib ??= ResolveCoreLibAssembly(lookup);
        return UsageExpression(binding, load.Evidence, coreLib);
    }

    private static string ResolveCoreLibAssembly(IInstanceFieldLookup? lookup)
    {
        if (lookup is FactDbSemanticAdapters adapters)
        {
            return adapters.CoreLibAssemblyName();
        }

        if (lookup is IStaticFieldLookup statics)
        {
            var pointerSize = (lookup as IAbiLayoutClassifier)?.PointerSize is > 0 and var abiPtr
                ? abiPtr
                : statics.PointerSize is > 0 and var staticPtr
                    ? (int)staticPtr
                    : 8;
            for (long offset = 0; offset < 1024; offset += pointerSize)
            {
                if (statics.DefaultsClassAt(offset) is { } slot && TypeKey.IsCoreLibAssembly(slot.Assembly))
                {
                    return slot.Assembly;
                }
            }
        }

        return lookup is IRuntimeStructureFacts ? "System.Private.CoreLib.dll" : "mscorlib.dll";
    }

    private static bool TryUsageAddress(
        SemanticExpression.RuntimeIntrinsic load,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        out ulong address)
    {
        address = 0;
        if (load.Arguments.Length == 1)
        {
            // ARM64 adrp 页 4K 对齐。usage 槽在 page+off；1 参 ldr 的基址
            // 若只是页本身，对上表多半是碰撞，会收成无关的 Method/Type。
            return TryAddressConstant(
                    SemanticDefinitions.Deref(load.Arguments[0], definitions),
                    out address)
                && ((address & 0xFFF) != 0 || address < 0x1000);
        }

        if (load.Arguments.Length < 2
            || !TryAddressConstant(
                SemanticDefinitions.Deref(load.Arguments[0], definitions),
                out var page)
            || !TryConstant(load.Arguments[1], out var offset)
            || offset < 0
            || IsKlassPointerDisplacement(lookup, offset))
        {
            return false;
        }

        address = unchecked(page + (ulong)offset);
        return true;
    }

    private static bool TryAddressConstant(SemanticExpression expression, out ulong value)
    {
        value = 0;
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        switch (raw)
        {
            case ulong unsigned:
                value = unsigned;
                return true;
            case long signed when signed >= 0:
                value = (ulong)signed;
                return true;
            case uint unsigned:
                value = unsigned;
                return true;
            case int signed when signed >= 0:
                value = (uint)signed;
                return true;
            default:
                return false;
        }
    }

    /// <summary>usage 槽里的东西写成表达式：字串字面量 → 常量；类型 / 方法 → <c>metadata.*</c> intrinsic。别的（字段 rgctx 等）不认。</summary>
    internal static SemanticExpression? UsageExpression(
        MetadataUsageBinding binding,
        EvidenceSet evidence,
        string coreLib = "mscorlib.dll")
    {
        if (binding.Kind == MetadataUsageKind.StringLiteral
            && binding.Constant is string text)
        {
            return new SemanticExpression.Constant(
                text,
                new TypeConstraint.ManagedReference(
                    new TypeKey(coreLib, "System", "String"),
                    evidence),
                evidence);
        }

        if (binding.Kind == MetadataUsageKind.Type && binding.Type is { } type)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                UsageName(binding),
                [],
                new TypeConstraint.ManagedReference(type, evidence),
                evidence) { UsageType = type };
        }

        // 方法 usage 的值是 MethodInfo*，不是它声明类型的对象；实例跟着 UsageMethod 走。
        if (binding.Method is { } method)
        {
            return new SemanticExpression.RuntimeIntrinsic(
                UsageName(binding),
                [],
                new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, evidence),
                evidence)
            {
                UsageMethod = method.IsConstructed || method.DeclaringType.IsConstructed ? method : null
            };
        }

        return null;
    }

    private static string UsageName(MetadataUsageBinding usage)
    {
        var kind = usage.Kind.ToString().ToLowerInvariant();
        return string.IsNullOrWhiteSpace(usage.DisplayName)
            ? $"metadata.{kind}"
            : $"metadata.{kind}:{usage.DisplayName}";
    }
}
