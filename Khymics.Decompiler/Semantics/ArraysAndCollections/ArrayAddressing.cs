using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// il2cpp 数组元素地址。源码在 <c>il2cpp-object-internals.h</c>：
/// <c>il2cpp_array_addr_with_size(arr, size, idx) = arr + kIl2CppSizeOfArray + size * idx</c>，
/// 64 位下 <c>kIl2CppSizeOfArray</c> 就是 <see cref="ManagedArrayType.VectorOffset"/>（32）。
///
/// 元素宽是 2 次幂时编译器走 <c>add xt, arr, xi, lsl #k</c>；<c>Vector3</c> 这种 12 字节
/// 走 <c>smaddl xt, wn, #12, arr</c>（<c>umaddl</c> 同形）。两种都是下标寻址，
/// 不是把 <c>i*12</c> 当成逻辑下标。
///
/// 值类型数组上还有字节游标：起点停在元素区内，循环里每次加元素宽。
/// ARM64 常把指针停在结构体中间，再用负立即数读前面的字段。
/// </summary>
internal readonly record struct ArrayByteCursor(
    long Origin,
    long Stride,
    int? IndexId = null,
    SemanticExpression? Array = null,
    long VectorOffset = ManagedArrayType.VectorOffset,
    int PointerSize = 8);

internal static class ArrayAddressing
{
    public static bool TrySlot(
        SemanticExpression address,
        long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        out SemanticExpression array,
        out SemanticExpression index,
        out long fieldOffset,
        out TypeConstraint elementType,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors = null,
        int pointerSize = 8)
    {
        var arrayLayout = ManagedArrayType.LayoutFor(pointerSize);
        var vectorOffset = arrayLayout.VectorOffset;
        array = null!;
        index = null!;
        fieldOffset = 0;
        elementType = new TypeConstraint.Unknown(address.Evidence);
        // NativeArray<T> 没有 Il2CppArray 的 32 字节头。m_Buffer + index * sizeof(T)
        // 就是元素。2019–6000 的布局都是 { void* m_Buffer; int m_Length; Allocator }。
        if (TryNativeArraySlot(
                address,
                offset,
                separateByteIndex: null,
                definitions,
                lookup,
                context,
                out array,
                out index,
                out fieldOffset,
                out elementType,
                pointerSize))
        {
            return true;
        }

        address = PeelConversions(address);
        var visited = new HashSet<int>();
        while (NotRevisited(address, visited))
        {
            if (TryPeelInteriorAddressLoad(
                    address,
                    offset,
                    definitions,
                    lookup,
                    context,
                    cursors,
                    out var inner,
                    vectorOffset,
                    pointerSize))
            {
                address = inner;
                continue;
            }

            if (TryPeelManagedPointer(address, out inner)
                || TryPeelManagedPointer(
                    SemanticDefinitions.Deref(address, definitions),
                    out inner)
                || TryPeelPointerLane(address, definitions, out inner)
                || TryPeelPointerLane(
                    SemanticDefinitions.Deref(address, definitions),
                    definitions,
                    out inner))
            {
                address = inner;
                continue;
            }

            if (TryPeelConstantOffset(address, out var peeled, out var baked)
                || TryPeelConstantOffset(
                    SemanticDefinitions.Deref(address, definitions),
                    out peeled,
                    out baked))
            {
                address = peeled;
                offset += baked;
                continue;
            }

            break;
        }

        if (TryFullPointerCursor(
                address,
                cursors,
                out var cursorArray,
                out var cursorOrigin,
                out var cursorStride,
                out var cursorIndex,
                vectorOffset,
                pointerSize))
        {
            var remainder = (cursorOrigin - vectorOffset) % cursorStride;
            offset += vectorOffset + remainder;
            address = IsZeroIndex(cursorIndex)
                ? cursorArray
                : new SemanticExpression.Binary(
                    "+",
                    cursorArray,
                    new SemanticExpression.Binary(
                        "*",
                        cursorIndex,
                        ConstantIndex(cursorStride, cursorIndex.Evidence),
                        cursorIndex.Type,
                        cursorIndex.Evidence),
                    cursorArray.Type,
                    address.Evidence);
        }

        if (TryNormalizeInteriorCursor(
                address,
                offset,
                definitions,
                lookup,
                context,
                cursors,
                out var normalized,
                out var effective,
                vectorOffset,
                pointerSize))
        {
            address = normalized;
            offset = effective;
        }

        var scaled = 1L;
        var hadIndex = TryArrayAndIndex(
            address,
            definitions,
            out array,
            out index,
            out scaled,
            vectorOffset);
        if (!hadIndex && !IsArrayTyped(address, definitions, vectorOffset))
        {
            return false;
        }

        // 地址就是那颗 T[] 类型的值本身：没有下标，也没剥掉 ToPointer / +32 这样的数据指针包装。
        var bare = array is null;
        if (array is null)
        {
            array = address;
            index = Zero(address.Evidence);
            scaled = 1;
        }

        var root = PeelArrayRoot(array, definitions, out var peeledHeader, vectorOffset);
        bare &= ReferenceEquals(root, array);
        array = root;

        // LLVM LICM 常把 `arr[i + extra]` 的偏移数组基址 `shifted = arr + extra * elemSize`（或 `arr + (extra * elemSize + 32)`、
        // `arr + (cond ? k1*S : k2*S)`）提到循环外，循环里按 `shifted + cursor` 寻址。此时 `shifted` 本身类型为 i64:Unknown 而非 T[]，
        // 必须在 TryElement 之前剥回真正的托管数组 `arr`，再把逻辑偏移 `extra` 并入最终下标。
        var shiftedExtra = PeelShiftedArrayRoot(ref array, ref offset, definitions, lookup, context, vectorOffset, pointerSize);
        if (shiftedExtra is not null)
        {
            bare = false;
        }

        // TypeInfo / MethodInfo 指针宽和 T[] 一样，<c>vector+i*8</c>
        // 会把 <c>cctor_finished</c> / <c>rgctx_data</c> 收成 <c>arr[i]</c>。
        if (RuntimeStructureQueries.IsTypeInfoOperand(array, definitions)
            || RuntimeStructureQueries.IsMethodInfoOperand(array, definitions))
        {
            return false;
        }

        // `arr + ((i << k) + 32)`：头位移在下标侧，地址上剥不到。
        // 只剥 kIl2CppSizeOfArray，避免把元素内部的 +8/+16 当成数组头。
        if (TryPeelConstantOffset(
                SemanticDefinitions.Deref(index, definitions),
                out var peeledIndex,
                out var header)
            && header == vectorOffset)
        {
            index = peeledIndex;
            offset += header;
        }

        var typed = SemanticDefinitions.Deref(array, definitions);
        if (!ManagedArrayType.TryElement(typed.Type, out elementType)
            && !ManagedArrayType.TryElement(array.Type, out elementType)
            && !(IsCollectionItemsArray(array, definitions)
                && TryCollectionItemsElement(array, definitions, lookup, context, out elementType, pointerSize)))
        {
            return false;
        }

        elementType = RefineValueElement(elementType, lookup, context, pointerSize);
        var stride = TryElementStride(elementType, lookup, context, out var measured, pointerSize)
            ? measured
            : 0;

        if (hadIndex
            && scaled == 1
            && stride > 1
            && TryStridedByteCursor(index, offset, stride, cursors, out var strided, out var within, vectorOffset))
        {
            index = CombineShiftedIndex(strided, shiftedExtra);
            fieldOffset = within;
            return true;
        }

        // 下标加在数据指针上（`p = arr + 32` 提到循环外，`p + i` 才是元素）：剥掉的那 32 字节头属于地址。
        // 值类型元素小于 32 的立即数在下面按「停在元素区」补回头部；别的都在这里补。
        // 立即数本身也可能不小于 32：`ldrsw x23, [p + i * 376, #0x30]` 是元素内位移 48，不减头（g2 TMP_CharacterInfo.materialReferenceIndex 曾读成位移 16 的 textElement）。
        if (peeledHeader && (offset >= vectorOffset || elementType is not TypeConstraint.ManagedValue))
        {
            offset += vectorOffset;
        }

        if (offset < vectorOffset)
        {
            // 头 32 字节以内而地址是那颗 T[] 值本身：真是数组对象的话那里是 klass / monitor / bounds / max_length，不是元素；
            // 是从数组上算出来的游标（`p = arr + 52; p += 12`，类型沿用了基址的 T[]）的话，说不出停在第几颗元素，
            // 写成 p[0] 会把整个循环都读成首元素（ObjectBreak.CalculateMeshCenter）。都不认，交给游标折叠。
            if (bare)
            {
                return false;
            }

            // ToPointer(arr)+i*elemSize 已经停在元素区，立即数是元素内字段
            // （Vector3.y 的 +4），不是 Il2CppArray 头里的位移。只认值类型数组。
            if (elementType is not TypeConstraint.ManagedValue)
            {
                return false;
            }

            // 循环游标停在元素中间（`p = arr + 36`，每轮 +8）：它不是元素起点的数据指针，
            // 立即数要先加上游标在元素里的起点才是字段位移，交给游标折叠按起点换算。
            if (IsMidElementCursor(address, cursors, vectorOffset))
            {
                return false;
            }

            if (offset < 0)
            {
                // `ldr [p, #-12]`：p 停在元素头时，负位移是前面的元素。
                // Vector3 的 p=&arr[i]、#-12 就是 arr[i-1]。
                if (!TryNegativeElementOffset(
                        offset,
                        scaled,
                        stride,
                        ref index,
                        out fieldOffset,
                        pointerSize))
                {
                    return false;
                }
            }
            else if (!TryPromoteDataPointerOffset(offset, scaled, stride, out offset, vectorOffset, pointerSize))
            {
                return false;
            }
            else
            {
                fieldOffset = offset - vectorOffset;
            }
        }
        else
        {
            fieldOffset = offset - vectorOffset;
        }

        if (scaled > 1)
        {
            // smaddl 的立即数就是 klass->element_size，必须和元素宽对上才剥。
            // 字段加总少几个字节时，多出来的是对齐填充。值类型数组在
            // TryElement 里常还是指针宽 8，循环游标的步长才是真 element_size。
            // 移位只给了元素宽的一部分（Vector3[] 上按 float 步长寻址，TMP_TextSelector_B 的 `num6 = (long)(num5 * 3);
            // vertices + (num6 << 2)`）：下标数的是 4 字节，剩下的 3 要从下标的定义里剥掉才是第几颗元素。
            if (stride > scaled
                && stride % scaled == 0
                && fieldOffset >= 0
                && TryPeelScale(
                    PeelConversions(SemanticDefinitions.Deref(index, definitions)),
                    (int)(stride / scaled),
                    definitions,
                    out var counted))
            {
                if (fieldOffset >= stride)
                {
                    var extra = fieldOffset / stride;
                    fieldOffset %= stride;
                    counted = IsZeroIndex(counted)
                        ? ConstantIndex(extra, address.Evidence)
                        : new SemanticExpression.Binary(
                            "+",
                            counted,
                            ConstantIndex(extra, counted.Evidence),
                            counted.Type,
                            counted.Evidence);
                }

                index = CombineShiftedIndex(counted, shiftedExtra);
                return true;
            }

            if (stride > 0
                && scaled != stride
                && !IsPaddedStride(stride, scaled, pointerSize)
                && !IsCursorElementStride(stride, scaled, pointerSize)
                && !IsOpenTypeParameter(elementType))
            {
                // 开放 T[] 按引用宽 8 记账，但具体实例的 element_size 在乘加立即数里
                // （List<Vector3> 是 12）。元数据还没把 T 收成 Vector3 时，以编译器的步长为准。
                return false;
            }

            // 下标已按元素步长缩放，剩余大于等于单元素步长的正立即数位移（如引用数组 `ldr x1, [arr + i*8, #48]`
            // 访问 `arr[i + 2]`）属于元素下标偏移，而非元素内部字段（否则引用数组会把 #48 错解成元素内偏移 +16 的字段）。
            var effectiveStride = stride > 0
                && (scaled == stride || IsPaddedStride(stride, scaled, pointerSize) || IsCursorElementStride(stride, scaled, pointerSize))
                    ? scaled
                    : (stride > 0 ? stride : scaled);
            var strideProven = IsExactStrideElement(elementType)
                || ElementKey(elementType) is { } strideKey
                    && (lookup?.IsValueType(strideKey, context) == false
                        || lookup?.UnboxedInstanceSize(strideKey, context) is > 0);
            if (effectiveStride > 0
                && fieldOffset >= effectiveStride
                && (strideProven || ElementKey(elementType) is not { } fieldKey || lookup?.FindInstanceField(fieldKey, fieldOffset, context) is null))
            {
                var extra = fieldOffset / effectiveStride;
                fieldOffset %= effectiveStride;
                index = IsZeroIndex(index)
                    ? ConstantIndex(extra, address.Evidence)
                    : new SemanticExpression.Binary(
                        "+",
                        index,
                        ConstantIndex(extra, index.Evidence),
                        index.Type,
                        index.Evidence);
            }

            index = CombineShiftedIndex(index, shiftedExtra);
            return true;
        }

        // 常量下标被折进位移：`str xt, [arr, #32 + i*stride]`。地址里没有下标
        // 寄存器时，超出一颗元素宽的位移是逻辑下标，不是元素里的字段。
        var logicalIndex = false;
        if (!hadIndex && stride > 0 && fieldOffset >= stride)
        {
            index = ConstantIndex(fieldOffset / stride, address.Evidence);
            fieldOffset %= stride;
            logicalIndex = true;
        }

        if (stride > 1 && TryPeelScale(index, stride, definitions, out var unscaled))
        {
            index = unscaled;
            logicalIndex = true;
        }
        else if (stride > 1
            && hadIndex
            && TryByteCursorIndex(index, stride, cursors, out var logical))
        {
            // 元素宽大于 1 而下标没有可见的缩放，且这个局部登记成了字节游标
            // （`cursor = 0; cursor += 16`，头部 32 在访存位移里）：换成同步递增的
            // 逻辑下标。没有伙伴时按实际字节位移整除，保留非零起点。
            index = logical;
            logicalIndex = true;
        }
        else if (stride > 1 && hadIndex && IsVisiblyScaled(index, definitions))
        {
            // 下标里还带着没剥掉的缩放：那是字节位移，按逻辑下标用会把 arr[i] 写成 arr[2*i]。
            return false;
        }
        else if (stride > 1 && hadIndex && !IsZeroIndex(index))
        {
            // `arr + x` 是按字节加的地址（ARM64 的 add 不带元素缩放）。x 既没有可见的缩放、也不是登记过的字节游标：
            // 它是字节位移，说不出是元素宽的几倍，就不是下标——按下标用会把 arr[x / 12] 写成 arr[x]
            // （结构化阶段把一串语句单拿出来重折时，循环的步进不在片段里，游标登记不上）。
            return false;
        }

        // `load [ToPointer(arr) + i*12, #44]`：游标从 0 起，数组头和下一颗
        // 元素都在立即数里。已经收成逻辑下标之后，余下的整颗步长还是下标。
        if (logicalIndex && stride > 1 && fieldOffset >= stride)
        {
            var extra = fieldOffset / stride;
            fieldOffset %= stride;
            index = IsZeroIndex(index)
                ? ConstantIndex(extra, address.Evidence)
                : new SemanticExpression.Binary(
                    "+",
                    index,
                    ConstantIndex(extra, index.Evidence),
                    index.Type,
                    index.Evidence);
        }

        index = CombineShiftedIndex(index, shiftedExtra);
        return true;
    }

    private static SemanticExpression CombineShiftedIndex(
        SemanticExpression index,
        SemanticExpression? shiftedExtra) =>
        shiftedExtra is null
            ? index
            : IsZeroIndex(index)
                ? shiftedExtra
                : new SemanticExpression.Binary(
                    "+",
                    index,
                    shiftedExtra,
                    index.Type,
                    index.Evidence);

    /// <summary>
    /// 循环外提的偏移数组基址：LLVM LICM 常把 <c>arr[i + offset]</c> 的 <c>shifted = arr + offset * elemSize</c>
    /// （或 <c>arr + (cond ? k1 * elemSize : k2 * elemSize)</c>）提到循环外再在循环内按 <c>shifted + cursor</c> 寻址。
    /// 从数组自己的元素类型直接量出步长，将 <paramref name="array"/> 还原回内层托管数组，返回剥出的逻辑下标增量。
    /// </summary>
    private static SemanticExpression? PeelShiftedArrayRoot(
        ref SemanticExpression array,
        ref long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        long vectorOffset = ManagedArrayType.VectorOffset,
        int pointerSize = 8)
    {
        SemanticExpression? totalExtra = null;
        for (var depth = 0; depth < 4; depth++)
        {
            var defined = PeelConversions(SemanticDefinitions.Deref(array, definitions));
            if (!TrySplitAdd(defined, out var left, out var right))
            {
                break;
            }

            if (!TryMatchShiftedBase(left, right, definitions, lookup, context, vectorOffset, pointerSize, out var baseArr, out var extraIndex, out var bakedHeader)
                && !TryMatchShiftedBase(right, left, definitions, lookup, context, vectorOffset, pointerSize, out baseArr, out extraIndex, out bakedHeader))
            {
                break;
            }

            offset += bakedHeader;

            // 布尔比较结果乘元素宽（`!(wps[0] == v) * 12`）：在 C# 里不能写成 `i + bool`，转成整数条件 `(cond ? 1 : 0)`。
            if (extraIndex.Type is TypeConstraint.Integer { Width: 1 })
            {
                var intType = new TypeConstraint.Integer(32, Signedness.Signed, extraIndex.Evidence);
                extraIndex = new SemanticExpression.RuntimeIntrinsic(
                    "ssa.select",
                    [
                        extraIndex,
                        new SemanticExpression.Constant(1L, intType, extraIndex.Evidence),
                        new SemanticExpression.Constant(0L, intType, extraIndex.Evidence)
                    ],
                    intType,
                    extraIndex.Evidence);
            }

            array = baseArr;
            totalExtra = totalExtra is null
                ? extraIndex
                : new SemanticExpression.Binary("+", totalExtra, extraIndex, totalExtra.Type, extraIndex.Evidence);
        }

        return totalExtra;

        static bool TryMatchShiftedBase(
            SemanticExpression candidateArray,
            SemanticExpression candidateOffset,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            IInstanceFieldLookup? fields,
            TypeKey? ctx,
            long vecOffset,
            int ptrSize,
            out SemanticExpression baseArray,
            out SemanticExpression extra,
            out long headerBytes)
        {
            baseArray = null!;
            extra = null!;
            headerBytes = 0;
            var peeledArr = PeelArrayRoot(candidateArray, defs, vecOffset);
            var derefArr = SemanticDefinitions.Deref(peeledArr, defs);
            if ((!ManagedArrayType.TryElement(derefArr.Type, out var elem) && !ManagedArrayType.TryElement(peeledArr.Type, out elem))
                || !TryElementStride(RefineValueElement(elem, fields, ctx, ptrSize), fields, ctx, out var elementStride, ptrSize)
                || elementStride <= 0)
            {
                return false;
            }

            if (TryPeelScale(candidateOffset, (int)elementStride, defs, out extra))
            {
                baseArray = peeledArr;
                return true;
            }

            // 偏移量侧把数组头 32 字节一起提到了循环外（`num6 = (precision << 3) + 32; arr + num6 + i * 8`）：
            // 先剥去 32 字节数组头，再按元素宽剥出逻辑偏移下标。
            var derefOffset = PeelConversions(SemanticDefinitions.Deref(candidateOffset, defs));
            if (TryPeelConstantOffset(derefOffset, out var withoutHeader, out var constHeader)
                && constHeader == vecOffset
                && TryPeelScale(withoutHeader, (int)elementStride, defs, out extra))
            {
                baseArray = peeledArr;
                headerBytes = constHeader;
                return true;
            }

            // 条件字节偏移：`cond ? k1 * stride : k2 * stride`（如 `cond ? 0 : 12`）→ `cond ? k1 : k2`。
            var peeledOff = PeelConversions(SemanticDefinitions.Deref(candidateOffset, defs));
            if (peeledOff is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var cond, var whenTrue, var whenFalse]
                } select
                && SemanticConstants.TryInt64(whenTrue, out var trueBytes)
                && SemanticConstants.TryInt64(whenFalse, out var falseBytes)
                && trueBytes % elementStride == 0
                && falseBytes % elementStride == 0)
            {
                var intType = new TypeConstraint.Integer(32, Signedness.Signed, select.Evidence);
                extra = new SemanticExpression.RuntimeIntrinsic(
                    "ssa.select",
                    [
                        cond,
                        new SemanticExpression.Constant(trueBytes / elementStride, intType, select.Evidence),
                        new SemanticExpression.Constant(falseBytes / elementStride, intType, select.Evidence)
                    ],
                    intType,
                    select.Evidence);
                baseArray = peeledArr;
                return true;
            }

            return false;
        }
    }

    /// <summary>
    /// 加在数组上的字节游标一圈跨好几颗元素、或停在元素中间（ProFlareBatch.SetupMeshes 的 <c>p = 76; p += 48</c> 走 Vector3[]，
    /// 每圈写 4 颗：<c>vertices + p</c> 上的 -44、-32、-20、-8 是这 4 颗的 x）。第 n 圈 p = 起点 + 步长·n，步长是元素宽的整数倍，
    /// 于是元素内位移 f = (起点 + 位移 − 32) mod 元素宽 每圈不变，元素下标是 (p + 位移 − 32 − f) / 元素宽，除法每圈都整除。
    /// 第一圈落在数组头之前、或游标正好按元素宽从元素边界走（那一支由 <see cref="TryByteCursorIndex"/> 配下标）时不收。
    /// </summary>
    private static bool TryStridedByteCursor(
        SemanticExpression index,
        long offset,
        long stride,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticExpression logical,
        out long fieldOffset,
        long defaultVectorOffset = ManagedArrayType.VectorOffset)
    {
        logical = index;
        fieldOffset = 0;
        if (PeelConversions(index) is not SemanticExpression.Local local
            || cursors is null
            || !cursors.TryGetValue(local.Id, out var cursor)
            || cursor.Stride <= 0
            || cursor.Stride % stride != 0
            // 位移里没有数组头（`str s0, [arr, x20]`，游标从 VectorOffset 起）时这条也归这里。
            || cursor.Stride == stride && cursor.Origin % stride == 0 && offset >= cursor.VectorOffset)
        {
            return false;
        }

        var vectorOffset = cursor.VectorOffset > 0 ? cursor.VectorOffset : defaultVectorOffset;
        var relative = cursor.Origin + offset - vectorOffset;
        var within = (relative % stride + stride) % stride;
        if (relative - within < 0)
        {
            return false;
        }

        var bias = vectorOffset + within - offset;
        SemanticExpression bytes = bias switch
        {
            0 => index,
            > 0 => new SemanticExpression.Binary("-", index, ConstantIndex(bias, index.Evidence), index.Type, index.Evidence),
            _ => new SemanticExpression.Binary("+", index, ConstantIndex(-bias, index.Evidence), index.Type, index.Evidence)
        };
        logical = new SemanticExpression.Binary(
            "/",
            bytes,
            ConstantIndex(stride, index.Evidence),
            new TypeConstraint.Integer(32, Signedness.Signed, index.Evidence),
            index.Evidence);
        fieldOffset = within;
        return true;
    }

    private static bool TryByteCursorIndex(
        SemanticExpression index,
        int stride,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticExpression logical)
    {
        logical = index;
        if (PeelConversions(index) is not SemanticExpression.Local local
            || cursors is null
            || !cursors.TryGetValue(local.Id, out var cursor)
            || cursor.Stride != stride
            || cursor.Origin % stride != 0)
        {
            return false;
        }

        var start = cursor.Origin / stride;
        if (cursor.IndexId is { } indexId)
        {
            SemanticExpression paired = new SemanticExpression.Local(
                indexId,
                "i",
                new TypeConstraint.Integer(32, Signedness.Signed, index.Evidence),
                index.Evidence);
            logical = start == 0
                ? paired
                : new SemanticExpression.Binary(
                    "+",
                    paired,
                    ConstantIndex(start, index.Evidence),
                    paired.Type,
                    index.Evidence);
            return true;
        }

        if (cursor.Array is not null) return false;
        logical = new SemanticExpression.Binary(
            "/",
            index,
            ConstantIndex(stride, index.Evidence),
            new TypeConstraint.Integer(32, Signedness.Signed, index.Evidence),
            index.Evidence);
        return true;
    }

    /// <summary>
    /// 多维数组 <c>T[,]</c> 的元素地址。il2cpp（2020–6000）先从
    /// <c>arr-&gt;bounds[1].length</c> 取出第二维长度，再算
    /// <c>j + length * i</c>，最后 <c>arr + kIl2CppSizeOfArray + size * linear</c>。
    /// 源码就是 <c>arr[i, j]</c>。一维仍走 <see cref="TrySlot"/>，这里只认
    /// bounds 解出来的那次乘加，避免把偶然的 <c>a + b * c</c> 收成下标。
    /// </summary>
    public static bool TryRectangularSlot(
        SemanticExpression address,
        long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        out SemanticExpression array,
        out SemanticExpression row,
        out SemanticExpression column,
        out long fieldOffset,
        out TypeConstraint elementType,
        int pointerSize = 8)
    {
        var arrayLayout = ManagedArrayType.LayoutFor(pointerSize);
        var vectorOffset = arrayLayout.VectorOffset;
        array = null!;
        row = null!;
        column = null!;
        fieldOffset = 0;
        elementType = new TypeConstraint.Unknown(address.Evidence);
        address = PeelConversions(address);
        var visited = new HashSet<int>();
        while (NotRevisited(address, visited))
        {
            if (TryPeelManagedPointer(address, out var inner)
                || TryPeelManagedPointer(
                    SemanticDefinitions.Deref(address, definitions),
                    out inner)
                || TryPeelPointerLane(address, definitions, out inner)
                || TryPeelPointerLane(
                    SemanticDefinitions.Deref(address, definitions),
                    definitions,
                    out inner))
            {
                address = inner;
                continue;
            }

            if (TryPeelConstantOffset(address, out var peeled, out var baked)
                || TryPeelConstantOffset(
                    SemanticDefinitions.Deref(address, definitions),
                    out peeled,
                    out baked))
            {
                address = peeled;
                offset += baked;
                continue;
            }

            break;
        }

        // 下标全是常数时 clang 把 `j * stride` 折进位移，地址上只剩 `arr + 32 + k*stride`
        // （第 0 行）或 `arr + len1*stride*i + 常量`（第 i 行，乘加里没有 `+ j`）。
        SemanticExpression? scaled = null;
        if (!TryRectangularArrayAndScaled(address, definitions, out array, out scaled)
            && !TryRectangularArrayAndScaled(
                SemanticDefinitions.Deref(address, definitions),
                definitions,
                out array,
                out scaled))
        {
            if (IsRectangularArrayTyped(address, definitions))
            {
                array = address;
                scaled = null;
            }
            else
            {
                return false;
            }
        }

        if (!ManagedArrayType.TryElement(
                SemanticDefinitions.Deref(array, definitions).Type,
                out elementType)
            && !ManagedArrayType.TryElement(array.Type, out elementType))
        {
            return false;
        }

        elementType = RefineValueElement(elementType, lookup, context, pointerSize);
        var hasStride = TryElementStride(elementType, lookup, context, out var stride, pointerSize)
            && stride > 0;

        if (scaled is not null
            && TryPeelConstantOffset(
                SemanticDefinitions.Deref(scaled, definitions),
                out var peeledIndex,
                out var header)
            && header == vectorOffset)
        {
            scaled = peeledIndex;
            offset += header;
        }

        if (offset < vectorOffset)
        {
            return false;
        }

        // 值类型的 element_size 常常只有机器乘加知道（TryElement 对非基元
        // 落成引用宽 8）。libil2cpp 当场用的 klass->element_size 才是步长。
        // 先看乘出来的数，再退回已知步长的移位剥法（int[,] 的 << 2）。
        SemanticExpression? linear = null;
        long? foldedRow = null;
        if (scaled is null)
        {
            if (!hasStride)
            {
                return false;
            }
        }
        else if (TryUnscaledIndex(scaled, definitions, out linear, out var machine)
            && machine is >= 2 and <= 1024)
        {
            if (elementType is TypeConstraint.ManagedReference { Type: { } key }
                && machine > pointerSize
                && machine % 4 == 0)
            {
                elementType = new TypeConstraint.ManagedValue(key, elementType.Evidence);
                stride = (int)machine;
            }
            else if (hasStride
                && machine > stride
                && machine % stride == 0
                && (IsExactStrideElement(elementType)
                    || !(IsPaddedStride(stride, machine, pointerSize) || IsCursorElementStride(stride, machine, pointerSize)))
                && TrySecondDimensionLength(linear, definitions, out var foldedBounds, arrayLayout)
                && SameArray(array, foldedBounds, definitions))
            {
                // `arr[k, j]` 的 `len1 * k * stride`：clang 把常量行号乘进了步长（`len1 * 80` = 第 2 行、每元素 40 字节；
                // int[,] 的 `len1 * 8` = 第 2 行）。行号就是乘数除以步长，列全在位移常量里。基元元素的步长是准的，
                // 不存在"补齐到 8"的另一种解释。
                foldedRow = machine / stride;
            }
            else if (!hasStride
                || machine == stride
                || IsPaddedStride(stride, machine, pointerSize)
                || IsCursorElementStride(stride, machine, pointerSize))
            {
                stride = (int)machine;
            }
            else
            {
                return false;
            }
        }
        else if (hasStride && stride == 1)
        {
            linear = scaled;
        }
        else if (!hasStride || stride <= 1 || !TryPeelScale(scaled, stride, definitions, out linear))
        {
            return false;
        }

        // 位移里折进去的整元素数是列的常量部分，余数才是元素内的字段偏移。
        var elementBytes = offset - vectorOffset;
        var bakedColumns = elementBytes / stride;
        fieldOffset = elementBytes % stride;
        var evidence = address.Evidence;

        if (linear is null)
        {
            // 纯常量下标：需要知道第二维长度才能把线性下标拆成 (行, 列)；线性下标 0 不需要。
            if (bakedColumns == 0)
            {
                row = ConstantIndex(0, evidence);
                column = ConstantIndex(0, evidence);
                return true;
            }

            if (!TryConstantSecondDimension(array, definitions, out var secondLength) || secondLength <= 0)
            {
                return false;
            }

            row = ConstantIndex(bakedColumns / secondLength, evidence);
            column = ConstantIndex(bakedColumns % secondLength, evidence);
            return true;
        }

        if (foldedRow is { } constantRow)
        {
            row = ConstantIndex(constantRow, evidence);
            column = ConstantIndex(bakedColumns, evidence);
            return true;
        }

        if (TryCubicLinearIndex(linear, definitions, out var cubicArray, out row, out var middle, out var last, arrayLayout))
        {
            if (bakedColumns != 0 || !SameArray(array, cubicArray, definitions))
            {
                return false;
            }

            column = new SemanticExpression.RuntimeIntrinsic(TrailingIndices, [middle, last], middle.Type, evidence);
            return true;
        }

        if (TryRectangularLinearIndex(linear, definitions, out var boundsArray, out row, out column, arrayLayout))
        {
            if (!SameArray(array, boundsArray, definitions))
            {
                return false;
            }

            column = AddConstant(column, bakedColumns, evidence);
            return true;
        }

        // 乘加里只有 `len1 * i`：列全部折进了位移常量。
        if (TryBoundsLengthProduct(linear, definitions, out boundsArray, out row, arrayLayout))
        {
            if (!SameArray(array, boundsArray, definitions))
            {
                return false;
            }

            column = ConstantIndex(bakedColumns, evidence);
            return true;
        }

        // 第 1 行：`len1 * 1` 被化成裸的 `len1`。
        if (TrySecondDimensionLength(linear, definitions, out boundsArray, arrayLayout))
        {
            if (!SameArray(array, boundsArray, definitions))
            {
                return false;
            }

            row = ConstantIndex(1, evidence);
            column = ConstantIndex(bakedColumns, evidence);
            return true;
        }

        return false;
    }

    /// <summary>数组局部的定义是 <c>new T[n, m]</c> 且 m 是常数时取 m。</summary>
    private static bool TryConstantSecondDimension(
        SemanticExpression array,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out long length)
    {
        length = 0;
        return SemanticDefinitions.Deref(array, definitions) is SemanticExpression.NewArray
            {
                ExtraLengths: [var second, ..]
            }
            && SemanticConstants.TryInt64(second, out length);
    }

    private static SemanticExpression AddConstant(SemanticExpression index, long addend, EvidenceSet evidence)
    {
        if (addend == 0)
        {
            return index;
        }

        if (SemanticConstants.TryInt64(index, out var constant))
        {
            return ConstantIndex(constant + addend, evidence);
        }

        return new SemanticExpression.Binary(
            "+",
            index,
            ConstantIndex(addend, evidence),
            index.Type,
            evidence);
    }

    /// <summary>
    /// <c>load.unknown(arr + 32, i &lt;&lt; k)</c> / <c>store.unknown(v, arr + 32, i * stride)</c>。
    /// 元素区起点已经加在基址上，第二实参才是下标，不是常量位移。
    /// </summary>
    public static bool TryIndexedVector(
        SemanticExpression address,
        SemanticExpression indexExpression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        out SemanticExpression array,
        out SemanticExpression index,
        out TypeConstraint elementType,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors = null,
        int pointerSize = 8)
    {
        var vectorOffset = ManagedArrayType.LayoutFor(pointerSize).VectorOffset;
        array = null!;
        index = null!;
        elementType = new TypeConstraint.Unknown(address.Evidence);
        var current = SemanticDefinitions.Deref(address, definitions);
        // 沿定义走是为了剥 `arr + 32` 这类数据指针包装。定义本身是分配 / 调用（`x = new Particle[n]`）时基址是装着它的局部：
        // 代进去就成了每次写一个新数组（g3 ParticleController.LateRun 的 `new Particle[n][i - 4] = c`，错码）。
        if (current is SemanticExpression.NewArray or SemanticExpression.NewObject or SemanticExpression.Call)
        {
            current = address;
        }

        var baked = 0L;
        if (TryPeelConstantOffset(current, out var peeled, out baked))
        {
            current = peeled;
        }
        else if (TryPeelConstantOffset(
                     SemanticDefinitions.Deref(current, definitions),
                     out peeled,
                     out baked))
        {
            current = peeled;
        }

        if (!IsArrayTyped(current, definitions, vectorOffset))
        {
            return TryNativeArraySlot(
                    current,
                    baked,
                    indexExpression,
                    definitions,
                    lookup,
                    context,
                    out array,
                    out index,
                    out var nativeField,
                    out elementType,
                    pointerSize)
                && nativeField == 0;
        }

        // `ldr [arr, i, lsl #k]`：元素区的 32 字节头折进了下标，基址仍是数组对象。
        // `load(arr + 32, i << k)` 走下面的元素区起点。2020–6000 头都是 32。
        // 基址是循环游标（`p = arr + 40; p += 8`，类型随指针算术沿用了 T[]）时它不是数组对象，头不在下标里。
        if (baked < vectorOffset)
        {
            return baked == 0
                && !IsCollectedCursor(current, cursors)
                && TryHeaderBiasedScaled(
                    current,
                    indexExpression,
                    definitions,
                    lookup,
                    context,
                    out array,
                    out index,
                    out elementType,
                    vectorOffset,
                    pointerSize);
        }

        var typed = SemanticDefinitions.Deref(current, definitions);
        if (!ManagedArrayType.TryElement(typed.Type, out elementType)
            && !ManagedArrayType.TryElement(current.Type, out elementType))
        {
            return false;
        }

        elementType = RefineValueElement(elementType, lookup, context, pointerSize);
        if (!TryElementStride(elementType, lookup, context, out var stride, pointerSize) || stride <= 0)
        {
            return false;
        }

        var extra = baked - vectorOffset;
        if (extra % stride != 0)
        {
            return false;
        }

        index = indexExpression;
        if (TryPeelScale(index, stride, definitions, out var unscaled))
        {
            index = unscaled;
        }
        else if (stride > 1 && TryByteCursorIndex(index, (int)stride, cursors, out var logical))
        {
            // 寄存器位移是登记过的字节游标（`off = 0; … ldr s0, [arr + 36, off]; off += 4`）：换成同步前进的逻辑下标，
            // 没有伙伴时仍保留字节位移的起点，与 TrySlot 同一条规则。
            index = logical;
        }
        else if (stride > 1 && (IsVisiblyScaled(index, definitions) || !IsZeroIndex(index)))
        {
            // ARM64 寄存器位移寻址的缩放写在指令里（`lsl #k`，降层成 `i << k`）：没有可见缩放、又不是登记过的字节游标的寄存器
            // 是字节位移，说不出是元素宽的几倍，不是下标。以前照收，Cinemachine SplineHelpers 的 `ldr s, [a + 36, x8]`
            // （x8 每圈 +4）读成了 `a[1 + x8]`（应为 `a[x8 / 4 + 1]`），静默错码。
            return false;
        }

        var start = extra / stride;
        if (start > 0)
        {
            index = new SemanticExpression.Binary(
                "+",
                ConstantIndex(start, index.Evidence),
                index,
                index.Type,
                index.Evidence);
        }

        array = current;
        return true;
    }

    /// <summary>
    /// 多维数组前面的下标全是 0（<c>arr[0, 0, k]</c>）：<c>0 * len</c> 被折掉，线性下标只剩最后一维，寻址和一维一样是
    /// <c>load.unknown(arr + 32, k &lt;&lt; s)</c>，说明它是多维的只有数组类型（和已经折掉的 bounds 检查）。
    /// 带 <c>bounds[d].length</c> 的线性下标是别的行，走 <see cref="TryRectangularSlot"/>，这里不认。
    /// </summary>
    public static SemanticExpression.ArrayElement? LastDimensionElement(
        SemanticExpression address,
        SemanticExpression indexExpression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        EvidenceSet evidence,
        int pointerSize = 8)
    {
        var arrayLayout = ManagedArrayType.LayoutFor(pointerSize);
        var current = SemanticDefinitions.Deref(address, definitions);
        // 下标外提到循环外：`p = arr + (k << s); … load.unknown(p, 32)`，常数和缩放的下标换了位置，地址还是这一个。
        if (indexExpression is SemanticExpression.Constant
            && current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var hoistedArray, var hoistedIndex] }
            && IsRectangularArrayTyped(hoistedArray, definitions))
        {
            current = new SemanticExpression.Binary("+", hoistedArray, indexExpression, hoistedArray.Type, evidence);
            indexExpression = hoistedIndex;
        }

        if (!TryPeelConstantOffset(current, out var array, out var baked)
            || baked < arrayLayout.VectorOffset
            || !IsRectangularArrayTyped(array, definitions))
        {
            return null;
        }

        var typed = SemanticDefinitions.Deref(array, definitions).Type;
        var rank = Math.Max(ManagedArrayType.RankOf(array.Type), ManagedArrayType.RankOf(typed));
        if (!ManagedArrayType.TryElement(typed, out var elementType)
            && !ManagedArrayType.TryElement(array.Type, out elementType))
        {
            return null;
        }

        elementType = RefineValueElement(elementType, lookup, context, pointerSize);
        if (!TryElementStride(elementType, lookup, context, out var stride, pointerSize)
            || stride <= 0
            || (baked - arrayLayout.VectorOffset) % stride != 0
            || !TryPeelScale(indexExpression, stride, definitions, out var last)
            || MentionsDimensionLength(last, definitions, arrayLayout.BoundsOffset))
        {
            return null;
        }

        last = AddConstant(last, (baked - arrayLayout.VectorOffset) / stride, evidence);
        var zero = ConstantIndex(0, evidence);
        var second = rank == 2
            ? last
            : new SemanticExpression.RuntimeIntrinsic(TrailingIndices, [.. Enumerable.Repeat<SemanticExpression>(zero, rank - 2), last], last.Type, evidence);
        return new SemanticExpression.ArrayElement(array, zero, elementType, evidence, second);
    }

    private static bool MentionsDimensionLength(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long boundsOffsetTarget = ManagedArrayType.BoundsOffset)
    {
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        return current switch
        {
            SemanticExpression.Call { DisplayName: "GetLength" or "GetUpperBound" } => true,
            SemanticExpression.Binary binary => MentionsDimensionLength(binary.Left, definitions, boundsOffsetTarget) || MentionsDimensionLength(binary.Right, definitions, boundsOffsetTarget),
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.add" or "ptr.add" } add => add.Arguments.Any(argument => MentionsDimensionLength(argument, definitions, boundsOffsetTarget)),
            _ => TryConstantOffsetLoad(current, definitions, out var bounds, out _)
                && TryConstantOffsetLoad(bounds, definitions, out var owner, out var boundsOffset)
                && boundsOffset == boundsOffsetTarget
                && IsRectangularArrayTyped(owner, definitions)
        };
    }

    /// <summary>
    /// <c>NativeArray&lt;T&gt;</c> 的元素。基址是 <c>m_Buffer</c>（或被收成整颗
    /// 结构体的那次 8 字节加载，因为 <c>m_Buffer</c> 在偏移 0），下标乘
    /// <c>sizeof(T)</c>。没有托管数组头。缩放对不上元素宽就不认，避免把
    /// <c>m_Length</c>（偏移 8）收成元素。
    /// </summary>
    private static bool TryNativeArraySlot(
        SemanticExpression address,
        long immediate,
        SemanticExpression? separateByteIndex,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        out SemanticExpression array,
        out SemanticExpression index,
        out long fieldOffset,
        out TypeConstraint elementType,
        int pointerSize = 8)
    {
        array = null!;
        index = null!;
        fieldOffset = 0;
        elementType = new TypeConstraint.Unknown(address.Evidence);
        if (!TrySplitBufferAddress(
                address,
                definitions,
                out var basis,
                out var embedded,
                out var embeddedScale,
                out var constant)
            || !TryNativeBuffer(basis, definitions, lookup, context, address.Evidence, out array, out elementType))
        {
            return false;
        }

        if (!TryElementStride(elementType, lookup, context, out var stride, pointerSize) || stride <= 0)
        {
            return false;
        }

        constant += immediate;
        SemanticExpression logical;
        if (separateByteIndex is not null)
        {
            if (embedded is not null)
            {
                return false;
            }

            if (!TryPeelScale(separateByteIndex, stride, definitions, out logical))
            {
                // sizeof(T) == 1 时下标就是字节位移，没有移位。
                if (stride != 1)
                {
                    return false;
                }

                logical = PeelPointerCast(
                    SemanticDefinitions.Deref(separateByteIndex, definitions));
            }
        }
        else if (embedded is not null && embeddedScale == stride)
        {
            logical = embedded;
        }
        else if (embedded is null && array.Type is TypeConstraint.NativePointer)
        {
            // 经指针本身的读写（*p、p[2]、p[-1]）：没有下标，元素序号就是常数位移按元素宽取整（向下，指针可以往回指）。
            // NativeArray 的缓冲不在此列：那里的常数位移可能是结构体的另一个字段（m_Length）。
            var element = Math.DivRem(constant, stride, out var remainder) - (remainder < 0 ? 1 : 0);
            fieldOffset = constant - element * stride;
            index = ConstantIndex(element, address.Evidence);
            return true;
        }
        else
        {
            return false;
        }

        // 指针可以往回指（p[i - 1]）；NativeArray 的元素从缓冲起点开始。
        var pointer = array.Type is TypeConstraint.NativePointer;
        if (constant < 0 && !pointer)
        {
            return false;
        }

        var extra = Math.DivRem(constant, stride, out var rest) - (rest < 0 ? 1 : 0);
        fieldOffset = constant - extra * stride;
        index = extra == 0
            ? logical
            : new SemanticExpression.Binary(
                "+",
                logical,
                ConstantIndex(extra, logical.Evidence),
                logical.Type,
                logical.Evidence);
        return true;
    }

    private static bool TrySplitBufferAddress(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression basis,
        out SemanticExpression? embedded,
        out long embeddedScale,
        out long constant)
    {
        basis = address;
        embedded = null;
        embeddedScale = 0;
        constant = 0;
        // 顺着定义找的是地址运算（基址 + 位移 / 下标）。走到头不是运算、而是算出这颗基址值的东西（构造、调用）时，
        // 基址停在链上最后那个存它的位置，不把那次构造当基址交出去。
        // A typed pointer local holds the address captured at its definition.
        // Re-reading its source here could observe a later ref write.
        var current = PeelPointerCast(address);
        if (current is not SemanticExpression.Local { Type: TypeConstraint.NativePointer { Pointee: not null } })
        {
            current = PeelPointerCast(SemanticDefinitions.Deref(address, definitions));
        }

        if (current is SemanticExpression.NewObject or SemanticExpression.Call)
        {
            current = CopiedStorage(address, definitions);
        }

        for (var depth = 0; depth < 6; depth++)
        {
            current = PeelPointerCast(current);
            if (current is SemanticExpression.Binary { Operator: "+" or "add" } binary)
            {
                if (SemanticConstants.TryInt64(binary.Right, out var right))
                {
                    constant += right;
                    current = binary.Left;
                    continue;
                }

                if (SemanticConstants.TryInt64(binary.Left, out var left))
                {
                    constant += left;
                    current = binary.Right;
                    continue;
                }

                if (embedded is null && TryBufferScale(binary.Right, definitions, out var index, out var scale))
                {
                    embedded = index;
                    embeddedScale = scale;
                    current = binary.Left;
                    continue;
                }

                if (embedded is null && TryBufferScale(binary.Left, definitions, out index, out scale))
                {
                    embedded = index;
                    embeddedScale = scale;
                    current = binary.Right;
                    continue;
                }
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or "arm64.add",
                    Arguments.Length: >= 2
                } add)
            {
                if (SemanticConstants.TryInt64(add.Arguments[1], out var added))
                {
                    constant += added;
                    current = add.Arguments[0];
                    continue;
                }

                if (embedded is null
                    && TryBufferScale(add.Arguments[1], definitions, out var index, out var scale))
                {
                    embedded = index;
                    embeddedScale = scale;
                    current = add.Arguments[0];
                    continue;
                }
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.smaddl" or "arm64.umaddl" or "arm64.madd",
                    Arguments.Length: 3
                } madd
                && embedded is null
                && TryScaledIndex(madd.Arguments[0], madd.Arguments[1], out var scaled, out var maddScale))
            {
                embedded = scaled;
                embeddedScale = maddScale;
                current = madd.Arguments[2];
                continue;
            }

            break;
        }

        basis = PeelPointerCast(current);
        return true;
    }

    private static bool TryBufferScale(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression index,
        out long scale)
    {
        var current = PeelPointerCast(SemanticDefinitions.Deref(expression, definitions));
        if (current is SemanticExpression.Binary { Operator: "*" or "mul" } binary
            && TryScaledIndex(binary.Left, binary.Right, out index, out scale))
        {
            return true;
        }

        if (current is SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
            && SemanticConstants.TryInt64(shift.Right, out var bits)
            && bits is >= 1 and <= 4)
        {
            index = shift.Left;
            scale = 1L << (int)bits;
            return true;
        }

        index = expression;
        scale = 1;
        return false;
    }

    private static SemanticExpression PeelPointerCast(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            expression = PeelConversions(expression);
            if (expression is SemanticExpression.Call { Arguments.Length: 1 } call
                && call.DisplayName is "op_Explicit" or "op_Implicit")
            {
                expression = call.Arguments[0];
                continue;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "int_convert" or "uint_convert" or "truncate" or "cast"
                        or "zero_extend" or "sign_extend",
                    Arguments.Length: >= 1
                } converted)
            {
                expression = converted.Arguments[0];
                continue;
            }

            return expression;
        }

        return expression;
    }

    /// <summary>
    /// 没有托管数组头、元素从基址开始连续排的缓冲：<c>NativeArray&lt;T&gt;</c> 的 <c>m_Buffer</c>，或 metadata 声明成指针 <c>T*</c> 的形参 / 字段
    /// （ECMA-335 ELEMENT_TYPE_PTR；BCL / 引擎里的 unsafe 代码：IPv6AddressHelper.IsValidStrict(char* name, …) 的 <c>name[start]</c>）。
    /// 指针是声明处就写成指针的存储：形参、字段（类型壳按 metadata 写成 <c>char*</c>），以及 <see cref="UnmanagedPointerTyping"/>
    /// 定成 T* 的局部（发射成 <c>char* p</c>；拷进寄存器、在循环里往前推的那些指针）。
    /// 元素类型要是非托管的（整数 / 浮点 / 值类型）：<c>void*</c>、托管引用没有元素宽。
    /// </summary>
    private static bool TryNativeBuffer(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        Evidence.EvidenceSet evidence,
        out SemanticExpression buffer,
        out TypeConstraint elementType)
    {
        if (TryNativeArrayValue(expression, definitions, out buffer, out var elementKey))
        {
            elementType = NativeElementType(elementKey, evidence, lookup, context);
            return true;
        }

        elementType = new TypeConstraint.Unknown(evidence);
        var storage = expression is SemanticExpression.Local { Type: TypeConstraint.NativePointer { Pointee: not null } }
            ? expression
            : CopiedStorage(expression, definitions);
        if (storage is SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.Local
            && storage.Type is TypeConstraint.NativePointer { Pointee: { } pointee }
            && pointee is TypeConstraint.Integer { Width: >= 8 } or TypeConstraint.Float or TypeConstraint.Enum
                or TypeConstraint.ManagedValue { Type: not { Namespace: "System", Name: "Void" } })
        {
            buffer = storage;
            elementType = pointee;
            return true;
        }

        buffer = expression;
        return false;
    }

    private static bool TryNativeArrayValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out TypeKey elementKey)
    {
        array = expression;
        elementKey = default;
        var current = PeelPointerCast(SemanticDefinitions.Deref(expression, definitions));
        // m_Buffer 的字段键可能挂在泛型定义上（按偏移解出来的字段只带定义）；实参看接收者的构造类型。
        if (current is SemanticExpression.Field
            {
                Key.Name: "m_Buffer",
                IsStatic: false,
                Receiver: { } receiver
            } buffer
            && IsNativeArray(buffer.Key.DeclaringType)
            && (buffer.Key.DeclaringType.Arguments.Length == 1
                || TryNativeElementKey(receiver.Type, out _)))
        {
            array = receiver;
            if (buffer.Key.DeclaringType.Arguments.Length == 1)
            {
                elementKey = buffer.Key.DeclaringType.Arguments[0];
            }
            else
            {
                TryNativeElementKey(receiver.Type, out elementKey);
            }

            return true;
        }

        // System.Span<T> / System.ReadOnlySpan<T> 的内部指针字段 _pointer（或 _pointer._value）。
        if (current is SemanticExpression.Field
            {
                Key.Name: "_pointer",
                IsStatic: false,
                Receiver: { } spanReceiver
            } spanPtr
            && IsSpanType(spanPtr.Key.DeclaringType)
            && (spanPtr.Key.DeclaringType.Arguments.Length == 1
                || TryNativeElementKey(spanReceiver.Type, out _)))
        {
            array = spanReceiver;
            if (spanPtr.Key.DeclaringType.Arguments.Length == 1)
            {
                elementKey = spanPtr.Key.DeclaringType.Arguments[0];
            }
            else
            {
                TryNativeElementKey(spanReceiver.Type, out elementKey);
            }

            return true;
        }

        if (current is SemanticExpression.Field
            {
                Key.Name: "_value",
                IsStatic: false,
                Receiver: { } byRefReceiver
            } byRefField
            && IsByReferenceType(byRefField.Key.DeclaringType))
        {
            var byRefOwner = PeelPointerCast(SemanticDefinitions.Deref(byRefReceiver, definitions));
            if (byRefOwner is SemanticExpression.Field
                {
                    Key.Name: "_pointer",
                    IsStatic: false,
                    Receiver: { } spanOwnerReceiver
                } spanOwnerPtr
                && IsSpanType(spanOwnerPtr.Key.DeclaringType)
                && (spanOwnerPtr.Key.DeclaringType.Arguments.Length == 1
                    || TryNativeElementKey(spanOwnerReceiver.Type, out _)))
            {
                array = spanOwnerReceiver;
                if (spanOwnerPtr.Key.DeclaringType.Arguments.Length == 1)
                {
                    elementKey = spanOwnerPtr.Key.DeclaringType.Arguments[0];
                }
                else
                {
                    TryNativeElementKey(spanOwnerReceiver.Type, out elementKey);
                }

                return true;
            }

            if (TryNativeElementKey(byRefOwner.Type, out elementKey))
            {
                array = CopiedStorage(byRefReceiver, definitions);
                return true;
            }
        }

        if (current is SemanticExpression.Field { IsStatic: false } host
            && TryNativeElementKey(host.Type, out elementKey))
        {
            array = host;
            return true;
        }

        if (TryNativeElementKey(current.Type, out elementKey))
        {
            // 定义链走到头是算出这颗值的那次构造 / 调用（`x9 = t; t = new NativeArray<int>(…)`）时，数组是链上最后那个存它的位置：
            // 把构造代到每处元素访问上，就成了每访问一次重新构造一颗（g2 ArcadeDamageSystem.RunDeformJobOnPart）。
            array = CopiedStorage(expression, definitions);
            return true;
        }

        return false;
    }

    /// <summary>顺着局部到局部（形参、字段、元素）的拷贝走到最后一个存储位置；再往下的定义是算出值的表达式，不是能重复写的位置。</summary>
    private static SemanticExpression CopiedStorage(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var visited = new HashSet<int>();
        expression = PeelPointerCast(expression);
        while (expression is SemanticExpression.Local local
            && visited.Add(local.Id)
            && definitions.TryGetValue(local.Id, out var definition)
            && PeelPointerCast(definition) is (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement) and var storage)
        {
            expression = storage;
        }

        return expression;
    }

    private static bool TryNativeElementKey(TypeConstraint? type, out TypeKey elementKey)
    {
        elementKey = default;
        if (type is not TypeConstraint.ManagedValue { Type: { } key }
            || !(IsNativeArray(key) || IsSpanType(key)))
        {
            return false;
        }

        if (key.Arguments.Length == 1)
        {
            elementKey = key.Arguments[0];
            return true;
        }

        if (PrintedGenericTypeKeys.TryParse(key, out var parsed) && parsed.Arguments.Length == 1)
        {
            elementKey = parsed.Arguments[0];
            return true;
        }

        return false;
    }

    /// <summary>
    /// Unity.Collections.NativeArray&lt;T&gt;。名字是运行时类型，不是某个游戏脚本。
    /// </summary>
    public static bool IsNativeArrayValue(TypeConstraint? type) =>
        type is TypeConstraint.ManagedValue { Type: { } key } && IsNativeArray(key);

    /// <summary>
    /// System.Span&lt;T&gt; / System.ReadOnlySpan&lt;T&gt;（含按值、按引用或栈槽视图形式）。
    /// </summary>
    public static bool IsSpanValue(TypeConstraint? type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: { } key } => IsSpanType(key),
            TypeConstraint.ManagedReference { Type: { } key } => IsSpanType(key),
            TypeConstraint.ManagedByRef { Type: { } key } => IsSpanType(key),
            _ => false
        };

    public static bool IsSpanType(TypeKey key) =>
        key.Namespace == "System"
        && (key.Name is "Span`1" or "ReadOnlySpan`1"
            || key.Name is "Span" or "ReadOnlySpan" && key.Arguments.Length == 1
            || PrintedGenericTypeKeys.TryParse(key, out var parsed) && parsed.Name is "Span" or "ReadOnlySpan" && parsed.Arguments.Length == 1);

    public static bool IsByReferenceType(TypeKey key) =>
        key.Namespace is "System" or "System.Runtime.CompilerServices"
        && (key.Name is "ByReference`1" or "ByReference"
            || PrintedGenericTypeKeys.TryParse(key, out var parsed) && parsed.Name == "ByReference" && parsed.Arguments.Length == 1);

    // 元数据名带元数（`NativeArray`1`，按偏移解出来的字段键挂在定义上），构造类型的键是 C# 名加一个实参（`NativeArray` + <int>）：两种都认。
    // 只认元数名时，帧上那颗 NativeArray<int> 局部的 `m_Buffer + (j << 2)` 认不出是 `deformationCounts[j]`（ArcadeDamageSystem.RunDeformJobOnPart）。
    // script.json 一侧的打印形把实参写进名字（`NativeArray<int>`，栈上构造 `new NativeArray<int>(…)` 的类型就是这种）：先拆开再认，
    // 不然构造结果写回帧槽之后同一颗局部换成了打印形，三处元素访问又留成 `m_Buffer + (j << 2)`。
    private static bool IsNativeArray(TypeKey key) =>
        key.Namespace == "Unity.Collections"
        && (key.Name == "NativeArray`1"
            || key.Name == "NativeArray" && key.Arguments.Length == 1
            || PrintedGenericTypeKeys.TryParse(key, out var parsed) && parsed.Name == "NativeArray" && parsed.Arguments.Length == 1);

    private static TypeConstraint NativeElementType(
        TypeKey key,
        EvidenceSet evidence,
        IInstanceFieldLookup? lookup = null,
        TypeKey? context = null)
    {
        if (key.Namespace == "System")
        {
            return key.Name switch
            {
                "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
                "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
                "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
                "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
                "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
                "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
                "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
                "Single" => new TypeConstraint.Float(32, evidence),
                "Double" => new TypeConstraint.Float(64, evidence),
                "Boolean" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
                _ => lookup?.IsValueType(key, context) == false
                    ? new TypeConstraint.ManagedReference(key, evidence)
                    : new TypeConstraint.ManagedValue(key, evidence)
            };
        }

        return lookup?.IsValueType(key, context) == false
            ? new TypeConstraint.ManagedReference(key, evidence)
            : new TypeConstraint.ManagedValue(key, evidence);
    }

    /// <summary>
    /// <c>load(arr, i &lt;&lt; k)</c> / <c>load(arr, i * stride + c)</c>。
    /// 字节地址从对象头算起，元素 0 在 32。缩放必须等于元素宽，否则是别的表。
    /// </summary>
    private static bool TryHeaderBiasedScaled(
        SemanticExpression arrayExpression,
        SemanticExpression indexExpression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        out SemanticExpression array,
        out SemanticExpression index,
        out TypeConstraint elementType,
        long vectorOffset = ManagedArrayType.VectorOffset,
        int pointerSize = 8)
    {
        array = null!;
        index = null!;
        elementType = new TypeConstraint.Unknown(arrayExpression.Evidence);
        var typed = SemanticDefinitions.Deref(arrayExpression, definitions);
        if (!ManagedArrayType.TryElement(typed.Type, out elementType)
            && !ManagedArrayType.TryElement(arrayExpression.Type, out elementType))
        {
            return false;
        }

        elementType = RefineValueElement(elementType, lookup, context, pointerSize);
        if (!TryElementStride(elementType, lookup, context, out var stride, pointerSize)
            || stride <= 0
            || vectorOffset % stride != 0
            || !TryScaledByteOffset(
                indexExpression,
                stride,
                definitions,
                out var unscaled,
                out var byteExtra)
            || (byteExtra - vectorOffset) % stride != 0)
        {
            return false;
        }

        var adjust = (byteExtra - vectorOffset) / stride;
        index = adjust switch
        {
            0 => unscaled,
            > 0 => new SemanticExpression.Binary(
                "+",
                unscaled,
                ConstantIndex(adjust, unscaled.Evidence),
                unscaled.Type,
                unscaled.Evidence),
            _ => new SemanticExpression.Binary(
                "-",
                unscaled,
                ConstantIndex(-adjust, unscaled.Evidence),
                unscaled.Type,
                unscaled.Evidence)
        };
        array = arrayExpression;
        return true;
    }

    private static bool TryScaledByteOffset(
        SemanticExpression expression,
        int stride,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression unscaled,
        out long byteExtra)
    {
        unscaled = expression;
        byteExtra = 0;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (TryPeelScale(current, stride, definitions, out unscaled))
        {
            return true;
        }

        if (current is SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            if (SemanticConstants.TryInt64(binary.Right, out byteExtra)
                && TryPeelScale(binary.Left, stride, definitions, out unscaled))
            {
                return true;
            }

            if (SemanticConstants.TryInt64(binary.Left, out byteExtra)
                && TryPeelScale(binary.Right, stride, definitions, out unscaled))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// <see cref="ManagedArrayType.TryElement"/> 对非基元元素一律落成托管引用，
    /// <c>Vector3[]</c> 的元素其实是值类型。ABI / 字段布局能量出不是指针宽的尺寸时，
    /// 改成 <see cref="TypeConstraint.ManagedValue"/>，后面才能按 HFA 整颗读写。
    /// </summary>
    public static TypeConstraint RefineValueElement(
        TypeConstraint element,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        int pointerSize = 8)
    {
        if (element is not TypeConstraint.ManagedReference { Type: { } key })
        {
            return element;
        }

        var value = new TypeConstraint.ManagedValue(key, element.Evidence);
        // metadata 直接知道是不是值类型时按它来：8 字节的单引用字段结构体
        // （`struct S { T[] items; }`）光看步长跟类元素分不开。
        switch (lookup?.IsValueType(key, context))
        {
            case true:
                return value;
            case false:
                return element;
        }

        return TryElementStride(value, lookup, context, out var stride, pointerSize)
            && stride > 0
            && stride != pointerSize
                ? value
                : element;
    }

    /// <summary>
    /// 值类型元素在偏移 0 的 8 字节读：元素第一个字段是引用时，机器码读的是那个引用
    /// （<c>arr[i].items</c>），不是把整颗值类型搬进寄存器。HFA 仍是整颗 <c>arr[i]</c>。
    /// </summary>
    public static SemanticExpression.Field? TryLeadingReferenceField(
        TypeKey? elementKey,
        SemanticExpression.ArrayElement slot,
        IInstanceFieldLookup lookup,
        TypeKey? context,
        EvidenceSet evidence,
        int pointerSize = 8)
    {
        ArgumentNullException.ThrowIfNull(slot);
        ArgumentNullException.ThrowIfNull(lookup);
        if (elementKey is not { } typed
            || slot.Type is not TypeConstraint.ManagedValue
            || InstanceOffsetFields.Resolve(typed, 0, slot, lookup, context, evidence) is not { } field
            || field.Type is not TypeConstraint.ManagedReference)
        {
            return null;
        }

        if (lookup.IsValueType(typed, context) == true)
        {
            return field;
        }

        return TryElementStride(slot.Type, lookup, context, out var stride, pointerSize) && stride > pointerSize
            ? field
            : null;
    }

    /// <summary>
    /// 数据指针寻址：<c>ToPointer(arr) + i * element_size</c> 已经过了
    /// <c>kIl2CppSizeOfArray</c>，立即数是元素内字段。缩放必须对得上元素宽，
    /// 避免把引用数组上偶然的 +4 收成字段。
    /// </summary>
    private static bool TryPromoteDataPointerOffset(
        long offset,
        long scaled,
        int stride,
        out long promoted,
        long vectorOffset = ManagedArrayType.VectorOffset,
        int pointerSize = 8)
    {
        promoted = offset;
        if (offset < 0)
        {
            return false;
        }

        var element = stride > 0
            ? stride
            : scaled > 1 ? (int)scaled : 0;
        if (element <= 0 || offset >= element)
        {
            return false;
        }

        if (scaled > 1
            && scaled != element
            && !IsPaddedStride(element, scaled, pointerSize)
            && !IsCursorElementStride(element, scaled, pointerSize))
        {
            return false;
        }

        if (scaled <= 1 && stride <= 0)
        {
            return false;
        }

        promoted = offset + vectorOffset;
        return true;
    }

    /// <summary>
    /// 数据指针停在元素头，负立即数跨回前面的元素：
    /// <c>ldr s, [p, #-12]</c> 且 p = <c>&amp;arr[i]</c>、元素宽 12，就是
    /// <c>arr[i - 1]</c>。余数落在元素内字段（#-8 是上一颗的 .y）。
    /// </summary>
    private static bool TryNegativeElementOffset(
        long offset,
        long scaled,
        int stride,
        ref SemanticExpression index,
        out long fieldOffset,
        int pointerSize = 8)
    {
        fieldOffset = 0;
        var element = stride > 0
            ? stride
            : scaled > 1 ? (int)scaled : 0;
        if (element <= 0 || offset >= 0)
        {
            return false;
        }

        if (scaled > 1
            && scaled != element
            && !IsPaddedStride(element, scaled, pointerSize)
            && !IsCursorElementStride(element, scaled, pointerSize))
        {
            return false;
        }

        var back = 0;
        var field = offset;
        while (field < 0)
        {
            field += element;
            back++;
            if (back > 8)
            {
                return false;
            }
        }

        if (field >= element)
        {
            return false;
        }

        if (back > 0)
        {
            var previous = ShiftIndex(index, -back);
            if (SemanticConstants.TryInt64(previous, out var constant) && constant < 0)
            {
                return false;
            }

            index = previous;
        }

        fieldOffset = field;
        return true;
    }

    /// <summary>
    /// 地址里的下标缩放（<c>i * 12</c>、<c>i &lt;&lt; 2</c>）。开放 <c>T[]</c> 的元素宽以它为准。
    /// </summary>
    public static bool TryAddressScale(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out long scale)
    {
        scale = 1;
        return TryArrayAndIndex(PeelConversions(address), definitions, out _, out _, out scale)
            && scale > 1;
    }

    /// <summary>共享泛型留下的 <c>T</c> / <c>T1</c>，没有程序集和命名空间。</summary>
    public static bool IsOpenTypeParameter(TypeConstraint element)
    {
        if (ElementKey(element) is not { } key
            || key.Namespace.Length > 0
            || key.IsConstructed
            || key.Name.Length == 0
            || key.Name[0] != 'T')
        {
            return false;
        }

        for (var index = 1; index < key.Name.Length; index++)
        {
            if (!char.IsDigit(key.Name[index]))
            {
                return false;
            }
        }

        return true;
    }

    public static bool TryElementStride(
        TypeConstraint element,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        out int stride,
        int pointerSize = 8)
    {
        stride = 0;
        switch (element)
        {
            case TypeConstraint.Integer { Width: var width } when width > 0:
                stride = Math.Max(1, (width + 7) / 8);
                return true;
            case TypeConstraint.Float { Width: 64 }:
                stride = 8;
                return true;
            case TypeConstraint.Float:
                stride = 4;
                return true;
            case TypeConstraint.ManagedReference:
            case TypeConstraint.NativePointer:
                stride = pointerSize == 4 ? 4 : 8;
                return true;
            case TypeConstraint.Enum { Underlying: { Width: var width } } when width > 0:
                stride = Math.Max(1, (width + 7) / 8);
                return true;
            case TypeConstraint.ManagedValue { Type: { } key }:
                if (lookup is IAbiLayoutClassifier abi)
                {
                    var layout = abi.Classify(element);
                    if (layout.Size > 0
                        && layout.Kind is not Aapcs64TypeKind.Pointer)
                    {
                        stride = layout.Size;
                        return true;
                    }
                }

                if (lookup?.UnboxedInstanceSize(key, context) is { } measuredSize
                    && measuredSize > 0)
                {
                    stride = measuredSize;
                    return true;
                }

                if (lookup is IValueTypePartLookup parts
                    && TryMeasureLayout(key, parts, context, out stride, pointerSize))
                {
                    return true;
                }

                return false;
            default:
                return false;
        }
    }

    private static bool TryMeasureLayout(
        TypeKey type,
        IValueTypePartLookup parts,
        TypeKey? context,
        out int stride,
        int pointerSize = 8)
    {
        stride = 0;
        var lookup = parts as IInstanceFieldLookup;
        for (var index = 0; index < 16; index++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(type, index, context) is not { } field)
            {
                break;
            }

            if (!TryElementStride(field.Type, lookup, context, out var size, pointerSize))
            {
                return false;
            }

            stride += size;
        }

        return stride > 0;
    }

    private static bool TryArrayAndIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out SemanticExpression index,
        out long scale,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        array = null!;
        index = null!;
        scale = 1;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when TryCommutedScaledArray(
                    binary.Left,
                    binary.Right,
                    definitions,
                    out array,
                    out index,
                    out scale,
                    vectorOffset):
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when IsArrayTyped(binary.Left, definitions, vectorOffset)
                    && TryShiftedIndex(binary.Right, definitions, out index, out scale):
                array = binary.Left;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when IsArrayTyped(binary.Left, definitions, vectorOffset)
                    && TryUnscaledIndex(binary.Right, definitions, out index, out scale):
                array = binary.Left;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when IsArrayTyped(binary.Right, definitions, vectorOffset)
                    && TryUnscaledIndex(binary.Left, definitions, out index, out scale):
                array = binary.Right;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when IsArrayTyped(binary.Left, definitions, vectorOffset):
                array = binary.Left;
                index = binary.Right;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when IsArrayTyped(binary.Right, definitions, vectorOffset):
                array = binary.Right;
                index = binary.Left;
                return true;
            // 外提偏移数组基址：`shifted = arr + extraBytes` 后在循环里做 `shifted + cursor` / `shifted + i * S`。
            // `shifted` 本身类型为 i64:Unknown，仅在两侧都不是直接数组时再识别它，供 TrySlot 的 PeelShiftedArrayRoot 剥回原数组。
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when IsShiftedArrayBase(binary.Left, definitions, vectorOffset)
                    && !IsShiftedArrayBase(binary.Right, definitions, vectorOffset):
                array = binary.Left;
                if (!TryShiftedIndex(binary.Right, definitions, out index, out scale)
                    && !TryUnscaledIndex(binary.Right, definitions, out index, out scale))
                {
                    index = binary.Right;
                    scale = 1;
                }

                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when IsShiftedArrayBase(binary.Right, definitions, vectorOffset)
                    && !IsShiftedArrayBase(binary.Left, definitions, vectorOffset):
                array = binary.Right;
                if (!TryShiftedIndex(binary.Left, definitions, out index, out scale)
                    && !TryUnscaledIndex(binary.Left, definitions, out index, out scale))
                {
                    index = binary.Left;
                    scale = 1;
                }

                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when TryCommutedScaledArray(
                add.Arguments[0],
                add.Arguments[1],
                definitions,
                out array,
                out index,
                out scale,
                vectorOffset):
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when IsArrayTyped(add.Arguments[0], definitions, vectorOffset)
                && TryShiftedIndex(add.Arguments[1], definitions, out index, out scale):
                array = add.Arguments[0];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when IsArrayTyped(add.Arguments[0], definitions, vectorOffset)
                && TryUnscaledIndex(add.Arguments[1], definitions, out index, out scale):
                array = add.Arguments[0];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when IsArrayTyped(add.Arguments[1], definitions, vectorOffset)
                && TryUnscaledIndex(add.Arguments[0], definitions, out index, out scale):
                array = add.Arguments[1];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when IsArrayTyped(add.Arguments[0], definitions, vectorOffset):
                array = add.Arguments[0];
                index = add.Arguments[1];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when IsArrayTyped(add.Arguments[1], definitions, vectorOffset):
                array = add.Arguments[1];
                index = add.Arguments[0];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when IsShiftedArrayBase(add.Arguments[0], definitions, vectorOffset)
                && !IsShiftedArrayBase(add.Arguments[1], definitions, vectorOffset):
                array = add.Arguments[0];
                if (!TryShiftedIndex(add.Arguments[1], definitions, out index, out scale)
                    && !TryUnscaledIndex(add.Arguments[1], definitions, out index, out scale))
                {
                    index = add.Arguments[1];
                    scale = 1;
                }

                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when IsShiftedArrayBase(add.Arguments[1], definitions, vectorOffset)
                && !IsShiftedArrayBase(add.Arguments[0], definitions, vectorOffset):
                array = add.Arguments[1];
                if (!TryShiftedIndex(add.Arguments[0], definitions, out index, out scale)
                    && !TryUnscaledIndex(add.Arguments[0], definitions, out index, out scale))
                {
                    index = add.Arguments[0];
                    scale = 1;
                }

                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.smaddl" or "arm64.umaddl" or "arm64.madd",
                Arguments.Length: 3
            } madd when IsArrayTyped(madd.Arguments[2], definitions):
                array = madd.Arguments[2];
                return TryScaledIndex(madd.Arguments[0], madd.Arguments[1], out index, out scale);
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.smaddl" or "arm64.umaddl" or "arm64.madd",
                Arguments.Length: 3
            } madd when IsArrayTyped(madd.Arguments[0], definitions):
                // 少见：乘加的累加项不在最后。仍要求另一侧能拆出下标×元素宽。
                array = madd.Arguments[0];
                return TryScaledIndex(madd.Arguments[1], madd.Arguments[2], out index, out scale);
            default:
                return false;
        }
    }

    private static bool TryScaledIndex(
        SemanticExpression left,
        SemanticExpression right,
        out SemanticExpression index,
        out long scale)
    {
        index = left;
        scale = 1;
        if (SemanticConstants.TryInt64(right, out scale) && scale > 1)
        {
            index = left;
            return true;
        }

        if (SemanticConstants.TryInt64(left, out scale) && scale > 1)
        {
            index = right;
            return true;
        }

        scale = 1;
        return false;
    }

    /// <summary>
    /// 游标归一化会留下 <c>arr + i * element_size</c>。下标已经乘过元素宽，
    /// 不能再当逻辑下标。
    /// </summary>
    private static bool TryUnscaledIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression index,
        out long scale)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Binary { Operator: "*" or "mul" } binary
            && TryScaledIndex(binary.Left, binary.Right, out index, out scale))
        {
            return true;
        }

        index = expression;
        scale = 1;
        return false;
    }

    private static bool TryPeelScale(
        SemanticExpression index,
        int stride,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression unscaled)
    {
        unscaled = index;
        var current = SemanticDefinitions.Deref(index, definitions);
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "*" or "mul" } binary
                when MatchesScale(binary.Right, stride):
                unscaled = binary.Left;
                return true;
            case SemanticExpression.Binary { Operator: "*" or "mul" } binary
                when MatchesScale(binary.Left, stride):
                unscaled = binary.Right;
                return true;
            case SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
                when SemanticConstants.TryInt64(shift.Right, out var bits)
                    && bits is >= 0 and <= 4
                    && 1 << (int)bits == stride:
                unscaled = shift.Left;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.ubfiz",
                Arguments.Length: >= 3
            } ubfiz
                when SemanticConstants.TryInt64(ubfiz.Arguments[1], out var lsb)
                    && lsb is >= 0 and <= 4
                    && 1L << (int)lsb == stride:
                unscaled = ubfiz.Arguments[0];
                return true;
            // (x << 32) >> (32 − s)，元素宽 2^s：先把 x 的低 32 位推到高位、再算术右移回来少移 s 位，
            // 就是低 32 位符号扩展再乘元素宽（sxtw + lsl 的另一种写法）。下标是 x 的低 32 位（int）。
            // 高位上还可以先做加减（`(x << 32) + (-1 << 32)` 是 `(x - 1) << 32`），见 TryHighWord。
            case SemanticExpression.Binary { Operator: ">>", Left: var raisedValue, Right: var back }
                when SemanticConstants.TryInt64(back, out var backBits)
                    && StrideLog2(stride) is { } narrowBits
                    && backBits == 32 - narrowBits
                    && TryHighWord(raisedValue, definitions, 0, out var lowWord):
                unscaled = new SemanticExpression.Unary(
                    "truncate",
                    lowWord,
                    new TypeConstraint.Integer(32, Signedness.Signed, lowWord.Evidence),
                    lowWord.Evidence);
                return true;
            // x << k、元素宽 2^s、k > s：x·2^k = (x << (k-s))·元素宽。二维数组按 GetLength(1) 算行时
            // 行号和元素宽常并成一次移位（len1 << 5 = 第 2 行 × 16 字节）。
            case SemanticExpression.Binary { Operator: "<<" or "lsl" } wide
                when SemanticConstants.TryInt64(wide.Right, out var wideBits)
                    && StrideLog2(stride) is { } strideBits
                    && wideBits > strideBits && wideBits <= 16:
                unscaled = new SemanticExpression.Binary(
                    "<<",
                    wide.Left,
                    ConstantIndex(wideBits - strideBits, wide.Evidence),
                    wide.Type,
                    wide.Evidence);
                return true;
            // (x << k) | c，c 小于 x << k 低位全零的那一段：| 就是 +。整除元素宽时两部分各自去掉缩放。
            // 常量可以在左边（`8 | x`）；高位那一半常先存进局部、而且是两次移位（`num5 = (long)(len1 << 2) << 3`：
            // 第 4 行 × 8 字节，低 5 位为零；`arr + (16 | num5)` 是 [4, 2]）：照定义看穿，扩展 / 截断不动低位。
            case SemanticExpression.Binary { Operator: "|" or "or" } merged
                when OrConstant(merged, out var low) is { } highSide
                    && PeelWidthConversions(highSide, definitions)
                        is SemanticExpression.Binary { Operator: "<<" or "lsl" } high
                    && SemanticConstants.TryInt64(high.Right, out var highBits)
                    && StrideLog2(stride) is { } lowStrideBits
                    && highBits >= lowStrideBits && highBits <= 16
                    && low >= 0 && low < 1L << KnownTrailingZeros(high, definitions, 0)
                    && low % stride == 0:
                unscaled = new SemanticExpression.Binary(
                    "|",
                    highBits == lowStrideBits
                        ? high.Left
                        : new SemanticExpression.Binary(
                            "<<",
                            high.Left,
                            ConstantIndex(highBits - lowStrideBits, high.Evidence),
                            high.Type,
                            high.Evidence),
                    ConstantIndex(low / stride, merged.Evidence),
                    merged.Type,
                    merged.Evidence);
                return true;
            // sbfiz：(i << 32) >> s 是把 int 下标符号扩展后乘 2^(32-s)，C# 的 (long)(int)i * sizeof(T)。
            case SemanticExpression.Binary
            {
                Operator: ">>",
                Left: SemanticExpression.Binary { Operator: "<<" or "lsl" } widened
            } narrowed
                when SemanticConstants.TryInt64(widened.Right, out var up) && up == 32
                    && SemanticConstants.TryInt64(narrowed.Right, out var down) && down is >= 28 and <= 32
                    && 1L << (int)(32 - down) == stride:
                unscaled = widened.Left;
                return true;
            default:
                // ARM64 移位加减强度削弱（如 `((x << 1) + x) << 2` = `x * 12`，`((x << 2) + x) << 2` = `x * 20` 等）：
                // 代数求线性系数 k，满足 expr == k * var 且 k == stride 时直接剥出逻辑下标 var。
                if (stride > 1
                    && TryLinearScale(current, definitions, 0, out var scaledVar, out var linearFactor)
                    && linearFactor == stride)
                {
                    unscaled = scaledVar;
                    return true;
                }

                return false;
        }
    }

    internal static bool TryLinearScale(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth,
        out SemanticExpression variable,
        out long factor)
    {
        variable = null!;
        factor = 0;
        if (depth > 5)
        {
            return false;
        }

        var unexpanded = StripWidthConversionsNoDeref(expression);
        var current = PeelWidthConversions(expression, definitions);
        switch (current)
        {
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.sbfiz" or "arm64.ubfiz",
                    Arguments: [var bfSrc, var bfLsb, var bfWidth]
                }
                when SemanticConstants.TryInt64(bfLsb, out var lsb) && lsb is >= 0 and <= 12
                    && SemanticConstants.TryInt64(bfWidth, out var width) && width >= 32:
                if (TryLinearScale(bfSrc, definitions, depth + 1, out variable, out var bfInner))
                {
                    factor = checked(bfInner << (int)lsb);
                    return factor > 0 && factor <= 4096;
                }

                return false;
            case SemanticExpression.Binary
                {
                    Operator: ">>" or ">>u",
                    Left: SemanticExpression.Binary { Operator: "<<" or "lsl", Left: var sbfSrc, Right: var sbfUp },
                    Right: var sbfDown
                }
                when SemanticConstants.TryInt64(sbfUp, out var up) && up == 32
                    && SemanticConstants.TryInt64(sbfDown, out var down) && down is >= 20 and <= 32:
                if (TryLinearScale(sbfSrc, definitions, depth + 1, out variable, out var sbfInner))
                {
                    factor = checked(sbfInner << (int)(32 - down));
                    return factor > 0 && factor <= 4096;
                }

                return false;
            case SemanticExpression.Binary { Operator: "<<" or "lsl", Left: var left, Right: var right }
                when SemanticConstants.TryInt64(right, out var shift) && shift is >= 0 and <= 12:
                if (TryLinearScale(left, definitions, depth + 1, out variable, out var shiftedInner))
                {
                    factor = checked(shiftedInner << (int)shift);
                    return factor > 0 && factor <= 4096;
                }

                return false;
            case SemanticExpression.Binary { Operator: "*" or "mul", Left: var left, Right: var right }:
                if (SemanticConstants.TryInt64(right, out var rightMul) && rightMul is > 0 and <= 4096
                    && TryLinearScale(left, definitions, depth + 1, out variable, out var leftInner))
                {
                    factor = checked(leftInner * rightMul);
                    return factor > 0 && factor <= 4096;
                }

                if (SemanticConstants.TryInt64(left, out var leftMul) && leftMul is > 0 and <= 4096
                    && TryLinearScale(right, definitions, depth + 1, out variable, out var rightInner))
                {
                    factor = checked(rightInner * leftMul);
                    return factor > 0 && factor <= 4096;
                }

                return false;
            case SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub", Left: var left, Right: var right } bin:
                if (TryLinearScale(left, definitions, depth + 1, out var lv, out var lf)
                    && TryLinearScale(right, definitions, depth + 1, out var rv, out var rf)
                    && (SemanticDefinitions.StructurallyEqual(lv, rv)
                        || SemanticDefinitions.StructurallyEqual(
                            PeelWidthConversions(lv, definitions),
                            PeelWidthConversions(rv, definitions))))
                {
                    factor = bin.Operator is "+" or "add" ? lf + rf : lf - rf;
                    if (factor > 0 && factor <= 4096)
                    {
                        variable = lv is SemanticExpression.Local or SemanticExpression.Parameter ? lv : rv;
                        return true;
                    }
                }

                return false;
            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.add" or "ptr.add" or "arm64.sub" or "ptr.subtract",
                    Arguments: [var addLeft, var addRight]
                } addIntrinsic:
                if (TryLinearScale(addLeft, definitions, depth + 1, out var alv, out var alf)
                    && TryLinearScale(addRight, definitions, depth + 1, out var arv, out var arf)
                    && (SemanticDefinitions.StructurallyEqual(alv, arv)
                        || SemanticDefinitions.StructurallyEqual(
                            PeelWidthConversions(alv, definitions),
                            PeelWidthConversions(arv, definitions))))
                {
                    factor = addIntrinsic.Name is "arm64.add" or "ptr.add" ? alf + arf : alf - arf;
                    if (factor > 0 && factor <= 4096)
                    {
                        variable = alv is SemanticExpression.Local or SemanticExpression.Parameter ? alv : arv;
                        return true;
                    }
                }

                return false;
            default:
                if (unexpanded is SemanticExpression.Constant or SemanticExpression.Unknown)
                {
                    return false;
                }

                // 任意非线性基表达式（如 `halfLength = length / 2`）：保留未展开的局部名，线性系数记为 1，
                // 供外层移位/加减组合（`((halfLength << 1) + halfLength) << 2` = `12 * halfLength`）代数化简。
                variable = unexpanded;
                factor = 1;
                return true;
        }
    }

    private static SemanticExpression StripWidthConversionsNoDeref(SemanticExpression expression)
    {
        var current = expression;
        for (var depth = 0; depth < 6
            && current is SemanticExpression.Unary
            {
                Operator: "cast" or "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert"
            } conversion; depth++)
        {
            current = conversion.Operand;
        }

        return current;
    }

    /// <summary>
    /// 低位已知为零的位数（不超过 62）：移位加上被移量自己的；扩展 / 截断不动低位，局部照定义看。
    /// 别的一元运算不认（取反 ~ 会把低位的零翻成一）。
    /// </summary>
    private static int KnownTrailingZeros(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 8)
        {
            return 0;
        }

        var current = PeelWidthConversions(expression, definitions);
        var zeros = current switch
        {
            SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
                when SemanticConstants.TryInt64(shift.Right, out var bits) && bits is >= 0 and < 63 =>
                (int)bits + KnownTrailingZeros(shift.Left, definitions, depth + 1),
            _ => 0
        };
        return Math.Min(zeros, 62);
    }

    /// <summary>照定义看穿局部，剥掉只改宽度 / 类型的转换（扩展、截断、cast）；别的一元运算（求负、取反）留着。</summary>
    private static SemanticExpression PeelWidthConversions(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        for (var depth = 0; depth < 6
            && current is SemanticExpression.Unary
            {
                Operator: "cast" or "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert"
            } conversion; depth++)
        {
            current = SemanticDefinitions.Deref(conversion.Operand, definitions);
        }

        return current;
    }

    /// <summary>按位或的一侧是常量时的另一侧（或可交换，常量在哪边都行）。</summary>
    private static SemanticExpression? OrConstant(SemanticExpression.Binary or, out long constant) =>
        SemanticConstants.TryInt64(or.Right, out constant)
            ? or.Left
            : SemanticConstants.TryInt64(or.Left, out constant)
                ? or.Right
                : null;

    private static int? StrideLog2(int stride) =>
        stride > 0 && (stride & (stride - 1)) == 0 ? System.Numerics.BitOperations.Log2((uint)stride) : null;

    /// <summary>
    /// 低 32 位全零的「高位字」：<c>x &lt;&lt; 32</c>、低 32 位为零的常量（<c>0xFFFFFFFF00000000</c> 即 <c>-1 &lt;&lt; 32</c>），以及它们的和差。
    /// 给出那个 32 位的量 L（高位字 = L &lt;&lt; 32，按 2^64 取模）。clang 把 int 下标的加减挪到高 32 位上做，再一次算术右移回来顺带乘元素宽：
    /// LocalizationDataSO.GetCorrectedString 的 <c>array[array.Length - 1] = ' '</c> 是 <c>((len &lt;&lt; 32) + (-1 &lt;&lt; 32)) &gt;&gt; 31</c>
    /// （char 数组的 <c>(len - 1) * 2</c>）；以前认不出，这个字节位移被原样当成了下标。
    /// </summary>
    private static bool TryHighWord(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth,
        out SemanticExpression low)
    {
        low = expression;
        if (depth > 4)
        {
            return false;
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
                when SemanticConstants.TryInt64(shift.Right, out var bits) && bits == 32:
                low = shift.Left;
                return true;
            case SemanticExpression.Constant when SemanticConstants.TryInt64(current, out var value) && (value & 0xFFFF_FFFFL) == 0:
                low = new SemanticExpression.Constant(value >> 32, new TypeConstraint.Integer(32, Signedness.Signed, current.Evidence), current.Evidence);
                return true;
            case SemanticExpression.Binary { Operator: "+" or "-" } sum
                when TryHighWord(sum.Left, definitions, depth + 1, out var left)
                    && TryHighWord(sum.Right, definitions, depth + 1, out var right):
                var type = new TypeConstraint.Integer(32, Signedness.Signed, sum.Evidence);
                // 常量放到右边，负常量的加写成减：`(-1 << 32) + (x << 32)` → `x - 1`。
                if (sum.Operator == "+" && SemanticConstants.TryInt64(left, out _) && !SemanticConstants.TryInt64(right, out _))
                {
                    (left, right) = (right, left);
                }

                low = sum.Operator == "+" && SemanticConstants.TryInt64(right, out var addend) && addend < 0
                    ? new SemanticExpression.Binary("-", left, new SemanticExpression.Constant(-addend, type, right.Evidence), type, sum.Evidence)
                    : new SemanticExpression.Binary(sum.Operator, left, right, type, sum.Evidence);
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 下标表达式本身带着可见的缩放（<c>&lt;&lt; k</c>、<c>* c</c>、sbfiz 的移位对、<c>ubfiz/sbfiz</c>）。
    /// 这种表达式是字节位移，不是逻辑下标；缩放没能按元素宽剥掉时绝不能直接当下标用，
    /// 否则会发出 <c>arr[2 * i]</c> 这种静默错误。
    /// </summary>
    private static bool IsVisiblyScaled(
        SemanticExpression index,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(SemanticDefinitions.Deref(index, definitions));
        return current switch
        {
            SemanticExpression.Binary { Operator: "<<" or "lsl" } shift =>
                SemanticConstants.TryInt64(shift.Right, out var bits) && bits > 0,
            SemanticExpression.Binary { Operator: ">>", Left: SemanticExpression.Binary { Operator: "<<" or "lsl" } } => true,
            SemanticExpression.Binary { Operator: ">>", Right: var back, Left: var raised } =>
                SemanticConstants.TryInt64(back, out var backBits) && backBits is > 0 and < 32 && TryHighWord(raised, definitions, 0, out _),
            SemanticExpression.Binary { Operator: "*" or "mul" } product =>
                SemanticConstants.TryInt64(product.Right, out var right) && right > 1
                || SemanticConstants.TryInt64(product.Left, out var left) && left > 1,
            SemanticExpression.RuntimeIntrinsic { Name: "arm64.ubfiz" or "arm64.sbfiz" } => true,
            _ => false
        };
    }

    private static bool MatchesScale(SemanticExpression expression, int stride) =>
        SemanticConstants.TryInt64(expression, out var value)
        && value > 1
        && (value == stride
            || IsPaddedStride(stride, value)
            || IsCursorElementStride(stride, value));

    /// <summary>
    /// <c>add w, i, arr, lsl #k</c> 会留下 <c>i + (arr &lt;&lt; k)</c>。那不是把数组
    /// 当逻辑下标，而是 <c>arr + (i &lt;&lt; k)</c> 的交换编码。
    /// </summary>
    private static bool TryCommutedScaledArray(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out SemanticExpression index,
        out long scale,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        array = null!;
        index = null!;
        scale = 1;
        if (TryArrayShift(left, definitions, out array, out var bits, vectorOffset)
            && !IsArrayTyped(right, definitions, vectorOffset))
        {
            index = right;
            scale = 1L << bits;
            return scale > 1;
        }

        if (TryArrayShift(right, definitions, out array, out bits, vectorOffset)
            && !IsArrayTyped(left, definitions, vectorOffset))
        {
            index = left;
            scale = 1L << bits;
            return scale > 1;
        }

        return false;
    }

    private static bool TryArrayShift(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out int bits,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        array = null!;
        bits = 0;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
            || !SemanticConstants.TryInt64(shift.Right, out var amount)
            || amount is < 1 or > 4
            || !IsArrayTyped(shift.Left, definitions, vectorOffset))
        {
            return false;
        }

        array = shift.Left;
        bits = (int)amount;
        return true;
    }

    /// <summary>
    /// <c>load.unknown(arr, cursor)</c> / <c>store.unknown(v, arr, cursor)</c>
    /// 的第二实参是字节游标，不是常量位移。合成 <c>arr + cursor</c> 再走
    /// <see cref="TrySlot"/>。
    /// </summary>
    public static SemanticExpression AddOffset(
        SemanticExpression address,
        SemanticExpression offset) =>
        new SemanticExpression.Binary(
            "+",
            address,
            offset,
            address.Type,
            address.Evidence);

    public static bool IsCollectedCursor(
        SemanticExpression expression,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors) =>
        expression is SemanticExpression.Local local
        && cursors is not null
        && cursors.ContainsKey(local.Id);

    private static bool IsShiftedArrayBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        var defined = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        return TrySplitAdd(defined, out var left, out var right)
            && (IsArrayTyped(left, definitions, vectorOffset) ^ IsArrayTyped(right, definitions, vectorOffset));
    }

    public static bool IsArrayTyped(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        var peeled = PeelConversions(expression);
        // `ptr.add(32, arr)`（数据指针提到循环外，头 32 字节在常数侧：LTBezierPath.setPoints 的 `(pts + 32) + (i + 2) * 12`）
        // 是数组上的包装，不是缩放过的下标式；下面剥根时照样剥得掉。
        if (IsScaledForm(peeled) && !TryPeelDataPointer(peeled, definitions, out _, out _, vectorOffset)
            || RuntimeStructureQueries.IsTypeInfoOperand(peeled, definitions)
            || RuntimeStructureQueries.IsMethodInfoOperand(peeled, definitions))
        {
            return false;
        }

        // 只认一维：多维数组（T[,]）的元素要先过 bounds 算线性下标，
        // 走这里的 `vector + i * stride` 会读到错误的槽。
        // ToPointer(arr)+32 已经停在元素区，根仍是那颗 T[]。
        var current = PeelArrayRoot(expression, definitions, vectorOffset);
        var defined = SemanticDefinitions.Deref(current, definitions);
        return !IsScaledForm(current)
            && !RuntimeStructureQueries.IsTypeInfoOperand(current, definitions)
            && !RuntimeStructureQueries.IsMethodInfoOperand(current, definitions)
            && (ManagedArrayType.IsSingleDimensional(current.Type)
                || ManagedArrayType.IsSingleDimensional(defined.Type));
    }

    /// <summary>
    /// 从数据指针走回托管数组：<c>ToPointer(arr)</c>、<c>arr + 32</c>、
    /// 两者叠在一起（<c>ToPointer(arr) + kIl2CppSizeOfArray</c>）。
    /// 只剥数组头，不剥元素内位移。
    /// </summary>
    private static SemanticExpression PeelArrayRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long vectorOffset = ManagedArrayType.VectorOffset) =>
        PeelArrayRoot(expression, definitions, out _, vectorOffset);

    /// <param name="header">剥掉的包装里有没有 <c>+ kIl2CppSizeOfArray</c>（数据指针）；只有 <c>ToPointer</c> 时没有。</param>
    private static SemanticExpression PeelArrayRoot(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out bool header,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        var typed = PeelConversions(expression);
        if (TryPeelDataPointer(typed, definitions, out var root, out header, vectorOffset))
        {
            return root;
        }

        if (TryPeelDataPointer(
                SemanticDefinitions.Deref(typed, definitions),
                definitions,
                out root,
                out header,
                vectorOffset))
        {
            return root;
        }

        header = false;
        return typed;
    }

    /// <summary>
    /// 只剥 <c>ToPointer</c> / <c>arr + 32</c> 这类数据指针包装。
    /// 普通抄写（<c>x = items</c> / <c>x = new T[]</c>）不是包装，保持原表达式。
    /// </summary>
    private static bool TryPeelDataPointer(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression root,
        out bool header,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        root = expression;
        header = false;
        var current = PeelConversions(expression);
        var sawWrapper = false;
        for (var depth = 0; depth < 6; depth++)
        {
            if (TryPeelManagedPointer(current, out var inner))
            {
                current = PeelConversions(inner);
                sawWrapper = true;
                continue;
            }

            if (TryPeelConstantOffset(current, out var basis, out var displacement)
                && displacement == vectorOffset)
            {
                current = PeelConversions(basis);
                sawWrapper = true;
                header = true;
                continue;
            }

            // 单定义局部可能是 `fixed` 指针表达式（如 `p = (arr == null || arr.Length == 0) ? null : arr + 32`）的中间别名。
            if (current is SemanticExpression.Local aliasLocal
                && definitions.TryGetValue(aliasLocal.Id, out var aliasDef)
                && !ReferenceEquals(aliasDef, current)
                && (aliasDef is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" }
                    || TryPeelManagedPointer(PeelConversions(aliasDef), out _)
                    || (TryPeelConstantOffset(PeelConversions(aliasDef), out _, out var aliasDisp) && aliasDisp == vectorOffset)))
            {
                current = PeelConversions(aliasDef);
                continue;
            }

            // Roslyn `fixed (T* p = arr)` 固定表达式：`(arr == null || arr.Length == 0) ? null : (arr + 32)`。
            // 指针已经越过 32 字节 Il2CppArray 头，必须识别为带头数据指针（header = true），
            // 否则下游按托管数组对待时会对下标误减 32（如 BinaryDataReader 的 `array[bufferIndex - 32]` 静默错码）。
            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [_, var whenTrue, var whenFalse]
                })
            {
                var trueNull = whenTrue is SemanticExpression.Constant tc && (tc.Value is null || (SemanticConstants.TryInt64(tc, out var tv) && tv == 0));
                var falseNull = whenFalse is SemanticExpression.Constant fc && (fc.Value is null || (SemanticConstants.TryInt64(fc, out var fv) && fv == 0));
                if (trueNull != falseNull)
                {
                    var liveArm = SemanticDefinitions.Deref(trueNull ? whenFalse : whenTrue, definitions);
                    if (TryPeelDataPointer(liveArm, definitions, out var selectedRoot, out var selectedHeader, vectorOffset)
                        && selectedHeader)
                    {
                        current = PeelConversions(selectedRoot);
                        sawWrapper = true;
                        header = true;
                        continue;
                    }
                }
            }

            break;
        }

        if (!sawWrapper)
        {
            return false;
        }

        // Deref 只用来看穿抄写（`x = arr`）。数组局部的定义是调用 / new 这类表达式时根停在局部本身：
        // 拿定义当数组会在每个使用点重算一遍（循环里的 `ComputeHash(bytes)[i]`）。
        var defined = PeelConversions(SemanticDefinitions.Deref(current, definitions));
        root = defined is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
            ? defined
            : PeelConversions(current);
        return !IsScaledForm(defined);
    }

    /// <summary>
    /// <c>List&lt;T&gt;._items</c> / <c>Stack&lt;T&gt;._array</c> 就是 T[]。字段类型
    /// 还停在 Unknown 时，靠接收者已经是构造后的集合来认。
    /// </summary>
    public static bool IsCollectionItemsArray(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
               && seen.Add(local.Id)
               && definitions.TryGetValue(local.Id, out var next)
               && !ReferenceEquals(next, current))
        {
            current = SemanticDefinitions.Deref(next, definitions);
        }

        return current is SemanticExpression.Field { Key.Name: "_items" or "_array" };
    }

    public static bool TryCollectionItemsElement(
        SemanticExpression array,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        out TypeConstraint elementType,
        int pointerSize = 8)
    {
        elementType = new TypeConstraint.Unknown(array.Evidence);
        var current = SemanticDefinitions.Deref(array, definitions);
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
               && seen.Add(local.Id)
               && definitions.TryGetValue(local.Id, out var next)
               && !ReferenceEquals(next, current))
        {
            current = SemanticDefinitions.Deref(next, definitions);
        }

        if (current is not SemanticExpression.Field { Key.Name: "_items" or "_array" } field
            || field.Receiver is null
            || ElementKey(field.Receiver.Type) is not { } owner
            || WellKnownBclMembers.ItemsElement(owner) is not { } element)
        {
            return false;
        }

        var value = new TypeConstraint.ManagedValue(element, array.Evidence);
        var reference = new TypeConstraint.ManagedReference(element, array.Evidence);
        elementType = lookup?.IsValueType(element, context ?? element) switch
        {
            true => value,
            false => reference,
            _ => TryElementStride(value, lookup, context, out var stride, pointerSize) && stride > 0 && stride != pointerSize
                ? value
                : reference
        };
        return true;
    }

    private static bool TryShiftedIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression index,
        out long scale)
    {
        index = expression;
        scale = 1;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
            || !SemanticConstants.TryInt64(shift.Right, out var bits)
            || bits is < 0 or > 6)
        {
            return false;
        }

        index = shift.Left;
        scale = 1L << (int)bits;
        return scale > 1;
    }

    private static bool IsRectangularArrayTyped(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (IsScaledForm(expression))
        {
            return false;
        }

        if (ManagedArrayType.RankOf(expression.Type) >= 2)
        {
            return true;
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        return !IsScaledForm(current) && ManagedArrayType.RankOf(current.Type) >= 2;
    }

    private static bool TryRectangularArrayAndScaled(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out SemanticExpression scaled)
    {
        array = null!;
        scaled = null!;
        var current = SemanticDefinitions.Deref(expression, definitions);
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when IsRectangularArrayTyped(binary.Left, definitions):
                array = binary.Left;
                scaled = binary.Right;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when IsRectangularArrayTyped(binary.Right, definitions):
                array = binary.Right;
                scaled = binary.Left;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when IsRectangularArrayTyped(add.Arguments[0], definitions):
                array = add.Arguments[0];
                scaled = add.Arguments[1];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add when IsRectangularArrayTyped(add.Arguments[1], definitions):
                array = add.Arguments[1];
                scaled = add.Arguments[0];
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// <c>j + bounds[1].length * i</c> / <c>bounds[1].length * i + j</c>。
    /// C# 的 <c>T[i, j]</c> 按行主序展开，第二维长度在
    /// <c>Il2CppArrayBounds[1].length</c>（<see cref="ManagedArrayType.BoundsStride"/>）。
    /// </summary>
    private static bool TryRectangularLinearIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out SemanticExpression row,
        out SemanticExpression column,
        ManagedArrayType.ManagedArrayLayout? arrayLayout = null)
    {
        array = null!;
        row = null!;
        column = null!;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        // `len1 * 2 + 1` 被 clang 编成 `bfi(1, len1, #1, #63)`：把 len1 插进 1 的高位，就是 `(len1 << 1) | 1`。
        // 低位常量小于 1 << lsb 时按位或等于相加，行号 1 << lsb、列号就是那个常量。
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.bfi",
                Arguments.Length: >= 3
            } insert
            && SemanticConstants.TryInt64(insert.Arguments[0], out var low)
            && SemanticConstants.TryInt64(insert.Arguments[2], out var lsb)
            && lsb is > 0 and <= 8
            && low >= 0
            && low < 1L << (int)lsb
            && TrySecondDimensionLength(insert.Arguments[1], definitions, out array, arrayLayout))
        {
            row = ConstantIndex(1L << (int)lsb, current.Evidence);
            column = ConstantIndex(low, current.Evidence);
            return true;
        }

        if (current is SemanticExpression.Binary { Operator: "|" or "or" } orred)
        {
            if (TryBoundsLengthShift(orred.Left, definitions, out array, out row, out var bits, arrayLayout)
                && SemanticConstants.TryInt64(orred.Right, out var orLow)
                && orLow >= 0
                && orLow < 1L << bits)
            {
                column = ConstantIndex(orLow, current.Evidence);
                return true;
            }

            if (TryBoundsLengthShift(orred.Right, definitions, out array, out row, out bits, arrayLayout)
                && SemanticConstants.TryInt64(orred.Left, out orLow)
                && orLow >= 0
                && orLow < 1L << bits)
            {
                column = ConstantIndex(orLow, current.Evidence);
                return true;
            }
        }

        // `add x, x, w, sxtw` 降成两参 arm64.add（扩展已显式写在实参里），就是整数加法。
        if (current is SemanticExpression.RuntimeIntrinsic { Name: "arm64.add", Arguments.Length: 2 } intrinsicAdd)
        {
            current = new SemanticExpression.Binary(
                "+",
                intrinsicAdd.Arguments[0],
                intrinsicAdd.Arguments[1],
                intrinsicAdd.Type,
                intrinsicAdd.Evidence);
        }

        if (current is not SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            return false;
        }

        if (TryBoundsLengthProduct(binary.Left, definitions, out array, out row, arrayLayout)
            || TryBoundsLengthShift(binary.Left, definitions, out array, out row, out _, arrayLayout))
        {
            column = PeelConversions(binary.Right);
            return true;
        }

        if (TryBoundsLengthProduct(binary.Right, definitions, out array, out row, arrayLayout)
            || TryBoundsLengthShift(binary.Right, definitions, out array, out row, out _, arrayLayout))
        {
            column = PeelConversions(binary.Left);
            return true;
        }

        return false;
    }

    /// <summary><c>len1 &lt;&lt; k</c>：第 <c>1 &lt;&lt; k</c> 行。</summary>
    private static bool TryBoundsLengthShift(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out SemanticExpression row,
        out int bits,
        ManagedArrayType.ManagedArrayLayout? arrayLayout = null)
    {
        array = null!;
        row = null!;
        bits = 0;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is not SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
            || !SemanticConstants.TryInt64(shift.Right, out var amount)
            || amount is < 1 or > 8
            || !TrySecondDimensionLength(shift.Left, definitions, out array, arrayLayout))
        {
            return false;
        }

        bits = (int)amount;
        row = ConstantIndex(1L << bits, current.Evidence);
        return true;
    }

    private static bool TryBoundsLengthProduct(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out SemanticExpression row,
        ManagedArrayType.ManagedArrayLayout? arrayLayout = null)
    {
        array = null!;
        row = null!;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is not SemanticExpression.Binary { Operator: "*" or "mul" } product)
        {
            return false;
        }

        if (TrySecondDimensionLength(product.Left, definitions, out array, arrayLayout))
        {
            row = PeelConversions(product.Right);
            return true;
        }

        if (TrySecondDimensionLength(product.Right, definitions, out array, arrayLayout))
        {
            row = PeelConversions(product.Left);
            return true;
        }

        return false;
    }

    /// <summary>三维数组 <see cref="SemanticExpression.ArrayElement.Second"/> 位上的后两个下标（<c>arr[x, y, z]</c> 的 y、z）。</summary>
    public const string TrailingIndices = "array.trailing_indices";

    /// <summary>三维 <c>arr[x, y, z]</c> 的线性下标 <c>z + len2 * (y + len1 * x)</c>。</summary>
    private static bool TryCubicLinearIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out SemanticExpression first,
        out SemanticExpression second,
        out SemanticExpression third,
        ManagedArrayType.ManagedArrayLayout? arrayLayout = null)
    {
        array = null!;
        first = null!;
        second = null!;
        third = null!;
        SemanticExpression left;
        SemanticExpression right;
        switch (PeelConversions(SemanticDefinitions.Deref(expression, definitions)))
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } sum:
                (left, right) = (sum.Left, sum.Right);
                break;
            // `add x, x, w, sxtw` 降成两参 arm64.add，同 TryRectangularLinearIndex。
            case SemanticExpression.RuntimeIntrinsic { Name: "arm64.add", Arguments: [var augend, var addend] }:
                (left, right) = (augend, addend);
                break;
            default:
                return false;
        }

        foreach (var (scaled, rest) in new[] { (left, right), (right, left) })
        {
            if (PeelConversions(SemanticDefinitions.Deref(scaled, definitions)) is not SemanticExpression.Binary { Operator: "*" or "mul" } product)
            {
                continue;
            }

            foreach (var (length, inner) in new[] { (product.Left, product.Right), (product.Right, product.Left) })
            {
                if (TryThirdDimensionLength(length, definitions, out array, arrayLayout)
                    && TryRectangularLinearIndex(inner, definitions, out var lower, out first, out second, arrayLayout)
                    && SameArray(array, lower, definitions))
                {
                    third = PeelConversions(rest);
                    return true;
                }
            }
        }

        return false;
    }

    private static bool TryThirdDimensionLength(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        ManagedArrayType.ManagedArrayLayout? arrayLayout = null)
    {
        var resolvedLayout = arrayLayout ?? ManagedArrayType.LayoutFor(8);
        array = null!;
        if (PeelConversions(SemanticDefinitions.Deref(expression, definitions)) is SemanticExpression.Call
            {
                DisplayName: "GetLength",
                Receiver: { } receiver,
                Arguments: [var dimension]
            }
            && SemanticConstants.TryInt64(dimension, out var which)
            && which == 2
            && ManagedArrayType.RankOf(receiver.Type) >= 3)
        {
            array = receiver;
            return true;
        }

        return TryConstantOffsetLoad(expression, definitions, out var bounds, out var lengthOffset)
            && lengthOffset == 2 * resolvedLayout.BoundsStride
            && TryConstantOffsetLoad(bounds, definitions, out array, out var boundsOffset)
            && boundsOffset == resolvedLayout.BoundsOffset
            && ManagedArrayType.RankOf(array.Type) >= 3;
    }

    private static bool TrySecondDimensionLength(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        ManagedArrayType.ManagedArrayLayout? arrayLayout = null)
    {
        var resolvedLayout = arrayLayout ?? ManagedArrayType.LayoutFor(8);
        array = null!;
        // 越界检查那一趟可能已经把 bounds[1].length 写成了 arr.GetLength(1)：同一个量。
        if (PeelConversions(SemanticDefinitions.Deref(expression, definitions)) is SemanticExpression.Call
            {
                DisplayName: "GetLength",
                Receiver: { } receiver,
                Arguments: [var dimension]
            }
            && SemanticConstants.TryInt64(dimension, out var which)
            && which == 1
            && IsRectangularArrayTyped(receiver, definitions))
        {
            array = receiver;
            return true;
        }

        if (!TryConstantOffsetLoad(expression, definitions, out var bounds, out var lengthOffset)
            || lengthOffset != resolvedLayout.BoundsStride
            || !TryConstantOffsetLoad(bounds, definitions, out array, out var boundsOffset)
            || boundsOffset != resolvedLayout.BoundsOffset)
        {
            return false;
        }

        return IsRectangularArrayTyped(array, definitions);
    }

    private static bool TryConstantOffsetLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression receiver,
        out long offset)
    {
        receiver = null!;
        offset = 0;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        switch (current)
        {
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: { } name,
                Arguments.Length: >= 2
            } intrinsic
                when name.StartsWith("load.", StringComparison.Ordinal)
                    && SemanticConstants.TryInt64(intrinsic.Arguments[1], out offset):
                receiver = intrinsic.Arguments[0];
                return true;
            case SemanticExpression.Call
            {
                DisplayName: { } display,
                Arguments.Length: >= 2
            } call
                when display.StartsWith("load.", StringComparison.Ordinal)
                    && SemanticConstants.TryInt64(call.Arguments[1], out offset):
                receiver = call.Arguments[0];
                return true;
            default:
                return false;
        }
    }

    private static bool SameArray(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = PeelConversions(SemanticDefinitions.Deref(left, definitions));
        right = PeelConversions(SemanticDefinitions.Deref(right, definitions));
        return (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                FieldKey.TokenCompatibleEquals(a.Key, b.Key) && a.IsStatic == b.IsStatic,
            _ => left.Equals(right)
        };
    }

    private static bool IsScaledForm(SemanticExpression expression) =>
        expression is SemanticExpression.Binary
        {
            Operator: "<<" or "lsl" or "*" or "mul"
        }
        || expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.lsl"
                or "arm64.smaddl" or "arm64.umaddl" or "arm64.madd"
        };

    public static TypeKey? ElementKey(TypeConstraint element) => element switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue { Type: { } key } => key,
        TypeConstraint.Enum { Type: { } key } => key,
        _ => ManagedArrayType.KeyOf(element)
    };

    private static SemanticExpression.Constant Zero(EvidenceSet evidence) =>
        ConstantIndex(0L, evidence);

    private static SemanticExpression.Constant ConstantIndex(long value, EvidenceSet evidence) =>
        new(
            value,
            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            evidence);

    /// <summary>
    /// 循环里 <c>cursor = C; cursor += stride</c> 再 <c>load(arr + cursor, -off)</c>
    /// 是同一颗元素的字段。起点 C 对不上元素宽就不认，避免把偶然的指针加法收成下标。
    /// </summary>
    public static Dictionary<int, ArrayByteCursor> CollectByteCursors(SemanticMethod method, int? pointerSize = null)
    {
        var ptr = pointerSize is > 0 ? pointerSize.Value : TargetAbiDescriptor.For(method.Abi).PointerSize;
        var vectorOffset = ManagedArrayType.LayoutFor(ptr).VectorOffset;
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!assigns.TryGetValue(local.Id, out var values))
            {
                values = [];
                assigns[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var cursors = new Dictionary<int, ArrayByteCursor>();
        var symbolicCursors = new Dictionary<int, (long Origin, long Stride, long Step, int BaseIndexId)>();
        foreach (var (id, values) in assigns)
        {
            if (TryCursorFromAssignments(id, values, assigns, out var cursor, vectorOffset))
            {
                cursors[id] = cursor with { VectorOffset = vectorOffset, PointerSize = ptr };
            }
            else if (TrySymbolicCursorFromAssignments(id, values, assigns, out var symOrigin, out var symStride, out var symStep, out var symBase, vectorOffset))
            {
                symbolicCursors[id] = (symOrigin, symStride, symStep, symBase);
            }
        }

        var scaledOrigins = cursors.Where(item => item.Value.IndexId is not null).Select(item => item.Key).ToHashSet();
        PairLockstepIndices(method, cursors, vectorOffset, ptr);
        PairSymbolicLockstepCursors(method, assigns, symbolicCursors, cursors, vectorOffset, ptr);
        var timing = new JointSolver.ArrayCursorTiming(method, assigns);
        foreach (var (id, cursor) in cursors)
        {
            if (cursor.IndexId is { } counter && timing.IsAligned(id, counter, cursor.Stride, scaledOrigins.Contains(id)))
                continue;
            if (!timing.PreservesSnapshots(id))
                cursors.Remove(id);
            else if (cursor.IndexId is not null)
                cursors[id] = cursor with { IndexId = null };
        }
        return cursors;
    }

    /// <summary>片段之外收集的游标补进片段自己的表；片段里认得出的优先。</summary>
    public static void AddOuterCursors(
        Dictionary<int, ArrayByteCursor> cursors,
        IReadOnlyDictionary<int, ArrayByteCursor>? outer)
    {
        if (outer is null)
        {
            return;
        }

        foreach (var (id, cursor) in outer)
        {
            cursors.TryAdd(id, cursor);
        }
    }

    /// <summary>
    /// 同一循环里常有两颗 φ：字节游标 <c>cursor += element_size</c>，逻辑下标
    /// <c>i += 1</c>。下标应是 <c>i</c>，不是 <c>(cursor - origin) / stride</c>。
    /// 只在两颗局部写在同一组块、且共用同一个支配初始化块时配对，避免把另一个循环的计数器借过来。
    /// </summary>
    private static void PairLockstepIndices(
        SemanticMethod method,
        Dictionary<int, ArrayByteCursor> cursors,
        long vectorOffset,
        int pointerSize)
    {
        var dominators = SemanticDominators.Compute(method);
        var assignedBlocks = new Dictionary<int, HashSet<int>>();
        var initBlocks = new Dictionary<int, HashSet<int>>();
        var stepBlocks = new Dictionary<int, HashSet<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: var value
                    })
                {
                    continue;
                }

                if (!assignedBlocks.TryGetValue(local.Id, out var blocks))
                {
                    blocks = [];
                    assignedBlocks[local.Id] = blocks;
                }

                blocks.Add(block.Id);
                if (TryAddedConstant(value, local.Id, out _))
                {
                    if (!stepBlocks.TryGetValue(local.Id, out var steps))
                    {
                        stepBlocks[local.Id] = steps = [];
                    }

                    steps.Add(block.Id);
                }
                else
                {
                    if (!initBlocks.TryGetValue(local.Id, out var inits))
                    {
                        initBlocks[local.Id] = inits = [];
                    }

                    inits.Add(block.Id);
                }
            }
        }

        var counters = cursors
            .Where(entry => entry.Value.Origin == 0 && entry.Value.Stride == 1)
            .Select(entry => entry.Key)
            .ToArray();
        foreach (var id in cursors.Keys.ToArray())
        {
            var cursor = cursors[id];
            // 结构体游标步长大于一个指针。标量数组（char/byte/int）的元素指针
            // 是 `p = arr + VectorOffset; p += sizeof(T)`，步长是 1/2/4，也要配上旁边的 i++。
            // 起点可以落在任一元素边界上（clang 常从第二个元素起、按负位移读）。
            var scalarElement = cursor.Stride is 1 or 2 or 4
                && cursor.Origin >= vectorOffset
                && (cursor.Origin - vectorOffset) % cursor.Stride == 0;
            if (cursor.IndexId is not null || cursor.Stride <= pointerSize && !scalarElement)
            {
                continue;
            }

            var straight = StraightAfterAdvance(method, id);
            var partners = counters
                .Where(counter => (SharesAssignedBlocks(assignedBlocks, id, counter)
                        || assignedBlocks.TryGetValue(counter, out var stepped) && stepped.Overlaps(straight))
                    && HasDominatingSharedInit(id, counter, initBlocks, stepBlocks, dominators))
                .ToArray();
            if (partners.Length == 1)
            {
                cursors[id] = cursor with { IndexId = partners[0] };
            }
        }

        static bool HasDominatingSharedInit(
            int cursorId,
            int counterId,
            Dictionary<int, HashSet<int>> inits,
            Dictionary<int, HashSet<int>> steps,
            SemanticDominators doms)
        {
            if (!inits.TryGetValue(cursorId, out var cInits)
                || !inits.TryGetValue(counterId, out var jInits)
                || !steps.TryGetValue(cursorId, out var cSteps)
                || !steps.TryGetValue(counterId, out var jSteps))
            {
                return true;
            }

            foreach (var shared in cInits)
            {
                if (!jInits.Contains(shared))
                {
                    continue;
                }

                if (cSteps.All(b => doms.Dominates(shared, b))
                    && jSteps.All(b => doms.Dominates(shared, b)))
                {
                    return true;
                }
            }

            return false;
        }
    }


    /// <summary>
    /// 推进游标的块（含 <c>t = writeback(p, 12)</c> 这种先落临时的回写），以及从它只经无条件跳转
    /// 走到的块：调用把循环体切成一串直通块，<c>i++</c> 常在几块之后，但每轮与游标同步执行。
    /// </summary>
    private static HashSet<int> StraightAfterAdvance(SemanticMethod method, int cursorId)
    {
        var byId = method.Blocks.ToDictionary(block => block.Id);
        var reached = new HashSet<int>();
        foreach (var block in method.Blocks)
        {
            if (!block.Statements.Any(statement => statement is SemanticStatement.Assign { Value: var value }
                && TryAddedConstant(value, cursorId, out _)))
            {
                continue;
            }

            var current = block;
            for (var hops = 0; hops < 8 && reached.Add(current.Id); hops++)
            {
                if (current.Statements.Any(statement => statement is SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch)
                    || current.Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var next }
                    || !byId.TryGetValue(next, out var following))
                {
                    break;
                }

                current = following;
            }
        }

        return reached;
    }

    private static bool SharesAssignedBlocks(
        IReadOnlyDictionary<int, HashSet<int>> assignedBlocks,
        int left,
        int right) =>
        assignedBlocks.TryGetValue(left, out var first)
        && assignedBlocks.TryGetValue(right, out var second)
        && first.Count >= 2
        && second.Count >= 2
        && first.Overlaps(second);

    /// <summary>
    /// 循环里 <c>p = arr + cursor</c> 每轮都写，单赋值表会丢掉。各次定义都是
    /// 同一组加法时，仍然按这个地址去对字段。
    /// </summary>
    public static void AddUniformAddresses(
        SemanticMethod method,
        Dictionary<int, SemanticExpression> definitions)
    {
        var assigns = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!assigns.TryGetValue(local.Id, out var values))
            {
                values = [];
                assigns[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        foreach (var (id, values) in assigns)
        {
            if (definitions.ContainsKey(id)
                || !TryUniformAdd(values, out var address))
            {
                continue;
            }

            definitions[id] = address;
        }
    }

    private static bool TryUniformAdd(
        IReadOnlyList<SemanticExpression> values,
        out SemanticExpression address)
    {
        address = null!;
        if (values.Count == 0 || !TrySplitAdd(values[0], out var left, out var right))
        {
            return false;
        }

        for (var index = 1; index < values.Count; index++)
        {
            if (!TrySplitAdd(values[index], out var otherLeft, out var otherRight)
                || !SameAddressOperand(left, otherLeft)
                || !SameAddressOperand(right, otherRight))
            {
                if (!TrySplitAdd(values[index], out otherLeft, out otherRight)
                    || !SameAddressOperand(left, otherRight)
                    || !SameAddressOperand(right, otherLeft))
                {
                    return false;
                }
            }
        }

        address = values[0];
        return true;
    }

    private static bool TrySplitAdd(
        SemanticExpression expression,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        if (expression is SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            left = binary.Left;
            right = binary.Right;
            return true;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add)
        {
            left = add.Arguments[0];
            right = add.Arguments[1];
            return true;
        }

        left = expression;
        right = expression;
        return false;
    }

    private static bool SameAddressOperand(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && ((first.Receiver is null && second.Receiver is null)
                    || (first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameAddressOperand(leftReceiver, rightReceiver))),
            _ => false
        };

    /// <summary>
    /// 把 <c>arr + cursor</c> 且 <c>cursor = C + i * stride</c> 收成
    /// <c>arr + i * stride</c>，位移加上 C。之后走原来的元素区起点 32。
    /// </summary>
    public static bool TryNormalizeInteriorCursor(
        SemanticExpression address,
        long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticExpression normalized,
        out long effectiveOffset,
        long vectorOffset = ManagedArrayType.VectorOffset,
        int pointerSize = 8)
    {
        normalized = address;
        effectiveOffset = offset;
        if (!TryArrayAndIndex(address, definitions, out var array, out var cursor, out var scale, vectorOffset)
            || scale > 1
            || !TryCursorOrigin(cursor, definitions, cursors, out var origin, out var index, vectorOffset))
        {
            return false;
        }

        array = PeelArrayRoot(array, definitions, vectorOffset);

        var effective = origin + offset;
        if (effective < vectorOffset)
        {
            return false;
        }

        if (IsZeroIndex(index))
        {
            normalized = array;
            effectiveOffset = effective;
            return true;
        }

        if (!ManagedArrayType.TryElement(
                SemanticDefinitions.Deref(array, definitions).Type,
                out var element)
            && !ManagedArrayType.TryElement(array.Type, out element))
        {
            return false;
        }

        element = RefineValueElement(element, lookup, context, pointerSize);
        var measured = TryElementStride(element, lookup, context, out var stride, pointerSize)
            ? stride
            : 0;
        var cursorStride = cursor is SemanticExpression.Local local
            && cursors is not null
            && cursors.TryGetValue(local.Id, out var found)
                ? found.Stride
                : 0;
        // 值类型数组在 TryElement 里常还是托管引用，量出来是指针宽 8。
        // 循环游标的步长才是 klass->element_size。
        if (measured <= 0 || (measured == pointerSize && cursorStride > pointerSize))
        {
            measured = (int)cursorStride;
        }

        if (measured <= 0)
        {
            return false;
        }

        if (cursorStride > 0 && cursorStride != measured)
        {
            if (!IsPaddedStride(measured, cursorStride, pointerSize))
            {
                return false;
            }

            measured = (int)cursorStride;
        }

        var remainder = (origin - vectorOffset) % measured;
        if (remainder < 0)
        {
            return false;
        }

        // 游标停在元素中间（Color+12 / Vector3+8）时，负立即数写的是这颗
        // 元素前面的字段。逻辑下标按「数组头之后的整颗元素」算，余数留在位移里。
        // 循环里若已经有同步递增的 i，用那颗下标；否则把字节游标除掉数组头。
        var start = (origin - vectorOffset) / measured;
        var logical = index is SemanticExpression.Local
            ? ShiftIndex(index, start)
            : cursor is SemanticExpression.Local
                ? ByteIndex(cursor, measured, vectorOffset)
                : ShiftIndex(index, start);
        var fromElement = remainder + offset;
        var field = fromElement;
        if (fromElement < 0 && (-fromElement) >= measured)
        {
            // 游标停在后半段（第二行 Color+12），负立即数跳回前面的元素：
            // `store [cursor + ToPointer(arr) - 2060]` 是 arr[0].r，不是当前槽。
            var extra = fromElement / measured;
            field = fromElement - extra * measured;
            if (field < 0)
            {
                extra--;
                field += measured;
            }

            logical = ShiftIndex(logical, extra);
        }

        if (field < 0)
        {
            return false;
        }

        normalized = IsZeroIndex(logical)
            ? array
            : new SemanticExpression.Binary(
                "+",
                array,
                new SemanticExpression.Binary(
                    "*",
                    logical,
                    ConstantIndex(measured, logical.Evidence),
                    logical.Type,
                    logical.Evidence),
                array.Type,
                address.Evidence);
        effectiveOffset = vectorOffset + field;
        return effectiveOffset >= 0;
    }

    private static SemanticExpression ByteIndex(
        SemanticExpression cursor,
        int stride,
        long vectorOffset = ManagedArrayType.VectorOffset) =>
        new SemanticExpression.Binary(
            "/",
            new SemanticExpression.Binary(
                "-",
                cursor,
                ConstantIndex(vectorOffset, cursor.Evidence),
                cursor.Type,
                cursor.Evidence),
            ConstantIndex(stride, cursor.Evidence),
            new TypeConstraint.Integer(32, Signedness.Signed, cursor.Evidence),
            cursor.Evidence);

    private static SemanticExpression ShiftIndex(SemanticExpression index, long start)
    {
        if (start == 0)
        {
            return index;
        }

        if (IsZeroIndex(index))
        {
            return ConstantIndex(start, index.Evidence);
        }

        return new SemanticExpression.Binary(
            "+",
            ConstantIndex(start, index.Evidence),
            index,
            index.Type,
            index.Evidence);
    }

    private static bool TryCursorOrigin(
        SemanticExpression cursor,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out long origin,
        out SemanticExpression index,
        long defaultVectorOffset = ManagedArrayType.VectorOffset)
    {
        if (SemanticConstants.TryInt64(cursor, out origin))
        {
            index = Zero(cursor.Evidence);
            return true;
        }

        var peeled = SemanticDefinitions.Deref(cursor, definitions);
        if (SemanticConstants.TryInt64(peeled, out origin))
        {
            index = Zero(cursor.Evidence);
            return true;
        }

        // 指针游标（值是「数组地址 + 起点 + k×步长」）没有配对下标时，(游标 − 起点) / 步长 只是地址除以步长，
        // 不是下标；只有整数字节游标能这样换算。
        if (cursor is SemanticExpression.Local local
            && cursors is not null
            && cursors.TryGetValue(local.Id, out var found)
            && (found.Stride >= 8 || (found.IndexId is not null && found.Stride is 1 or 2 or 4))
            && found.Origin >= (found.VectorOffset > 0 ? found.VectorOffset : defaultVectorOffset)
            && (found.Array is null || found.IndexId is not null))
        {
            origin = found.Origin;
            index = found.IndexId is { } indexId
                ? new SemanticExpression.Local(
                    indexId,
                    "i",
                    new TypeConstraint.Integer(32, Signedness.Signed, cursor.Evidence),
                    cursor.Evidence)
                : new SemanticExpression.Binary(
                    "/",
                    new SemanticExpression.Binary(
                        "-",
                        cursor,
                        ConstantIndex(found.Origin, cursor.Evidence),
                        cursor.Type,
                        cursor.Evidence),
                    ConstantIndex(found.Stride, cursor.Evidence),
                    new TypeConstraint.Integer(32, Signedness.Signed, cursor.Evidence),
                    cursor.Evidence);
            return true;
        }

        origin = 0;
        index = cursor;
        return false;
    }

    private static bool IsZeroIndex(SemanticExpression index) =>
        SemanticConstants.TryInt64(index, out var value) && value == 0;

    private static bool TryCursorFromAssignments(
        int id,
        IReadOnlyList<SemanticExpression> values,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigns,
        out ArrayByteCursor cursor,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        cursor = default;
        long? origin = null;
        long? stride = null;
        SemanticExpression? array = null;
        int? indexId = null;
        foreach (var value in values)
        {
            if (TryIndexScaledOrigin(value, assigns, out var header, out var scale, out var scaledIndex, vectorOffset))
            {
                if (origin is { } seenHeader && seenHeader != header
                    || stride is { } seenScale && seenScale != scale
                    || indexId is { } seenIndex && seenIndex != scaledIndex)
                {
                    return false;
                }

                origin = header;
                stride = scale;
                indexId = scaledIndex;
                continue;
            }

            if (SemanticConstants.TryInt64(value, out var constant))
            {
                if (origin is { } seen && seen != constant)
                {
                    return false;
                }

                origin = constant;
                continue;
            }

            // 游标的类型随 `ptr.add(36, arr)` 定成了数组，`p = p + 8` 看着也像「数组 + 8」：
            // 加在自己身上的是步进，不是起点。
            if (TryArrayBaseOrigin(value, out constant, out var basis)
                && !(basis is SemanticExpression.Local self && self.Id == id))
            {
                if (origin is { } seen && seen != constant)
                {
                    return false;
                }

                origin = constant;
                array ??= basis;
                continue;
            }

            if (!TryStep(value, id, assigns, out var step) || step is 0 or long.MinValue)
            {
                return false;
            }

            var width = Math.Abs(step);
            if (stride is { } existing && existing != width)
            {
                return false;
            }

            stride = width;
        }

        if (origin is not { } start || stride is not { } size)
        {
            return false;
        }

        cursor = new ArrayByteCursor(start, size, indexId, Array: array);
        return true;
    }

    internal static bool TryStep(
        SemanticExpression value,
        int cursorId,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigns,
        out long step)
    {
        if (TryAddedConstant(value, cursorId, out step))
        {
            return true;
        }

        if (value is not SemanticExpression.Local temporary
            || !assigns.TryGetValue(temporary.Id, out var values)
            || values.Count == 0)
        {
            step = 0;
            return false;
        }

        long? found = null;
        foreach (var assigned in values)
        {
            if (!TryAddedConstant(assigned, cursorId, out var width))
            {
                step = 0;
                return false;
            }

            if (found is { } seen && seen != width)
            {
                step = 0;
                return false;
            }

            found = width;
        }

        step = found ?? 0;
        return step != 0;
    }

    /// <summary>
    /// <c>cursor = 32 + (i &lt;&lt; k)</c>：起点是数组头，下标就是 i。
    /// 循环里再 <c>cursor -= element_size</c> 时常量起点对不上，得靠这个公式。
    /// </summary>
    private static bool TryIndexScaledOrigin(
        SemanticExpression value,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigns,
        out long origin,
        out long stride,
        out int indexId,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        origin = 0;
        stride = 0;
        indexId = 0;
        return TryPeelConstantOffset(value, out var rest, out origin)
            && origin == vectorOffset
            && TryShiftedIndex(rest, assigns, out indexId, out stride);
    }

    private static bool TryShiftedIndex(
        SemanticExpression expression,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigns,
        out int indexId,
        out long stride)
    {
        if (TryShiftedIndexForm(expression, out indexId, out stride))
        {
            return true;
        }

        if (expression is not SemanticExpression.Local temporary
            || !assigns.TryGetValue(temporary.Id, out var values)
            || values.Count == 0)
        {
            indexId = 0;
            stride = 0;
            return false;
        }

        if (!TryShiftedIndexForm(values[0], out indexId, out stride))
        {
            return false;
        }

        for (var index = 1; index < values.Count; index++)
        {
            if (!TryShiftedIndexForm(values[index], out var otherId, out var other)
                || otherId != indexId
                || other != stride)
            {
                indexId = 0;
                stride = 0;
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 符号起点的字节游标：<c>c = K + baseVar * S</c>（<c>K &gt;= 32</c>）、循环内每次 <c>c += ±S</c>，
    /// 与同循环里同步步进的下标 <c>j = baseVar + d; j += ±1</c> 满足不变式 <c>c = (K - d * S) + j * S</c>
    /// （如内层循环 <c>for (int j = i + 1; j &lt; n; j++)</c> 伴随字节偏移游标 <c>off = 40 + (i &lt;&lt; 3); off += 8</c>）。
    /// </summary>
    private static bool TrySymbolicCursorFromAssignments(
        int id,
        IReadOnlyList<SemanticExpression> values,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigns,
        out long origin,
        out long stride,
        out long signedStep,
        out int baseIndexId,
        long vectorOffset = ManagedArrayType.VectorOffset)
    {
        origin = 0;
        stride = 0;
        signedStep = 0;
        baseIndexId = 0;
        long? foundOrigin = null;
        long? foundScale = null;
        long? foundStep = null;
        int? foundBase = null;
        foreach (var value in values)
        {
            if (TryPeelConstantOffset(value, out var rest, out var constantOrigin)
                && constantOrigin >= vectorOffset
                && TryShiftedIndex(rest, assigns, out var scaledId, out var scale)
                && scaledId != id)
            {
                if (foundOrigin is { } seenOrigin && seenOrigin != constantOrigin
                    || foundScale is { } seenScale && seenScale != scale
                    || foundBase is { } seenBase && seenBase != scaledId)
                {
                    return false;
                }

                foundOrigin = constantOrigin;
                foundScale = scale;
                foundBase = scaledId;
                continue;
            }

            if (!TryStep(value, id, assigns, out var step) || step == 0)
            {
                return false;
            }

            if (foundStep is { } seenStep && seenStep != step)
            {
                return false;
            }

            foundStep = step;
        }

        if (foundOrigin is not { } start
            || foundScale is not { } elementStride
            || foundStep is not { } stepValue
            || foundBase is not { } baseId
            || stepValue == long.MinValue || Math.Abs(stepValue) != elementStride)
        {
            return false;
        }

        origin = start;
        stride = elementStride;
        signedStep = stepValue;
        baseIndexId = baseId;
        return true;
    }

    /// <summary>
    /// 为符号起点字节游标（<c>c = K + base * S; c += ±S</c>）配对同循环内同步步进的下标（<c>j = base + d; j += ±1</c>），
    /// 按归纳不变式 <c>c = (K - d * S) + j * S</c> 登记成普通字节游标。
    /// </summary>
    private static void PairSymbolicLockstepCursors(
        SemanticMethod method,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigns,
        IReadOnlyDictionary<int, (long Origin, long Stride, long Step, int BaseIndexId)> symbolicCursors,
        Dictionary<int, ArrayByteCursor> cursors,
        long vectorOffset,
        int pointerSize)
    {
        if (symbolicCursors.Count == 0)
        {
            return;
        }

        var dominators = SemanticDominators.Compute(method);

        // 记录每个局部在哪些块里被赋值，以及每个 (local, block) 上的赋值表达式。
        var assignedBlocks = new Dictionary<int, HashSet<int>>();
        var blockValues = new Dictionary<(int Local, int Block), List<SemanticExpression>>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
                {
                    continue;
                }

                if (!assignedBlocks.TryGetValue(local.Id, out var blocks))
                {
                    assignedBlocks[local.Id] = blocks = [];
                }

                blocks.Add(block.Id);
                var key = (local.Id, block.Id);
                if (!blockValues.TryGetValue(key, out var list))
                {
                    blockValues[key] = list = [];
                }

                list.Add(value);
            }
        }

        // 识别所有单位步进的循环计数器：每次赋值要么是 `base + delta`（或 `base`），要么是 `j += ±1`。
        var affineCounters = new List<(int CounterId, int BaseId, long Delta, long Step)>();
        foreach (var (counterId, values) in assigns)
        {
            if (symbolicCursors.ContainsKey(counterId) || values.Count < 2)
            {
                continue;
            }

            long? stepFound = null;
            int? baseFound = null;
            long? deltaFound = null;
            var valid = true;
            foreach (var value in values)
            {
                if (TryStep(value, counterId, assigns, out var cStep) && cStep is 1 or -1)
                {
                    if (stepFound is { } seen && seen != cStep)
                    {
                        valid = false;
                        break;
                    }

                    stepFound = cStep;
                    continue;
                }

                if (TryAffineBase(value, out var bId, out var delta) && bId != counterId)
                {
                    if (baseFound is { } seenBase && (seenBase != bId || deltaFound != delta))
                    {
                        valid = false;
                        break;
                    }

                    baseFound = bId;
                    deltaFound = delta;
                    continue;
                }

                valid = false;
                break;
            }

            if (valid && stepFound is { } step && baseFound is { } b && deltaFound is { } d)
            {
                affineCounters.Add((counterId, b, d, step));
            }
        }

        foreach (var (cursorId, info) in symbolicCursors)
        {
            if (cursors.ContainsKey(cursorId) || !assignedBlocks.TryGetValue(cursorId, out var cursorBlocks))
            {
                continue;
            }

            var straight = StraightAfterAdvance(method, cursorId);
            var stepSign = Math.Sign(info.Step);
            var matches = new List<(int CounterId, long EffectiveOrigin)>();
            foreach (var (counterId, baseId, delta, counterStep) in affineCounters)
            {
                if (baseId != info.BaseIndexId
                    || Math.Sign(counterStep) != stepSign
                    || !(SharesAssignedBlocks(assignedBlocks, cursorId, counterId)
                        || assignedBlocks.TryGetValue(counterId, out var counterBlocks) && counterBlocks.Overlaps(straight)))
                {
                    continue;
                }

                // 初值赋值须出现在同一支配入口块（确保两者同一次进入循环时同步初始化）。
                var sharedInitBlock = cursorBlocks.Any(blockId =>
                    blockValues.TryGetValue((cursorId, blockId), out var cVals)
                    && cVals.Any(v => TryPeelConstantOffset(v, out _, out var o) && o == info.Origin)
                    && blockValues.TryGetValue((counterId, blockId), out var jVals)
                    && jVals.Any(v => TryAffineBase(v, out var b, out var d) && b == baseId && d == delta)
                    && (assignedBlocks.GetValueOrDefault(counterId) is not { } jAll
                        || jAll.Where(b => b != blockId).All(b => dominators.Dominates(blockId, b))));
                if (!sharedInitBlock)
                {
                    continue;
                }

                var effectiveOrigin = info.Origin - delta * info.Stride;
                if (effectiveOrigin >= vectorOffset)
                {
                    matches.Add((counterId, effectiveOrigin));
                }
            }

            if (matches.Count == 1)
            {
                cursors[cursorId] = new ArrayByteCursor(matches[0].EffectiveOrigin, info.Stride, IndexId: matches[0].CounterId, VectorOffset: vectorOffset, PointerSize: pointerSize);
            }
        }

        static bool TryAffineBase(SemanticExpression expr, out int baseId, out long delta)
        {
            var peeled = PeelConversions(expr);
            if (peeled is SemanticExpression.Local direct)
            {
                baseId = direct.Id;
                delta = 0;
                return true;
            }

            if (TryPeelConstantOffset(peeled, out var rest, out delta)
                && PeelConversions(rest) is SemanticExpression.Local local)
            {
                baseId = local.Id;
                return true;
            }

            baseId = 0;
            delta = 0;
            return false;
        }
    }

    private static bool TryShiftedIndexForm(
        SemanticExpression expression,
        out int indexId,
        out long stride)
    {
        indexId = 0;
        stride = 0;
        expression = PeelConversions(expression);
        // ARM64 `sbfiz/ubfiz Xd, Xn, #lsb, #width`（width >= 32）即 `(long)(int)idx << lsb`。
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.sbfiz" or "arm64.ubfiz",
                Arguments: [var bfSrc, var bfLsb, var bfWidth]
            }
            && PeelConversions(bfSrc) is SemanticExpression.Local bfIndex
            && SemanticConstants.TryInt64(bfLsb, out var bfShift)
            && bfShift is >= 1 and <= 4
            && SemanticConstants.TryInt64(bfWidth, out var bfBits)
            && bfBits >= 32)
        {
            indexId = bfIndex.Id;
            stride = 1L << (int)bfShift;
            return stride >= 2;
        }

        if (expression is SemanticExpression.Binary { Operator: "<<" or "lsl" } shift
            && PeelConversions(shift.Left) is SemanticExpression.Local index
            && SemanticConstants.TryInt64(shift.Right, out var bits)
            && bits is >= 1 and <= 4)
        {
            indexId = index.Id;
            stride = 1L << (int)bits;
            return stride >= 2;
        }

        if (expression is not SemanticExpression.Binary { Operator: "*" or "mul" } mul)
        {
            return false;
        }

        if (PeelConversions(mul.Left) is SemanticExpression.Local left
            && SemanticConstants.TryInt64(mul.Right, out stride)
            && stride >= 2)
        {
            indexId = left.Id;
            return true;
        }

        if (PeelConversions(mul.Right) is SemanticExpression.Local right
            && SemanticConstants.TryInt64(mul.Left, out stride)
            && stride >= 2)
        {
            indexId = right.Id;
            return true;
        }

        return false;
    }

    internal static bool TryAddedConstant(
        SemanticExpression value,
        int cursorId,
        out long step)
    {
        step = 0;
        if (value is SemanticExpression.Binary { Operator: "+" or "add" } binary
            && ((binary.Left is SemanticExpression.Local left
                    && left.Id == cursorId
                    && SemanticConstants.TryInt64(binary.Right, out step))
                || (binary.Right is SemanticExpression.Local right
                    && right.Id == cursorId
                    && SemanticConstants.TryInt64(binary.Left, out step)))
            && step != 0)
        {
            return true;
        }

        if (value is SemanticExpression.Binary { Operator: "-" or "sub" } subtracted
            && subtracted.Left is SemanticExpression.Local minuend
            && minuend.Id == cursorId
            && SemanticConstants.TryInt64(subtracted.Right, out step)
            && step != 0)
        {
            step = -step;
            return true;
        }

        // post-index 访存的回写（`ldr s, [p], #12`）也是推进游标。
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add"
                    or "arm64.add"
                    or WritebackFolding.StoreWriteback
                    or WritebackFolding.AddressWriteback,
                Arguments.Length: >= 2
            } add
            && ((add.Arguments[0] is SemanticExpression.Local added
                    && added.Id == cursorId
                    && SemanticConstants.TryInt64(add.Arguments[1], out step))
                || (add.Arguments[1] is SemanticExpression.Local swapped
                    && swapped.Id == cursorId
                    && SemanticConstants.TryInt64(add.Arguments[0], out step)))
            && step != 0)
        {
            return true;
        }

        return false;
    }

    /// <summary>
    /// il2cpp 值类型数组的 <c>element_size</c> 按对齐补尾。字段偏移加总常常
    /// 比这个数小几个字节，差的是 padding，不是另一种元素。
    /// </summary>
    /// <summary>
    /// 基元 / 枚举元素的步长就是它的宽度，没有结构体补齐那层歧义。引用不算：TryElement 对没量出来的
    /// 值类型也落成引用宽 8，那时 16 既可能是第 2 行也可能是一颗 16 字节的结构体。
    /// </summary>
    private static bool IsExactStrideElement(TypeConstraint elementType) =>
        elementType is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum;

    private static bool IsPaddedStride(int measured, long stride, int pointerSize = 8) =>
        measured > 0
        && stride > measured
        && stride - measured < pointerSize
        && stride % pointerSize == 0;

    /// <summary>
    /// 值类型元素量出来常是指针宽，循环加法的立即数才是 <c>klass->element_size</c>。
    /// </summary>
    private static bool IsCursorElementStride(int measured, long stride, int pointerSize = 8) =>
        measured > 0 && measured <= pointerSize
        && stride > pointerSize
        && stride % pointerSize == 0;

    /// <summary>
    /// <summary>
    /// 内部游标地址被 <c>ldr xn, [x8]</c> 抄进另一颗寄存器时，SSA 会留下
    /// <c>load.unknown(ptr.add(cursor, arr))</c>。随后 <c>stp …, [xn, #-108]</c>
    /// 的基址其实还是那颗元素内部指针，不是读出来的 8 字节值。
    /// 只在游标停在元素中间时才剥——停在元素 0 字节上的 load 是带头的引用字段。
    /// </summary>
    private static bool TryPeelInteriorAddressLoad(
        SemanticExpression expression,
        long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticExpression inner,
        long vectorOffset = ManagedArrayType.VectorOffset,
        int pointerSize = 8)
    {
        inner = expression;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        if (load.Arguments.Length >= 2
            && SemanticConstants.TryInt64(load.Arguments[1], out var extra)
            && extra != 0)
        {
            return false;
        }

        var address = PeelConversions(
            SemanticDefinitions.Deref(load.Arguments[0], definitions));
        if (!IsInteriorArrayAddress(
                address,
                offset,
                definitions,
                lookup,
                context,
                cursors,
                vectorOffset,
                pointerSize))
        {
            return false;
        }

        inner = address;
        return true;
    }

    private static bool IsInteriorArrayAddress(
        SemanticExpression address,
        long storeOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        long vectorOffset = ManagedArrayType.VectorOffset,
        int pointerSize = 8)
    {
        if (!TryArrayAndIndex(address, definitions, out var array, out var cursor, out var scale, vectorOffset)
            || scale > 1
            || !TryCursorOrigin(cursor, definitions, cursors, out var origin, out _, vectorOffset))
        {
            return false;
        }

        if (!ManagedArrayType.TryElement(
                SemanticDefinitions.Deref(array, definitions).Type,
                out var element)
            && !ManagedArrayType.TryElement(array.Type, out element))
        {
            return false;
        }

        element = RefineValueElement(element, lookup, context, pointerSize);
        var measured = TryElementStride(element, lookup, context, out var stride, pointerSize)
            ? stride
            : 0;
        var cursorStride = cursor is SemanticExpression.Local local
            && cursors is not null
            && cursors.TryGetValue(local.Id, out var found)
                ? found.Stride
                : 0;
        if (measured <= 0 || measured == pointerSize && cursorStride > pointerSize)
        {
            measured = (int)cursorStride;
        }

        if (measured <= pointerSize)
        {
            return false;
        }

        var remainder = origin - vectorOffset;
        if (remainder < 0)
        {
            return false;
        }

        remainder %= measured;
        // 停在元素头上的 load 是 transform 这种引用；中间指针才按地址用。
        // 负位移写回也要求合在同一颗元素里：否则 -108 会落到对象头前面。
        return remainder != 0 && remainder + storeOffset >= 0;
    }

    /// <summary>
    /// 数组引用打进 SIMD 寄存器时，lane 0 就是那颗指针。
    /// <c>40 + load.compound_part(arr, 0)</c> 等于 <c>arr + 40</c>。
    /// </summary>
    private static bool TryPeelPointerLane(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression owner)
    {
        owner = expression;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
            || !SemanticConstants.TryInt64(part.Arguments[1], out var lane)
            || lane != 0)
        {
            return false;
        }

        var receiver = part.Arguments[0];
        var typed = definitions is null
            ? receiver
            : SemanticDefinitions.Deref(receiver, definitions);
        if (!ManagedArrayType.IsArray(receiver.Type)
            && !ManagedArrayType.IsArray(typed.Type))
        {
            return false;
        }

        owner = receiver;
        return true;
    }

    private static bool IsMidElementCursor(
        SemanticExpression address,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        long defaultVectorOffset = ManagedArrayType.VectorOffset) =>
        address is SemanticExpression.Local local
        && cursors is not null
        && cursors.TryGetValue(local.Id, out var cursor)
        && cursor.Stride > 0
        && cursor.Origin >= (cursor.VectorOffset > 0 ? cursor.VectorOffset : defaultVectorOffset)
        && (cursor.Origin - (cursor.VectorOffset > 0 ? cursor.VectorOffset : defaultVectorOffset)) % cursor.Stride != 0;

    private static bool TryFullPointerCursor(
        SemanticExpression address,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticExpression array,
        out long origin,
        out long stride,
        out SemanticExpression index,
        long defaultVectorOffset = ManagedArrayType.VectorOffset,
        int defaultPointerSize = 8)
    {
        array = null!;
        origin = 0;
        stride = 0;
        index = null!;
        // 游标每轮都在走：没有配上同步递增的下标，就说不出这是第几颗元素，
        // 写成常量下标 0 会把整个循环都读成首元素。
        if (address is not SemanticExpression.Local local
            || cursors is null
            || !cursors.TryGetValue(local.Id, out var cursor)
            || cursor.Array is null
            || cursor.IndexId is not { } indexId
            || cursor.Origin < (cursor.VectorOffset > 0 ? cursor.VectorOffset : defaultVectorOffset)
            || cursor.Stride <= (cursor.PointerSize > 0 ? cursor.PointerSize : defaultPointerSize))
        {
            return false;
        }

        array = cursor.Array;
        origin = cursor.Origin;
        stride = cursor.Stride;
        index = new SemanticExpression.Local(
            indexId,
            "i",
            new TypeConstraint.Integer(32, Signedness.Signed, address.Evidence),
            address.Evidence);
        return true;
    }

    /// <summary>
    /// 循环游标有时直接是 <c>arr + 40</c>，不是单独的字节立即数。
    /// </summary>
    private static bool TryArrayBaseOrigin(
        SemanticExpression value,
        out long origin,
        out SemanticExpression array)
    {
        origin = 0;
        array = value;
        if (!TryPeelConstantOffset(value, out var basis, out origin) || origin < 0)
        {
            return false;
        }

        if (TryPeelPointerLane(basis, null, out var peeled))
        {
            basis = peeled;
        }

        if (!ManagedArrayType.IsArray(basis.Type))
        {
            return false;
        }

        array = basis;
        return true;
    }

    /// <c>arr + 32</c> / <c>ptr.add(arr, 32)</c>。元素区起点经常单独加在基址上，
    /// 下标走另一条寄存器。
    /// </summary>
    private static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            if (expression is SemanticExpression.Unary unary)
            {
                expression = unary.Operand;
                continue;
            }

            if (TryPeelManagedPointer(expression, out var inner))
            {
                expression = inner;
                continue;
            }

            return expression;
        }

        return expression;
    }

    /// <summary>
    /// il2cpp 把托管数组打成 <c>Il2CppArray*</c> 时常先 <c>ToPointer</c>，
    /// 再加字节游标。地址算术里的包装不是下标。
    /// </summary>
    private static bool TryPeelManagedPointer(
        SemanticExpression expression,
        out SemanticExpression inner)
    {
        inner = expression;
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ToPointer" or "to.pointer" or "FromPointer" or "from.pointer",
                Arguments.Length: >= 1
            } pointer:
                inner = pointer.Arguments[0];
                return true;
            case SemanticExpression.Call { Arguments.Length: >= 1 } call
                when IsManagedPointerName(call.DisplayName):
                inner = call.Arguments[0];
                return true;
            default:
                return false;
        }
    }

    private static bool IsManagedPointerName(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return false;
        }

        var simple = name;
        var dot = name.LastIndexOf('.');
        if (dot >= 0 && dot + 1 < name.Length)
        {
            simple = name[(dot + 1)..];
        }

        return simple is "ToPointer" or "to.pointer" or "FromPointer" or "from.pointer";
    }

    /// <summary>
    /// 顺着定义剥地址是确定性的：同一个局部第二次出现就是绕回来了
    /// （<c>a = b + 8; b = a - 8</c> 这类结构化后的非 SSA 局部），再剥只会
    /// 无限累加位移。
    /// </summary>
    private static bool NotRevisited(SemanticExpression address, HashSet<int> visited) =>
        PeelConversions(address) is not SemanticExpression.Local local || visited.Add(local.Id);

    private static bool TryPeelConstantOffset(
        SemanticExpression expression,
        out SemanticExpression owner,
        out long offset)
    {
        owner = expression;
        offset = 0;
        expression = PeelConversions(expression);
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
            case SemanticExpression.Binary { Operator: "-" or "sub" } binary
                when SemanticConstants.TryInt64(binary.Right, out var subtracted):
                owner = binary.Left;
                offset = -subtracted;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add"
                    or "arm64.add"
                    or WritebackFolding.StoreWriteback
                    or WritebackFolding.AddressWriteback,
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
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.subtract" or "arm64.sub",
                Arguments.Length: >= 2
            } sub when SemanticConstants.TryInt64(sub.Arguments[1], out var peeled):
                owner = sub.Arguments[0];
                offset = -peeled;
                return true;
            default:
                return false;
        }
    }
}
