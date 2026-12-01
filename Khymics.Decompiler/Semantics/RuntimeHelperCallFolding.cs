using System.Buffers.Binary;
using System.Collections.Generic;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record RuntimeHelperCallFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 按 IL2CPP codegen 的调用形状，收掉还没对上 helper 地址的运行时调用。
///
/// 没有 runtime-facts 时，<c>il2cpp_runtime_class_init</c> /
/// <c>il2cpp_raise_invalid_cast_exception</c> 全是 <c>call.unknown</c>。
/// 它们不是游戏逻辑：C# 里类初始化由运行时触发，强制转换失败就是一次普通转型。
/// 只认「实参是 TypeInfo / 对象+TypeInfo」这种 ABI 形状，不钉类型名或脚本。
///
/// 赋值形式的 <c>call.unknown(typeof(T))</c> 是 <c>object_new</c>，留给
/// <see cref="AllocationCtorFolding"/>。带长度的
/// <c>call.unknown(typeof(T[]), n)</c> 才是 <c>new T[n]</c>，helper 地址对不上时这里收。
/// </summary>
public static partial class RuntimeHelperCallFolding
{
    public static RuntimeHelperCallFoldingResult Apply(
        SemanticMethod method,
        IStaticFieldLookup? layout = null,
        IFieldInitializerData? fieldData = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var literalInits = 0;
        method = HelperTypeOperandForwarding.Apply(method);
        method = FoldFieldArrayInitializers(method, layout, fieldData, ref literalInits);
        method = FoldStringLiteralInitialization(method, ref literalInits);
        method = FoldTypeInfoInitialization(method, ref literalInits);
        var definitions = SemanticDefinitions.Collect(method);
        var typeLocals = CollectTypeInfoLocals(method);
        var arrayTypes = ArrayTypesFromCopies(method);
        arrayTypes = ArrayTypesFromElementStores(method, arrayTypes);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var pairs = new HashSet<(int Object, string Type)>();
        CollectStoredIsInst(method, definitions, typeLocals, pairs);
        var predecessors = SemanticFlow.Predecessors(method);
        var castResults = new HashSet<SemanticStatement>(ReferenceEqualityComparer.Instance);
        var provenCasts = new List<ProvenCast>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (IsClassInit(statement, definitions, typeLocals))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.ConditionalBranch branch
                    && TryCastClassSuccess(
                        branch,
                        new CastClassSite(block, blocks, predecessors, castResults),
                        definitions,
                        typeLocals,
                        pairs,
                        out var success,
                        out var sealedCastObj,
                        out var sealedCastType))
                {
                    if (sealedCastObj is not null && sealedCastType is { } resolvedSealedType)
                    {
                        provenCasts.Add(new ProvenCast(block.Id, success, sealedCastObj, resolvedSealedType));
                    }

                    statements.Add(new SemanticStatement.Branch(success, branch.Evidence));
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.Assign assign
                    && TryArrayNew(
                        assign.Value,
                        ArrayNewTarget(assign.Target, arrayTypes),
                        definitions,
                        typeLocals,
                        out var allocation))
                {
                    statements.Add(assign with { Value = allocation });
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.Expression unused
                    && IsUnusedArrayNew(unused.Value, definitions, typeLocals))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                // 不在赋值右边的建数组（`return new float[] { 0f }`、实参里的 `new T[n]`）：判据是这次调用本身——
                // klass 实参写着 T[]、第二实参是长度——不是它所在语句的形状。
                var inPlace = 0;
                var withArrays = SemanticExpressionRewrite.Statement(statement, expression =>
                {
                    if (!IsUnknownCall(expression, out var candidate)
                        || candidate.Arguments.Length < 2
                        || !IsArrayLength(candidate.Arguments[1], definitions)
                        || !TryArrayNew(expression, new TypeConstraint.Unknown(candidate.Evidence), definitions, typeLocals, out var created))
                    {
                        return expression;
                    }

                    inPlace++;
                    return created;
                });
                if (inPlace > 0)
                {
                    statements.Add(withArrays);
                    folded += inPlace;
                    changed = true;
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var current = folded == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
        current = MarkCastClassResults(current, castResults);
        current = FoldInlinedIsInstSealed(current, layout, typeLocals, ref folded);
        current = FoldInlinedClassCast(
            current,
            layout,
            typeLocals,
            pairs,
            provenCasts,
            ref folded);
        current = ApplyProvenCastClasses(current, provenCasts, layout, ref folded);
        current = FoldInlinedClassChecks(current, layout, typeLocals, ref folded);
        current = FoldInlinedIsInstClass(current, layout, typeLocals, ref folded);
        current = FoldInlinedIsInstSelect(current, layout, typeLocals, ref folded);
        current = FoldHasParentUnsafeExpressions(current, layout, typeLocals, ref folded);
        var replaced = ReplaceCastClass(current, pairs, typeLocals, ref folded);
        replaced = FoldStandaloneIsInst(replaced, typeLocals, ref folded);
        // class_is_assignable_from 的原生结果是 0/1，codegen 写成 `(flag & 1) == 0`。
        // 收成 `as T` 之后必须改成空检查，否则会留下 `(ex as T) & 1`。
        replaced = RewriteAssignableBitTests(replaced, ref folded);
        // FoldStandaloneIsInst 之后才有 `as T`。失败边的
        // `raise_invalid_cast(obj, typeof(T))` 还可能留着表达式语句：
        // 源码的 `as` 不抛，Castclass 的抛已经含在转型里。按同一对 (obj, T) 删掉。
        CollectAsPairs(replaced, pairs);
        replaced = ReplaceCastClass(replaced, pairs, typeLocals, ref folded);
        return folded == 0
            ? new RuntimeHelperCallFoldingResult(method, literalInits)
            : new RuntimeHelperCallFoldingResult(replaced, folded + literalInits);
    }

    /// <summary>
    /// <c>RuntimeHelpers.InitializeArray(new T[n], fieldHandle)</c>。
    /// fieldHandle 是 <c>fieldRefs</c> 里带 RVA 的字段，数据是元素的原始字节
    /// （2020–6000 的 <c>Field::GetData</c> + <c>memcpy</c>）。长度和元素宽度对得上
    /// 才展开成 <c>new T[] { … }</c>。
    /// </summary>
    private static SemanticMethod FoldFieldArrayInitializers(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IFieldInitializerData? fieldData,
        ref int folded)
    {
        if (fieldData is null)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var initializers = new Dictionary<int, (ImmutableArray<SemanticExpression> Elements, ImmutableArray<byte> RawBytes)>();
        var positioned = new Dictionary<(int Block, int Index), (ImmutableArray<SemanticExpression> Elements, ImmutableArray<byte> RawBytes)>();
        var drop = new HashSet<(int Block, int Index)>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block).Distinct())
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    predecessors[successor] = list = [];
                }

                list.Add(block.Id);
            }
        }

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (TryInitializeArray(blocks, predecessors, block.Id, index, definitions, layout, fieldData) is not { } planned)
                {
                    continue;
                }

                if (planned.Assignment is { } assignment)
                {
                    positioned[assignment] = (planned.Elements, planned.RawBytes);
                }
                else
                {
                    initializers[planned.Local] = (planned.Elements, planned.RawBytes);
                }

                drop.Add((block.Id, index));
                folded++;
            }
        }

        if (drop.Count == 0)
        {
            return FoldStaticReadOnlySpanInitializers(method, layout, fieldData, ref folded);
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (drop.Contains((block.Id, index)))
                {
                    changed = true;
                    continue;
                }

                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Value: SemanticExpression.NewArray array } assign
                    && (positioned.TryGetValue((block.Id, index), out var payload)
                        || assign.Target is SemanticExpression.Local local && initializers.TryGetValue(local.Id, out payload)))
                {
                    statements.Add(assign with
                    {
                        Value = array with { Elements = payload.Elements, RawByteElements = payload.RawBytes }
                    });
                    changed = true;
                    continue;
                }

                statements.Add(statement);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return FoldStaticReadOnlySpanInitializers(
            SemanticReachability.KeepReachable(method, rewritten),
            layout,
            fieldData,
            ref folded);
    }

    /// <summary>
    /// C# 7.3+ 的静态只读数据跨度初始化（<c>ReadOnlySpan&lt;T&gt; data = new byte[] { ... };</c>）：
    /// Roslyn 不走 <c>InitializeArray</c>，直接把 RVA 字段指针与元素个数交给 <c>new ReadOnlySpan&lt;T&gt;(void*, int)</c> 或
    /// <c>MemoryMarshal.CreateReadOnlySpan&lt;T&gt;(ref rvaField, int)</c>。按 RVA 字节还原成 <c>new ReadOnlySpan&lt;T&gt;(new T[] { ... })</c>。
    /// </summary>
    private static SemanticMethod FoldStaticReadOnlySpanInitializers(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IFieldInitializerData fieldData,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var localFolded = 0;
        var mapped = SemanticExpressionMap.Map(method, expr =>
        {
            if (expr is SemanticExpression.NewObject
                {
                    ObjectType: { Namespace: "System", Name: var spanName, Arguments: [var elemKey] } spanType,
                    Arguments: [var ptrArg, var lenArg]
                } created
                && spanName.StartsWith("ReadOnlySpan", StringComparison.Ordinal)
                && SemanticConstants.TryInt64(lenArg, out var count)
                && count is > 0 and <= 4096
                && FieldRefIndex(SemanticDefinitions.Deref(ptrArg, definitions)) is { } fieldRef
                && ElementStride(elemKey, layout, fieldData, fieldRef, (int)count) is { } stride
                && stride > 0
                && count <= int.MaxValue / stride
                && fieldData.TryGet(fieldRef, (int)(count * stride), out var bytes)
                && TryDecodeArrayElements(bytes.Span, elemKey, stride, (int)count, layout as IInstanceFieldLookup, method.Method.DeclaringType, created.Evidence) is { } elements)
            {
                localFolded++;
                var arrayType = ManagedArrayType.TryCreate(
                    ManagedArrayType.ConstraintOf(elemKey, created.Evidence, key => (layout as IInstanceFieldLookup)?.IsValueType(key, method.Method.DeclaringType)),
                    out var arrKey)
                    ? new TypeConstraint.ManagedReference(arrKey, created.Evidence)
                    : new TypeConstraint.ManagedReference(null, created.Evidence);
                var arrayLiteral = new SemanticExpression.NewArray(
                    elemKey,
                    new SemanticExpression.Constant((int)count, new TypeConstraint.Integer(32, Signedness.Signed, created.Evidence), created.Evidence),
                    arrayType,
                    created.Evidence)
                {
                    Elements = elements
                };
                return created with
                {
                    Arguments = [arrayLiteral],
                    ParameterTypes = [arrayType]
                };
            }

            return expr;
        });
        folded += localFolded;
        return localFolded == 0 ? method : mapped;
    }

    private static ImmutableArray<SemanticExpression>? TryDecodeArrayElements(
        ReadOnlySpan<byte> bytes,
        TypeKey elementType,
        int stride,
        int length,
        IInstanceFieldLookup? fields,
        TypeKey? context,
        EvidenceSet evidence)
    {
        var elements = ImmutableArray.CreateBuilder<SemanticExpression>(length);
        var isPrimitive = PrimitiveStride(elementType) is not null;
        var isEnum = !isPrimitive
            && fields is not null
            && fields.ValueTypeInstanceFields(elementType, context) is { } layout
            && ValueImageDecoding.IsEnumLayout(layout);

        for (var index = 0; index < length; index++)
        {
            var slice = bytes.Slice(index * stride, stride);
            if (!isPrimitive && !isEnum && fields is not null && fields.IsValueType(elementType, context) is true)
            {
                if (ValueImageDecoding.Whole(elementType, slice, fields, context, evidence) is { } decodedStruct)
                {
                    elements.Add(decodedStruct);
                    continue;
                }

                // 结构体布局不完整且超过 8 字节时放弃（绝不静默产出全 0 整数！）。
                if (stride > 8)
                {
                    return null;
                }
            }

            elements.Add(ElementConstant(slice, elementType, evidence));
        }

        return elements.MoveToImmutable();
    }

    /// <param name="Assignment">分配那一句的位置（目标是形参、或多次赋值的局部时沿直线路径往前找到的）；按单赋值局部找到的为 null。</param>
    private readonly record struct PlannedInitializer(
        int Local,
        ImmutableArray<SemanticExpression> Elements,
        (int Block, int Index)? Assignment = null,
        ImmutableArray<byte> RawBytes = default);

    private static PlannedInitializer? TryInitializeArray(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        int block,
        int position,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IStaticFieldLookup? layout,
        IFieldInitializerData fieldData)
    {
        var statement = blocks[block].Statements[position];
        SemanticExpression? arrayArg = null;
        SemanticExpression? fieldArg = null;
        var call = statement switch
        {
            SemanticStatement.Expression { Value: SemanticExpression.Call called } => called,
            SemanticStatement.Assign { Value: SemanticExpression.Call called } => called,
            _ => null
        };
        if (call is not null && IsInitializeArray(call) && call.Arguments.Length >= 2)
        {
            arrayArg = call.Arguments[0];
            fieldArg = call.Arguments[1];
        }
        else
        {
            // Unity 6000.5+：il2cpp_codegen_runtime_helpers_initialize_array(RuntimeArray*, const Il2CppFieldRvaData&)
            var intrinsic = statement switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.RuntimeIntrinsic intr } => intr,
                SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic intr } => intr,
                _ => null
            };
            if (intrinsic is not null
                && (intrinsic.Operation == RuntimeOperation.InitializeArray
                    || string.Equals(intrinsic.Name, "il2cpp_codegen_runtime_helpers_initialize_array", StringComparison.Ordinal))
                && intrinsic.Arguments.Length >= 2)
            {
                arrayArg = intrinsic.Arguments[0];
                fieldArg = intrinsic.Arguments[1];
            }
        }

        if (arrayArg is null
            || fieldArg is null
            || Allocation(blocks, predecessors, block, position, arrayArg, definitions)
                is not { Allocation: var allocation, Local: var local, Assignment: var assignment }
            || allocation.HasInitializer
            || allocation.Rank is < 1 or > 8
            || !TryTotalArrayLength(allocation, out var length)
            || FieldRefIndex(SemanticDefinitions.Deref(fieldArg, definitions)) is not { } fieldRef
            || ElementStride(allocation.ElementType, layout, fieldData, fieldRef, (int)length) is not { } stride
            || stride <= 0
            || length > int.MaxValue / stride
            || !fieldData.TryGet(fieldRef, (int)(length * stride), out var bytes))
        {
            return null;
        }

        // 大型一维 byte[] 静态表直接以紧致 RawBytes 持有，跳过 15 万+ SemanticExpression.Constant 的多趟分配与扫描。
        if (allocation.Rank == 1
            && stride == 1
            && allocation.ElementType is { Namespace: "System", Name: "Byte" }
            && length > 64)
        {
            return new PlannedInitializer(local, [], assignment, bytes.ToArray().ToImmutableArray());
        }

        if (TryDecodeArrayElements(
                bytes.Span,
                allocation.ElementType,
                stride,
                (int)length,
                layout as IInstanceFieldLookup,
                null,
                allocation.Evidence) is not { } elements)
        {
            return null;
        }

        return new PlannedInitializer(local, elements, assignment);
    }

    private static bool TryTotalArrayLength(SemanticExpression.NewArray allocation, out long total)
    {
        total = 1;
        foreach (var dimension in allocation.Lengths)
        {
            if (!SemanticConstants.TryInt64(dimension, out var extent) || extent <= 0 || total > 262144 / extent)
            {
                total = 0;
                return false;
            }

            total *= extent;
        }

        return total is > 0 and <= 262144;
    }

    private readonly record struct AllocationSite(SemanticExpression.NewArray Allocation, int Local, (int Block, int Index)? Assignment);

    /// <summary>
    /// <c>InitializeArray(a, …)</c> 的 a 是哪次分配：单赋值局部按定义；形参（<c>delays = new float[8]</c> 之后初始化）、多次赋值的局部
    /// （ExponentialBackoff 的 <c>a = delays</c> / <c>a = new float[8]</c> 两路汇合），沿直线路径往前找紧挨着的那次 <c>a = new T[…]</c>：
    /// 同一块里往前、块首之后进唯一的、只通向这一块的前驱，中间不许碰到 a。多维数组按行主序（二维由发射端切行）。
    /// </summary>
    private static AllocationSite? Allocation(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        int block,
        int position,
        SemanticExpression target,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (target is SemanticExpression.Local single
            && definitions.TryGetValue(single.Id, out var created)
            && created is SemanticExpression.NewArray defined)
        {
            return new AllocationSite(defined, single.Id, null);
        }

        if (target is not (SemanticExpression.Local or SemanticExpression.Parameter))
        {
            return null;
        }

        bool Same(SemanticExpression expression) =>
            (expression, target) switch
            {
                (SemanticExpression.Local left, SemanticExpression.Local right) => left.Id == right.Id,
                (SemanticExpression.Parameter left, SemanticExpression.Parameter right) => left.Index == right.Index,
                _ => false
            };

        var visited = new HashSet<int>();
        var index = position - 1;
        while (visited.Add(block))
        {
            var statements = blocks[block].Statements;
            for (; index >= 0; index--)
            {
                if (statements[index] is SemanticStatement.Assign { Target: var assigned, Value: SemanticExpression.NewArray allocation }
                    && Same(assigned))
                {
                    return new AllocationSite(allocation, target is SemanticExpression.Local local ? local.Id : -1, (block, index));
                }

                if (SemanticExpressionWalk.All(statements[index]).Any(Same))
                {
                    return null;
                }
            }

            if (!predecessors.TryGetValue(block, out var previous)
                || previous.Count != 1
                || SemanticReachability.Successors(blocks[previous[0]]).Distinct().Count() != 1)
            {
                return null;
            }

            block = previous[0];
            index = blocks[block].Statements.Length - 1;
        }

        return null;
    }

    private static bool IsInitializeArray(SemanticExpression.Call call) =>
        call.DisplayName is "InitializeArray"
        || call.Method?.Name is "InitializeArray"
        || call.DisplayName.EndsWith(".InitializeArray", StringComparison.Ordinal);

    private static int? FieldRefIndex(SemanticExpression expression)
    {
        var name = expression is SemanticExpression.RuntimeIntrinsic intrinsic
            ? intrinsic.Name
            : null;
        if (name is null)
        {
            return null;
        }

        const string marker = "fieldRef[";
        var start = name.LastIndexOf(marker, StringComparison.Ordinal);
        if (start < 0 || !name.EndsWith(']'))
        {
            return null;
        }

        var digits = name.AsSpan(start + marker.Length, name.Length - start - marker.Length - 1);
        return int.TryParse(digits, System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture, out var index)
            ? index
            : null;
    }

    private static int? ElementStride(
        TypeKey element,
        IStaticFieldLookup? layout,
        IFieldInitializerData fieldData,
        int fieldRef,
        int count)
    {
        if (PrimitiveStride(element) is { } primitive)
        {
            return primitive;
        }

        if (layout is IInstanceFieldLookup fields
            && fields.UnboxedInstanceSize(element) is int sized
            && sized is > 0 and <= 4096)
        {
            return sized;
        }

        int? found = null;
        foreach (var candidate in new[] { 1, 2, 4, 8 })
        {
            if (!fieldData.TryGet(fieldRef, count * candidate, out _))
            {
                continue;
            }

            if (found is not null)
            {
                return null;
            }

            found = candidate;
        }

        return found;
    }

    private static int? PrimitiveStride(TypeKey type) =>
        type.Namespace == "System"
            ? type.Name switch
            {
                "Boolean" or "Byte" or "SByte" => 1,
                "Char" or "Int16" or "UInt16" => 2,
                "Int32" or "UInt32" or "Single" => 4,
                "Int64" or "UInt64" or "Double" => 8,
                _ => null
            }
            : null;

    private static SemanticExpression ElementConstant(
        ReadOnlySpan<byte> bytes,
        TypeKey element,
        EvidenceSet evidence)
    {
        if (element.Namespace == "System" && element.Name == "Single" && bytes.Length == 4)
        {
            return new SemanticExpression.Constant(
                BitConverter.Int32BitsToSingle(BinaryPrimitives.ReadInt32LittleEndian(bytes)),
                new TypeConstraint.Float(32, evidence),
                evidence);
        }

        if (element.Namespace == "System" && element.Name == "Double" && bytes.Length == 8)
        {
            return new SemanticExpression.Constant(
                BitConverter.Int64BitsToDouble(BinaryPrimitives.ReadInt64LittleEndian(bytes)),
                new TypeConstraint.Float(64, evidence),
                evidence);
        }

        if (element.Namespace == "System" && element.Name == "Boolean" && bytes.Length == 1)
        {
            return new SemanticExpression.Constant(bytes[0] != 0, new TypeConstraint.Integer(1, Signedness.Unsigned, evidence), evidence);
        }

        // 元素按自己的符号性解（ECMA-335 的元素类型：u1 / u2 / u4 / u8 / char 无符号）。4 / 8 字节原来一律按有符号读、定型也一律有符号：
        // System.Core AesTransform 的 uint[] 查表里 ≥ 2³¹ 的元素成了 `int.MinValue`、`-671088640`（CS0031，一个文件上千条）。
        var primitive = PrimitiveStride(element) is not null;
        var unsigned = primitive && element.Name is "Byte" or "UInt16" or "UInt32" or "UInt64" or "Char";
        object bits = bytes.Length switch
        {
            1 => element.Name == "SByte" ? (long)(sbyte)bytes[0] : bytes[0],
            2 => element.Name == "Int16"
                ? (long)BinaryPrimitives.ReadInt16LittleEndian(bytes)
                : BinaryPrimitives.ReadUInt16LittleEndian(bytes),
            4 => unsigned ? (long)BinaryPrimitives.ReadUInt32LittleEndian(bytes) : BinaryPrimitives.ReadInt32LittleEndian(bytes),
            8 => unsigned ? BinaryPrimitives.ReadUInt64LittleEndian(bytes) : BinaryPrimitives.ReadInt64LittleEndian(bytes),
            _ => 0L
        };
        var type = primitive
            ? (TypeConstraint)new TypeConstraint.Integer(bytes.Length * 8, unsigned ? Signedness.Unsigned : Signedness.Signed, evidence, IsCharacter: element.Name == "Char")
            : new TypeConstraint.ManagedValue(element, evidence);
        return new SemanticExpression.Constant(bits, type, evidence);
    }

    /// <summary>
    /// <summary>
    /// 结构化之后才合成的 <c>depth &amp;&amp; slot</c> 也走同一套
    /// <c>HasParentUnsafe</c> 认法。认不出就原样返回。
    /// </summary>
    public static SemanticExpression? TryFoldHasParentUnsafe(
        SemanticExpression expression,
        SemanticMethod method,
        IStaticFieldLookup? layout)
    {
        ArgumentNullException.ThrowIfNull(expression);
        return HasParentUnsafeFolder(method, layout)(expression);
    }

    /// <summary>
    /// 全方法的定义表与 TypeInfo 局部只算一次，返回逐个表达式试折的函数。结构化之后那一趟对每个表达式节点都要问一次：
    /// 以前每问一次都把整个方法重扫两遍，几千语句的方法（TextCore TextGenerator.GenerateTextMesh）这一趟就要 37 秒。
    /// </summary>
    public static Func<SemanticExpression, SemanticExpression?> HasParentUnsafeFolder(
        SemanticMethod method,
        IStaticFieldLookup? layout)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var typeLocals = CollectTypeInfoLocals(method);
        return expression => TryHasParentUnsafeBoolean(expression, definitions, typeLocals, layout, out var test)
            ? test
            : null;
    }

    /// <summary>
    /// 懒初始化的 TypeInfo 槽：<c>x = il2cpp_codegen_initialize_runtime_metadata(&amp;T_var)</c> 返回 klass，helper 地址对不上时留成
    /// <c>x = call.unknown(typeof(T))</c>，与 <c>object_new(klass)</c> 同形。两种情况能肯定它是取 klass、不是分配：
    /// T 是数组类型（数组只经 <c>il2cpp_array_new(klass, n)</c> 建，从不 object_new），或 x 被按偏移读过（<c>klass-&gt;cctor_finished</c>
    /// 之类的类字段）。此时 x 就是 <c>typeof(T)</c>，随后的 <c>call.unknown(x, 8)</c> 才能收成 <c>new T[8]</c>。
    /// </summary>
    private static SemanticMethod FoldTypeInfoInitialization(SemanticMethod method, ref int folded)
    {
        var candidates = new Dictionary<int, SemanticExpression>();
        var klassReads = new HashSet<int>();
        var objectUses = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "call.unknown",
                        Arguments: [SemanticExpression.RuntimeIntrinsic { Name: var usage } typeInfo]
                    }
                }
                && usage.StartsWith("metadata.type", StringComparison.Ordinal))
            {
                if (candidates.ContainsKey(target.Id))
                {
                    objectUses.Add(target.Id);
                }
                else
                {
                    candidates[target.Id] = typeInfo;
                }

                continue;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local read, var offset] }
                        when SemanticConstants.TryInt64(offset, out _):
                        klassReads.Add(read.Id);
                        break;
                    case SemanticExpression.Call call:
                        foreach (var local in Locals(call.Receiver).Concat(call.Arguments.SelectMany(Locals)))
                        {
                            objectUses.Add(local);
                        }

                        break;
                    case SemanticExpression.NewObject created:
                        foreach (var local in created.Arguments.SelectMany(Locals))
                        {
                            objectUses.Add(local);
                        }

                        break;
                }
            }

            switch (statement)
            {
                case SemanticStatement.Return { Value: { } returned }:
                    foreach (var local in Locals(returned))
                    {
                        objectUses.Add(local);
                    }

                    break;
                case SemanticStatement.StoreIntrinsic { Arguments: [var stored, ..] }:
                    foreach (var local in Locals(stored))
                    {
                        objectUses.Add(local);
                    }

                    break;
                case SemanticStatement.Assign { Target: not SemanticExpression.Local } fieldWrite:
                    foreach (var local in Locals(fieldWrite.Value))
                    {
                        objectUses.Add(local);
                    }

                    break;
            }
        }

        var replace = candidates
            .Where(entry => !objectUses.Contains(entry.Key)
                && (klassReads.Contains(entry.Key) || IsArrayTypeUsage(entry.Value)))
            .ToDictionary(entry => entry.Key, entry => entry.Value);
        if (replace.Count == 0)
        {
            return method;
        }

        var count = 0;
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                    && replace.TryGetValue(target.Id, out var typeInfo)
                    && assign.Value is SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" })
                {
                    statements[index] = assign with
                    {
                        Target = target with { Type = typeInfo.Type },
                        Value = typeInfo
                    };
                    count++;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        folded += count;
        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);

        static IEnumerable<int> Locals(SemanticExpression? expression) =>
            expression is null
                ? []
                : SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Select(local => local.Id);
    }

    private static bool IsArrayTypeUsage(SemanticExpression typeInfo) =>
        typeInfo is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && (name.EndsWith("[]", StringComparison.Ordinal)
            || name.Contains("[]", StringComparison.Ordinal) && name.StartsWith("metadata.type", StringComparison.Ordinal)
            || typeInfo.Type is TypeConstraint.ManagedReference { Type: { } key } && ManagedArrayType.RankOf(key.Name) >= 1);

    /// <summary>
    /// 懒初始化的字串字面量：2021+ 的 codegen 在字面量槽可能还没填时先调
    /// <c>il2cpp_codegen_initialize_runtime_metadata(&amp;_stringLiteral)</c>，它返回槽里的值。helper 地址对不上时留成
    /// <c>call.unknown("literal")</c>——降级已把槽地址写成字串常量，这次调用就是那个字面量本身。只认"唯一实参是字串常量、
    /// 结果被用"的形状：object_new 吃的是 klass，不会拿字串当实参。
    /// </summary>
    private static SemanticMethod FoldStringLiteralInitialization(SemanticMethod method, ref int folded)
    {
        var count = 0;
        var definitions = SemanticDefinitions.Collect(method);
        var assigns = CollectAssignValues(method);
        SemanticExpression Rewrite(SemanticExpression expression)
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown",
                    Operation: RuntimeOperation.MetadataInit,
                    Arguments: [var only]
                }
                && IsStringLiteralValue(only, definitions, assigns))
            {
                count++;
                return only;
            }

            return expression;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                // 单独成句的已绑定元数据初始化调用（结果没人用）直接删；绝不删未定性用户 call.unknown("...")！
                if (statements[index] is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "call.unknown",
                            Operation: RuntimeOperation.MetadataInit,
                            Arguments: [var unused]
                        }
                    }
                    && IsStringLiteralValue(unused, definitions, assigns))
                {
                    statements.RemoveAt(index);
                    index--;
                    count++;
                    changed = true;
                    continue;
                }

                var next = SemanticExpressionRewrite.Statement(statements[index], Rewrite);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        folded += count;
        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 字面量本身，或只被赋成字面量的局部。codegen 常先把槽写进局部再
    /// <c>il2cpp_codegen_initialize_runtime_metadata(&amp;slot)</c>，helper
    /// 地址对不上时就是 <c>call.unknown(text)</c>。
    /// </summary>
    private static bool IsStringLiteralValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, List<SemanticExpression>> assigns,
        HashSet<int>? visiting = null)
    {
        if (expression is SemanticExpression.Constant { Value: string })
        {
            return true;
        }

        if (expression is not SemanticExpression.Local local)
        {
            return false;
        }

        visiting ??= [];
        if (!visiting.Add(local.Id))
        {
            return false;
        }

        if (definitions.TryGetValue(local.Id, out var defined)
            && IsStringLiteralValue(defined, definitions, assigns, visiting))
        {
            return true;
        }

        // 多条错误路径各写一个字面量时 Collect 不当唯一定义，但每次
        // 赋值仍是字串常量。call.unknown(text) 还是那次 metadata 初始化。
        return assigns.TryGetValue(local.Id, out var values)
            && values.Count > 0
            && values.All(value => IsStringLiteralValue(value, definitions, assigns, visiting));
    }

    private static Dictionary<int, List<SemanticExpression>> CollectAssignValues(SemanticMethod method)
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

        return assigns;
    }

    /// <summary>
    /// 内联的 <c>IsInstSealed</c>：<c>obj-&gt;klass == typeof(T) ? obj : null</c>。
    /// libil2cpp 的快路径就是这次 klass 指针比较；源码写的是 <c>obj as T</c>。
    /// 真臂常被收成 <c>load.compound_part(obj, 0)</c>（指针落在 SIMD 首 lane），
    /// 假臂有时定成 <c>0f</c>，都按形状认，不钉类型名。
    /// </summary>
    private static SemanticMethod FoldInlinedIsInstSealed(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<int, string> typeLocals,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = RewriteIsInst(statement, definitions, typeLocals, layout, ref folded);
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

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 两实参 <c>call.unknown(obj, typeof(T))</c> 是 <c>IsInst</c>，源码是
    /// <c>obj as T</c>。三实参带槽号的是接口 resolve，不能收成 <c>as</c>。
    /// 失败即抛的 Castclass 已经在 <see cref="ReplaceCastClass"/> 收成对象本身。
    /// 值位置上的同形（<c>return (T)call.unknown(x, typeof(T))</c>、
    /// <c>(T)(object)x</c>）也收；单独成句的同形是 raise，留给
    /// <see cref="ReplaceCastClass"/> 按 (obj, T) 对删。
    /// </summary>
    private static SemanticMethod FoldStandaloneIsInst(
        SemanticMethod method,
        IReadOnlyDictionary<int, string> typeLocals,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Expression)
                {
                    statements.Add(statement);
                    continue;
                }

                var count = new FoldCount(folded);
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => FoldIsInstValue(
                        expression,
                        definitions,
                        typeLocals,
                        count));
                folded = count.Value;
                if (next is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.Unary { Operator: "as" or "cast", Type: { } asType }
                    } assign)
                {
                    next = assign with { Target = local with { Type = asType } };
                }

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

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticExpression FoldIsInstValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        FoldCount folded)
    {
        if (!TryStandaloneIsInst(
                expression,
                definitions,
                typeLocals,
                out var obj,
                out var type))
        {
            return expression;
        }

        // obj 是顺着局部看穿出来的；是调用时写回持有它的局部，不能把那次调用再抄一份。
        obj = RegisterLanes.ObjectWord(SemanticForwarding.Forwardable(expression, obj, definitions), expression.Evidence);
        var asType = new TypeConstraint.ManagedReference(type, expression.Evidence);
        folded.Value++;
        if (SharedGenericUseFolding.IsTypeParameter(type))
        {
            return new SemanticExpression.Unary(
                "cast",
                obj,
                asType,
                expression.Evidence.Union(obj.Evidence));
        }

        // castclass 就是 C# 的显式转换 `(T)obj`（失败抛 InvalidCastException）：只返回 obj 会把 T 丢掉，
        // 接口转换之后的接口调用、foreach 的元素转换之后的虚调用都解不出目标。
        if (expression is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.CastClass })
        {
            return new SemanticExpression.Unary(
                "cast",
                obj,
                asType,
                expression.Evidence.Union(obj.Evidence));
        }

        return new SemanticExpression.Unary(
            "as",
            obj,
            asType,
            expression.Evidence.Union(obj.Evidence));
    }

    private sealed class FoldCount(int value)
    {
        public int Value = value;
    }

    /// <summary>
    /// 已经折成 <c>obj as T</c> / <c>(T)obj</c> 的对，和内联 Castclass 记下的 (obj, T) 是同一事实。
    /// 失败边还挂着的 <c>raise_invalid_cast</c> 按这对删。
    /// </summary>
    private static void CollectAsPairs(
        SemanticMethod method,
        HashSet<(int Object, string Type)> pairs)
    {
        var definitions = SemanticDefinitions.Collect(method);
        foreach (var expression in method.Blocks
                     .SelectMany(block => block.Statements)
                     .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is not SemanticExpression.Unary
                {
                    Operator: "as" or "cast",
                    Type: TypeConstraint.ManagedReference { Type: { } type }
                } cast)
            {
                continue;
            }

            if (!string.IsNullOrEmpty(type.FullName))
            {
                RememberPair(pairs, cast.Operand, type.FullName, definitions);
            }

            if (!string.IsNullOrEmpty(type.Name))
            {
                RememberPair(pairs, cast.Operand, type.Name, definitions);
            }
        }
    }

    /// <summary>
    /// 内联的 <c>IsInstClass</c> / <c>CastclassClass</c>：
    /// <c>if (obj-&gt;klass-&gt;typeHierarchyDepth &lt; T-&gt;typeHierarchyDepth) raise</c>
    /// 再 <c>if (obj-&gt;klass-&gt;typeHierarchy[T.depth-1] != T) raise</c>。
    /// 偏移来自画像，不是写死的 304/200。失败边仍走
    /// <see cref="IsCastClassHelperBlock"/>。
    /// </summary>
    private sealed record ProvenCast(int BlockId, int SuccessBlockId, SemanticExpression Obj, TypeKey TargetType);

    private static SemanticMethod FoldInlinedClassCast(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs,
        List<ProvenCast> provenCasts,
        ref int folded)
    {
        if (layout?.TypeHierarchyDisplacement is not { } hierarchy
            || layout.TypeHierarchyDepthDisplacement is not { } depth
            || layout.PointerSize is not { } pointerSize
            || pointerSize <= 0)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var reaching = ReachingTypeLocals(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault()
                    is not SemanticStatement.ConditionalBranch branch
                || !TryInlinedClassCastSuccess(
                    branch,
                    blocks,
                    BlockDefinitions(definitions, block),
                    ScopedTypeLocals(block, typeLocals, reaching.GetValueOrDefault(block.Id)),
                    pairs,
                    depth,
                    hierarchy,
                    pointerSize,
                    out var success,
                    out var castObj,
                    out var castType))
            {
                continue;
            }

            if (castObj is not null && castType is { } resolvedType)
            {
                provenCasts.Add(new ProvenCast(block.Id, success, castObj, resolvedType));
            }

            folded++;
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                [
                    .. block.Statements[..^1],
                    new SemanticStatement.Branch(success, branch.Evidence)
                ],
                block.ExceptionSuccessors);
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 内联 <c>castclass</c>（含密封精确比对与 <c>typeHierarchy</c> 深度/槽比对，及其外层 <c>if (x == null) goto join else check</c> 菱形）
    /// 删掉抛异常边后，不能把已证明的目标类型 <c>T</c> 一并扔掉：在锚点块显式物化 <c>t = (T)obj</c> 并把锚点严格支配区域内对 <c>obj</c>
    /// 的后续读取改绑到 <c>t : ref T</c>，既保留运行期 <c>InvalidCastException</c> 语义，又让下游访问路径解出派生类字段。
    /// </summary>
    private static SemanticMethod ApplyProvenCastClasses(
        SemanticMethod method,
        List<ProvenCast> provenCasts,
        IStaticFieldLookup? layout,
        ref int folded)
    {
        if (provenCasts.Count == 0)
        {
            return method;
        }

        var fieldLookup = layout as IInstanceFieldLookup;
        var assignedLocals = new Dictionary<int, int>();
        var assignedParams = new HashSet<int>();
        var nextLocalId = 1;
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc })
            {
                assignedLocals[loc.Id] = assignedLocals.GetValueOrDefault(loc.Id) + 1;
            }
            else if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Parameter p })
            {
                assignedParams.Add(p.Index);
            }

            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.Local anyLoc
                    && anyLoc.Id < SemanticLocalRenumbering.NestedBase
                    && anyLoc.Id >= nextLocalId)
                {
                    nextLocalId = anyLoc.Id + 1;
                }
            }
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var byBlock = new Dictionary<int, ProvenCast>();
        foreach (var cast in provenCasts)
        {
            if (blocks.ContainsKey(cast.BlockId))
            {
                byBlock[cast.BlockId] = cast;
            }
        }

        if (byBlock.Count == 0)
        {
            return method;
        }

        // 合并连续两步的同 (obj, T) 检查链（如 depth 检查块 → hierarchy 检查块）。
        var consumedAsContinuation = new HashSet<int>();
        foreach (var cast in byBlock.Values)
        {
            if (byBlock.TryGetValue(cast.SuccessBlockId, out var nextCast)
                && SameCastSubject(cast.Obj, nextCast.Obj)
                && TypeKey.SameDefinition(cast.TargetType, nextCast.TargetType))
            {
                consumedAsContinuation.Add(nextCast.BlockId);
            }
        }

        var chains = new List<(int EntryBlock, int LastCheckBlock, int ExitBlock, SemanticExpression Obj, TypeKey TargetType)>();
        foreach (var cast in byBlock.Values)
        {
            if (consumedAsContinuation.Contains(cast.BlockId))
            {
                continue;
            }

            var lastCheck = cast.BlockId;
            var exit = cast.SuccessBlockId;
            var guard = 0;
            while (guard++ < 4
                && byBlock.TryGetValue(exit, out var nextCast)
                && SameCastSubject(cast.Obj, nextCast.Obj)
                && TypeKey.SameDefinition(cast.TargetType, nextCast.TargetType))
            {
                lastCheck = nextCast.BlockId;
                exit = nextCast.SuccessBlockId;
            }

            chains.Add((cast.BlockId, lastCheck, exit, cast.Obj, cast.TargetType));
        }

        var changedAny = false;
        foreach (var (entryBlockId, lastCheckBlockId, exitBlockId, rawObj, targetType) in chains)
        {
            var obj = PeelConversions(rawObj);
            if (obj is not (SemanticExpression.Local or SemanticExpression.Parameter)
                || string.IsNullOrEmpty(targetType.Name)
                || targetType is { Namespace: "System", Name: "Object" }
                || SharedGenericUseFolding.IsTypeParameter(targetType)
                || fieldLookup?.IsValueType(targetType) == true)
            {
                continue;
            }

            if (obj is SemanticExpression.Local objLoc && assignedLocals.GetValueOrDefault(objLoc.Id) > 1
                || obj is SemanticExpression.Parameter objParam && assignedParams.Contains(objParam.Index))
            {
                continue;
            }

            if (obj.Type is TypeConstraint.ManagedReference { Type: { } already }
                && TypeKey.SameDefinition(already, targetType))
            {
                continue;
            }

            var currentBlocks = method.Blocks.ToDictionary(b => b.Id);
            if (!currentBlocks.ContainsKey(entryBlockId))
            {
                continue;
            }

            var preds = SemanticFlow.Predecessors(method);
            int anchorBlockId;
            int targetNextBlockId;
            var isNullDiamond = TryFindNullBypassGuard(
                entryBlockId,
                exitBlockId,
                obj,
                currentBlocks,
                preds,
                out var nullGuardBlockId,
                out var joinBlockId);
            if (isNullDiamond)
            {
                anchorBlockId = nullGuardBlockId;
                targetNextBlockId = joinBlockId;
            }
            else
            {
                // 非 null-diamond 路径在检查链末尾块落位转型赋值，既不跳过中间块里可能夹带的语句，
                // 也保持各检查块的顺序结构（depth → hierarchy → success）。
                anchorBlockId = lastCheckBlockId;
                targetNextBlockId = exitBlockId;
            }

            if (!currentBlocks.TryGetValue(anchorBlockId, out var anchorBlock)
                || anchorBlock.Statements.IsDefaultOrEmpty
                || anchorBlock.Statements[^1] is not (SemanticStatement.Branch or SemanticStatement.ConditionalBranch))
            {
                continue;
            }

            var castConstraint = new TypeConstraint.ManagedReference(targetType, obj.Evidence);
            var castLocal = new SemanticExpression.Local(
                nextLocalId++,
                obj is SemanticExpression.Local l ? l.PreferredName : null,
                castConstraint,
                obj.Evidence);
            var castAssign = new SemanticStatement.Assign(
                castLocal,
                new SemanticExpression.Unary("cast", obj, castConstraint, obj.Evidence),
                obj.Evidence);

            // 预演锚点改写与可达裁剪，核验锚点严格支配区域里确实存在对 obj 的读取后再提交，绝不制造未使用的死转型局部。
            var trialRewritten = new Dictionary<int, SemanticBlock>
            {
                [anchorBlockId] = new SemanticBlock(
                    anchorBlockId,
                    [
                        .. anchorBlock.Statements[..^1],
                        castAssign,
                        new SemanticStatement.Branch(targetNextBlockId, anchorBlock.Statements[^1].Evidence)
                    ],
                    anchorBlock.ExceptionSuccessors)
            };
            var trialMethod = SemanticReachability.KeepReachable(method, trialRewritten);
            var dominators = SemanticDominators.Compute(trialMethod);

            var replacedInDominated = new Dictionary<int, SemanticBlock>();
            var readReplacements = 0;
            foreach (var block in trialMethod.Blocks)
            {
                if (block.Id == anchorBlockId || !dominators.Dominates(anchorBlockId, block.Id))
                {
                    continue;
                }

                var stmts = block.Statements.ToBuilder();
                var blockChanged = false;
                for (var i = 0; i < stmts.Count; i++)
                {
                    var nextStmt = SemanticExpressionRewrite.Statement(stmts[i], expr =>
                    {
                        if (SameCastSubject(expr, obj))
                        {
                            readReplacements++;
                            return castLocal;
                        }

                        return expr;
                    });
                    if (!ReferenceEquals(nextStmt, stmts[i]))
                    {
                        stmts[i] = nextStmt;
                        blockChanged = true;
                    }
                }

                if (blockChanged)
                {
                    replacedInDominated[block.Id] = new SemanticBlock(block.Id, stmts.ToImmutable(), block.ExceptionSuccessors);
                }
            }

            if (readReplacements == 0)
            {
                continue;
            }

            method = SemanticReachability.KeepReachable(trialMethod, replacedInDominated);
            folded++;
            changedAny = true;
        }

        return changedAny ? method : method;

        static bool SameCastSubject(SemanticExpression left, SemanticExpression right) =>
            (left, right) switch
            {
                (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
                (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
                _ => false
            };

        static int FollowEmptyBranches(int startBlockId, IReadOnlyDictionary<int, SemanticBlock> allBlocks)
        {
            var cur = startBlockId;
            for (var hop = 0; hop < 4; hop++)
            {
                if (allBlocks.TryGetValue(cur, out var blk)
                    && blk.Statements is [SemanticStatement.Branch { TargetBlock: var next }]
                    && next != cur)
                {
                    cur = next;
                    continue;
                }

                break;
            }

            return cur;
        }

        static bool TryFindNullBypassGuard(
            int checkEntryBlockId,
            int checkExitBlockId,
            SemanticExpression obj,
            IReadOnlyDictionary<int, SemanticBlock> allBlocks,
            Dictionary<int, List<int>> preds,
            out int guardBlockId,
            out int joinBlockId)
        {
            guardBlockId = 0;
            joinBlockId = 0;
            var cur = checkEntryBlockId;
            for (var hop = 0; hop < 3; hop++)
            {
                if (!preds.TryGetValue(cur, out var incoming) || incoming.Count != 1)
                {
                    return false;
                }

                var predId = incoming[0];
                if (!allBlocks.TryGetValue(predId, out var predBlock))
                {
                    return false;
                }

                if (predBlock.Statements is [SemanticStatement.Branch { TargetBlock: var next }] && next == cur)
                {
                    cur = predId;
                    continue;
                }

                if (predBlock.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch condBranch
                    || !TryObjectNullTest(condBranch, out var tested, out var whenNull, out var whenNotNull)
                    || whenNotNull != cur
                    || !SameCastSubject(PeelConversions(tested), obj))
                {
                    return false;
                }

                var nullDest = FollowEmptyBranches(whenNull, allBlocks);
                var okDest = FollowEmptyBranches(checkExitBlockId, allBlocks);
                if (nullDest != okDest)
                {
                    return false;
                }

                guardBlockId = predId;
                joinBlockId = nullDest;
                return true;
            }

            return false;
        }
    }

    /// <summary>
    /// 内联的 <c>IsInstClass</c>（<c>obj is T</c> / <c>obj as T</c> 后接判空），libil2cpp 2020–6000 的
    /// <c>ClassInlines::HasParentUnsafe</c> 就两句：
    /// <c>klass-&gt;typeHierarchyDepth &gt;= T-&gt;typeHierarchyDepth &amp;&amp; klass-&gt;typeHierarchy[T.depth - 1] == T</c>。
    /// 编成两条分支：深度不够 → 失败块；深度够 → 再比 <c>typeHierarchy</c> 槽，不等 → 同一个失败块。
    /// 与 <see cref="FoldInlinedClassCast"/> 的差别只在失败边不是抛异常而是普通续流，所以它没法靠
    /// 助手块认；这里靠"两条失败边落在同一块"认。收成一条分支
    /// <c>if ((obj as T) != null) 成功 else 失败</c>，发射层写成 <c>obj is T</c>。
    /// 第二块里除分支外只许有纯赋值（地址算术、类型槽读），搬到第一块里让它们变成死代码。
    /// 偏移来自画像，不是写死的。
    /// </summary>
    private static SemanticMethod FoldInlinedIsInstClass(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<int, string> methodTypeLocals,
        ref int folded)
    {
        if (layout?.TypeHierarchyDisplacement is not { } hierarchy
            || layout.TypeHierarchyDepthDisplacement is not { } depth
            || layout.PointerSize is not { } pointerSize
            || pointerSize <= 0)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, int>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                predecessors[successor] = predecessors.GetValueOrDefault(successor) + 1;
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var reaching = ReachingTypeLocals(method);
        foreach (var block in method.Blocks)
        {
            var typeLocals = ScopedTypeLocals(block, methodTypeLocals, reaching.GetValueOrDefault(block.Id));
            // 多个 catch 子句 / switch 各臂复用同一枚寄存器（`x8 = typeHierarchy[…]` 各写一次）：全局定义表没有它，
            // 但在本块与紧随的 typeHierarchy 块里，块内最后一次赋值就是分支读到的值。
            var blockDefinitions = BlockDefinitions(definitions, block);
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || !TryDepthTest(branch, blockDefinitions, typeLocals, depth, out var obj, out var typeName, out var deepBlock, out var shallowBlock)
                || deepBlock == shallowBlock
                || predecessors.GetValueOrDefault(deepBlock) != 1
                || !blocks.TryGetValue(deepBlock, out var hierarchyBlock)
                || !hierarchyBlock.ExceptionSuccessors.IsEmpty
                || hierarchyBlock.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch hierarchyBranch)
            {
                continue;
            }

            var armDefinitions = BlockDefinitions(blockDefinitions, hierarchyBlock);
            if (!TryHierarchyTest(hierarchyBranch, armDefinitions, typeLocals, hierarchy, pointerSize, out var hierarchyObj, out var hierarchyType, out var okBlock, out var mismatchBlock)
                // 两条失败边要落到同一处。中间可以隔着只含一条 goto 的空跳板，
                // 也可以隔着循环回边的 φ 拷贝（各失败边各写一份相同的寄存器，再 goto 同一块）。
                || !FailuresConverge(shallowBlock, mismatchBlock, blocks)
                || okBlock == mismatchBlock
                || !string.Equals(typeName, hierarchyType, StringComparison.Ordinal)
                || !SameObject(obj, hierarchyObj, armDefinitions)
                || !hierarchyBlock.Statements[..^1].All(IsPureAssignment)
                || !TryTypeKeyFromName(branch, blockDefinitions, typeLocals, depth, typeName, out var type)
                || IsPrimitive(type))
            {
                continue;
            }

            var evidence = branch.Evidence.Union(hierarchyBranch.Evidence);
            var asType = new TypeConstraint.ManagedReference(type, evidence);
            // 第二块并进第一块后排在深度检查之前。`r = select(槽 == T, obj, 0)` 在那里会先读 typeHierarchy[T.depth - 1]
            // （深度不够时越界）；它只在 as 成功的那条路上被用到，那里它就是 obj as T——按值写成 as，不留预读。
            var moved = hierarchyBlock.Statements[..^1]
                .Select(statement => AsSelect(statement, obj, typeName, asType, armDefinitions, typeLocals, hierarchy, pointerSize))
                .ToArray();
            var test = new SemanticExpression.Binary(
                "!=",
                new SemanticExpression.Unary("as", obj, asType, evidence),
                new SemanticExpression.Constant(null, asType, evidence),
                new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
                evidence);
            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                [
                    .. block.Statements[..^1],
                    .. moved,
                    new SemanticStatement.ConditionalBranch(test, okBlock, shallowBlock, evidence)
                ],
                block.ExceptionSuccessors);
            folded++;
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary><c>r = select(klass(obj)-&gt;typeHierarchy[T.depth - 1] == T, obj, 0)</c>（或反过来的极性）就是 <c>r = obj as T</c>。</summary>
    private static SemanticStatement AsSelect(
        SemanticStatement statement,
        SemanticExpression obj,
        string typeName,
        TypeConstraint asType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long hierarchyOffset,
        long pointerSize)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local,
                Value: SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var condition, var whenTrue, var whenFalse] }
            } assign
            || !TryHierarchyCondition(condition, definitions, typeLocals, hierarchyOffset, pointerSize, out var tested, out var testedType, out var equalIsTrue)
            || !string.Equals(testedType, typeName, StringComparison.Ordinal)
            || !SameObject(tested, obj, definitions))
        {
            return statement;
        }

        var (selected, other) = equalIsTrue ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
        return IsZeroConstant(other) && SameObject(selected, obj, definitions)
            ? assign with { Value = new SemanticExpression.Unary("as", obj, asType, assign.Evidence) }
            : statement;
    }

    /// <summary><c>depth(obj) &lt; depth(T)</c> 四种极性；给出"深度不够"走的块与"够"走的块。</summary>
    private static bool TryDepthTest(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long depthOffset,
        out SemanticExpression obj,
        out string typeName,
        out int deepBlock,
        out int shallowBlock)
    {
        obj = default!;
        typeName = "";
        deepBlock = 0;
        shallowBlock = 0;
        var condition = PeelConversions(branch.Condition);
        if (condition is not SemanticExpression.Binary { Operator: "<" or ">" or "lt" or "gt" or "<=" or ">=" or "le" or "ge" } comparison)
        {
            return false;
        }

        var left = PeelConversions(comparison.Left);
        var right = PeelConversions(comparison.Right);
        if (!TryOffsetLoad(left, depthOffset, definitions, out var leftBasis)
            || !TryOffsetLoad(right, depthOffset, definitions, out var rightBasis))
        {
            return false;
        }

        var leftIsType = TryTypeName(leftBasis, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(rightBasis, definitions, typeLocals, out var rightType);
        bool objShallowerIsTrue;
        if (leftIsType && !rightIsType && TryHierarchyObject(rightBasis, definitions, typeLocals, out obj))
        {
            // T.depth  op  obj.depth：obj 更浅 ⇔ T.depth > obj.depth
            typeName = leftType;
            objShallowerIsTrue = comparison.Operator is ">" or "gt" or ">=" or "ge";
        }
        else if (rightIsType && !leftIsType && TryHierarchyObject(leftBasis, definitions, typeLocals, out obj))
        {
            typeName = rightType;
            objShallowerIsTrue = comparison.Operator is "<" or "lt" or "<=" or "le";
        }
        else
        {
            return false;
        }

        // `<=` / `>=` 的边界处理与 `<` / `>` 一致：HasParentUnsafe 用的是 `>=`，取反就是 `<`。
        shallowBlock = objShallowerIsTrue ? branch.TrueBlock : branch.FalseBlock;
        deepBlock = objShallowerIsTrue ? branch.FalseBlock : branch.TrueBlock;
        return true;
    }

    /// <summary><c>klass-&gt;typeHierarchy[T.depth - 1] == T</c> 两种极性；给出相等走的块与不等走的块。</summary>
    private static bool TryHierarchyTest(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression obj,
        out string typeName,
        out int equalBlock,
        out int mismatchBlock)
    {
        obj = default!;
        typeName = "";
        equalBlock = 0;
        mismatchBlock = 0;
        if (!TryHierarchyCondition(branch.Condition, definitions, typeLocals, hierarchyOffset, pointerSize, out obj, out typeName, out var equalIsTrue))
        {
            return false;
        }

        mismatchBlock = equalIsTrue ? branch.FalseBlock : branch.TrueBlock;
        equalBlock = equalIsTrue ? branch.TrueBlock : branch.FalseBlock;
        return true;
    }

    /// <summary><c>klass-&gt;typeHierarchy[T.depth - 1] == T</c> 作为一个布尔表达式（分支条件或 select 的条件）。</summary>
    private static bool TryHierarchyCondition(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression obj,
        out string typeName,
        out bool equalIsTrue)
    {
        obj = default!;
        typeName = "";
        equalIsTrue = false;
        condition = PeelConditionCode(PeelConversions(condition), definitions);
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" } comparison)
        {
            return false;
        }

        var left = PeelConversions(comparison.Left);
        var right = PeelConversions(comparison.Right);
        var leftIsType = TryTypeName(left, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(right, definitions, typeLocals, out var rightType);
        if (leftIsType == rightIsType)
        {
            return false;
        }

        typeName = leftIsType ? leftType : rightType;
        var slot = leftIsType ? right : left;
        if (!ContainsOffsetLoad(slot, hierarchyOffset, definitions, 0)
            || !ContainsNegativePointerLoad(slot, pointerSize, definitions, 0)
            || !TryFindHierarchyObject(slot, hierarchyOffset, definitions, typeLocals, out obj))
        {
            return false;
        }

        equalIsTrue = comparison.Operator is "==" or "eq";
        return true;
    }

    /// <summary>
    /// 条件码还没折成比较时的形状：<c>arm64.condition.eq(nzcv)</c>，<c>nzcv = (a compare b)</c>。
    /// 折成 <c>a == b</c> / <c>a != b</c>；别的条件码不认。
    /// </summary>
    private static SemanticExpression PeelConditionCode(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (condition is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.condition.eq" or "arm64.condition.ne",
                Arguments: [var flags]
            } code)
        {
            return condition;
        }

        var compare = flags is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var definition)
            ? definition
            : flags;
        return compare is SemanticExpression.Binary { Operator: "compare" } binary
            ? new SemanticExpression.Binary(
                code.Name.EndsWith(".eq", StringComparison.Ordinal) ? "==" : "!=",
                binary.Left,
                binary.Right,
                new TypeConstraint.Integer(1, Signedness.Unsigned, code.Evidence),
                code.Evidence)
            : condition;
    }

    /// <summary>
    /// 内联 <c>IsInstClass</c> 的 select 形：<c>obj as T</c> 的结果直接当值用（传参、赋字段）而不是紧接着判空时，
    /// 编译器把第二步比对编成 <c>csel</c>：
    /// <code>
    /// if (klass-&gt;typeHierarchyDepth &gt;= T-&gt;typeHierarchyDepth) r = (klass-&gt;typeHierarchy[T.depth-1] == T) ? obj : null;
    /// else r = null;
    /// </code>
    /// 深度不够那条边赋的 null 与 <c>as</c> 语义一致，整个钻石就是 <c>r = obj as T</c>。前面常还有一层
    /// <c>if (obj == null) r = null</c>——<c>null as T</c> 也是 null，同样并掉。偏移来自画像。
    /// </summary>
    private static readonly bool s_traceIsInst = Environment.GetEnvironmentVariable("IL2CPP_TRACE_ISINST") == "1";

    private static readonly IReadOnlyDictionary<int, SemanticExpression> s_emptyDefinitions =
        new Dictionary<int, SemanticExpression>();

    private static SemanticMethod FoldInlinedIsInstSelect(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<int, string> methodTypeLocals,
        ref int folded)
    {
        if (layout?.TypeHierarchyDisplacement is not { } hierarchy
            || layout.TypeHierarchyDepthDisplacement is not { } depth
            || layout.PointerSize is not { } pointerSize
            || pointerSize <= 0)
        {
            return method;
        }

        for (var round = 0; round < 2; round++)
        {
            var methodDefinitions = SemanticDefinitions.Collect(method);
            var blocks = method.Blocks.ToDictionary(block => block.Id);
            var predecessors = new Dictionary<int, int>();
            foreach (var block in method.Blocks)
            {
                foreach (var successor in SemanticReachability.Successors(block))
                {
                    predecessors[successor] = predecessors.GetValueOrDefault(successor) + 1;
                }
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            var reaching = ReachingTypeLocals(method);
            foreach (var block in method.Blocks)
            {
                if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch)
                {
                    continue;
                }

                var typeLocals = ScopedTypeLocals(block, methodTypeLocals, reaching.GetValueOrDefault(block.Id));
                var definitions = BlockDefinitions(methodDefinitions, block);
                // 第一步：深度比较 + select。
                if (s_traceIsInst
                    && TryDepthTest(branch, definitions, typeLocals, depth, out var traceObj, out var traceType, out var traceDeep, out var traceShallow))
                {
                    var traceBlock = blocks.GetValueOrDefault(traceDeep);
                    Console.Error.WriteLine(
                        $"[isinst] B{block.Id} depth-test obj={traceObj} type={traceType} deep=B{traceDeep} shallow=B{traceShallow} "
                        + $"deepPreds={predecessors.GetValueOrDefault(traceDeep)} deepTail={traceBlock?.Statements.LastOrDefault()} "
                        + $"select={(traceBlock is not null && TrySelectArm(traceBlock, definitions, typeLocals, hierarchy, pointerSize, out _, out var so, out var st, out var sj, out _) ? $"ok obj={so} type={st} join=B{sj}" : "no")}");
                }

                // select 臂赋的可能是另一个 SSA 局部（`r' = select(…)`），随后经 φ 拷贝块 `r = r'; goto J` 汇合，
                // 空臂直接 `r = 0; goto J`。看穿那一层拷贝，最终写的是汇合局部 r。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var obj, out var typeName, out var deepBlock, out var shallowBlock)
                    && deepBlock != shallowBlock
                    && predecessors.GetValueOrDefault(deepBlock) == 1
                    && blocks.TryGetValue(deepBlock, out var selectBlock)
                    && selectBlock.ExceptionSuccessors.IsEmpty
                    && TrySelectArm(selectBlock, BlockDefinitions(definitions, selectBlock), typeLocals, hierarchy, pointerSize, out var target, out var selectObj, out var selectType, out var join, out var nullFallback)
                    && IsZeroConstant(nullFallback)
                    && string.Equals(typeName, selectType, StringComparison.Ordinal)
                    && SameObject(obj, selectObj, BlockDefinitions(definitions, selectBlock))
                    && TryJoinThroughCopy(join, blocks, target, predecessors, out var joinLocal, out var realJoin)
                    && TryNullArm(shallowBlock, blocks, joinLocal, out var nullJoin)
                    && nullJoin == realJoin
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, typeName, out var type)
                    && !IsPrimitive(type))
                {
                    var evidence = branch.Evidence;
                    var asType = new TypeConstraint.ManagedReference(type, evidence);
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. selectBlock.Statements[..^2],
                            new SemanticStatement.Assign(
                                joinLocal with { Type = asType },
                                new SemanticExpression.Unary("as", obj, asType, evidence),
                                evidence),
                            new SemanticStatement.Branch(realJoin, evidence)
                        ],
                        block.ExceptionSuccessors);
                    // 空臂的 `r = 0` 是寄存器宽整数；r 现在是引用，两处定型不一致会被后面按类型拆成两个局部。
                    // 别的路径上给 r 赋的 0（对象为空那条、根本没走到 as 那条）同样是 null。
                    RetypeNullArm(shallowBlock, blocks, joinLocal, asType, rewritten);
                    RetypeZeroAssignments(method, joinLocal, asType, rewritten);
                    folded++;
                    continue;
                }

                // 失败臂不是 null，而是同一个后备值：`r = (obj as T) ?? fallback`。
                // `value as List<T> ?? defaultValue` 就是这个菱形，2020–6000 的 IsInstClass 都这样。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var fallObj, out var fallTypeName, out var fallDeep, out var fallShallow)
                    && fallDeep != fallShallow
                    && predecessors.GetValueOrDefault(fallDeep) == 1
                    && blocks.TryGetValue(fallDeep, out var fallSelect)
                    && fallSelect.ExceptionSuccessors.IsEmpty
                    && TrySelectArm(fallSelect, BlockDefinitions(definitions, fallSelect), typeLocals, hierarchy, pointerSize, out var fallTarget, out var fallSelectObj, out var fallSelectType, out var fallJoin, out var fallback)
                    && !IsZeroConstant(fallback)
                    && string.Equals(fallTypeName, fallSelectType, StringComparison.Ordinal)
                    && SameObject(fallObj, fallSelectObj, BlockDefinitions(definitions, fallSelect))
                    && TryJoinThroughCopy(fallJoin, blocks, fallTarget, predecessors, out var fallJoinLocal, out var fallRealJoin)
                    && TryFallbackArm(fallShallow, blocks, fallJoinLocal, fallback, out var fallNullJoin)
                    && fallNullJoin == fallRealJoin
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, fallTypeName, out var fallType)
                    && !IsPrimitive(fallType))
                {
                    var evidence = branch.Evidence;
                    var asType = new TypeConstraint.ManagedReference(fallType, evidence);
                    var coalesced = new SemanticExpression.Binary(
                        "??",
                        new SemanticExpression.Unary("as", fallObj, asType, evidence),
                        fallback,
                        asType,
                        evidence);
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. fallSelect.Statements[..^2],
                            new SemanticStatement.Assign(
                                fallJoinLocal with { Type = asType },
                                coalesced,
                                evidence),
                            new SemanticStatement.Branch(fallRealJoin, evidence)
                        ],
                        block.ExceptionSuccessors);
                    folded++;
                    continue;
                }

                // 布尔形：深度够 → r = (槽 == T) ? 1 : 0（或直接 r = 槽 == T），深度不够 → r = 0。
                // 源码是 `obj is T`，不是 `obj as T`。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var boolObj, out var boolTypeName, out var boolDeep, out var boolShallow)
                    && boolDeep != boolShallow
                    && predecessors.GetValueOrDefault(boolDeep) == 1
                    && blocks.TryGetValue(boolDeep, out var boolBlock)
                    && boolBlock.ExceptionSuccessors.IsEmpty
                    && TryBooleanSelectArm(boolBlock, BlockDefinitions(definitions, boolBlock), typeLocals, hierarchy, pointerSize, out var boolTarget, out var boolSelectObj, out var boolSelectType, out var boolJoin)
                    && string.Equals(boolTypeName, boolSelectType, StringComparison.Ordinal)
                    && SameObject(boolObj, boolSelectObj, BlockDefinitions(definitions, boolBlock))
                    && TryJoinThroughCopy(boolJoin, blocks, boolTarget, predecessors, out var boolJoinLocal, out var boolRealJoin)
                    && TryNullArm(boolShallow, blocks, boolJoinLocal, out var boolNullJoin)
                    && boolNullJoin == boolRealJoin
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, boolTypeName, out var boolType)
                    && !IsPrimitive(boolType))
                {
                    var evidence = branch.Evidence;
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. KeepPureAssignsExcept(boolBlock, boolTarget),
                            new SemanticStatement.Assign(
                                boolJoinLocal,
                                TypeIsTest(boolObj, boolType, evidence),
                                evidence),
                            new SemanticStatement.Branch(boolRealJoin, evidence)
                        ],
                        block.ExceptionSuccessors);
                    folded++;
                    continue;
                }

                // 布尔结果插进了后续用户分支：深度够的块先写
                // dest = (slot == T)，结尾却是 `if (b == null)`，深度不够那侧
                // 是同一条件（可取反）再给 dest 赋 0。libil2cpp 把下一个
                // 比较排进了 HasParentUnsafe 菱形。dest 已经是 `obj is T`，
                // 始终走深边的用户尾即可，浅边只是 dest=0 的副本。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var interObj, out var interTypeName, out var interDeep, out var interShallow)
                    && interDeep != interShallow
                    && predecessors.GetValueOrDefault(interDeep) == 1
                    && blocks.TryGetValue(interDeep, out var interBlock)
                    && interBlock.ExceptionSuccessors.IsEmpty
                    && interBlock.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch interTail
                    && TryBooleanHierarchyAssign(
                        interBlock,
                        BlockDefinitions(definitions, interBlock),
                        typeLocals,
                        hierarchy,
                        pointerSize,
                        out var interTarget,
                        out var interSelectObj,
                        out var interSelectType)
                    && string.Equals(interTypeName, interSelectType, StringComparison.Ordinal)
                    && SameObject(interObj, interSelectObj, BlockDefinitions(definitions, interBlock))
                    && ShallowRegionIsInterleaved(
                        interShallow,
                        interDeep,
                        interTail,
                        blocks,
                        BlockDefinitions(definitions, interBlock))
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, interTypeName, out var interType)
                    && !IsPrimitive(interType))
                {
                    var evidence = branch.Evidence;
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            new SemanticStatement.Assign(
                                interTarget,
                                TypeIsTest(interObj, interType, evidence),
                                evidence),
                            interTail
                        ],
                        block.ExceptionSuccessors);
                    folded++;
                    continue;
                }

                // 引用结果插进了后续用户分支：深度够的块写 r = select(槽 == T, obj, null)，结尾却是下一个用户比较
                // （`Text text = texts[0]` 内联的 as 之后紧跟 `if (alertButton != null)`）；深度不够那侧是同一比较（可取反），
                // 那条路上 r 是 null（φ 拷贝赋 0）。r 已经是 `obj as T`，始终走深边的用户尾即可。
                if (TryDepthTest(branch, definitions, typeLocals, depth, out var refObj, out var refTypeName, out var refDeep, out var refShallow)
                    && refDeep != refShallow
                    && predecessors.GetValueOrDefault(refDeep) == 1
                    && blocks.TryGetValue(refDeep, out var refBlock)
                    && refBlock.ExceptionSuccessors.IsEmpty
                    && refBlock.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch refTail
                    && TryInterleavedSelect(
                        refBlock,
                        BlockDefinitions(definitions, refBlock),
                        typeLocals,
                        hierarchy,
                        pointerSize,
                        out var refSelect,
                        out var refSelectObj,
                        out var refSelectType)
                    && string.Equals(refTypeName, refSelectType, StringComparison.Ordinal)
                    && SameObject(refObj, refSelectObj, BlockDefinitions(definitions, refBlock))
                    && ShallowRegionIsInterleaved(
                        refShallow,
                        refDeep,
                        refTail,
                        blocks,
                        BlockDefinitions(definitions, refBlock))
                    && TryTypeKeyFromName(branch, definitions, typeLocals, depth, refTypeName, out var refType)
                    && !IsPrimitive(refType))
                {
                    var evidence = branch.Evidence;
                    var asType = new TypeConstraint.ManagedReference(refType, evidence);
                    var refTarget = (SemanticExpression.Local)((SemanticStatement.Assign)refBlock.Statements[refSelect]).Target;
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. refBlock.Statements[..^1].Select((statement, index) => index == refSelect
                                ? new SemanticStatement.Assign(
                                    refTarget with { Type = asType },
                                    new SemanticExpression.Unary("as", refObj, asType, evidence),
                                    evidence)
                                : statement),
                            refTail
                        ],
                        block.ExceptionSuccessors);
                    RetypeZeroAssignments(method, refTarget, asType, rewritten);
                    folded++;
                    continue;
                }

                // 第二步：`if (obj == null) r = null else r = obj as T` → `r = obj as T`。
                if (TryNullTest(branch, definitions, out var tested, out var nullBlock, out var nonNullBlock)
                    && predecessors.GetValueOrDefault(nonNullBlock) == 1
                    && blocks.TryGetValue(nonNullBlock, out var asBlock)
                    && asBlock.ExceptionSuccessors.IsEmpty
                    && asBlock.Statements.Length >= 2
                    && asBlock.Statements[^1] is SemanticStatement.Branch asJump
                    && asBlock.Statements[^2] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local asTarget,
                        Value: SemanticExpression.Unary { Operator: "as", Operand: var asOperand }
                    }
                    && SameObject(tested, asOperand, definitions)
                    && asBlock.Statements[..^2].All(IsPureAssignment)
                    && TryJoinThroughCopy(asJump.TargetBlock, blocks, asTarget, predecessors, out var asJoinLocal, out var asRealJoin)
                    && TryNullArm(nullBlock, blocks, asJoinLocal, out var asNullJoin)
                    && asNullJoin == asRealJoin)
                {
                    var asAssign = (SemanticStatement.Assign)asBlock.Statements[^2];
                    rewritten[block.Id] = new SemanticBlock(
                        block.Id,
                        [
                            .. block.Statements[..^1],
                            .. asBlock.Statements[..^2],
                            asAssign with { Target = asJoinLocal with { Type = asAssign.Value.Type } },
                            new SemanticStatement.Branch(asRealJoin, asJump.Evidence)
                        ],
                        block.ExceptionSuccessors);
                    if (asJoinLocal.Id != asTarget.Id)
                    {
                        RetypeZeroAssignments(method, asJoinLocal, asAssign.Value.Type, rewritten);
                    }

                    folded++;
                }
            }

            if (rewritten.Count == 0)
            {
                break;
            }

            method = SemanticReachability.KeepReachable(method, rewritten);
        }

        return method;
    }

    /// <summary>块形如 <c>[纯赋值…] r = select(hierarchy[T.depth-1] == T, obj, 0); goto J</c>。</summary>
    private static bool TrySelectArm(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression.Local target,
        out SemanticExpression obj,
        out string typeName,
        out int join,
        out SemanticExpression fallback)
    {
        target = default!;
        obj = default!;
        typeName = "";
        join = 0;
        fallback = default!;
        if (block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch jump
            || block.Statements[^2] is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local assigned,
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select",
                    Arguments: [var condition, var whenTrue, var whenFalse]
                }
            }
            || !block.Statements[..^2].All(IsPureAssignment)
            || !TryHierarchyCondition(condition, definitions, typeLocals, hierarchyOffset, pointerSize, out var hierarchyObj, out typeName, out var equalIsTrue))
        {
            return false;
        }

        var picked = equalIsTrue ? whenTrue : whenFalse;
        var other = equalIsTrue ? whenFalse : whenTrue;
        if (!SameObjectValue(hierarchyObj, picked, definitions))
        {
            return false;
        }

        target = assigned;
        obj = hierarchyObj;
        fallback = other;
        join = jump.TargetBlock;
        return true;
    }

    /// <summary>
    /// 以下一个用户比较收尾的块里那句 <c>r = select(hierarchy[T.depth-1] == T, obj, 0)</c>（下标在 <paramref name="index"/>）；
    /// 块里别的语句都是纯赋值，且只有这一句 select。
    /// </summary>
    private static bool TryInterleavedSelect(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out int index,
        out SemanticExpression obj,
        out string typeName)
    {
        index = -1;
        obj = default!;
        typeName = "";
        for (var position = 0; position < block.Statements.Length - 1; position++)
        {
            var statement = block.Statements[position];
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ssa.select",
                        Arguments: [var condition, var whenTrue, var whenFalse]
                    }
                })
            {
                if (index >= 0
                    || !TryHierarchyCondition(condition, definitions, typeLocals, hierarchyOffset, pointerSize, out var hierarchyObj, out typeName, out var equalIsTrue)
                    || !SameObjectValue(hierarchyObj, equalIsTrue ? whenTrue : whenFalse, definitions)
                    || !IsZeroConstant(equalIsTrue ? whenFalse : whenTrue))
                {
                    return false;
                }

                index = position;
                obj = hierarchyObj;
                continue;
            }

            if (!IsPureAssignment(statement))
            {
                return false;
            }
        }

        return index >= 0;
    }

    /// <summary>
    /// 布尔形：<c>r = select(hierarchy[T.depth-1] == T, 1, 0)</c> 或 <c>r = (hierarchy[T.depth-1] == T)</c>。
    /// 与 <see cref="TrySelectArm"/> 的差别只在真值是 0/1，不是对象指针。
    /// 块里还可以夹着别的纯赋值（φ 拷贝 <c>aIs = saved</c>），dest 不必卡在倒数第二句。
    /// </summary>
    private static bool TryBooleanSelectArm(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression.Local target,
        out SemanticExpression obj,
        out string typeName,
        out int join)
    {
        target = default!;
        obj = default!;
        typeName = "";
        join = 0;
        if (block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch jump
            || !block.Statements[..^1].All(IsPureAssignment)
            || !TryBooleanHierarchyAssign(
                block,
                definitions,
                typeLocals,
                hierarchyOffset,
                pointerSize,
                out target,
                out obj,
                out typeName))
        {
            return false;
        }

        join = jump.TargetBlock;
        return true;
    }

    /// <summary>块里有一处 <c>dest = (hierarchy[T.depth-1] == T)</c> / 0/1 select。</summary>
    private static bool TryBooleanHierarchyAssign(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression.Local target,
        out SemanticExpression obj,
        out string typeName)
    {
        target = default!;
        obj = default!;
        typeName = "";
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: var value
                }
                && TryBooleanHierarchyValue(
                    value,
                    definitions,
                    typeLocals,
                    hierarchyOffset,
                    pointerSize,
                    out obj,
                    out typeName))
            {
                target = assigned;
                return true;
            }
        }

        return false;
    }

    private static bool TryBooleanHierarchyValue(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression obj,
        out string typeName)
    {
        obj = default!;
        typeName = "";
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var condition, var whenTrue, var whenFalse]
            }
            && TryHierarchyCondition(
                condition,
                definitions,
                typeLocals,
                hierarchyOffset,
                pointerSize,
                out obj,
                out typeName,
                out var equalIsTrue))
        {
            var picked = equalIsTrue ? whenTrue : whenFalse;
            var other = equalIsTrue ? whenFalse : whenTrue;
            return IsIntegerOne(picked) && IsZeroConstant(other);
        }

        return TryHierarchyCondition(
                value,
                definitions,
                typeLocals,
                hierarchyOffset,
                pointerSize,
                out obj,
                out typeName,
                out var isEqual)
            && isEqual;
    }

    private static IEnumerable<SemanticStatement> KeepPureAssignsExcept(
        SemanticBlock block,
        SemanticExpression.Local dest)
    {
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
            {
                yield break;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned }
                && assigned.Id == dest.Id)
            {
                continue;
            }

            if (IsPureAssignment(statement))
            {
                yield return statement;
            }
        }
    }

    /// <summary>
    /// 浅边只是同一条用户比较（可取反）加上 dest=0 / 拷贝：
    /// 编译器把下一个 <c>if (b == null)</c> 插进了 isinst 菱形。
    /// </summary>
    private static bool ShallowRegionIsInterleaved(
        int shallowId,
        int deepId,
        SemanticStatement.ConditionalBranch deepTail,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!blocks.TryGetValue(shallowId, out var shallow)
            || shallow.ExceptionSuccessors.IsEmpty is false
            || shallow.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch shallowTail
            || !shallow.Statements[..^1].All(IsPureAssignment)
            || !TrySameOrInvertedCompare(deepTail.Condition, shallowTail.Condition, definitions))
        {
            return false;
        }

        var deepReachable = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(deepId);
        while (pending.Count > 0)
        {
            var id = pending.Pop();
            if (!deepReachable.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                pending.Push(successor);
            }
        }

        var exclusive = new Stack<int>();
        var seen = new HashSet<int>();
        exclusive.Push(shallowId);
        while (exclusive.Count > 0)
        {
            var id = exclusive.Pop();
            if (deepReachable.Contains(id) || !seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            if (!block.ExceptionSuccessors.IsEmpty)
            {
                return false;
            }

            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
                {
                    continue;
                }

                if (!IsPureAssignment(statement))
                {
                    return false;
                }
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!deepReachable.Contains(successor))
                {
                    exclusive.Push(successor);
                }
            }
        }

        return true;
    }

    private static bool TrySameOrInvertedCompare(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = PeelConditionCode(PeelConversions(left), definitions);
        right = PeelConditionCode(PeelConversions(right), definitions);
        if (left is not SemanticExpression.Binary leftCompare
            || right is not SemanticExpression.Binary rightCompare
            || !IsEqualityOperator(leftCompare.Operator)
            || !IsEqualityOperator(rightCompare.Operator))
        {
            return false;
        }

        return SameCompareOperand(leftCompare.Left, rightCompare.Left, definitions)
                && SameCompareOperand(leftCompare.Right, rightCompare.Right, definitions)
            || SameCompareOperand(leftCompare.Left, rightCompare.Right, definitions)
                && SameCompareOperand(leftCompare.Right, rightCompare.Left, definitions);
    }

    private static bool IsEqualityOperator(string op) =>
        op is "==" or "!=" or "eq" or "ne";

    private static bool SameCompareOperand(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SameObject(left, right, definitions)
        || IsZeroConstant(left) && IsZeroConstant(right)
        || Structuring.StructuredEquality.Same(
            PeelConversions(left),
            PeelConversions(right));

    /// <summary>
    /// <c>HasParentUnsafe</c> 编成一条布尔：<c>depth(obj) &gt;= depth(T) &amp;&amp; hierarchy[T.depth-1] == T</c>
    /// 或其德摩根 <c>depth &lt; || slot !=</c>。偏移来自画像，2020 的 depth 是 300、2022–6000 是 304。
    /// </summary>
    private static SemanticMethod FoldHasParentUnsafeExpressions(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<int, string> typeLocals,
        ref int folded)
    {
        if (layout?.TypeHierarchyDisplacement is null
            || layout.TypeHierarchyDepthDisplacement is null
            || layout.PointerSize is not { } pointerSize
            || pointerSize <= 0)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = RewriteIsInst(statement, definitions, typeLocals, layout, ref folded);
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

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary><c>0</c> / <c>0f</c> / <c>null</c>：select 另一臂与"深度不够"臂的空值，寄存器定型不同写法也不同。</summary>
    private static bool IsZeroConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var zero) && zero == 0
        || expression is SemanticExpression.Constant { Value: float single } && single == 0f
        || expression is SemanticExpression.Constant { Value: double wide } && wide == 0d;

    /// <summary>
    /// select 里被选中的对象经常不再是那个局部：ABI 猜错定型时它被包成 <c>load.compound_part(call, 0)</c>，
    /// 或者定义（一次调用）被重复代进来。剥掉 0 号部件读，再按定义做结构比较。
    /// </summary>
    private static bool SameObjectValue(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        right = PeelConversions(right);
        if (right is SemanticExpression.RuntimeIntrinsic { Name: "load.compound_part", Arguments: [var whole, var part] }
            && SemanticConstants.TryInt64(part, out var index)
            && index == 0)
        {
            right = whole;
        }

        if (SameObject(left, right, definitions))
        {
            return true;
        }

        var leftValue = PeelConversions(left) is SemanticExpression.Local leftLocal && definitions.TryGetValue(leftLocal.Id, out var leftDefinition)
            ? leftDefinition
            : left;
        var rightValue = right is SemanticExpression.Local rightLocal && definitions.TryGetValue(rightLocal.Id, out var rightDefinition)
            ? rightDefinition
            : right;
        return Structuring.StructuredEquality.Same(PeelConversions(leftValue), PeelConversions(rightValue));
    }

    /// <summary>把空臂的 <c>r = 0</c> 改成 <c>r = null</c>（引用定型）。</summary>
    private static void RetypeNullArm(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression.Local target,
        TypeConstraint asType,
        Dictionary<int, SemanticBlock> rewritten)
    {
        var resolved = ResolveThroughTrampolines(blockId, blocks);
        if (rewritten.ContainsKey(resolved)
            || !blocks.TryGetValue(resolved, out var block)
            || block.Statements.Length != 2
            || block.Statements[0] is not SemanticStatement.Assign { Target: SemanticExpression.Local assigned } zero
            || assigned.Id != target.Id)
        {
            return;
        }

        rewritten[resolved] = new SemanticBlock(
            resolved,
            [
                zero with
                {
                    Target = assigned with { Type = asType },
                    Value = new SemanticExpression.Constant(null, asType, zero.Evidence)
                },
                block.Statements[1]
            ],
            block.ExceptionSuccessors);
    }

    /// <summary>方法里其余给 r 赋 0 的语句都改成 <c>r = null</c>；已改写过的块在 <paramref name="rewritten"/> 里就地再改。</summary>
    private static void RetypeZeroAssignments(
        SemanticMethod method,
        SemanticExpression.Local target,
        TypeConstraint asType,
        Dictionary<int, SemanticBlock> rewritten)
    {
        foreach (var original in method.Blocks)
        {
            var block = rewritten.GetValueOrDefault(original.Id) ?? original;
            var changed = false;
            var statements = block.Statements.ToBuilder();
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned, Value: var value } zero
                    && assigned.Id == target.Id
                    && IsZeroConstant(value))
                {
                    statements[index] = zero with
                    {
                        Target = assigned with { Type = asType },
                        Value = new SemanticExpression.Constant(null, asType, zero.Evidence)
                    };
                    changed = true;
                }
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }
    }

    /// <summary>
    /// select 臂 / as 臂跳去的地方若是 φ 拷贝块 <c>r = r'; goto J</c>（r' 就是臂里赋的局部、块只有这两句、只从这一臂进来），
    /// 真正的汇合局部是 r、汇合点是 J；否则就是臂里的局部与跳板之后的目标。
    /// </summary>
    private static bool TryJoinThroughCopy(
        int join,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression.Local source,
        IReadOnlyDictionary<int, int> predecessors,
        out SemanticExpression.Local joinLocal,
        out int realJoin)
    {
        joinLocal = source;
        realJoin = ResolveThroughTrampolines(join, blocks);
        if (blocks.TryGetValue(realJoin, out var copy)
            && copy.Statements.Length == 2
            && copy.ExceptionSuccessors.IsEmpty
            && predecessors.GetValueOrDefault(realJoin) == 1
            && copy.Statements[0] is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local copied,
                Value: SemanticExpression.Local from
            }
            && from.Id == source.Id
            && copied.Id != source.Id
            && copy.Statements[1] is SemanticStatement.Branch onward)
        {
            joinLocal = copied;
            realJoin = ResolveThroughTrampolines(onward.TargetBlock, blocks);
        }

        return true;
    }

    /// <summary>
    /// 沿只含 goto 的跳板走到「纯赋值 + <c>r = 0</c> + goto J」。
    /// 允许夹着别的 φ 拷贝，dest 不必是块里第一句。
    /// </summary>
    private static bool TryNullArm(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression.Local target,
        out int join)
    {
        join = 0;
        var resolved = ResolveThroughTrampolines(blockId, blocks);
        if (!blocks.TryGetValue(resolved, out var block)
            || block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch jump
            || !block.Statements[..^1].All(IsPureAssignment)
            || !block.Statements[..^1].Any(statement =>
                statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: var value
                }
                && assigned.Id == target.Id
                && IsZeroConstant(value)))
        {
            return false;
        }

        join = ResolveThroughTrampolines(jump.TargetBlock, blocks);
        return true;
    }

    /// <summary>
    /// 与 <see cref="TryNullArm"/> 相同，失败臂赋的是 <paramref name="fallback"/> 而不是 0。
    /// </summary>
    private static bool TryFallbackArm(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticExpression.Local target,
        SemanticExpression fallback,
        out int join)
    {
        join = 0;
        var resolved = ResolveThroughTrampolines(blockId, blocks);
        if (!blocks.TryGetValue(resolved, out var block)
            || block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch jump
            || !block.Statements[..^1].All(IsPureAssignment)
            || !block.Statements[..^1].Any(statement =>
                statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local assigned,
                    Value: var value
                }
                && assigned.Id == target.Id
                && SameFallback(value, fallback)))
        {
            return false;
        }

        join = ResolveThroughTrampolines(jump.TargetBlock, blocks);
        return true;
    }

    private static bool SameFallback(SemanticExpression left, SemanticExpression right)
    {
        if (IsZeroConstant(left) && IsZeroConstant(right))
        {
            return true;
        }

        return (left, right) switch
        {
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Constant first, SemanticExpression.Constant second) =>
                Equals(first.Value, second.Value),
            _ => false
        };
    }

    /// <summary><c>obj == null</c> / <c>obj != null</c> 两种极性；给出空走的块与非空走的块。</summary>
    private static bool TryNullTest(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression tested,
        out int nullBlock,
        out int nonNullBlock)
    {
        tested = default!;
        nullBlock = 0;
        nonNullBlock = 0;
        if (PeelConditionCode(PeelConversions(branch.Condition), definitions) is not SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison)
        {
            return false;
        }

        SemanticExpression candidate;
        if (SemanticConstants.TryInt64(comparison.Right, out var right) && right == 0)
        {
            candidate = comparison.Left;
        }
        else if (SemanticConstants.TryInt64(comparison.Left, out var left) && left == 0)
        {
            candidate = comparison.Right;
        }
        else
        {
            return false;
        }

        if (candidate.Type is not TypeConstraint.ManagedReference and not TypeConstraint.Unknown)
        {
            return false;
        }

        tested = candidate;
        var nullIsTrue = comparison.Operator is "==" or "eq";
        nullBlock = nullIsTrue ? branch.TrueBlock : branch.FalseBlock;
        nonNullBlock = nullIsTrue ? branch.FalseBlock : branch.TrueBlock;
        return true;
    }

    /// <summary>
    /// 失败边不是同一块时：两边若只是把同一组局部抄到回边，再跳到同一块，
    /// 那仍是一次 <c>is T</c> 的失败。拷贝必须逐条相同，否则两条边的值不一样，不能并。
    /// </summary>
    private static bool FailuresConverge(
        int left,
        int right,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        if (ResolveThroughTrampolines(left, blocks) == ResolveThroughTrampolines(right, blocks))
        {
            return true;
        }

        return TryPhiCopy(left, blocks, out var leftJoin, out var leftCopies)
            && TryPhiCopy(right, blocks, out var rightJoin, out var rightCopies)
            && leftJoin == rightJoin
            && SameCopies(leftCopies, rightCopies);
    }

    private static bool TryPhiCopy(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        out int join,
        out ImmutableArray<SemanticStatement> copies)
    {
        join = 0;
        copies = [];
        // 失败边先隔着几层只有 goto 的跳板，再到那块 φ 拷贝。
        blockId = ResolveThroughTrampolines(blockId, blocks);
        if (!blocks.TryGetValue(blockId, out var block)
            || block.ExceptionSuccessors.Length != 0
            || block.Statements.Length < 2
            || block.Statements[^1] is not SemanticStatement.Branch branch)
        {
            return false;
        }

        // φ 拷贝的值没有副作用：局部、形参、活入值，或常数（as 失败那一侧的 `r = null`）。
        for (var index = 0; index < block.Statements.Length - 1; index++)
        {
            if (block.Statements[index] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.Local or SemanticExpression.Unknown or SemanticExpression.Parameter or SemanticExpression.Constant
                })
            {
                return false;
            }
        }

        join = ResolveThroughTrampolines(branch.TargetBlock, blocks);
        copies = block.Statements[..^1];
        return true;
    }

    private static bool SameCopies(
        ImmutableArray<SemanticStatement> left,
        ImmutableArray<SemanticStatement> right)
    {
        if (left.Length != right.Length)
        {
            return false;
        }

        for (var index = 0; index < left.Length; index++)
        {
            if (left[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local first, Value: var leftValue }
                || right[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local second, Value: var rightValue }
                || first.Id != second.Id
                || !SameCopyValue(leftValue, rightValue))
            {
                return false;
            }
        }

        return true;
    }

    private static bool SameCopyValue(SemanticExpression left, SemanticExpression right) =>
        left is SemanticExpression.Local first
            && right is SemanticExpression.Local second
            && first.Id == second.Id
        || left is SemanticExpression.Parameter leftParameter
            && right is SemanticExpression.Parameter rightParameter
            && leftParameter.Index == rightParameter.Index
        || left is SemanticExpression.Unknown && right is SemanticExpression.Unknown
        || left is SemanticExpression.Constant
            && right is SemanticExpression.Constant
            && SemanticConstants.TryInt64(left, out var leftBits)
            && SemanticConstants.TryInt64(right, out var rightBits)
            && leftBits == rightBits
        || left.Equals(right);

    private static int ResolveThroughTrampolines(int blockId, IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = blockId;
        var visited = new HashSet<int>();
        while (visited.Add(current)
            && blocks.TryGetValue(current, out var block)
            && block.Statements.Length == 1
            && block.Statements[0] is SemanticStatement.Branch jump)
        {
            current = jump.TargetBlock;
        }

        return current;
    }

    private static bool IsPureAssignment(SemanticStatement statement) =>
        statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
        && SemanticExpressionWalk.All(assign.Value).All(expression => expression switch
        {
            SemanticExpression.Call or SemanticExpression.NewObject => false,
            SemanticExpression.RuntimeIntrinsic { Name: var name } =>
                name.StartsWith("load.", StringComparison.Ordinal)
                || name.StartsWith("metadata.", StringComparison.Ordinal)
                || name.StartsWith("arm64.", StringComparison.Ordinal)
                || name.StartsWith("ptr.", StringComparison.Ordinal)
                || name == "ssa.select",
            _ => true
        });

    private static bool TryTypeKeyFromName(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long depthOffset,
        string typeName,
        out TypeKey type)
    {
        type = default!;
        // 先从深度比较两侧的类型槽表达式取键（带程序集），取不到再按全名建键。
        if (PeelConversions(branch.Condition) is SemanticExpression.Binary comparison)
        {
            foreach (var side in new[] { comparison.Left, comparison.Right })
            {
                if (TryOffsetLoad(PeelConversions(side), depthOffset, definitions, out var basis)
                    && TryTypeKey(basis, definitions, typeLocals, out type)
                    && string.Equals($"{type.Namespace}.{type.Name}".TrimStart('.'), typeName.TrimStart('.'), StringComparison.Ordinal))
                {
                    return true;
                }
            }
        }

        if (FactDbVirtualDispatchResolver.TypeKeyFromFullName("", typeName) is { } key)
        {
            type = key;
            return true;
        }

        return false;
    }

    private static bool TryInlinedClassCastSuccess(
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs,
        long depthOffset,
        long hierarchyOffset,
        long pointerSize,
        out int success,
        out SemanticExpression? castObj,
        out TypeKey? castType)
    {
        success = 0;
        castObj = null;
        castType = null;
        var condition = PeelConversions(branch.Condition);
        if (condition is not SemanticExpression.Binary comparison)
        {
            return false;
        }

        var left = PeelConversions(comparison.Left);
        var right = PeelConversions(comparison.Right);
        if (TryDepthCompare(
                comparison.Operator,
                left,
                right,
                branch,
                blocks,
                definitions,
                typeLocals,
                pairs,
                depthOffset,
                out success,
                out castObj,
                out castType))
        {
            return true;
        }

        return TryHierarchyCompare(
            comparison.Operator,
            left,
            right,
            branch,
            blocks,
            definitions,
            typeLocals,
            pairs,
            hierarchyOffset,
            pointerSize,
            out success,
            out castObj,
            out castType);
    }

    private static bool TryDepthCompare(
        string op,
        SemanticExpression left,
        SemanticExpression right,
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs,
        long depthOffset,
        out int success,
        out SemanticExpression? castObj,
        out TypeKey? castType)
    {
        success = 0;
        castObj = null;
        castType = null;
        if (op is not ("<" or ">" or "lt" or "gt"))
        {
            return false;
        }

        if (!TryOffsetLoad(left, depthOffset, definitions, out var leftBasis)
            || !TryOffsetLoad(right, depthOffset, definitions, out var rightBasis))
        {
            return false;
        }

        var leftIsType = TryTypeName(leftBasis, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(rightBasis, definitions, typeLocals, out var rightType);
        SemanticExpression obj;
        SemanticExpression typeSide;
        string typeName;
        bool objShallowerIsTrue;
        if (leftIsType && !rightIsType && TryHierarchyObject(rightBasis, definitions, typeLocals, out obj))
        {
            typeName = leftType;
            typeSide = leftBasis;
            objShallowerIsTrue = op is ">" or "gt";
        }
        else if (rightIsType && !leftIsType && TryHierarchyObject(leftBasis, definitions, typeLocals, out obj))
        {
            typeName = rightType;
            typeSide = rightBasis;
            objShallowerIsTrue = op is "<" or "lt";
        }
        else
        {
            if (s_traceIsInst)
            {
                Console.Error.WriteLine(
                    $"[castclass] depth-compare 认不出：left={SemanticDump.Expression(leftBasis)} type={leftIsType} right={SemanticDump.Expression(rightBasis)} type={rightIsType}");
            }

            return false;
        }

        var throwBlock = objShallowerIsTrue ? branch.TrueBlock : branch.FalseBlock;
        var okBlock = objShallowerIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (throwBlock == okBlock
            || !IsCastClassHelperBlock(
                throwBlock,
                blocks,
                definitions,
                typeLocals,
                typeName,
                obj))
        {
            if (s_traceIsInst)
            {
                Console.Error.WriteLine($"[castclass] obj={SemanticDump.Expression(obj)} type={typeName} 失败边 B{throwBlock} 不是 raise 助手块");
            }

            return false;
        }

        RememberPair(pairs, obj, typeName, definitions);
        if (TryTypeKey(typeSide, definitions, typeLocals, out var resolvedKey))
        {
            castObj = obj;
            castType = resolvedKey;
        }

        success = okBlock;
        return true;
    }

    private static bool TryHierarchyCompare(
        string op,
        SemanticExpression left,
        SemanticExpression right,
        SemanticStatement.ConditionalBranch branch,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs,
        long hierarchyOffset,
        long pointerSize,
        out int success,
        out SemanticExpression? castObj,
        out TypeKey? castType)
    {
        success = 0;
        castObj = null;
        castType = null;
        if (op is not ("==" or "!=" or "eq" or "ne"))
        {
            return false;
        }

        var leftIsType = TryTypeName(left, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(right, definitions, typeLocals, out var rightType);
        if (leftIsType == rightIsType)
        {
            return false;
        }

        var typeName = leftIsType ? leftType : rightType;
        var typeSide = leftIsType ? left : right;
        var slot = leftIsType ? right : left;
        if (!ContainsOffsetLoad(slot, hierarchyOffset, definitions, 0)
            || !ContainsNegativePointerLoad(slot, pointerSize, definitions, 0)
            || !TryFindHierarchyObject(slot, hierarchyOffset, definitions, typeLocals, out var obj))
        {
            if (s_traceIsInst)
            {
                Console.Error.WriteLine(
                    $"[castclass] hierarchy-compare 认不出：slot={SemanticDump.Expression(slot)} type={typeName} "
                    + $"offset={ContainsOffsetLoad(slot, hierarchyOffset, definitions, 0)} neg={ContainsNegativePointerLoad(slot, pointerSize, definitions, 0)}");
            }

            return false;
        }

        var mismatchIsTrue = op is "!=" or "ne";
        var throwBlock = mismatchIsTrue ? branch.TrueBlock : branch.FalseBlock;
        var okBlock = mismatchIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (throwBlock == okBlock
            || !IsCastClassHelperBlock(
                throwBlock,
                blocks,
                definitions,
                typeLocals,
                typeName,
                obj))
        {
            return false;
        }

        RememberPair(pairs, obj, typeName, definitions);
        if (TryTypeKey(typeSide, definitions, typeLocals, out var resolvedKey))
        {
            castObj = obj;
            castType = resolvedKey;
        }

        success = okBlock;
        return true;
    }

    private static bool TryOffsetLoad(
        SemanticExpression expression,
        long fieldOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression basis)
    {
        basis = default!;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            || !SemanticConstants.TryInt64(load.Arguments[^1], out var offset)
            || offset != fieldOffset)
        {
            return false;
        }

        basis = PeelConversions(load.Arguments[0]);
        return true;
    }

    private static bool ContainsOffsetLoad(
        SemanticExpression expression,
        long fieldOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 10)
        {
            return false;
        }

        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        switch (current)
        {
            case SemanticExpression.Binary binary:
                return ContainsOffsetLoad(binary.Left, fieldOffset, definitions, depth + 1)
                    || ContainsOffsetLoad(binary.Right, fieldOffset, definitions, depth + 1);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.Name is "load.unknown" or "load.compound"
                    && intrinsic.Arguments.Length >= 2
                    && SemanticConstants.TryInt64(intrinsic.Arguments[^1], out var offset)
                    && offset == fieldOffset)
                {
                    return true;
                }

                return intrinsic.Arguments.Any(argument =>
                    ContainsOffsetLoad(argument, fieldOffset, definitions, depth + 1));
            default:
                return false;
        }
    }

    private static bool ContainsNegativePointerLoad(
        SemanticExpression expression,
        long pointerSize,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth)
    {
        if (depth > 10)
        {
            return false;
        }

        if (Il2CppClassFacts.TryHierarchySlot(expression, definitions, out _, out _))
        {
            return true;
        }

        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        switch (current)
        {
            case SemanticExpression.Binary binary:
                return ContainsNegativePointerLoad(binary.Left, pointerSize, definitions, depth + 1)
                    || ContainsNegativePointerLoad(
                        binary.Right, pointerSize, definitions, depth + 1);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                if (intrinsic.Name is "load.unknown" or "load.compound"
                    && intrinsic.Arguments.Length >= 2
                    && SemanticConstants.TryInt64(intrinsic.Arguments[^1], out var offset)
                    && offset == -pointerSize)
                {
                    return true;
                }

                return intrinsic.Arguments.Any(argument =>
                    ContainsNegativePointerLoad(argument, pointerSize, definitions, depth + 1));
            default:
                return false;
        }
    }

    private static bool TryFindHierarchyObject(
        SemanticExpression expression,
        long hierarchyOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out SemanticExpression obj)
    {
        obj = default!;
        return TryFindHierarchyObject(
            expression, hierarchyOffset, definitions, typeLocals, 0, out obj);
    }

    private static bool TryFindHierarchyObject(
        SemanticExpression expression,
        long hierarchyOffset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        int depth,
        out SemanticExpression obj)
    {
        obj = default!;
        if (depth > 10)
        {
            return false;
        }

        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load
            && SemanticConstants.TryInt64(load.Arguments[^1], out var offset)
            && offset == hierarchyOffset
            && TryHierarchyObject(load.Arguments[0], definitions, typeLocals, out obj))
        {
            return true;
        }

        switch (current)
        {
            case SemanticExpression.Binary binary:
                return TryFindHierarchyObject(
                           binary.Left,
                           hierarchyOffset,
                           definitions,
                           typeLocals,
                           depth + 1,
                           out obj)
                    || TryFindHierarchyObject(
                           binary.Right,
                           hierarchyOffset,
                           definitions,
                           typeLocals,
                           depth + 1,
                           out obj);
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    if (TryFindHierarchyObject(
                            argument,
                            hierarchyOffset,
                            definitions,
                            typeLocals,
                            depth + 1,
                            out obj))
                    {
                        return true;
                    }
                }

                return false;
            default:
                return false;
        }
    }

    private static SemanticStatement RewriteIsInst(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        IStaticFieldLookup? layout,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteIsInst(assign.Value, definitions, typeLocals, layout, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteIsInst(expression.Value, definitions, typeLocals, layout, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned => returned with
            {
                Value = RewriteIsInst(value, definitions, typeLocals, layout, ref folded)
            },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewriteIsInst(thrown.Value, definitions, typeLocals, layout, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteIsInst(
                    branch.Condition,
                    definitions,
                    typeLocals,
                    layout,
                    ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteIsInst(
                    store.Arguments,
                    definitions,
                    typeLocals,
                    layout,
                    ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> RewriteIsInst(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        IStaticFieldLookup? layout,
        ref int folded)
    {
        if (arguments.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(arguments.Length);
        var changed = false;
        foreach (var argument in arguments)
        {
            var next = RewriteIsInst(argument, definitions, typeLocals, layout, ref folded);
            changed |= !ReferenceEquals(next, argument);
            builder.Add(next);
        }

        return changed ? builder.ToImmutable() : arguments;
    }

    private static SemanticExpression RewriteIsInst(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        IStaticFieldLookup? layout,
        ref int folded)
    {
        // 先认整条 HasParentUnsafe（`depth && slot` / `depth || !slot`）。
        // 子式里的深度读可能已经丢成 default / 多写局部，必须在下钻之前看父式。
        if (TryHasParentUnsafeBoolean(expression, definitions, typeLocals, layout, out var earlyTest))
        {
            folded++;
            return earlyTest;
        }

        var rewritten = expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteIsInst(binary.Left, definitions, typeLocals, layout, ref folded),
                Right = RewriteIsInst(binary.Right, definitions, typeLocals, layout, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteIsInst(unary.Operand, definitions, typeLocals, layout, ref folded)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteIsInst(receiver, definitions, typeLocals, layout, ref folded)
                    : null,
                Arguments = RewriteIsInst(call.Arguments, definitions, typeLocals, layout, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteIsInst(
                    intrinsic.Arguments,
                    definitions,
                    typeLocals,
                    layout,
                    ref folded)
            },
            SemanticExpression.Field { Receiver: { } receiver } field => field with
            {
                Receiver = RewriteIsInst(receiver, definitions, typeLocals, layout, ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteIsInst(element.Array, definitions, typeLocals, layout, ref folded),
                Index = RewriteIsInst(element.Index, definitions, typeLocals, layout, ref folded),
                Second = element.Second is { } trailing ? RewriteIsInst(trailing, definitions, typeLocals, layout, ref folded) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteIsInst(
                    created.Arguments,
                    definitions,
                    typeLocals,
                    layout,
                    ref folded)
            },
            _ => expression
        };

        if (TryIsInstSealed(rewritten, definitions, typeLocals, out var obj, out var type))
        {
            folded++;
            return new SemanticExpression.Unary(
                "as",
                obj,
                new TypeConstraint.ManagedReference(type, rewritten.Evidence),
                rewritten.Evidence.Union(obj.Evidence));
        }

        if (TryHasParentUnsafeBoolean(
                rewritten,
                definitions,
                typeLocals,
                layout,
                out var isTest))
        {
            folded++;
            return isTest;
        }

        if (TryAsPointerLane(rewritten, out var asExpr))
        {
            folded++;
            return asExpr;
        }

        return rewritten;
    }

    /// <summary>
    /// 内联 <c>HasParentUnsafe</c> 的布尔形：
    /// <c>depth(obj) &gt;= depth(T) &amp;&amp; hierarchy[T.depth-1] == T</c> → <c>(obj as T) != null</c>；
    /// <c>depth &lt; || slot !=</c> → <c>(obj as T) == null</c>；
    /// <c>select(depth_ok, slot==T, 0)</c> 同样是 <c>is T</c>。
    /// klass 指针常被剥掉，<c>load.unknown(obj, typeHierarchyDepth)</c> 也认。
    /// </summary>
    private static bool TryHasParentUnsafeBoolean(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        IStaticFieldLookup? layout,
        out SemanticExpression isTest)
    {
        isTest = default!;
        if (layout?.TypeHierarchyDisplacement is not { } hierarchy
            || layout.TypeHierarchyDepthDisplacement is not { } depth
            || layout.PointerSize is not { } pointerSize
            || pointerSize <= 0)
        {
            return false;
        }

        if (expression is SemanticExpression.Binary { Operator: "&&" or "&" or "and" or "||" or "|" or "or" } binary
            && TryHasParentUnsafePair(
                binary.Left,
                binary.Right,
                binary.Operator is "&&" or "&" or "and",
                definitions,
                typeLocals,
                depth,
                hierarchy,
                pointerSize,
                out var obj,
                out var type,
                out var isMatch))
        {
            isTest = isMatch
                ? TypeIsTest(obj, type, expression.Evidence)
                : TypeIsNotTest(obj, type, expression.Evidence);
            return true;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var test, var whenTrue, var whenFalse]
            }
            && TryDepthPredicate(test, definitions, typeLocals, depth, out obj, out var typeName, out var deepIsTrue)
            && TryTypeKeyFromTypeName(test, definitions, typeLocals, depth, typeName, out type)
            && !IsPrimitive(type))
        {
            if (deepIsTrue
                && TryHierarchyPredicate(whenTrue, definitions, typeLocals, hierarchy, pointerSize, out var selectObj, out var selectType, out var eqIsTrue)
                && eqIsTrue
                && string.Equals(typeName, selectType, StringComparison.Ordinal)
                && SameObject(obj, selectObj, definitions)
                && IsZeroConstant(whenFalse))
            {
                isTest = TypeIsTest(obj, type, expression.Evidence);
                return true;
            }

            if (!deepIsTrue
                && IsZeroConstant(whenTrue)
                && TryHierarchyPredicate(whenFalse, definitions, typeLocals, hierarchy, pointerSize, out selectObj, out selectType, out eqIsTrue)
                && eqIsTrue
                && string.Equals(typeName, selectType, StringComparison.Ordinal)
                && SameObject(obj, selectObj, definitions))
            {
                isTest = TypeIsTest(obj, type, expression.Evidence);
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 深度读丢成 default / 多写局部时，只要同一条 AND/OR 里还有
    /// <c>T.depth</c> 与 <c>hierarchy[T.depth-1] == T</c>，仍是 <c>HasParentUnsafe</c>。
    /// </summary>
    private static bool TryHasParentUnsafePair(
        SemanticExpression left,
        SemanticExpression right,
        bool conjunction,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long depthOffset,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression obj,
        out TypeKey type,
        out bool isMatch)
    {
        obj = default!;
        type = default!;
        isMatch = false;
        if (TryDepthPredicate(left, definitions, typeLocals, depthOffset, out var depthObj, out var depthType, out var deepEnough)
            && TryHierarchyPredicate(right, definitions, typeLocals, hierarchyOffset, pointerSize, out var hierObj, out var hierType, out var equal)
            && string.Equals(depthType, hierType, StringComparison.Ordinal)
            && SameObject(depthObj, hierObj, definitions)
            && TryResolveTypeKey(left, right, definitions, typeLocals, depthOffset, depthType, out type))
        {
            obj = depthObj;
            return FinishHasParentPair(conjunction, deepEnough, equal, out isMatch);
        }

        if (TryDepthPredicate(right, definitions, typeLocals, depthOffset, out depthObj, out depthType, out deepEnough)
            && TryHierarchyPredicate(left, definitions, typeLocals, hierarchyOffset, pointerSize, out hierObj, out hierType, out equal)
            && string.Equals(depthType, hierType, StringComparison.Ordinal)
            && SameObject(depthObj, hierObj, definitions)
            && TryResolveTypeKey(left, right, definitions, typeLocals, depthOffset, depthType, out type))
        {
            obj = depthObj;
            return FinishHasParentPair(conjunction, deepEnough, equal, out isMatch);
        }

        if (TryHierarchyPredicate(left, definitions, typeLocals, hierarchyOffset, pointerSize, out hierObj, out hierType, out equal)
            && MentionsTypeDepth(right, definitions, typeLocals, depthOffset, hierType)
            && TryResolveTypeKey(right, left, definitions, typeLocals, depthOffset, hierType, out type))
        {
            obj = hierObj;
            return FinishHasParentPair(conjunction, depthOk: conjunction, equal, out isMatch);
        }

        if (TryHierarchyPredicate(right, definitions, typeLocals, hierarchyOffset, pointerSize, out hierObj, out hierType, out equal)
            && MentionsTypeDepth(left, definitions, typeLocals, depthOffset, hierType)
            && TryResolveTypeKey(left, right, definitions, typeLocals, depthOffset, hierType, out type))
        {
            obj = hierObj;
            return FinishHasParentPair(conjunction, depthOk: conjunction, equal, out isMatch);
        }

        return false;
    }

    private static bool FinishHasParentPair(bool conjunction, bool depthOk, bool equal, out bool isMatch)
    {
        if (conjunction)
        {
            isMatch = depthOk && equal;
            return isMatch;
        }

        isMatch = false;
        return !depthOk && !equal;
    }

    private static bool TryResolveTypeKey(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long depthOffset,
        string typeName,
        out TypeKey type) =>
        (TryTypeKeyFromTypeName(left, definitions, typeLocals, depthOffset, typeName, out type)
            || TryTypeKeyFromTypeName(right, definitions, typeLocals, depthOffset, typeName, out type)
            || TryTypeKeyFromFullName(typeName, out type))
        && !IsPrimitive(type);

    private static bool MentionsTypeDepth(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long depthOffset,
        string typeName)
    {
        var current = PeelDefined(PeelConversions(expression), definitions);
        if (current is not SemanticExpression.Binary comparison)
        {
            return TryOffsetLoad(current, depthOffset, definitions, out var basis)
                && TryTypeName(basis, definitions, typeLocals, out var name)
                && string.Equals(name, typeName, StringComparison.Ordinal);
        }

        return MentionsTypeDepth(comparison.Left, definitions, typeLocals, depthOffset, typeName)
            || MentionsTypeDepth(comparison.Right, definitions, typeLocals, depthOffset, typeName);
    }

    private static SemanticExpression TypeIsTest(
        SemanticExpression obj,
        TypeKey type,
        EvidenceSet evidence)
    {
        var asType = new TypeConstraint.ManagedReference(type, evidence);
        return new SemanticExpression.Binary(
            "!=",
            new SemanticExpression.Unary("as", obj, asType, evidence),
            new SemanticExpression.Constant(null, asType, evidence),
            new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            evidence);
    }

    private static SemanticExpression TypeIsNotTest(
        SemanticExpression obj,
        TypeKey type,
        EvidenceSet evidence)
    {
        var asType = new TypeConstraint.ManagedReference(type, evidence);
        return new SemanticExpression.Binary(
            "==",
            new SemanticExpression.Unary("as", obj, asType, evidence),
            new SemanticExpression.Constant(null, asType, evidence),
            new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            evidence);
    }

    /// <summary>
    /// 深度 / typeHierarchy 读的基址：<c>obj-&gt;klass</c>，或 klass 已被剥掉后的对象本身。
    /// TypeInfo 一侧不算对象。
    /// </summary>
    private static bool TryHierarchyObject(
        SemanticExpression basis,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out SemanticExpression obj)
    {
        if (IsKlassLoad(basis, definitions, typeLocals, out obj))
        {
            return true;
        }

        if (TryTypeName(basis, definitions, typeLocals, out _))
        {
            obj = default!;
            return false;
        }

        obj = PeelConversions(SemanticDefinitions.Deref(basis, definitions));
        return obj is not SemanticExpression.Constant
            && !IsIntegerZero(obj)
            && obj is not SemanticExpression.Unknown;
    }

    /// <summary><c>depth(obj) op depth(T)</c> 作为布尔，给出对象、类型名、以及该布尔为真是否表示深度够。</summary>
    private static bool TryDepthPredicate(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long depthOffset,
        out SemanticExpression obj,
        out string typeName,
        out bool deepEnoughIsTrue)
    {
        obj = default!;
        typeName = "";
        deepEnoughIsTrue = false;
        var condition = PeelDefined(PeelConversions(expression), definitions);
        if (condition is not SemanticExpression.Binary { Operator: "<" or ">" or "lt" or "gt" or "<=" or ">=" or "le" or "ge" } comparison)
        {
            return false;
        }

        var left = PeelConversions(comparison.Left);
        var right = PeelConversions(comparison.Right);
        if (!TryOffsetLoad(left, depthOffset, definitions, out var leftBasis)
            || !TryOffsetLoad(right, depthOffset, definitions, out var rightBasis))
        {
            return false;
        }

        var leftIsType = TryTypeName(leftBasis, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(rightBasis, definitions, typeLocals, out var rightType);
        bool objShallowerIsTrue;
        if (leftIsType && !rightIsType && TryHierarchyObject(rightBasis, definitions, typeLocals, out obj))
        {
            typeName = leftType;
            objShallowerIsTrue = comparison.Operator is ">" or "gt" or ">=" or "ge";
        }
        else if (rightIsType && !leftIsType && TryHierarchyObject(leftBasis, definitions, typeLocals, out obj))
        {
            typeName = rightType;
            objShallowerIsTrue = comparison.Operator is "<" or "lt" or "<=" or "le";
        }
        else
        {
            return false;
        }

        deepEnoughIsTrue = !objShallowerIsTrue;
        return true;
    }

    private static bool TryHierarchyPredicate(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long hierarchyOffset,
        long pointerSize,
        out SemanticExpression obj,
        out string typeName,
        out bool equalIsTrue) =>
        TryHierarchyCondition(
            PeelDefined(expression, definitions),
            definitions,
            typeLocals,
            hierarchyOffset,
            pointerSize,
            out obj,
            out typeName,
            out equalIsTrue);

    private static SemanticExpression PeelDefined(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        expression = PeelConversions(expression);
        return expression is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var definition)
            ? PeelConversions(definition)
            : expression;
    }

    private static bool TryTypeKeyFromTypeName(
        SemanticExpression hint,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        long depthOffset,
        string typeName,
        out TypeKey type)
    {
        type = default!;
        if (PeelDefined(PeelConversions(hint), definitions) is SemanticExpression.Binary comparison)
        {
            foreach (var side in new[] { comparison.Left, comparison.Right })
            {
                if (TryOffsetLoad(PeelConversions(side), depthOffset, definitions, out var basis)
                    && TryTypeKey(basis, definitions, typeLocals, out type)
                    && NamesMatch(type, typeName))
                {
                    return true;
                }
            }
        }

        return TryTypeKeyFromFullName(typeName, out type);
    }

    private static bool TryTypeKeyFromFullName(string typeName, out TypeKey type)
    {
        if (FactDbVirtualDispatchResolver.TypeKeyFromFullName("", typeName) is { } key)
        {
            type = key;
            return true;
        }

        type = default!;
        return false;
    }

    private static bool NamesMatch(TypeKey type, string typeName)
    {
        var full = $"{type.Namespace}.{type.Name}".TrimStart('.');
        return string.Equals(full, typeName.TrimStart('.'), StringComparison.Ordinal)
            || string.Equals(type.Name, typeName, StringComparison.Ordinal);
    }

    /// <summary>
    /// <c>select(obj-&gt;klass == TypeInfo(T), obj, 0)</c> 以及两臂对调的
    /// <c>!=</c> 形态。比较一侧必须是 TypeInfo，另一侧必须是对象头读。
    /// </summary>
    private static bool TryIsInstSealed(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out SemanticExpression obj,
        out TypeKey type)
    {
        obj = default!;
        type = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var test, var whenTrue, var whenFalse]
            }
            || PeelConversions(test) is not SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison
            || !TryKlassTypeCompare(
                comparison.Left,
                comparison.Right,
                definitions,
                typeLocals,
                out obj,
                out type))
        {
            return false;
        }

        var equal = comparison.Operator is "==" or "eq";
        var matched = equal ? whenTrue : whenFalse;
        var missed = equal ? whenFalse : whenTrue;
        return IsNull(missed)
            && SameObject(matched, obj, definitions);
    }

    private static bool TryKlassTypeCompare(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out SemanticExpression obj,
        out TypeKey type)
    {
        obj = default!;
        type = default!;
        var leftType = TryTypeKey(left, definitions, typeLocals, out var leftKey);
        var rightType = TryTypeKey(right, definitions, typeLocals, out var rightKey);
        if (leftType == rightType)
        {
            return false;
        }

        if (leftType)
        {
            if (!IsKlassLoad(right, definitions, typeLocals, out obj))
            {
                return false;
            }

            type = leftKey;
            return true;
        }

        if (!IsKlassLoad(left, definitions, typeLocals, out obj))
        {
            return false;
        }

        type = rightKey;
        return true;
    }

    private static bool TryTypeKey(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out TypeKey type)
    {
        type = default!;
        var peeled = PeelKlassLoad(expression, definitions);
        if (!TryTypeName(peeled, definitions, typeLocals, out var fullName)
            && !TryTypeName(expression, definitions, typeLocals, out fullName))
        {
            return false;
        }

        var assembly = "";
        if (SemanticDefinitions.Deref(peeled, definitions)
                is SemanticExpression.RuntimeIntrinsic intrinsic
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out var parsedAssembly,
                out _))
        {
            assembly = parsedAssembly;
        }

        if (FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName)
            is not { } key)
        {
            return false;
        }

        // 名字串只有全名，泛型实参不在里面（TypeKey.ToString 不打实参）；值本身的类型上带着完整的键
        // （共享泛型里 RGCTX 膨胀出的 `ValueTuple<Range, bool, bool>[]`、`List<string>` 等）。
        // 只要定义匹配（不限于 RuntimeIntrinsic，且允许剥离反引号元数匹配），一律保留完整实参表，绝不擦除泛型实参！
        static TypeKey? ConstructedKeyOf(TypeConstraint type) => type switch
        {
            TypeConstraint.ManagedReference { Type: { IsConstructed: true } full } => full,
            TypeConstraint.ManagedValue { Type: { IsConstructed: true } full } => full,
            _ => null
        };

        foreach (var candidate in (ReadOnlySpan<TypeKey?>)[
            ConstructedKeyOf(SemanticDefinitions.Deref(peeled, definitions).Type),
            ConstructedKeyOf(peeled.Type),
            ConstructedKeyOf(expression.Type)])
        {
            if (candidate is { } full
                && (string.Equals(full.FullName, key.FullName, StringComparison.Ordinal)
                    || TypeKey.SameDefinition(full, key)
                    || CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(full.FullName, key.FullName)))
            {
                key = full;
                break;
            }
        }

        type = key;
        return true;
    }

    private static bool IsKlassLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out SemanticExpression obj)
    {
        obj = default!;
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments.Length: >= 1
            } load
            || (load.Arguments.Length >= 2
                && !(SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                    && offset == 0)))
        {
            return false;
        }

        obj = PeelConversions(load.Arguments[0]);
        return !TryTypeName(obj, definitions, typeLocals, out _);
    }

    /// <summary>
    /// <c>obj as T</c> 落在 SIMD 寄存器里时，真值是首 lane：
    /// <c>load.compound_part(as T, 0)</c>。那不是对象头、也不是 HFA 的 .x，
    /// 源码就是这次 <c>as</c>。只收数值定型的 lane，避免把 klass 读收成对象指针。
    /// </summary>
    private static bool TryAsPointerLane(
        SemanticExpression expression,
        out SemanticExpression asExpr)
    {
        asExpr = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part" or "load.compound",
                Arguments.Length: >= 1
            } load
            || load.Type is not (TypeConstraint.Float or TypeConstraint.Integer)
            || (load.Arguments.Length >= 2
                && !(SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                    && offset == 0)))
        {
            return false;
        }

        var receiver = load.Arguments[0];
        for (var depth = 0; depth < 4; depth++)
        {
            if (receiver is SemanticExpression.Unary { Operator: "as" } unary)
            {
                asExpr = unary;
                return true;
            }

            if (receiver is not SemanticExpression.Unary conversion
                || conversion.Operator is "!" or "~" or "as")
            {
                return false;
            }

            receiver = conversion.Operand;
        }

        return false;
    }

    /// <summary>
    /// <c>x = IsInst(obj, T); field = x</c>：Combine 之后的强制转换。失败边上的
    /// helper 不一定带着 Throw；结果已经写进 T 字段，源码就是把 obj 赋上去。
    /// </summary>
    private static void CollectStoredIsInst(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs)
    {
        var stored = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { Type: TypeConstraint.ManagedReference },
                    Value: { } value
                })
            {
                continue;
            }

            if (TryLocalId(value, definitions, out var id))
            {
                stored.Add(id);
            }

            if (IsUnknownCall(SemanticDefinitions.Deref(value, definitions), out var direct)
                && TryIsInstCall(direct, definitions, typeLocals, out var directObj, out var directType))
            {
                RememberPair(pairs, directObj, directType, definitions);
            }
        }

        if (stored.Count == 0)
        {
            return;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                }
                || !stored.Contains(local.Id)
                || !IsUnknownCall(value, out var call)
                || !TryIsInstCall(call, definitions, typeLocals, out var obj, out var typeName))
            {
                continue;
            }

            RememberPair(pairs, obj, typeName, definitions);
        }
    }

    /// <summary>
    /// 语句级 <c>call.unknown(typeof(T), …)</c>：类初始化。
    /// 头一个实参必须是 TypeInfo——<c>Class::Init(klass)</c> 的 ABI。
    /// 后面跟的是按寄存器猜出来的残留（HFA 分量、占位），不能当成第二个类型实参；
    /// <c>raise_invalid_cast(obj, typeof(T))</c> 的 TypeInfo 在第二位，正好被这条挡掉。
    /// </summary>
    private static bool IsClassInit(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect"
                } call
            }
            || call.Arguments.Length == 0
            || !TryTypeName(call.Arguments[0], definitions, typeLocals, out _))
        {
            return false;
        }

        return call.Arguments.Skip(1).All(argument =>
            !TryTypeName(argument, definitions, typeLocals, out _)
            && !IsMethodMetadataArgument(argument, definitions)
            && !IsStackPointerArgument(argument, definitions));
    }

    private static bool IsMethodMetadataArgument(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(argument, definitions) is SemanticExpression.RuntimeIntrinsic { Name: var name }
        && name.StartsWith("metadata.method:", StringComparison.Ordinal);

    private static bool IsStackPointerArgument(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        FramePointerAddressFolding.IsFrameAddress(SemanticDefinitions.Deref(argument, definitions))
        || Analyst.AddressForm.Of(argument, definitions).IsFrame
        || FullySharedValueFolding.IsDynamicStackAllocation(argument, definitions);

    /// <summary>
    /// <c>if (obj-&gt;klass != typeof(T)) raise_invalid_cast</c> /
    /// <c>if (IsInst(obj, T) == null) raise_invalid_cast</c>。
    /// libil2cpp 的 <c>CastclassSealed</c> / <c>IsInstSealed</c> 快路径；源码里就是一次转型。
    /// TypeInfo 一侧经常是 <c>load.compound_part(typeof(T), 0)</c>（SIMD 首 lane），
    /// 失败边常带着 ABI 拷贝（<c>x0 = obj; x1 = type</c>），也不一定是 noreturn。
    /// </summary>
    private static bool TryCastClassSuccess(
        SemanticStatement.ConditionalBranch branch,
        CastClassSite site,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs,
        out int success,
        out SemanticExpression? castObj,
        out TypeKey? castType)
    {
        success = 0;
        castObj = null;
        castType = null;
        var blocks = site.Blocks;
        var condition = PeelConversions(branch.Condition);
        if (condition is not SemanticExpression.Binary
            {
                Operator: "==" or "!=" or "eq" or "ne"
            } comparison)
        {
            return false;
        }

        var left = PeelConversions(comparison.Left);
        var right = PeelConversions(comparison.Right);
        if (TryIsInstFailure(
                comparison.Operator,
                left,
                right,
                branch,
                site,
                definitions,
                typeLocals,
                pairs,
                out success))
        {
            return true;
        }

        var leftIsType = TryTypeName(left, definitions, typeLocals, out var leftType);
        var rightIsType = TryTypeName(right, definitions, typeLocals, out var rightType);
        if (leftIsType == rightIsType)
        {
            return false;
        }

        var expected = leftIsType ? leftType : rightType;
        var typeSide = leftIsType ? left : right;
        var objectSide = leftIsType ? right : left;
        if (!IsKlassLoad(objectSide, definitions, typeLocals, out var obj))
        {
            return false;
        }

        var mismatchIsTrue = comparison.Operator is "!=" or "ne";
        var throwBlock = mismatchIsTrue ? branch.TrueBlock : branch.FalseBlock;
        var okBlock = mismatchIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (throwBlock == okBlock
            || !IsCastClassHelperBlock(
                throwBlock,
                blocks,
                definitions,
                typeLocals,
                expected,
                obj))
        {
            return false;
        }

        RememberPair(pairs, obj, expected, definitions);
        if (TryTypeKey(typeSide, definitions, typeLocals, out var resolvedKey))
        {
            castObj = obj;
            castType = resolvedKey;
        }

        success = okBlock;
        return true;
    }

    /// <summary>
    /// <c>result = IsInst(obj, T); if (result == null) raise</c>：libil2cpp 的 <c>Castclass</c>（vm 里那次 <c>IsInst</c> 调用不内联）。
    /// 认出来就记下 result 的那句定义：源码是 <c>(T)obj</c>，不是 <c>obj as T</c>——检查删掉之后再写成 <c>as</c>，
    /// 失败时就成了得到 null 往下走，而不是抛 InvalidCastException。
    /// </summary>
    private static bool TryIsInstFailure(
        string op,
        SemanticExpression left,
        SemanticExpression right,
        SemanticStatement.ConditionalBranch branch,
        CastClassSite site,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs,
        out int success)
    {
        success = 0;
        var blocks = site.Blocks;
        SemanticExpression result;
        if (IsNull(right))
        {
            result = left;
        }
        else if (IsNull(left))
        {
            result = right;
        }
        else
        {
            return false;
        }

        // 写屏障让 il2cpp 把 `f = (T)x` 的 Castclass 求值两遍，第二遍的结果与空臂的 0 汇合成同一个局部：
        // 那个局部有两次赋值，按定义表看不穿，按分支处的到达定义认。
        var defining = site.DefiningAssign(result);
        if (!TryIsInstValue(result, definitions, typeLocals, out var obj, out var typeName)
            && !(defining is { Value: var reaching }
                && IsUnknownCall(reaching, out var reachingCall)
                && TryIsInstCall(reachingCall, definitions, typeLocals, out obj, out typeName)))
        {
            return false;
        }

        var failureIsTrue = op is "==" or "eq";
        var throwBlock = failureIsTrue ? branch.TrueBlock : branch.FalseBlock;
        var okBlock = failureIsTrue ? branch.FalseBlock : branch.TrueBlock;
        if (throwBlock == okBlock)
        {
            return false;
        }

        if (!(TryLocalId(PeelKlassLoad(obj, definitions), definitions, out var objectId)
                && pairs.Contains((objectId, typeName)))
            && !IsCastClassHelperBlock(
                throwBlock,
                blocks,
                definitions,
                typeLocals,
                typeName,
                obj))
        {
            return false;
        }

        if (defining is { Value: var value } && IsUnknownCall(value, out var call) && TryIsInstCall(call, definitions, typeLocals, out _, out _))
        {
            site.CastResults.Add(defining);
        }

        RememberPair(pairs, obj, typeName, definitions);
        success = okBlock;
        return true;
    }

    /// <summary>条件分支所在的块与整方法的块表、前驱，以及认定为 Castclass 结果的 IsInst 定义句（按引用）。</summary>
    private sealed record CastClassSite(
        SemanticBlock Block,
        IReadOnlyDictionary<int, SemanticBlock> Blocks,
        IReadOnlyDictionary<int, List<int>> Predecessors,
        HashSet<SemanticStatement> CastResults)
    {
        /// <summary>
        /// 被测局部在分支处的到达定义：本块从后往前找，没有就沿唯一前驱往上（至多八块）；仍找不到而它整方法只赋值一次时，取那一句。
        /// </summary>
        public SemanticStatement.Assign? DefiningAssign(SemanticExpression tested)
        {
            if (PeelConversions(tested) is not SemanticExpression.Local local)
            {
                return null;
            }

            var current = Block;
            var end = Block.Statements.Length - 1;
            for (var hop = 0; hop < 8; hop++)
            {
                for (var index = end - 1; index >= 0; index--)
                {
                    if (current.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign
                        && target.Id == local.Id)
                    {
                        return assign;
                    }
                }

                if (Predecessors.GetValueOrDefault(current.Id) is not [var single] || !Blocks.TryGetValue(single, out var previous))
                {
                    break;
                }

                current = previous;
                end = previous.Statements.Length;
            }

            var assigned = Blocks.Values
                .SelectMany(block => block.Statements)
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign.Target is SemanticExpression.Local { Id: var id } && id == local.Id)
                .Take(2)
                .ToList();
            return assigned.Count == 1 ? assigned[0] : null;
        }
    }

    /// <summary>
    /// 认定为 Castclass 结果的 IsInst 调用标成 <see cref="RuntimeOperation.CastClass"/>：<see cref="FoldIsInstValue"/>
    /// 据此写 <c>(T)obj</c>。其余形状趟照旧按 <c>call.unknown</c> 的形状认它。
    /// </summary>
    private static SemanticMethod MarkCastClassResults(SemanticMethod method, HashSet<SemanticStatement> castResults)
    {
        if (castResults.Count == 0)
        {
            return method;
        }

        var blocks = method.Blocks.Select(block => block.Statements.Any(castResults.Contains)
            ? block with
            {
                Statements =
                [
                    .. block.Statements.Select(statement => castResults.Contains(statement)
                        && statement is SemanticStatement.Assign { Value: SemanticExpression.RuntimeIntrinsic call } assign
                            ? assign with { Value = call with { Operation = RuntimeOperation.CastClass } }
                            : statement)
                ]
            }
            : block);
        return AccessPathFolding.WithBlocks(method, blocks);
    }

    /// <summary>
    /// libil2cpp 常把 ABI 拷贝和 <c>RaiseInvalidCastException</c> 拆开：失败边先
    /// <c>x0 = obj; x1 = type; goto helper</c>，真正的 <c>call.unknown</c> 在共享块。
    /// 只看起始块会漏掉；沿着纯拷贝 / 跳转跟过去，实参再按这条路上的别名认。
    /// </summary>
    private static bool IsCastClassHelperBlock(
        int startId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        string expectedType,
        SemanticExpression obj)
    {
        var aliasesObj = new HashSet<int>();
        var aliasesType = new HashSet<int>();
        if (TryLocalId(PeelKlassLoad(obj, definitions), definitions, out var objectId))
        {
            aliasesObj.Add(objectId);
        }

        var visited = new HashSet<int>();
        var currentId = startId;
        for (var hop = 0; hop < 8; hop++)
        {
            if (!visited.Add(currentId) || !blocks.TryGetValue(currentId, out var block))
            {
                return false;
            }

            SemanticExpression.RuntimeIntrinsic? call = null;
            int? next = null;
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Branch branch:
                        next = branch.TargetBlock;
                        continue;
                    case SemanticStatement.Throw:
                        continue;
                    case SemanticStatement.Assign { Value: SemanticExpression.Unknown }:
                        // foreach / 接口派发失败边上常残留未绑定的 caller-saved。
                        continue;
                    case SemanticStatement.Assign assign
                        when IsHelperCopy(
                            assign,
                            obj,
                            expectedType,
                            aliasesObj,
                            aliasesType,
                            definitions,
                            typeLocals):
                        RememberHelperCopy(
                            assign,
                            obj,
                            expectedType,
                            aliasesObj,
                            aliasesType,
                            definitions,
                            typeLocals);
                        continue;
                    case SemanticStatement.Expression expression
                        when call is null && IsUnknownCall(expression.Value, out var candidate):
                        call = candidate;
                        continue;
                    case SemanticStatement.Assign assign
                        when call is null && IsUnknownCall(assign.Value, out var candidate):
                        call = candidate;
                        continue;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local pureTarget } assign
                        when call is null
                            && IsPureAssignment(assign)
                            && !typeLocals.ContainsKey(pureTarget.Id)
                            && !aliasesObj.Contains(pureTarget.Id)
                            && !aliasesType.Contains(pureTarget.Id):
                        // 失败边共享一个 raise 块时，各前驱会把后续调用已提前的纯读（`v0 = this.endValueV3`）
                        // 也带着；这条路不会返回，纯读不影响认定。改写 obj / TypeInfo 别名的除外。
                        continue;
                    default:
                        return false;
                }
            }

            if (call is not null
                && MatchesInvalidCast(
                    call,
                    definitions,
                    typeLocals,
                    expectedType,
                    aliasesObj,
                    aliasesType))
            {
                return true;
            }

            // helper 识别之后常已写成 `throw new InvalidCastException()` /
            // `throw new NullReferenceException()`（IsInst 失败后立刻用结果）。
            if (IsDirectExceptionThrow(block, "InvalidCastException")
                || IsDirectExceptionThrow(block, "NullReferenceException"))
            {
                return true;
            }

            if (next is not { } target)
            {
                return false;
            }

            currentId = target;
        }

        return false;
    }

    private static bool IsDirectExceptionThrow(SemanticBlock block, string exceptionName)
    {
        foreach (var statement in block.Statements)
        {
            switch (statement)
            {
                case SemanticStatement.Throw { Value: SemanticExpression.NewObject { ObjectType.Name: var name } }
                    when name == exceptionName:
                    return true;
                case SemanticStatement.Throw { Value: SemanticExpression.Local thrown }:
                    foreach (var assign in block.Statements)
                    {
                        if (assign is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local target,
                                Value: SemanticExpression.NewObject { ObjectType.Name: var created }
                            }
                            && target.Id == thrown.Id
                            && created == exceptionName)
                        {
                            return true;
                        }
                    }

                    break;
            }
        }

        return false;
    }

    private static bool IsHelperCopy(
        SemanticStatement.Assign assign,
        SemanticExpression obj,
        string expectedType,
        HashSet<int> aliasesObj,
        HashSet<int> aliasesType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals)
    {
        if (IsIdentityCopy(assign, obj, expectedType, definitions, typeLocals))
        {
            return true;
        }

        return assign.Target is SemanticExpression.Local
            && TryLocalId(assign.Value, definitions, out var source)
            && (aliasesObj.Contains(source) || aliasesType.Contains(source));
    }

    private static void RememberHelperCopy(
        SemanticStatement.Assign assign,
        SemanticExpression obj,
        string expectedType,
        HashSet<int> aliasesObj,
        HashSet<int> aliasesType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals)
    {
        if (assign.Target is not SemanticExpression.Local target)
        {
            return;
        }

        if (SameObject(assign.Value, obj, definitions)
            || TryLocalId(assign.Value, definitions, out var objectSource)
                && aliasesObj.Contains(objectSource))
        {
            aliasesObj.Add(target.Id);
        }

        if (TryTypeName(assign.Value, definitions, typeLocals, out var name)
                && string.Equals(name, expectedType, StringComparison.Ordinal)
            || TryLocalId(assign.Value, definitions, out var typeSource)
                && aliasesType.Contains(typeSource))
        {
            aliasesType.Add(target.Id);
        }
    }

    private static bool IsIdentityCopy(
        SemanticStatement.Assign assign,
        SemanticExpression obj,
        string expectedType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals)
    {
        if (assign.Target is not SemanticExpression.Local)
        {
            return false;
        }

        return SameObject(assign.Value, obj, definitions)
            || TryTypeName(assign.Value, definitions, typeLocals, out var name)
                && string.Equals(name, expectedType, StringComparison.Ordinal);
    }

    /// <summary>
    /// <c>new Vector3[4]</c> 常先落到无类型指针，随后
    /// <c>store.unknown(v, arr, 32 + i * stride)</c>。元素类型从这些写入恢复。
    /// </summary>
    private static Dictionary<int, TypeConstraint> ArrayTypesFromElementStores(
        SemanticMethod method,
        Dictionary<int, TypeConstraint> existing)
    {
        var found = new Dictionary<int, TypeConstraint?>(
            existing.ToDictionary(entry => entry.Key, entry => (TypeConstraint?)entry.Value));
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.StoreIntrinsic store
                || store.Name is not ("store.unknown" or "store.compound")
                || store.Arguments.Length < 3
                || !SemanticConstants.TryInt64(store.Arguments[^1], out var offset)
                || offset < 32
                || store.Arguments[0].Type is not TypeConstraint.ManagedValue { Type: { } element })
            {
                continue;
            }

            var destination = store.Name == "store.compound" && store.Arguments.Length >= 4
                ? store.Arguments[2]
                : store.Arguments[1];
            if (destination is not SemanticExpression.Local array)
            {
                continue;
            }

            var arrayType = new TypeConstraint.ManagedReference(
                element with { Name = element.Name + "[]" },
                store.Evidence);
            MarkArrayType(found, array.Id, arrayType);
        }

        return found
            .Where(entry => entry.Value is not null)
            .ToDictionary(entry => entry.Key, entry => entry.Value!);
    }

    /// <summary>
    /// 赋值已经收成 <c>new T[n]</c> 之后，旁边那句丢掉返回值的
    /// <c>call.unknown(typeinfo, n)</c> 是同一次数组分配的 SSA 残影。
    /// </summary>
    private static bool IsUnusedArrayNew(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals) =>
        IsUnknownCall(value, out var call)
        && call.Arguments.Length >= 2
        && IsTypeInfo(call.Arguments[0], definitions, typeLocals)
        && SemanticConstants.TryInt64(
            SemanticDefinitions.Deref(call.Arguments[1], definitions),
            out var length)
        && length is >= 0 and <= 65536;

    /// <summary>
    /// 元素类型。直接赋给 <c>T[]</c> 字段时用目标类型；先落到无类型临时再拷到
    /// <c>T[]</c> 时，用那次拷贝的类型——<c>il2cpp_array_new</c> 的 TypeInfo 经常
    /// 还是 <c>metadata.candidate</c>。
    /// </summary>
    private static TypeConstraint ArrayNewTarget(
        SemanticExpression target,
        IReadOnlyDictionary<int, TypeConstraint> arrayTypes)
    {
        if (TrySzArrayElement(target.Type, out _))
        {
            return target.Type;
        }

        return target is SemanticExpression.Local local
            && arrayTypes.TryGetValue(local.Id, out var inferred)
                ? inferred
                : target.Type;
    }

    private static Dictionary<int, TypeConstraint> ArrayTypesFromCopies(SemanticMethod method)
    {
        var found = new Dictionary<int, TypeConstraint?>();
        var copies = new List<(int Destination, int Source)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign
                {
                    Target: { Type: { } targetType },
                    Value: SemanticExpression.Local source
                } when TrySzArrayElement(targetType, out _):
                    MarkArrayType(found, source.Id, targetType);
                    break;
                case SemanticStatement.Return { Value: SemanticExpression.Local returned }
                    when TrySzArrayElement(method.ReturnType, out _):
                    MarkArrayType(found, returned.Id, method.ReturnType);
                    break;
            }

            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local destination,
                    Value: SemanticExpression.Local copied
                })
            {
                copies.Add((destination.Id, copied.Id));
            }

            foreach (var call in Calls(statement))
            {
                MarkParamsArray(found, call);
            }
        }

        bool changed;
        do
        {
            changed = false;
            foreach (var (destination, source) in copies)
            {
                changed |= PropagateArrayType(found, destination, source);
                changed |= PropagateArrayType(found, source, destination);
            }
        }
        while (changed);

        return found
            .Where(entry => entry.Value is not null)
            .ToDictionary(entry => entry.Key, entry => entry.Value!);
    }

    /// <summary>
    /// 把已经定成 <c>T[]</c> 的局部类型抄到拷贝的另一头。
    /// 两边类型打架就整条链作废，免得 <c>string[]</c> 和 <c>int[]</c> 混成一个 new。
    /// </summary>
    private static bool PropagateArrayType(
        Dictionary<int, TypeConstraint?> found,
        int from,
        int to)
    {
        if (!found.TryGetValue(from, out var type) || type is null)
        {
            return false;
        }

        if (!found.TryGetValue(to, out var existing))
        {
            found[to] = type;
            return true;
        }

        if (existing is null || TypeConstraintShape.Same(existing, type))
        {
            return false;
        }

        found[to] = null;
        return true;
    }

    private static void MarkArrayType(
        Dictionary<int, TypeConstraint?> found,
        int id,
        TypeConstraint type)
    {
        if (!found.TryGetValue(id, out var existing))
        {
            found[id] = type;
            return;
        }

        if (existing is null || TypeConstraintShape.Same(existing, type))
        {
            return;
        }

        found[id] = null;
    }

    /// <summary>
    /// <c>string.Concat(object[])</c> / <c>string.Format(fmt, object[])</c>
    /// 的实参就是刚才那次数组分配。TypeInfo 还是 candidate 时，用这次调用的
    /// params 形状把元素类型定成 <c>object</c>。
    /// </summary>
    private static void MarkParamsArray(
        Dictionary<int, TypeConstraint?> found,
        SemanticExpression.Call call)
    {
        SemanticExpression.Local? packed = call.DisplayName switch
        {
            "Concat" or "Join" when call.Arguments.Length == 1
                && call.Arguments[0] is SemanticExpression.Local single =>
                single,
            "Format" when call.Arguments.Length == 2
                && call.Arguments[1] is SemanticExpression.Local args =>
                args,
            _ => null
        };
        if (packed is null)
        {
            return;
        }

        MarkArrayType(
            found,
            packed.Id,
            new TypeConstraint.ManagedReference(
                new TypeKey("System.Private.CoreLib", "System", "Object[]"),
                packed.Type.Evidence));
    }

    private static IEnumerable<SemanticExpression.Call> Calls(SemanticStatement statement)
    {
        foreach (var expression in Expressions(statement))
        {
            if (expression is SemanticExpression.Call call)
            {
                yield return call;
            }
        }
    }

    private static IEnumerable<SemanticExpression> Expressions(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                Expressions(assign.Target).Concat(Expressions(assign.Value)),
            SemanticStatement.Expression expression => Expressions(expression.Value),
            SemanticStatement.Return { Value: { } value } => Expressions(value),
            _ => []
        };

    private static IEnumerable<SemanticExpression> Expressions(SemanticExpression expression)
    {
        yield return expression;
        switch (expression)
        {
            case SemanticExpression.Call call:
                if (call.Receiver is { } receiver)
                {
                    foreach (var part in Expressions(receiver))
                    {
                        yield return part;
                    }
                }

                foreach (var part in call.Arguments.SelectMany(Expressions))
                {
                    yield return part;
                }

                break;
            case SemanticExpression.Binary binary:
                foreach (var part in Expressions(binary.Left).Concat(Expressions(binary.Right)))
                {
                    yield return part;
                }

                break;
        }
    }

    /// <summary>
    /// <c>il2cpp_array_new(typeof(T[]), n)</c>。TypeInfo 对不上名字时仍是
    /// <c>metadata.candidate</c>，长度在第二实参；元素类型从赋值目标的 <c>T[]</c> 来。
    /// 内联之后 klass 经常已经被吃掉，只剩 <c>call.unknown(n)</c> 赋给 <c>T[]</c>。
    /// </summary>
    private static bool TryArrayNew(
        SemanticExpression value,
        TypeConstraint targetType,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out SemanticExpression created)
    {
        created = default!;
        if (!IsUnknownCall(value, out var call))
        {
            return false;
        }

        // 全程序 helper 识别已经钉下这次调用是别的运行时操作（装箱、类型检查……）时，
        // 「klass + 整数」的形状不能再当成建数组：Box(klass, &value) 的第二实参也可能被定成整数。
        if (call.Operation is { } bound && bound != RuntimeOperation.ArrayNew)
        {
            return false;
        }

        // klass 实参自己就写着 `typeof(String[])`：元素类型以它为准，比目标局部的 object[] / Unknown 可靠。
        if (call.Arguments.Length >= 2
            && TryTypeKey(call.Arguments[0], definitions, typeLocals, out var arrayKey)
            && ManagedArrayType.RankOf(arrayKey.Name) == 1)
        {
            var typed = new TypeConstraint.ManagedReference(arrayKey, call.Evidence);
            if (TrySzArrayElement(typed, out var literal)
                && (!TrySzArrayElement(targetType, out var existing)
                    || string.IsNullOrEmpty(existing.Name)
                    || existing.Name == "Object"
                    // 目标的元素类型是按写进去的值猜的（`array[1].Item1 = range` 猜成 Range[]）或是基类：分配的类就写在这里。同一定义时目标可能带着实参，留目标。
                    || !TypeKey.SameDefinition(existing, literal)))
            {
                targetType = typed;
            }
        }

        if (!TrySzArrayElement(targetType, out var element))
        {
            return false;
        }

        SemanticExpression length;
        if (call.Arguments.Length >= 2
            && IsTypeInfo(call.Arguments[0], definitions, typeLocals))
        {
            length = call.Arguments[1];
        }
        else if (call.Arguments.Length == 1
            && IsArrayLength(call.Arguments[0], definitions))
        {
            length = call.Arguments[0];
        }
        else
        {
            return false;
        }

        created = new SemanticExpression.NewArray(
            element,
            length,
            targetType,
            call.Evidence);
        return true;
    }

    /// <summary>
    /// 共享泛型里的多维数组：klass 来自 RGCTX，降层时还不知道是数组（<c>call.unknown&lt;array_new&gt;(klass, sp + 8)</c>），走不到降层按形状认的那条路。
    /// RGCTX 解开之后 klass 写着 <c>T[,,]</c>：第二实参是帧上的 dims（每维 8 字节），各维长度是同一块里调用前写进去的。
    /// 要赶在帧变量恢复之前收：那之后帧地址就成了第一格的值（<c>call.unknown(typeof(T[,,]), numAreas)</c>）。
    /// </summary>
    public static SemanticMethod RectangularAllocations(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        Dictionary<int, SemanticExpression>? single = null;
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null;
        Dictionary<int, SemanticBlock>? rewritten = null;
        Dictionary<int, List<SemanticBlock>>? predecessors = null;
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is not SemanticStatement.Assign
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.ArrayNew, Arguments: [var klass, var dims, ..] } call
                    } assign)
                {
                    continue;
                }

                definitions ??= SemanticDefinitions.Collect(method);
                single ??= new Dictionary<int, SemanticExpression>(definitions);
                if (!TryTypeKey(klass, definitions, new Dictionary<int, string>(), out var arrayKey)
                    || ManagedArrayType.RankOf(arrayKey.Name) is not (>= 2 and var rank)
                    || FrameAddressSlotFolding.FrameOffset(dims, single, 0) is not { } start)
                {
                    continue;
                }

                var type = new TypeConstraint.ManagedReference(arrayKey, call.Evidence);
                var lengths = new SemanticExpression?[rank];
                // 写 dims 和调用之间常隔着类初始化的守卫：顺着唯一前驱往前找。
                predecessors ??= PredecessorMap(method);
                var walking = block;
                var position = index;
                for (var steps = 0; steps < 8 && lengths.Any(length => length is null); steps++)
                {
                    for (var earlier = position - 1; earlier >= 0; earlier--)
                    {
                        if (walking.Statements[earlier] is not SemanticStatement.StoreIntrinsic store)
                        {
                            continue;
                        }

                        foreach (var (value, at) in StoredCells(store, single))
                        {
                            var dimension = (at - start) / 8;
                            if ((at - start) % 8 == 0 && dimension >= 0 && dimension < rank)
                            {
                                lengths[dimension] ??= value;
                            }
                        }
                    }

                    if (!predecessors.TryGetValue(walking.Id, out var sources) || sources is not [var only])
                    {
                        break;
                    }

                    walking = only;
                    position = walking.Statements.Length;
                }

                if (lengths.Any(length => length is null)
                    || !ManagedArrayType.TryElement(type, out var element)
                    || ManagedArrayType.KeyOf(element) is not { } elementKey)
                {
                    continue;
                }

                var created = new SemanticExpression.NewArray(elementKey, lengths[0]!, type, call.Evidence)
                {
                    ExtraLengths = [.. lengths.Skip(1).Select(length => length!)]
                };
                var source = rewritten?.GetValueOrDefault(block.Id) ?? block;
                rewritten ??= [];
                rewritten[block.Id] = source with { Statements = source.Statements.SetItem(index, assign with { Value = created }) };
            }
        }

        return rewritten is null ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static Dictionary<int, List<SemanticBlock>> PredecessorMap(SemanticMethod method)
    {
        var map = new Dictionary<int, List<SemanticBlock>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block).Distinct())
            {
                if (!map.TryGetValue(successor, out var list))
                {
                    map[successor] = list = [];
                }

                list.Add(block);
            }
        }

        return map;
    }

    /// <summary>一条写落到帧上的各格（每格 8 字节）：<c>str x, [sp, #k]</c>、<c>stp x, y, [sp, #k]</c>。</summary>
    private static IEnumerable<(SemanticExpression Value, long At)> StoredCells(
        SemanticStatement.StoreIntrinsic store,
        Dictionary<int, SemanticExpression> definitions)
    {
        switch (store)
        {
            case { Name: "store.unknown", Arguments: [var value, var address, ..] rest }
                when StoredAt(address, rest.Length == 3 ? rest[2] : null, definitions) is { } at:
                yield return (value, at);
                break;
            case { Name: "store.compound", Arguments: [var low, var high, var address, ..] rest }
                when StoredAt(address, rest.Length == 4 ? rest[3] : null, definitions) is { } at:
                yield return (low, at);
                yield return (high, at + 8);
                break;
        }
    }

    private static long? StoredAt(SemanticExpression address, SemanticExpression? displacement, Dictionary<int, SemanticExpression> definitions)
    {
        var offset = 0L;
        return displacement is null || SemanticConstants.TryInt64(displacement, out offset)
            ? FrameAddressSlotFolding.FrameOffset(address, definitions, 0) + offset
            : null;
    }

    /// <summary>
    /// SZArray 长度是 32 位整数。对象指针、TypeInfo 不会带这种约束，避免把
    /// <c>object_new(klass)</c> 收成 <c>new T[]</c>。
    /// </summary>
    private static bool IsArrayLength(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current.Type is TypeConstraint.Integer { Width: <= 32 })
        {
            return true;
        }

        return SemanticConstants.TryInt64(current, out var length)
            && length is >= 0 and <= 65536;
    }

    private static bool IsTypeInfo(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals)
    {
        if (TryTypeName(expression, definitions, typeLocals, out _))
        {
            return true;
        }

        return SemanticDefinitions.Deref(expression, definitions)
            is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("metadata.type:", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("metadata.candidate:", StringComparison.Ordinal));
    }

    private static bool TrySzArrayElement(TypeConstraint type, out TypeKey element)
    {
        element = default;
        if (type is not TypeConstraint.ManagedReference { Type: { } array }
            || !array.Name.EndsWith("[]", StringComparison.Ordinal)
            || array.Name.Length <= 2)
        {
            return false;
        }

        element = array with { Name = array.Name[..^2] };
        return true;
    }

    private static bool IsUnknownCall(
        SemanticExpression expression,
        out SemanticExpression.RuntimeIntrinsic call)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "call.unknown" or "call.indirect"
            } candidate)
        {
            call = candidate;
            return true;
        }

        call = null!;
        return false;
    }

    /// <summary>
    /// <c>RaiseInvalidCastException(obj, klass)</c>。未知调用会带上 caller-saved
    /// 占位，不能卡死两个实参。失败边上的 <c>x0</c>/<c>x1</c> 经常是刚拷过的别名，
    /// Collect 对重复赋值的局部没有定义，要靠路径上记下的 id。
    /// </summary>
    private static bool MatchesInvalidCast(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        string expectedType,
        HashSet<int> aliasesObj,
        HashSet<int> aliasesType)
    {
        var types = 0;
        var objects = 0;
        var actual = "";
        foreach (var argument in call.Arguments)
        {
            if (TryTypeName(argument, definitions, typeLocals, out var name)
                || TryLocalId(argument, definitions, out var typeId)
                    && aliasesType.Contains(typeId))
            {
                types++;
                actual = string.IsNullOrEmpty(name) ? expectedType : name;
                continue;
            }

            if (SemanticDefinitions.Deref(argument, definitions) is SemanticExpression.Unknown)
            {
                continue;
            }

            objects++;
        }

        return types == 1
            && objects >= 1
            && string.Equals(actual, expectedType, StringComparison.Ordinal);
    }

    /// <summary>
    /// 同一个 SSA 名在不同块里装不同的 TypeInfo（switch 各臂各自 <c>x8 = typeof(T_i)</c>，失败边汇合到同一个
    /// raise 块，φ 拷贝并回后就剩一个名字）：全局表按"名字唯一"收不到它。块尾分支用到的 TypeInfo 局部，
    /// 以本块内最后一次赋值为准——在全局表上盖一层本块的。块里没有这种赋值就原样返回全局表。
    /// </summary>
    private static IReadOnlyDictionary<int, string> ScopedTypeLocals(
        SemanticBlock block,
        IReadOnlyDictionary<int, string> typeLocals) =>
        ScopedTypeLocals(block, typeLocals, reaching: null);

    /// <summary>
    /// 全局定义表（只收写一次的局部）叠上 <paramref name="block"/> 内的赋值：块尾分支读到的多写局部，
    /// 在本块内最后一次赋值就是它的值。递推（<c>x = x + 1</c>）不叠。
    /// </summary>
    private static IReadOnlyDictionary<int, SemanticExpression> BlockDefinitions(
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        SemanticBlock block)
    {
        Dictionary<int, SemanticExpression>? overlay = null;
        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value }
                || definitions.ContainsKey(local.Id)
                || SemanticDefinitions.IsRecurrence(local.Id, value))
            {
                continue;
            }

            overlay ??= new Dictionary<int, SemanticExpression>(definitions);
            overlay[local.Id] = value;
        }

        return overlay ?? definitions;
    }

    /// <summary>
    /// 块尾可见的 TypeInfo 局部：块入口的到达值（<paramref name="reaching"/>，见 <see cref="ReachingTypeLocals"/>）
    /// 再按块内赋值逐句更新；两者都没有的按全局表。
    /// </summary>
    private static IReadOnlyDictionary<int, string> ScopedTypeLocals(
        SemanticBlock block,
        IReadOnlyDictionary<int, string> typeLocals,
        IReadOnlyDictionary<int, string>? reaching)
    {
        Dictionary<int, string>? scoped = null;
        if (reaching is { Count: > 0 })
        {
            scoped = new Dictionary<int, string>(typeLocals);
            foreach (var (id, name) in reaching)
            {
                scoped[id] = name;
            }
        }

        foreach (var statement in block.Statements)
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                continue;
            }

            if (TryParseTypeInfoName(PeelTypeCoercion(assign.Value, s_emptyDefinitions), out var name))
            {
                scoped ??= new Dictionary<int, string>(typeLocals);
                scoped[local.Id] = name;
            }
            else if (scoped is not null)
            {
                // 同块里随后又被别的值覆盖：从这句起它不再是那个 TypeInfo。
                scoped.Remove(local.Id);
            }
        }

        return scoped ?? typeLocals;
    }

    /// <summary>
    /// 每个块入口处"确定装着哪个 TypeInfo"的局部：沿 CFG 做一次前向传播，块内按赋值更新，
    /// 汇合点只留所有已算过的前驱都一致的项。深度比较在一个块、typeHierarchy 槽比较在下一个块，
    /// 而 TypeInfo 只在第一个块里赋过一次——只看本块是接不上的。
    /// </summary>
    private static Dictionary<int, IReadOnlyDictionary<int, string>> ReachingTypeLocals(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (!predecessors.TryGetValue(successor, out var list))
                {
                    list = [];
                    predecessors[successor] = list;
                }

                list.Add(block.Id);
            }
        }

        var outs = new Dictionary<int, Dictionary<int, string>>();
        var entries = new Dictionary<int, IReadOnlyDictionary<int, string>>();
        var worklist = new Queue<int>();
        var queued = new HashSet<int>();
        void Enqueue(int id)
        {
            if (queued.Add(id))
            {
                worklist.Enqueue(id);
            }
        }

        Enqueue(method.EntryBlockId);
        foreach (var block in method.Blocks)
        {
            Enqueue(block.Id);
        }

        var iterations = 0;
        while (worklist.Count > 0 && iterations++ < 50_000)
        {
            var id = worklist.Dequeue();
            queued.Remove(id);
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            Dictionary<int, string>? entry = null;
            if (predecessors.TryGetValue(id, out var preds))
            {
                foreach (var pred in preds)
                {
                    if (!outs.TryGetValue(pred, out var predOut))
                    {
                        continue;
                    }

                    if (entry is null)
                    {
                        entry = new Dictionary<int, string>(predOut);
                        continue;
                    }

                    foreach (var key in entry.Keys.ToArray())
                    {
                        if (!predOut.TryGetValue(key, out var other) || !string.Equals(other, entry[key], StringComparison.Ordinal))
                        {
                            entry.Remove(key);
                        }
                    }
                }
            }

            entry ??= [];
            var exit = new Dictionary<int, string>(entry);
            foreach (var statement in block.Statements)
            {
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
                {
                    continue;
                }

                if (TryParseTypeInfoName(PeelTypeCoercion(assign.Value, definitions), out var name))
                {
                    exit[local.Id] = name;
                }
                else
                {
                    exit.Remove(local.Id);
                }
            }

            entries[id] = entry;
            if (outs.TryGetValue(id, out var previous)
                && previous.Count == exit.Count
                && previous.All(pair => exit.TryGetValue(pair.Key, out var value) && string.Equals(value, pair.Value, StringComparison.Ordinal)))
            {
                continue;
            }

            outs[id] = exit;
            foreach (var successor in SemanticReachability.Successors(block))
            {
                Enqueue(successor);
            }
        }

        return entries;
    }

    /// <summary>
    /// TypeInfo 经常被抄进多个 SSA 名：<c>x1 = typeof(T); x1 = typeof(T)</c>。
    /// Collect 对多次赋值的局部不记定义，这里按解析出的类型名收。
    /// </summary>
    private static Dictionary<int, string> CollectTypeInfoLocals(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var names = new Dictionary<int, HashSet<string>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
                || !TryParseTypeInfoName(PeelTypeCoercion(assign.Value, definitions), out var name))
            {
                continue;
            }

            if (!names.TryGetValue(local.Id, out var set))
            {
                set = new HashSet<string>(StringComparer.Ordinal);
                names[local.Id] = set;
            }

            set.Add(name);
        }

        return names
            .Where(entry => entry.Value.Count == 1)
            .ToDictionary(entry => entry.Key, entry => entry.Value.First());
    }

    private static bool TryParseTypeInfoName(SemanticExpression expression, out string fullName)
    {
        fullName = "";
        return expression is SemanticExpression.RuntimeIntrinsic intrinsic
            && FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                intrinsic.Name,
                out _,
                out fullName);
    }

    /// <summary>
    /// codegen 常把 TypeInfo 收成 <c>(T)(object)typeof(T)</c> /
    /// <c>abi.return_cast(typeof(T))</c>。剥开之后才认得出类型槽。
    /// </summary>
    private static SemanticExpression PeelTypeCoercion(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        for (var depth = 0; depth < 6; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Unary { Operator: "as" or "cast" or "conv" } unary:
                    current = PeelConversions(SemanticDefinitions.Deref(unary.Operand, definitions));
                    continue;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "abi.return_cast" or "castclass" or "isinst" or "unbox",
                    Arguments: [var inner, ..]
                }:
                    current = PeelConversions(SemanticDefinitions.Deref(inner, definitions));
                    continue;
                default:
                    return current;
            }
        }

        return current;
    }

    /// <summary>
    /// TypeInfo 指针经常落在 SIMD 首 lane：<c>load.compound_part(typeof(T), 0)</c>
    /// 或 <c>load.unknown(typeof(T))</c>。那就是 <c>Il2CppClass*</c> 本身，
    /// 和 <c>IsInstSealed</c> 比较的 <c>targetType</c> 是同一个值。
    /// </summary>
    private static bool TryTypeName(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out string fullName)
    {
        var current = PeelTypeCoercion(expression, definitions);
        for (var depth = 0; depth < 4; depth++)
        {
            if (TryTypeNameDirect(current, definitions, typeLocals, out fullName))
            {
                return true;
            }

            var peeled = PeelKlassLoad(current, definitions);
            if (ReferenceEquals(peeled, current) || peeled.Equals(current))
            {
                return false;
            }

            current = PeelTypeCoercion(peeled, definitions);
        }

        fullName = "";
        return false;
    }

    private static bool TryTypeNameDirect(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out string fullName)
    {
        fullName = "";
        if (expression is SemanticExpression.Local typed
            && typeLocals.TryGetValue(typed.Id, out fullName))
        {
            return true;
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Local defined
            && typeLocals.TryGetValue(defined.Id, out fullName))
        {
            return true;
        }

        return TryParseTypeInfoName(PeelTypeCoercion(current, definitions), out fullName);
    }

    /// <summary>
    /// 已经认出 Castclass 的 <c>(obj, T)</c> 之后，同方法里的
    /// <c>x = IsInst(obj, T)</c> 就是那个转型结果，源码里是 <c>obj</c>。
    /// </summary>
    private static SemanticMethod ReplaceCastClass(
        SemanticMethod method,
        HashSet<(int Object, string Type)> pairs,
        IReadOnlyDictionary<int, string> typeLocals,
        ref int folded)
    {
        if (pairs.Count == 0)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Expression expression
                    && IsUnknownCall(expression.Value, out var unused)
                    && (IsCastClassPair(unused, definitions, typeLocals, pairs)
                        || IsLeftoverRaiseOfAs(unused, definitions, typeLocals, pairs)))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: { } value
                    } assign
                    && IsUnknownCall(value, out var inst)
                    && TryCastClassObject(inst, definitions, typeLocals, pairs, out var obj))
                {
                    var target = local;
                    SemanticExpression castValue = obj;
                    foreach (var argument in inst.Arguments)
                    {
                        if (TryTypeKey(argument, definitions, typeLocals, out var key))
                        {
                            var castType = new TypeConstraint.ManagedReference(key, local.Evidence);
                            target = local with
                            {
                                Type = castType
                            };
                            if (obj.Type is not TypeConstraint.ManagedReference { Type: { } existing }
                                || !TypeKey.SameDefinition(existing, key))
                            {
                                castValue = new SemanticExpression.Unary("cast", obj, castType, assign.Evidence);
                            }

                            break;
                        }
                    }

                    statements.Add(assign with { Target = target, Value = castValue });
                    folded++;
                    changed = true;
                    continue;
                }

                statements.Add(statement);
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
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static void RememberPair(
        HashSet<(int Object, string Type)> pairs,
        SemanticExpression obj,
        string typeName,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (TryLocalId(PeelKlassLoad(obj, definitions), definitions, out var id))
        {
            pairs.Add((id, typeName));
        }
    }

    private static bool IsCastClassPair(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs) =>
        TryCastClassObject(call, definitions, typeLocals, pairs, out _);

    /// <summary>
    /// 仅当失败边调用本身已绑定为 CastClass / Throw helper，且对象与目标类型名均与已认出的 Castclass 对上时才删去，
    /// 绝不因对象曾做过 <c>as</c> 就误删对任意其他类型的调用。
    /// </summary>
    private static bool IsLeftoverRaiseOfAs(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs) =>
        call.Operation is RuntimeOperation.CastClass or RuntimeOperation.Throw
        && TryIsInstCall(call, definitions, typeLocals, out var obj, out var typeName)
        && TryLocalId(obj, definitions, out var id)
        && pairs.Contains((id, typeName));

    private static bool TryCastClassObject(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        HashSet<(int Object, string Type)> pairs,
        out SemanticExpression obj)
    {
        obj = default!;
        if (!TryIsInstCall(call, definitions, typeLocals, out obj, out var typeName)
            || !TryLocalId(obj, definitions, out var id)
            || !pairs.Contains((id, typeName)))
        {
            return false;
        }

        return true;
    }

    private static bool TryIsInstValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out SemanticExpression obj,
        out string typeName)
    {
        obj = default!;
        typeName = "";
        var current = SemanticDefinitions.Deref(expression, definitions);
        return IsUnknownCall(current, out var call)
            && TryIsInstCall(call, definitions, typeLocals, out obj, out typeName);
    }

    private static bool TryStandaloneIsInst(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out SemanticExpression obj,
        out TypeKey type)
    {
        obj = default!;
        type = default!;
        return IsUnknownCall(expression, out var call)
            // 已经按 helper 地址绑成分配 / 装拆箱的调用不是类型测试：`Box(klass, &t)` 也是「一个类型加一个值」，
            // 收成 `&t as T` 就把装箱的那颗值丢了（GetGameInfoParameters.ToJsonString）。
            && call.Operation is not (RuntimeOperation.Box or RuntimeOperation.Unbox or RuntimeOperation.ObjectNew
                or RuntimeOperation.ArrayNew or RuntimeOperation.ExceptionNew)
            && TryIsInstCall(call, definitions, typeLocals, out obj, out _)
            // isinst 的操作数是个引用，常量不可能是。`il2cpp_array_new(T[] 的 TypeInfo, 16)`
            // 也是「一个类型加一个整数」的两实参形状，收成 `16 as T[]` 既是错的语义，
            // 也编不过。类型槽认得越准，这种撞形状就越容易发生。
            && SemanticDefinitions.Deref(obj, definitions) is not SemanticExpression.Constant
            && IsTwoArgumentIsInst(call, obj, definitions, typeLocals)
            && TryTypeKeyFromCall(call, definitions, typeLocals, out type)
            // C# 的 as 只能用于引用类型或可空类型。类型槽认得出基元之后，
            // 「一个类型加一个值」的两实参调用就会撞上 isinst 这条规则，
            // 收成 `x as long` 编不过——那种形状是别的 helper，不是 isinst。
            && !IsPrimitive(type);
    }

    /// <summary>
    /// 基元类型。<c>as</c> 与 <c>castclass</c> 都只对引用类型成立。
    /// </summary>
    private static bool IsPrimitive(TypeKey type) =>
        string.Equals(type.Namespace, "System", StringComparison.Ordinal)
        && PrimitiveNames.Contains(type.Name);

    private static readonly HashSet<string> PrimitiveNames = new(StringComparer.Ordinal)
    {
        "Boolean", "Byte", "SByte", "Char", "Int16", "UInt16", "Int32", "UInt32",
        "Int64", "UInt64", "Single", "Double", "IntPtr", "UIntPtr", "Void"
    };

    /// <summary>
    /// 接口 resolve 是 <c>(obj, typeof(IEnumerator), slot)</c>。多出来的整数槽
    /// 不是 ABI 残留，不能收成 <c>as</c>。
    /// </summary>
    private static bool IsTwoArgumentIsInst(
        SemanticExpression.RuntimeIntrinsic call,
        SemanticExpression obj,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals)
    {
        foreach (var argument in call.Arguments)
        {
            if (TryTypeName(argument, definitions, typeLocals, out _))
            {
                continue;
            }

            if (SemanticDefinitions.Deref(argument, definitions) is SemanticExpression.Unknown)
            {
                continue;
            }

            if (MethodInfoCallFolding.IsCompilerHiddenMethodInfo(argument, definitions))
            {
                continue;
            }

            if (SameObject(argument, obj, definitions)
                || SameObject(PeelKlassLoad(argument, definitions), obj, definitions))
            {
                continue;
            }

            return false;
        }

        return true;
    }

    private static bool TryTypeKeyFromCall(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out TypeKey type)
    {
        type = default!;
        foreach (var argument in call.Arguments)
        {
            if (TryTypeKey(argument, definitions, typeLocals, out type))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryIsInstCall(
        SemanticExpression.RuntimeIntrinsic call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, string> typeLocals,
        out SemanticExpression obj,
        out string typeName)
    {
        obj = default!;
        typeName = "";
        SemanticExpression? foundObj = null;
        var types = 0;
        foreach (var argument in call.Arguments)
        {
            if (TryTypeName(argument, definitions, typeLocals, out var name))
            {
                types++;
                typeName = name;
                continue;
            }

            if (SemanticDefinitions.Deref(argument, definitions) is SemanticExpression.Unknown)
            {
                continue;
            }

            if (MethodInfoCallFolding.IsCompilerHiddenMethodInfo(argument, definitions))
            {
                continue;
            }

            // 认成 IsInst / CastClass 的 helper 收的是对象本身：0 号位移的读是从存储位置（帧槽、ref 形参）取出那颗对象，
            // 不是 obj->klass（那是 IsAssignableFrom 的形状）。剥掉就把读丢了，`as` 套在地址上
            // （GA_MiniJSON foreach 的 finally：`IDisposable d = (sp + 40) as IDisposable`）。
            foundObj ??= call.Operation is RuntimeOperation.IsInst or RuntimeOperation.CastClass
                ? PeelConversions(SemanticDefinitions.Deref(argument, definitions))
                : PeelKlassLoad(argument, definitions);
        }

        if (types != 1 || foundObj is null)
        {
            return false;
        }

        obj = foundObj;
        return true;
    }

    private static SemanticExpression PeelKlassLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelConversions(SemanticDefinitions.Deref(expression, definitions));
        // 2020–6000：obj->klass 一层；catch 过滤是 wrapper->ex->klass 两层。
        // 偏移 0 都是首指针，不是某个游戏自己的字段表。
        for (var depth = 0; depth < 3; depth++)
        {
            if (current is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound" or "load.compound_part",
                    Arguments.Length: >= 1
                } load
                || (load.Arguments.Length >= 2
                    && !(SemanticConstants.TryInt64(load.Arguments[1], out var offset) && offset == 0)))
            {
                break;
            }

            current = PeelConversions(SemanticDefinitions.Deref(load.Arguments[0], definitions));
        }

        return PeelConversions(current);
    }

    private static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            if (expression is not SemanticExpression.Unary unary)
            {
                return expression;
            }

            expression = unary.Operand;
        }

        return expression;
    }

    /// <summary>
    /// <c>class_is_assignable_from</c> 收成 <c>as T</c> 之后，把
    /// <c>(flag &amp; 1) == 0</c> 改成空检查。原生 helper 返回 0/1，
    /// 对象指针的低位测试没有这个含义。
    /// </summary>
    private static SemanticMethod RewriteAssignableBitTests(
        SemanticMethod method,
        ref int folded)
    {
        var asLocals = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: SemanticExpression.Unary { Operator: "as" }
                })
            {
                asLocals.Add(local.Id);
            }
        }

        if (asLocals.Count == 0)
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = RewriteAssignableBitTestStatement(statements[index], asLocals, ref folded);
                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                statements[index] = next;
                changed = true;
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
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticStatement RewriteAssignableBitTestStatement(
        SemanticStatement statement,
        IReadOnlySet<int> asLocals,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteAssignableBitTest(branch.Condition, asLocals, ref folded)
            },
            SemanticStatement.Assign assign => assign with
            {
                Value = RewriteAssignableBitTest(assign.Value, asLocals, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = RewriteAssignableBitTest(value, asLocals, ref folded) },
            _ => statement
        };

    private static SemanticExpression RewriteAssignableBitTest(
        SemanticExpression expression,
        IReadOnlySet<int> asLocals,
        ref int folded)
    {
        if (expression is SemanticExpression.Binary { Operator: "==" or "!=" } compare
            && (TryLowBitOfAs(compare.Left, asLocals, out var left)
                && IsIntegerZero(compare.Right)
                || TryLowBitOfAs(compare.Right, asLocals, out left)
                && IsIntegerZero(compare.Left)))
        {
            folded++;
            return compare with
            {
                Left = left,
                Right = new SemanticExpression.Constant(0L, compare.Right.Type, compare.Evidence)
            };
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteAssignableBitTest(binary.Left, asLocals, ref folded),
                Right = RewriteAssignableBitTest(binary.Right, asLocals, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = RewriteAssignableBitTest(unary.Operand, asLocals, ref folded) },
            _ => expression
        };
    }

    private static bool TryLowBitOfAs(
        SemanticExpression expression,
        IReadOnlySet<int> asLocals,
        out SemanticExpression.Local local)
    {
        local = default!;
        if (expression is not SemanticExpression.Binary { Operator: "&" } mask)
        {
            return false;
        }

        if (mask.Left is SemanticExpression.Local left && asLocals.Contains(left.Id) && IsIntegerOne(mask.Right))
        {
            local = left;
            return true;
        }

        if (mask.Right is SemanticExpression.Local right && asLocals.Contains(right.Id) && IsIntegerOne(mask.Left))
        {
            local = right;
            return true;
        }

        return false;
    }

    private static bool IsIntegerZero(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 0;

    private static bool IsIntegerOne(SemanticExpression expression) =>
        SemanticConstants.TryInt64(expression, out var value) && value == 1;

    private static bool SameObject(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        left = PeelKlassLoad(left, definitions);
        right = PeelKlassLoad(right, definitions);
        if (TryLocalId(left, definitions, out var leftId)
            && TryLocalId(right, definitions, out var rightId))
        {
            return leftId == rightId;
        }

        return left.Equals(right);
    }

    private static bool TryLocalId(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int id)
    {
        var current = PeelConversions(expression);
        if (current is SemanticExpression.Local local)
        {
            if (definitions.TryGetValue(local.Id, out var next)
                && next is SemanticExpression.Local copied)
            {
                id = copied.Id;
                return true;
            }

            id = local.Id;
            return true;
        }

        id = -1;
        return false;
    }

    private static bool IsNull(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: { } value })
        {
            return expression is SemanticExpression.Constant { Value: null };
        }

        return value is 0L or 0UL or 0 or 0U or false or 0f or 0d
            || value is float single && single == 0
            || value is double number && number == 0;
    }
}
