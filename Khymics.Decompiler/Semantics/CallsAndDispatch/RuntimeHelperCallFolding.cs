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
        // Resolve boolean consumers before object casts, including in early
        // dispatch windows where ordinary boxing has deliberately been deferred.
        method = JointSolver.BoxingFacts.FoldWouldBoxProbes(method,
            SemanticLayoutHelper.CoreLibAssembly(method, layout as IInstanceFieldLookup), ref literalInits);
        method = ForwardReachingTypeOperands(method);
        method = FoldFieldArrayInitializers(method, layout, fieldData, ref literalInits);
        method = FoldStringLiteralInitialization(method, ref literalInits);
        method = FoldTypeInfoInitialization(method, layout, ref literalInits);
        var definitions = SemanticDefinitions.Collect(method);
        var typeLocals = CollectTypeInfoLocals(method, definitions);
        var arrayTypes = ArrayTypesFromCopies(method);
        arrayTypes = ArrayTypesFromElementStores(method, arrayTypes);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var rewritten = new Dictionary<int, SemanticBlock>();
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
                        out var success,
                        out var sealedCastObj,
                        out var sealedCastType,
                        out var nullFailure))
                {
                    if (sealedCastObj is not null && sealedCastType is { } resolvedSealedType)
                    {
                        provenCasts.Add(new ProvenCast(block.Id, success, sealedCastObj, resolvedSealedType, nullFailure));
                    }

                    if (nullFailure is not null)
                    {
                        // 在证明可以物化转换之前保留包含异常的原始分支。
                        statements.Add(statement);
                        continue;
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

                // Stripped `RETHROW_IF_UNHANDLED`: `if (e != null) il2cpp_codegen_raise_exception(e);`
                if (block.Statements.Length == 2
                    && ReferenceEquals(statement, block.Statements[0])
                    && block.Statements[1] is SemanticStatement.Branch
                    && statement is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "call.unknown",
                            Operation: null,
                            Arguments: [SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: { Name: var excTypeName } } } excLoc]
                        }
                    }
                    && excTypeName.EndsWith("Exception", StringComparison.Ordinal)
                    && predecessors.TryGetValue(block.Id, out var rethrowPreds)
                    && rethrowPreds is [var guardPredId]
                    && blocks.TryGetValue(guardPredId, out var guardPredBlk)
                    && guardPredBlk.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch guardBr
                    && guardBr.TrueBlock != guardBr.FalseBlock
                    && PeelConversions(guardBr.Condition) is SemanticExpression.Binary { Operator: "==" or "!=", Left: var gl, Right: var gr }
                    && ((PeelConversions(gl) is SemanticExpression.Local l1 && l1.Id == excLoc.Id && IsZeroConstant(gr))
                        || (PeelConversions(gr) is SemanticExpression.Local l2 && l2.Id == excLoc.Id && IsZeroConstant(gl))))
                {
                    statements.Clear();
                    statements.Add(new SemanticStatement.Throw(excLoc, statement.Evidence, RuntimeRaised: false));
                    folded++;
                    changed = true;
                    break;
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
            provenCasts,
            ref folded);
        current = ApplyProvenCastClasses(current, provenCasts, layout, ref folded);
        current = FoldInlinedClassChecks(current, layout, typeLocals, ref folded);
        current = FoldInlinedIsInstClass(current, layout, typeLocals, ref folded);
        current = FoldInlinedIsInstSelect(current, layout, typeLocals, ref folded);
        current = FoldHasParentUnsafeExpressions(current, layout, typeLocals, ref folded);
        var replaced = FoldStandaloneIsInst(current, typeLocals, ref folded);
        // class_is_assignable_from 的原生结果是 0/1，codegen 写成 `(flag & 1) == 0`。
        // 收成 `as T` 之后必须改成空检查，否则会留下 `(ex as T) & 1`。
        replaced = RewriteAssignableBitTests(replaced, ref folded);
        replaced = FoldLambdas(replaced, layout, fieldData, ref folded);
        return folded == 0 && literalInits == 0
            ? new RuntimeHelperCallFoldingResult(method, 0)
            : new RuntimeHelperCallFoldingResult(replaced, folded + literalInits);
    }

    private static SemanticMethod FoldLambdas(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IFieldInitializerData? fieldData,
        ref int totalFolded)
    {
        var lambdaFolded = 0;
        var mapped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Lambda lambda)
            {
                return expression;
            }

            var graph = lambda.Graph;
            if (graph is not null)
            {
                var graphResult = Apply(graph, layout, fieldData);
                if (graphResult.Folded > 0)
                {
                    graph = graphResult.Method;
                    lambdaFolded += graphResult.Folded;
                }
            }

            var body = lambda.Body;
            if (!body.IsDefaultOrEmpty)
            {
                var synthetic = new SemanticMethod(
                    method.Method,
                    true,
                    lambda.Type,
                    lambda.Parameters)
                {
                    EntryBlockId = 0,
                    Abi = method.Abi
                };
                synthetic.AddBlock(new SemanticBlock(0, body, ImmutableArray<int>.Empty));
                synthetic.Locals.CopyFrom(method.Locals);
                var bodyResult = Apply(synthetic, layout, fieldData);
                if (bodyResult.Folded > 0)
                {
                    lambdaFolded += bodyResult.Folded;
                    if (bodyResult.Method.Blocks.Count == 1)
                    {
                        body = bodyResult.Method.Blocks[0].Statements;
                    }
                    else
                    {
                        body = ImmutableArray<SemanticStatement>.Empty;
                        graph = bodyResult.Method;
                    }
                }
            }

            return ReferenceEquals(graph, lambda.Graph) && ReferenceEquals(body, lambda.Body)
                ? lambda
                : lambda with { Body = body, Graph = graph };
        });

        totalFolded += lambdaFolded;
        return lambdaFolded == 0 ? method : mapped;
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
        var typeLocals = CollectTypeInfoLocals(method, definitions);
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
    private static SemanticMethod FoldTypeInfoInitialization(SemanticMethod method, IStaticFieldLookup? layout, ref int folded)
    {
        var candidates = new Dictionary<int, SemanticExpression.RuntimeIntrinsic>();
        var nonSlotUnboundCandidates = new HashSet<int>();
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
                        Operation: null or RuntimeOperation.MetadataInit or RuntimeOperation.TypeInit,
                        Arguments: [SemanticExpression.RuntimeIntrinsic { Name: var usage } typeInfo]
                    } initCall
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
                    if (initCall.Operation is null && !typeInfo.IsSlotAddress)
                    {
                        nonSlotUnboundCandidates.Add(target.Id);
                    }
                }

                continue;
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                switch (expression)
                {
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local read] }:
                        if (nonSlotUnboundCandidates.Contains(read.Id)
                            && candidates.TryGetValue(read.Id, out var candidateTypeInfo0)
                            && JointSolver.BoxingFacts.TypeOf(candidateTypeInfo0) is { } candidateKey0
                            && layout?.FindThreadStaticField(candidateKey0, 0, method.Method.DeclaringType) is not null)
                        {
                            objectUses.Add(read.Id);
                        }
                        else
                        {
                            klassReads.Add(read.Id);
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local read, var offset] }
                        when SemanticConstants.TryInt64(offset, out var readOffset):
                        if (nonSlotUnboundCandidates.Contains(read.Id)
                            && candidates.TryGetValue(read.Id, out var candidateTypeInfo)
                            && JointSolver.BoxingFacts.TypeOf(candidateTypeInfo) is { } candidateKey
                            && layout?.FindThreadStaticField(candidateKey, readOffset, method.Method.DeclaringType) is not null)
                        {
                            objectUses.Add(read.Id);
                        }
                        else
                        {
                            klassReads.Add(read.Id);
                        }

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
                case SemanticStatement.StoreIntrinsic store:
                    foreach (var local in store.Arguments.SelectMany(Locals))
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
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var (klassPointerLocals, klassPointerOwners) = CollectKlassPointerInfo(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            foreach (var statement in block.Statements)
            {
                var next = RewriteIsInst(statement, definitions, typeLocals, layout, ref folded, klassPointerLocals, klassPointerOwners);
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
    /// <see cref="MarkCastClassResults"/> 已在对应的到达定义上标明失败即抛的 Castclass。
    /// 无返回值的调用可能有副作用，不能仅凭对象和类型相同就忽略它。
    /// </summary>
    private static SemanticMethod FoldStandaloneIsInst(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        ref int folded)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            SemanticExpression.RuntimeIntrinsic? evaluated = null;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Expression unused)
                {
                    // 丢弃结果的重复类型查询只消除同一求值。不同调用目标或不同证据不能互相证明。
                    if (evaluated is not null
                        && unused.Value is SemanticExpression.RuntimeIntrinsic query
                        && query.Operation == evaluated.Operation
                        && query.DirectCallSite == evaluated.DirectCallSite
                        && (query.Operation == RuntimeOperation.IsInst
                            || query.Evidence.Items.SequenceEqual(evaluated.Evidence.Items))
                        && query.StructureReturn is null && !query.CallsResolvedMethod && !query.IsTailCall
                        && SemanticDefinitions.StructurallyEqual(evaluated, query))
                    {
                        folded++;
                        changed = true;
                        continue;
                    }

                    evaluated = null;
                    statements.Add(statement);
                    continue;
                }

                evaluated = null;
                var count = new FoldCount(folded);
                var next = SemanticExpressionRewrite.Statement(
                    statement,
                    expression => FoldIsInstValue(
                        expression,
                        definitions,
                        typeLocals,
                        count),
                    descendIntoLambdas: true);
                folded = count.Value;
                if (next is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local,
                        Value: SemanticExpression.Unary { Operator: "as" or "cast", Type: { } asType }
                    } assign && definitions.ContainsKey(local.Id))
                {
                    next = assign with { Target = local with { Type = asType } };
                    if (assign.Value is SemanticExpression.Unary { Operator: "as" }
                        && statement is SemanticStatement.Assign
                        {
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Operation: null or RuntimeOperation.IsInst, StructureReturn: null,
                                CallsResolvedMethod: false, IsTailCall: false
                            } query
                        }
                        && query.Arguments.All(argument => !EvaluationEffects.AnyObservable(argument))
                        && !SemanticExpressionWalk.All(query).Any(expr => expr is SemanticExpression.Local l && l.Id == local.Id))
                    {
                        evaluated = query;
                    }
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
        IReadOnlyDictionary<int, TypeKey> typeLocals,
        FoldCount folded)
    {
        if (!TryStandaloneIsInst(
                expression,
                definitions,
                typeLocals,
                out var obj,
                out var type,
                out var isBooleanKlassCheck))
        {
            return expression;
        }

        // obj 是顺着局部看穿出来的；是调用时写回持有它的局部，不能把那次调用再抄一份。
        obj = RegisterLanes.ObjectWord(SemanticForwarding.Forwardable(expression, obj, definitions), expression.Evidence);
        var mergedEv = expression.Evidence.Union(obj.Evidence);
        var asType = new TypeConstraint.ManagedReference(type, expression.Evidence);
        folded.Value++;
        if (SharedGenericUseFolding.IsTypeParameter(type))
        {
            return new SemanticExpression.Unary(
                "cast",
                obj,
                asType,
                mergedEv);
        }

        // castclass 就是 C# 的显式转换 `(T)obj`（失败抛 InvalidCastException）：只返回 obj 会把 T 丢掉，
        // 接口转换之后的接口调用、foreach 的元素转换之后的虚调用都解不出目标。
        if (expression is SemanticExpression.RuntimeIntrinsic { Operation: RuntimeOperation.CastClass })
        {
            return new SemanticExpression.Unary(
                "cast",
                obj,
                asType,
                mergedEv);
        }

        var asExpr = new SemanticExpression.Unary("as", obj, asType, mergedEv);
        if (isBooleanKlassCheck)
        {
            return new SemanticExpression.Binary(
                "!=",
                asExpr,
                new SemanticExpression.Constant(null, asType, mergedEv),
                new TypeConstraint.Integer(1, Signedness.Unsigned, mergedEv),
                mergedEv);
        }

        return asExpr;
    }

    private sealed class FoldCount(int value)
    {
        public int Value = value;
    }

    /// <summary>
    /// 内联的 <c>IsInstClass</c> / <c>CastclassClass</c>：
    /// <c>if (obj-&gt;klass-&gt;typeHierarchyDepth &lt; T-&gt;typeHierarchyDepth) raise</c>
    /// 再 <c>if (obj-&gt;klass-&gt;typeHierarchy[T.depth-1] != T) raise</c>。
    /// 偏移来自画像，不是写死的 304/200。失败边仍走
    /// <see cref="IsCastClassHelperBlock"/>。
    /// </summary>
    private sealed record ProvenCast(
        int BlockId,
        int SuccessBlockId,
        SemanticExpression Obj,
        TypeKey TargetType,
        SemanticExpression.NewObject? NullFailure,
        bool IsDepthCheck = false);

    private static SemanticMethod FoldInlinedClassCast(
        SemanticMethod method,
        IStaticFieldLookup? layout,
        IReadOnlyDictionary<int, TypeKey> typeLocals,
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
                    depth,
                    hierarchy,
                    pointerSize,
                    out var success,
                    out var castObj,
                    out var castType,
                    out var nullFailure,
                    out var depthCheck))
            {
                continue;
            }

            if (castObj is not null && castType is { } resolvedType)
            {
                provenCasts.Add(new ProvenCast(block.Id, success, castObj, resolvedType, nullFailure, depthCheck));
            }

            if (nullFailure is not null)
            {
                continue;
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

        static bool Continues(ProvenCast head, ProvenCast tail) =>
            SameCastSubject(head.Obj, tail.Obj)
            && head.TargetType == tail.TargetType
            && (head.NullFailure is null
                ? tail.NullFailure is null
                : head.IsDepthCheck && !tail.IsDepthCheck
                    && tail.NullFailure?.ObjectType == head.NullFailure.ObjectType);

        // 合并连续两步的同 (obj, T) 检查链（如 depth 检查块 → hierarchy 检查块）。
        var consumedAsContinuation = new HashSet<int>();
        foreach (var cast in byBlock.Values)
        {
            if (byBlock.TryGetValue(cast.SuccessBlockId, out var nextCast)
                && Continues(cast, nextCast))
            {
                consumedAsContinuation.Add(nextCast.BlockId);
            }
        }

        var chains = new List<(ProvenCast First, ProvenCast Last)>();
        foreach (var cast in byBlock.Values)
        {
            if (consumedAsContinuation.Contains(cast.BlockId))
            {
                continue;
            }

            var last = cast;
            var seen = new HashSet<int>();
            while (seen.Add(last.BlockId)
                && byBlock.TryGetValue(last.SuccessBlockId, out var nextCast)
                && Continues(last, nextCast))
            {
                last = nextCast;
            }

            chains.Add((cast, last));
        }

        foreach (var (first, last) in chains)
        {
            var entryBlockId = first.BlockId;
            var lastCheckBlockId = last.BlockId;
            var exitBlockId = last.SuccessBlockId;
            var targetType = first.TargetType;
            var obj = PeelConversions(first.Obj);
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
                && already == targetType)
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
            if (first.NullFailure is not null
                && (last.IsDepthCheck
                    || !currentBlocks[entryBlockId].ExceptionSuccessors.IsEmpty
                    || !currentBlocks.TryGetValue(lastCheckBlockId, out var check)
                    || !check.ExceptionSuccessors.IsEmpty
                    || first.IsDepthCheck && (preds.GetValueOrDefault(lastCheckBlockId)?.Count != 1
                        || check.Statements[..^1].Any(stmt => stmt is not SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                            || !IsPureAssignment(assign) || EvaluationEffects.AnyObservable(assign.Value)))))
            {
                continue;
            }

            var isNullDiamond = TryFindNullBypassGuard(
                entryBlockId,
                exitBlockId,
                obj,
                currentBlocks,
                preds,
                out var nullGuardBlockId,
                out var joinBlockId);
            if (isNullDiamond && first.NullFailure is null)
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
            var conversion = new SemanticExpression.Unary(
                first.NullFailure is null ? "cast" : "as", obj, castConstraint, obj.Evidence);
            var castAssign = new SemanticStatement.Assign(castLocal, conversion, conversion.Evidence);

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
            if (first.NullFailure is not null && first.IsDepthCheck)
            {
                var entry = currentBlocks[entryBlockId];
                trialRewritten[entryBlockId] = entry with
                {
                    Statements = [.. entry.Statements[..^1], new SemanticStatement.Branch(lastCheckBlockId, entry.Statements[^1].Evidence)]
                };
            }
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

            // 在实际改绑的使用点核验解引用。汇合点若有别的前驱，原接收者并不一定来自这次转换。
            if (first.NullFailure is { } failure
                && (!replacedInDominated.TryGetValue(ResolveThroughTrampolines(exitBlockId, currentBlocks), out var use)
                    || !DereferencesImmediately(use, castLocal, targetType)))
            {
                var guard = new SemanticExpression.Binary(
                    "??", conversion, new SemanticExpression.Unary("throw", failure, castConstraint, failure.Evidence),
                    castConstraint, obj.Evidence.Union(failure.Evidence));
                var anchor = trialRewritten[anchorBlockId];
                replacedInDominated[anchorBlockId] = anchor with
                {
                    Statements = anchor.Statements.SetItem(anchor.Statements.Length - 2,
                        new SemanticStatement.Assign(castLocal, guard, guard.Evidence))
                };
            }

            method = SemanticReachability.KeepReachable(trialMethod, replacedInDominated);
            folded++;
        }

        return method;

        static bool DereferencesImmediately(SemanticBlock use, SemanticExpression.Local subject, TypeKey targetType)
        {
            if (!use.ExceptionSuccessors.IsEmpty)
            {
                return false;
            }

            var value = use.Statements.FirstOrDefault() switch
            {
                SemanticStatement.Expression expression => expression.Value,
                SemanticStatement.Assign { Target: SemanticExpression.Local } assign => assign.Value,
                SemanticStatement.Return ret => ret.Value,
                _ => null
            };
            var receiver = value switch
            {
                SemanticExpression.Call { Dispatch: not (CallDispatch.Base or CallDispatch.LocalFunction) } call when call.Arguments.All(arg =>
                    arg is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Constant) => call.Receiver,
                SemanticExpression.Field { IsStatic: false } field => field.Receiver,
                _ => null
            };
            // 虚调用解析可能已按成功边收窄接收者类型。只剥离对已证明目标类型的转换。
            if (receiver is SemanticExpression.Unary
                {
                    Operator: "cast" or "as", Type: TypeConstraint.ManagedReference { Type: { } receiverType }
                } typed && targetType == receiverType)
            {
                receiver = typed.Operand;
            }

            return receiver is not null && SameCastSubject(receiver, subject);
        }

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
        IReadOnlyDictionary<int, TypeKey> methodTypeLocals,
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
        var (klassPointerLocals, klassPointerOwners) = CollectKlassPointerInfo(method);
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
                || !TryResolveKlassPointerObject(ref obj, klassPointerLocals, klassPointerOwners)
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
        IReadOnlyDictionary<int, TypeKey> typeLocals,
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
        IReadOnlyDictionary<int, TypeKey> typeLocals,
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
        if (condition is not SemanticExpression.Binary { Operator: "<" or ">" or "lt" or "gt" or "<=" or ">=" or "le" or "ge" or "<u" or ">u" or "<=u" or ">=u" } comparison)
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
            objShallowerIsTrue = comparison.Operator is ">" or "gt" or ">u" or ">=" or "ge" or ">=u";
        }
        else if (rightIsType && !leftIsType && TryHierarchyObject(leftBasis, definitions, typeLocals, out obj))
        {
            typeName = rightType;
            objShallowerIsTrue = comparison.Operator is "<" or "lt" or "<u" or "<=" or "le" or "<=u";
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
        IReadOnlyDictionary<int, TypeKey> typeLocals,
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
        IReadOnlyDictionary<int, TypeKey> typeLocals,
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
    /// 运行时 helper 的类型实参是写多次的局部，且在调用点上所有到达定义都是同一个类型令牌（<c>metadata.type:T</c>）时，将令牌代进实参。
    /// </summary>
    public static SemanticMethod ForwardReachingTypeOperands(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var assigned = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
            {
                assigned[local.Id] = assigned.GetValueOrDefault(local.Id) + 1;
            }
        }

        ReachingDefinitions? reaching = null;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        var changed = false;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var use = (block.Id, index);
                var statement = block.Statements[index];
                var rewritten = SemanticExpressionRewrite.Statement(statement, expression =>
                {
                    if (expression is not SemanticExpression.RuntimeIntrinsic { Operation: { } op } call
                        || !AcceptsTypeOperand(op)
                        || !call.Arguments.Any(Reused))
                    {
                        return expression;
                    }

                    var arguments = call.Arguments.Select(argument => Forward(argument, use)).ToImmutableArray();
                    return arguments.SequenceEqual(call.Arguments) ? expression : call with { Arguments = arguments };
                });
                changed |= !ReferenceEquals(rewritten, statement);
                statements.Add(rewritten);
            }

            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        return changed ? ReplaceBlocks(method, blocks) : method;

        static bool AcceptsTypeOperand(RuntimeOperation operation) => operation is
            RuntimeOperation.IsInst or RuntimeOperation.CastClass or RuntimeOperation.Box or RuntimeOperation.Unbox
            or RuntimeOperation.ObjectNew or RuntimeOperation.ArrayNew or RuntimeOperation.ClassInit
            or RuntimeOperation.TypeInit or RuntimeOperation.MetadataInit or RuntimeOperation.Rgctx
            or RuntimeOperation.FieldData or RuntimeOperation.WriteBarrier or RuntimeOperation.IsAssignableFrom
            or RuntimeOperation.BoxUnbox or RuntimeOperation.IsInstRuntime
            or RuntimeOperation.ConstrainedCall or RuntimeOperation.ConstrainedCallData or RuntimeOperation.StaticConstrainedCallData;

        bool Reused(SemanticExpression argument) =>
            argument is SemanticExpression.Local local && assigned.GetValueOrDefault(local.Id) >= 2;

        SemanticExpression Forward(SemanticExpression argument, (int Block, int Index) use)
        {
            if (!Reused(argument))
            {
                return argument;
            }

            var id = ((SemanticExpression.Local)argument).Id;
            if (!(reaching ??= new ReachingDefinitions(method)).TryResolveAll(id, use, out var values)
                || values[0] is not SemanticExpression.RuntimeIntrinsic token
                || !token.Name.StartsWith("metadata.type:", StringComparison.Ordinal))
            {
                return argument;
            }

            for (var i = 1; i < values.Count; i++)
            {
                if (!SemanticDefinitions.StructurallyEqual(token, values[i]))
                {
                    return argument;
                }
            }

            return token;
        }
    }

    private static SemanticMethod ReplaceBlocks(SemanticMethod method, IEnumerable<SemanticBlock> blocks)
    {
        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        foreach (var block in blocks)
        {
            result.AddBlock(block);
        }

        result.CopyMetadataFrom(method, copyDiagnostics: true);
        return result;
    }
}
