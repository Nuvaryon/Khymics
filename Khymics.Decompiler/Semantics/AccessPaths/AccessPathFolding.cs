using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record AccessPathFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 引擎一：按访问路径收 <c>load.unknown</c> / <c>store.unknown</c>。
///
/// 地址先求成线性形（<see cref="AddressEvaluator"/>），再按 metadata 布局解释
/// （<see cref="AccessPathResolver"/>）。两步都不看指令形状，所以对没见过的寻址写法同样成立；
/// 解不出就原样保留，绝不猜。地址是 φ 汇合（clang 尾合并两次读）时，把读提回各前驱
/// （<see cref="SinkMergedLoads"/>），等价于撤销那次合并。
/// <c>IL2CPP_TRACE_ACCESS=1</c> 时把剩下没收掉的访存连同原因码打到 stderr，供残留普查。
/// </summary>
public static partial class AccessPathFolding
{
    public static AccessPathFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        bool exactLoads = false,
        IReadOnlyDictionary<int, SemanticExpression>? outerDefinitions = null,
        bool includeStores = true,
        bool includeLoads = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null || (!includeStores && !includeLoads))
        {
            return new AccessPathFoldingResult(method, 0);
        }

        var folded = 0;
        method = NameArrayBases(method);
        if (includeStores)
        {
            method = SinkPreIncrementUpdates(ForwardFrameBlockCopies(method));
        }
        var resolver = new AccessPathResolver(lookup, method.Method.DeclaringType);
        var definitions = new AccessPathFacts(method, outerDefinitions);
        resolver.Definition = definitions.SingleDefinition;
        resolver.ArrayRankWitnesses = () => definitions.ArrayRankWitnesses;
        method = FoldInPlace(method, resolver, ref folded, exactLoads, outerDefinitions, includeStores, includeLoads);
        // 整颗聚合读解不开（不是一颗放得进寄存器的结构体）的 q 值才按 lane 拆成窄读，再折一遍。
        if (includeLoads && !exactLoads && SplitLaneReads(method, resolver) is var split && !ReferenceEquals(split, method))
        {
            method = FoldInPlace(split, resolver, ref folded, exactLoads: false, outerDefinitions, includeStores, includeLoads);
        }

        if (includeStores)
        {
            method = CoalesceSplitCopies(method, resolver, ref folded);
            method = SplitChunkCopies(method, resolver, ref folded);
        }

        if (includeLoads)
        {
            method = SinkMergedLoads(method, resolver, ref folded);
        }

        if (includeStores)
        {
            method = SinkMergedStores(method, resolver, ref folded);
        }

        return new AccessPathFoldingResult(method, folded);
    }

    /// <summary>
    /// 数组的数据指针提到循环外：<c>p = a.items + 32</c>，循环里 <c>load(p + i * 376, 68)</c>。基址是一次字段读，地址求值不穿过它（读的时机不能变），
    /// p 就成了求值的叶子，又标着数组类型，按数组头算位移就对不上任何东西。把那次读单独放进局部（<c>b = a.items; p = b + 32</c>），p 就是纯算术。
    /// C# <c>fixed (T* p = arr)</c> 编译出的可空数据指针局部（各处赋值都是 <c>0</c> 或 <c>arrExpr + 32</c>）同理：开一颗快照局部 <c>snap</c>，
    /// 每次给 p 赋非零指针前记下 <c>snap = arrExpr</c>、赋 0 前记下 <c>snap = null</c>，让 <see cref="AccessPathFacts.TryPinnedArrayBase"/> 统一识别。
    /// 还会往前走的 p 是游标（<c>p = a.items + 32; p = p + 4</c>），归游标那几趟。
    /// </summary>
    private static SemanticMethod NameArrayBases(SemanticMethod method)
    {
        var next = -1;
        var assignsByLocal = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!assignsByLocal.TryGetValue(target.Id, out var list))
                {
                    list = [];
                    assignsByLocal[target.Id] = list;
                }

                list.Add(value);
            }
        }

        var byRef = SemanticDefinitions.ByRefArguments(method);
        var uncovered = DefinitionCoverage.Uncovered(method);

        int AllocLocal()
        {
            if (next < 0)
            {
                next = method.Blocks
                    .SelectMany(item => item.Statements)
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .DefaultIfEmpty(0)
                    .Max() + 1;
            }

            return next++;
        }

        // 找出需要建快照局部的多赋值 / select 可空固定数组指针（C# fixed (T* p = expr)）。
        var pinnedSnapshots = new Dictionary<int, SemanticExpression.Local>();
        foreach (var (id, values) in assignsByLocal)
        {
            if (byRef.Contains(id) || uncovered.Contains(id))
            {
                continue;
            }

            TypeConstraint? commonType = null;
            SemanticExpression? singleStable = null;
            var allSameStable = true;
            var hasNonNull = false;
            var hasNullOrSelect = false;
            var needsSnapshot = false;
            var ok = true;
            foreach (var val in values)
            {
                if (AccessPathFacts.TryInteger(val, out var zero) && zero == 0)
                {
                    hasNullOrSelect = true;
                    continue;
                }

                if (PinnedDataPointerOf(val) is var (arr, _, _, isSelect))
                {
                    hasNonNull = true;
                    hasNullOrSelect |= isSelect;
                    if (commonType is null)
                    {
                        commonType = arr.Type;
                    }
                    else if (!TypeConstraintShape.Same(commonType, arr.Type))
                    {
                        ok = false;
                        break;
                    }

                    var isLocalOrParam = arr is SemanticExpression.Local or SemanticExpression.Parameter;
                    var stableVar = arr switch
                    {
                        SemanticExpression.Local l => assignsByLocal.GetValueOrDefault(l.Id)?.Count is null or <= 1 && !byRef.Contains(l.Id) && !uncovered.Contains(l.Id),
                        SemanticExpression.Parameter => true,
                        _ => false
                    };
                    if (!isLocalOrParam || !stableVar)
                    {
                        needsSnapshot = true;
                        allSameStable = false;
                    }
                    else if (singleStable is null)
                    {
                        singleStable = arr;
                    }
                    else if (!AccessPathFacts.SameValue(singleStable, arr))
                    {
                        needsSnapshot = true;
                        allSameStable = false;
                    }

                    continue;
                }

                ok = false;
                break;
            }

            if (ok && hasNonNull && (hasNullOrSelect || values.Count > 1) && needsSnapshot && !allSameStable && commonType is not null)
            {
                pinnedSnapshots[id] = new SemanticExpression.Local(AllocLocal(), null, commonType, commonType.Evidence);
            }
        }

        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        var changed = false;
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local pinned, Value: var pinnedValue } pinnedAssign
                    && pinnedSnapshots.TryGetValue(pinned.Id, out var snapshot))
                {
                    statements ??= CreatePrefix(block, index);
                    if (AccessPathFacts.TryInteger(pinnedValue, out var zero) && zero == 0)
                    {
                        statements.Add(new SemanticStatement.Assign(
                            snapshot,
                            new SemanticExpression.Constant(null, snapshot.Type, pinnedAssign.Evidence),
                            pinnedAssign.Evidence));
                        statements.Add(pinnedAssign);
                        changed = true;
                        continue;
                    }

                    if (PinnedDataPointerOf(pinnedValue) is var (arr, header, rebuild, _))
                    {
                        statements.Add(new SemanticStatement.Assign(snapshot, arr, pinnedAssign.Evidence));
                        statements.Add(pinnedAssign with { Value = rebuild(snapshot, header) });
                        changed = true;
                        continue;
                    }
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local pointer, Value: var value } assign
                    && assignsByLocal[pointer.Id].Count == 1
                    && DataPointerOf(value) is var (array, headerExpr, rebuildSingle))
                {
                    statements ??= CreatePrefix(block, index);
                    var named = new SemanticExpression.Local(AllocLocal(), null, array.Type, array.Evidence);
                    statements.Add(new SemanticStatement.Assign(named, array, assign.Evidence));
                    statements.Add(assign with { Value = rebuildSingle(named, headerExpr) });
                    changed = true;
                    continue;
                }

                statements?.Add(statement);
            }

            blocks.Add(statements is null ? block : block with { Statements = statements.ToImmutable() });
        }

        return changed ? WithBlocks(method, blocks) : method;

        static ImmutableArray<SemanticStatement>.Builder CreatePrefix(SemanticBlock block, int index)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length + 2);
            builder.AddRange(block.Statements.Take(index));
            return builder;
        }

        static (SemanticExpression Array, SemanticExpression Header, Func<SemanticExpression, SemanticExpression, SemanticExpression> Rebuild, bool IsSelect)? PinnedDataPointerOf(SemanticExpression value)
        {
            if (value is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [var condition, var whenTrue, var whenFalse]
                } select)
            {
                if (AccessPathFacts.TryInteger(whenTrue, out var zeroT) && zeroT == 0
                    && AnyArrayDataPointerOf(whenFalse) is var (arrF, hdrF, rebF))
                {
                    return (arrF, hdrF, (a, h) => select with { Arguments = [condition, whenTrue, rebF(a, h)] }, true);
                }

                if (AccessPathFacts.TryInteger(whenFalse, out var zeroF) && zeroF == 0
                    && AnyArrayDataPointerOf(whenTrue) is var (arrT, hdrT, rebT))
                {
                    return (arrT, hdrT, (a, h) => select with { Arguments = [condition, rebT(a, h), whenFalse] }, true);
                }

                return null;
            }

            return AnyArrayDataPointerOf(value) is var (arr, hdr, reb) ? (arr, hdr, reb, false) : null;
        }

        static (SemanticExpression Array, SemanticExpression Header, Func<SemanticExpression, SemanticExpression, SemanticExpression> Rebuild)? AnyArrayDataPointerOf(SemanticExpression value) =>
            value switch
            {
                SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } binary when IsHeader(right) && ManagedArrayType.IsSingleDimensional(left.Type) =>
                    (left, right, (array, header) => binary with { Left = array, Right = header }),
                SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } binary when IsHeader(left) && ManagedArrayType.IsSingleDimensional(right.Type) =>
                    (right, left, (array, header) => binary with { Left = header, Right = array }),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] } add when IsHeader(right) && ManagedArrayType.IsSingleDimensional(left.Type) =>
                    (left, right, (array, header) => add with { Arguments = [array, header] }),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var left, var right] } add when IsHeader(left) && ManagedArrayType.IsSingleDimensional(right.Type) =>
                    (right, left, (array, header) => add with { Arguments = [header, array] }),
                _ => null
            };

        static (SemanticExpression Array, SemanticExpression Header, Func<SemanticExpression, SemanticExpression, SemanticExpression> Rebuild)? DataPointerOf(SemanticExpression value) =>
            value switch
            {
                SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } binary when IsHeader(right) && IsArrayRead(left) =>
                    (left, right, (array, header) => binary with { Left = array, Right = header }),
                SemanticExpression.Binary { Operator: "+", Left: var left, Right: var right } binary when IsHeader(left) && IsArrayRead(right) =>
                    (right, left, (array, header) => binary with { Left = header, Right = array }),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } add when IsHeader(right) && IsArrayRead(left) =>
                    (left, right, (array, header) => add with { Arguments = [array, header] }),
                SemanticExpression.RuntimeIntrinsic { Name: "ptr.add", Arguments: [var left, var right] } add when IsHeader(left) && IsArrayRead(right) =>
                    (right, left, (array, header) => add with { Arguments = [header, array] }),
                _ => null
            };

        static bool IsHeader(SemanticExpression expression) =>
            AccessPathFacts.TryInteger(expression, out var offset) && offset == ManagedArrayType.VectorOffset;

        static bool IsArrayRead(SemanticExpression expression) =>
            expression is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call
            && ManagedArrayType.IsSingleDimensional(expression.Type);
    }

    /// <summary>残留普查（<c>IL2CPP_TRACE_ACCESS=1</c>）：在语义阶段最后跑一次，每处残留只记一遍。</summary>
    public static void ReportResidue(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        if (lookup is not null && Environment.GetEnvironmentVariable("IL2CPP_TRACE_ACCESS") == "1")
        {
            Census(method, new AccessPathResolver(lookup, method.Method.DeclaringType));
        }
    }

    private static SemanticMethod FoldInPlace(
        SemanticMethod method,
        AccessPathResolver resolver,
        ref int folded,
        bool exactLoads = false,
        IReadOnlyDictionary<int, SemanticExpression>? outerDefinitions = null,
        bool includeStores = true,
        bool includeLoads = true)
    {
        var facts = new AccessPathFacts(method, resolver.Lookup, outerDefinitions);
        var evaluator = new AddressEvaluator(facts) { ChunkCopied = ChunkCopiedLocals(method, facts) };
        var expectedValues = InferCompoundLoadValueTypes(method);
        var floatGprLoads = InferFloatGprLoadWidths(method, resolver.Lookup);
        var typedLocals = new Dictionary<int, TypeConstraint.ManagedValue>();
        var floatTypedLocals = new Dictionary<int, TypeConstraint.Float>();
        var count = new Counter();
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        var nextLocal = method.Blocks
            .SelectMany(b => b.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .DefaultIfEmpty(0)
            .Max() + 1;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            for (var index = 0; index < block.Statements.Length; index++)
            {
                // 改写是逐句一对一的，下标与原方法一致，到达定义按原方法的位置查。
                evaluator.Use = (block.Id, index);
                evaluator.Statement = block.Statements[index];
                var statement = block.Statements[index];
                TypeConstraint.ManagedValue? expected = null;
                TypeConstraint.ManagedValue? assignTargetValue = null;
                int? expectedFloatBits = null;
                if (statement is SemanticStatement.Assign { Target: var assignTarget, Value: var rawAssignValue })
                {
                    assignTargetValue = assignTarget.Type as TypeConstraint.ManagedValue;
                    if (rawAssignValue is SemanticExpression.RuntimeIntrinsic { Name: "load.compound", Type: TypeConstraint.Unknown })
                    {
                        expected = assignTargetValue
                            ?? (assignTarget is SemanticExpression.Local targetLocal && expectedValues.TryGetValue(targetLocal.Id, out var inferred)
                                ? inferred
                                : null);
                    }
                    else if (rawAssignValue is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Type: TypeConstraint.Integer { Width: 32 or 64, Signedness: Signedness.Unknown } or TypeConstraint.Unknown }
                        && assignTarget is SemanticExpression.Local floatTargetLocal
                        && floatGprLoads.TryGetValue(floatTargetLocal.Id, out var inferredBits))
                    {
                        expectedFloatBits = inferredBits;
                    }
                }

                SemanticStatement rewritten;
                if (!includeLoads)
                {
                    rewritten = statement;
                }
                else if (statement is SemanticStatement.Assign assignStatement)
                {
                    var rewrittenTarget = RewriteLoadTree(assignStatement.Target, evaluator, resolver, count, exactLoads);
                    var rewrittenValue = RewriteAssignValue(
                        assignStatement.Value,
                        evaluator,
                        resolver,
                        count,
                        expected,
                        assignTargetValue,
                        expectedFloatBits,
                        exactLoads);
                    rewritten = ReferenceEquals(rewrittenTarget, assignStatement.Target)
                        && ReferenceEquals(rewrittenValue, assignStatement.Value)
                        ? statement
                        : assignStatement with { Target = rewrittenTarget, Value = rewrittenValue };
                }
                else if (statement is SemanticStatement.Return { Value: { } returnValue } returnStatement)
                {
                    var expectedReturn = method.ReturnType as TypeConstraint.ManagedValue;
                    var rewrittenReturn = RewriteAssignValue(
                        returnValue,
                        evaluator,
                        resolver,
                        count,
                        expectedCompoundType: null,
                        assignTargetType: expectedReturn,
                        expectedFloatBits: null,
                        exactLoads: exactLoads);
                    rewritten = ReferenceEquals(rewrittenReturn, returnValue)
                        ? statement
                        : returnStatement with { Value = rewrittenReturn };
                }
                else
                {
                    rewritten = RewriteStatementLoads(statement, evaluator, resolver, count, exactLoads);
                }
                if (expected is not null
                    && rewritten is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: TypeConstraint.Unknown } assignedLocal, Value: SemanticExpression.Call { Type: TypeConstraint.ManagedValue resolvedValue } } assignedCall
                    && AccessPathFacts.SameType(resolvedValue.Type, expected.Type))
                {
                    rewritten = assignedCall with { Target = assignedLocal with { Type = resolvedValue } };
                    typedLocals[assignedLocal.Id] = resolvedValue;
                }
                else if (expectedFloatBits is { } resolvedFloatBits
                    && rewritten is SemanticStatement.Assign { Target: SemanticExpression.Local floatAssignedLocal, Value: { Type: TypeConstraint.Float { Width: var actualBits } resolvedFloat } } floatAssigned
                    && actualBits == resolvedFloatBits)
                {
                    rewritten = floatAssigned with { Target = floatAssignedLocal with { Type = resolvedFloat } };
                    floatTypedLocals[floatAssignedLocal.Id] = resolvedFloat;
                }

                if (!includeStores)
                {
                    statements.Add(rewritten);
                    continue;
                }

                if (TryBlockCopy(rewritten, evaluator, resolver) is { } assignment)
                {
                    count.Value++;
                    statements.Add(assignment);
                    continue;
                }

                if (TryFieldSpanCopy(rewritten, method, facts, evaluator, resolver) is { } copies)
                {
                    count.Value++;
                    statements.AddRange(copies);
                    continue;
                }

                if (TryFieldSpanStore(rewritten, evaluator, resolver, ref nextLocal, block, index) is { } lanes)
                {
                    count.Value++;
                    statements.AddRange(lanes);
                    continue;
                }

                if (IsPaddingStore(rewritten, evaluator, resolver))
                {
                    count.Value++;
                    continue;
                }

                statements.Add(RewriteStore(rewritten, evaluator, resolver, count));
            }

            evaluator.Use = null;
            evaluator.Statement = null;

            blocks.Add(block with { Statements = statements.ToImmutable() });
        }

        folded += count.Value;
        if (count.Value == 0)
        {
            return method;
        }

        // 若某无类型局部（如由 load.compound 定义、只赋给 decimal/Guid 出参的 v0）的全部定义都已收成该值类型，
        // 同步把它的 Unknown 读出现补上同一值类型，避免下游落成无谓的 `(T)` 强转。
        if (typedLocals.Count > 0)
        {
            var remainingUntyped = new HashSet<int>();
            foreach (var stmt in blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var val }
                    && typedLocals.TryGetValue(id, out var expectedVal)
                    && !(val.Type is TypeConstraint.ManagedValue mv && AccessPathFacts.SameType(mv.Type, expectedVal.Type)))
                {
                    remainingUntyped.Add(id);
                }
            }

            foreach (var id in remainingUntyped)
            {
                typedLocals.Remove(id);
            }

            if (typedLocals.Count > 0)
            {
                for (var i = 0; i < blocks.Count; i++)
                {
                    blocks[i] = blocks[i] with
                    {
                        Statements =
                        [
                            .. blocks[i].Statements.Select(stmt => SemanticExpressionRewrite.Statement(
                                stmt,
                                expr => expr is SemanticExpression.Local { Type: TypeConstraint.Unknown } loc
                                    && typedLocals.TryGetValue(loc.Id, out var resolved)
                                        ? loc with { Type = resolved }
                                        : expr))
                        ]
                    };
                }
            }
        }

        if (floatTypedLocals.Count > 0)
        {
            // 若 GPR 承载的浮点读已成功收成浮点字段，把同一纯浮点拷贝网里其余同宽且全覆盖定义的局部
            // 一并标回 Float，防止下游再把 0f / 拷贝局部当整数处理；未覆盖局部不跨方法重定型。
            var promotedFloats = floatTypedLocals
                .Where(kv => !facts.IsUncovered(kv.Key))
                .ToDictionary(kv => kv.Key, kv => kv.Value);
            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var stmt in blocks.SelectMany(b => b.Statements))
                {
                    if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: SemanticExpression.Local src }
                        && !facts.IsUncovered(dst.Id)
                        && floatGprLoads.TryGetValue(dst.Id, out var dstBits)
                        && promotedFloats.TryGetValue(src.Id, out var srcFloat)
                        && srcFloat.Width == dstBits
                        && !promotedFloats.ContainsKey(dst.Id))
                    {
                        promotedFloats[dst.Id] = srcFloat;
                        changed = true;
                    }
                }
            }

            for (var i = 0; i < blocks.Count; i++)
            {
                blocks[i] = blocks[i] with
                {
                    Statements =
                    [
                        .. blocks[i].Statements.Select(stmt =>
                        {
                            var mapped = SemanticExpressionRewrite.Statement(
                                stmt,
                                expr => expr is SemanticExpression.Local loc && promotedFloats.TryGetValue(loc.Id, out var ft)
                                    ? loc with { Type = ft }
                                    : expr);
                            if (mapped is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: SemanticExpression.Constant zeroConst } assignZero
                                && promotedFloats.TryGetValue(dst.Id, out var dstFloat)
                                && AccessPathFacts.TryInteger(zeroConst, out var z) && z == 0)
                            {
                                object zeroLiteral = dstFloat.Width == 64 ? 0d : 0f;
                                mapped = assignZero with { Value = new SemanticExpression.Constant(zeroLiteral, dstFloat, zeroConst.Evidence) };
                            }

                            return mapped;
                        })
                    ]
                };
            }
        }

        return WithBlocks(method, blocks);
    }

    /// <summary>
    /// ARM64 下 clang 常把纯搬运（不做浮点算术）的 float / double 字段经 GPR 寄存器（<c>ldr w / ldr x</c>）读出再传入
    /// <c>new Vector4(..., z, w)</c> 等浮点槽：降层把这类无符号位宽读记成 <c>i32:Unknown</c> / <c>i64:Unknown</c>。
    /// 本分析收集只被纯浮点槽消费（无任何整数算术 / 位运算 / 比较，可沿局部拷贝与 0 常量传递）的 GPR 读局部及其浮点位宽（32 / 64），
    /// 供 <see cref="RewriteLoad"/> 在整数口径解不出字段时按浮点字段口径重试。
    /// </summary>
    private static Dictionary<int, int> InferFloatGprLoadWidths(SemanticMethod method, IInstanceFieldLookup lookup)
    {
        var candidateWidth = new Dictionary<int, int>();
        var hasLoadDef = new HashSet<int>();
        var disqualified = new HashSet<int>();
        var copyEdges = new Dictionary<int, HashSet<int>>();
        var directFloatSink = new Dictionary<int, int>();

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                var width = target.Type switch
                {
                    TypeConstraint.Integer { Width: var w, Signedness: Signedness.Unknown } when w is 32 or 64 => w,
                    TypeConstraint.Unknown when value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", AccessWidth: var aw } && aw is 4 or 8 => aw * 8,
                    _ => 0
                };
                if (width == 0)
                {
                    disqualified.Add(target.Id);
                    continue;
                }

                if (candidateWidth.TryGetValue(target.Id, out var existingW) && existingW != width)
                {
                    disqualified.Add(target.Id);
                    continue;
                }

                candidateWidth[target.Id] = width;
                if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Type: TypeConstraint.Integer { Width: 32 or 64, Signedness: Signedness.Unknown } or TypeConstraint.Unknown })
                {
                    hasLoadDef.Add(target.Id);
                }
                else if (value is SemanticExpression.Local)
                {
                    // 拷贝边稍后检查两端均在候选集内。
                }
                else if ((AccessPathFacts.TryInteger(value, out var zero) && zero == 0)
                    || value is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 })
                {
                    // 0 / Default 也是合法浮点值（0f / 0d）。
                }
                else
                {
                    disqualified.Add(target.Id);
                }
            }
        }

        if (hasLoadDef.Count == 0)
        {
            return [];
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: SemanticExpression.Local src }:
                    if (candidateWidth.ContainsKey(src.Id))
                    {
                        if (dst.Type is TypeConstraint.Float { Width: var fw })
                        {
                            RecordFloatSink(src.Id, fw);
                        }
                        else if (candidateWidth.TryGetValue(dst.Id, out var dw) && dw == candidateWidth[src.Id] && !disqualified.Contains(dst.Id))
                        {
                            if (!copyEdges.TryGetValue(src.Id, out var edges))
                            {
                                copyEdges[src.Id] = edges = [];
                            }

                            edges.Add(dst.Id);
                        }
                        else
                        {
                            disqualified.Add(src.Id);
                        }
                    }

                    break;

                case SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Local src }
                    when candidateWidth.ContainsKey(src.Id):
                    if (target.Type is TypeConstraint.Float { Width: var targetFw })
                    {
                        RecordFloatSink(src.Id, targetFw);
                    }
                    else
                    {
                        disqualified.Add(src.Id);
                    }

                    if (target is not SemanticExpression.Local)
                    {
                        ScanUses(target, expectedFloat: null);
                    }

                    break;

                case SemanticStatement.Assign { Target: var target, Value: var value }:
                    if (target is not SemanticExpression.Local)
                    {
                        ScanUses(target, expectedFloat: null);
                    }

                    ScanUses(value, target.Type is TypeConstraint.Float { Width: var assignFw } ? assignFw : null);
                    break;

                case SemanticStatement.Return { Value: { } returned }:
                    ScanUses(returned, method.ReturnType is TypeConstraint.Float { Width: var retFw } ? retFw : null);
                    break;

                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        ScanUses(root, expectedFloat: null);
                    }

                    break;
            }
        }

        // 逆向传播淘汰与浮点汇：若拷贝目标被淘汰，源也淘汰；若拷贝目标流向浮点汇，源同样流向浮点汇。
        var changedProp = true;
        while (changedProp)
        {
            changedProp = false;
            foreach (var (src, dsts) in copyEdges)
            {
                if (disqualified.Contains(src))
                {
                    continue;
                }

                foreach (var dst in dsts)
                {
                    if (disqualified.Contains(dst))
                    {
                        disqualified.Add(src);
                        changedProp = true;
                        break;
                    }

                    if (directFloatSink.TryGetValue(dst, out var fw))
                    {
                        if (directFloatSink.TryGetValue(src, out var existing) && existing != fw)
                        {
                            disqualified.Add(src);
                            changedProp = true;
                            break;
                        }

                        if (!directFloatSink.ContainsKey(src))
                        {
                            directFloatSink[src] = fw;
                            changedProp = true;
                        }
                    }
                }
            }
        }

        var result = new Dictionary<int, int>();
        foreach (var (id, width) in candidateWidth)
        {
            if (!disqualified.Contains(id)
                && directFloatSink.TryGetValue(id, out var sinkWidth)
                && sinkWidth == width)
            {
                result[id] = width;
            }
        }

        return result;

        void RecordFloatSink(int id, int width)
        {
            if (!candidateWidth.TryGetValue(id, out var expected) || expected != width)
            {
                disqualified.Add(id);
                return;
            }

            if (directFloatSink.TryGetValue(id, out var existing) && existing != width)
            {
                disqualified.Add(id);
                return;
            }

            directFloatSink[id] = width;
        }

        void ScanUses(SemanticExpression expr, int? expectedFloat)
        {
            switch (expr)
            {
                case SemanticExpression.Local loc when candidateWidth.ContainsKey(loc.Id):
                    if (expectedFloat is { } fw)
                    {
                        RecordFloatSink(loc.Id, fw);
                    }
                    else
                    {
                        disqualified.Add(loc.Id);
                    }

                    return;

                case SemanticExpression.NewObject created:
                {
                    var paramTypes = created.ParameterTypes;
                    if (paramTypes.IsDefaultOrEmpty)
                    {
                        if (!created.Members.IsDefaultOrEmpty)
                        {
                            for (var i = 0; i < created.Arguments.Length; i++)
                            {
                                int? memberFloat = i < created.Members.Length
                                    && lookup.FindInstanceFieldByName(created.ObjectType, created.Members[i].Name, method.Method.DeclaringType) is { Type: TypeConstraint.Float { Width: var mw } }
                                    ? mw
                                    : null;
                                ScanUses(created.Arguments[i], memberFloat);
                            }

                            return;
                        }

                        if ((lookup as IConstructorSignatureLookup)?.ConstructorParameterTypes(created.ObjectType, created.Arguments.Length) is { } ctorParams)
                        {
                            paramTypes = ctorParams;
                        }
                    }

                    for (var i = 0; i < created.Arguments.Length; i++)
                    {
                        int? argFloat = !paramTypes.IsDefaultOrEmpty && i < paramTypes.Length && paramTypes[i] is TypeConstraint.Float { Width: var pw }
                            ? pw
                            : null;
                        ScanUses(created.Arguments[i], argFloat);
                    }

                    return;
                }

                case SemanticExpression.Call call:
                {
                    if (call.Receiver is { } r)
                    {
                        ScanUses(r, null);
                    }

                    if (call.StructureReturn is { } sret)
                    {
                        ScanUses(sret, null);
                    }

                    if (call.HiddenMethodInfo is { } hm)
                    {
                        ScanUses(hm, null);
                    }

                    var paramTypes = call.ParameterTypes;
                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        int? argFloat = !paramTypes.IsDefaultOrEmpty && i < paramTypes.Length && paramTypes[i] is TypeConstraint.Float { Width: var pw }
                            ? pw
                            : null;
                        ScanUses(call.Arguments[i], argFloat);
                    }

                    return;
                }

                default:
                    foreach (var child in SemanticExpressionWalk.Children(expr))
                    {
                        ScanUses(child, null);
                    }

                    return;
            }
        }
    }

    /// <summary>
    /// 只由未知类型的宽读（<c>load.compound</c> / <c>load.unknown</c>）定义、且全部读取使用都流向同一个值类型槽
    /// （如 <c>out decimal</c> / <c>out Guid</c> / 结构体返回）的局部：给出该唯一的值类型约束。
    /// </summary>
    private static Dictionary<int, TypeConstraint.ManagedValue> InferCompoundLoadValueTypes(SemanticMethod method)
    {
        var definedByLoad = new HashSet<int>();
        var disqualified = new HashSet<int>();
        var sinks = new Dictionary<int, TypeConstraint.ManagedValue>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (target.Type is not TypeConstraint.Unknown)
                {
                    disqualified.Add(target.Id);
                }
                else if (value is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown" })
                {
                    definedByLoad.Add(target.Id);
                }
                else
                {
                    disqualified.Add(target.Id);
                }
            }
        }

        definedByLoad.ExceptWith(disqualified);
        if (definedByLoad.Count == 0)
        {
            return [];
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: var target, Value: SemanticExpression.Local src }
                    when definedByLoad.Contains(src.Id):
                    if (target.Type is TypeConstraint.ManagedValue assignMv)
                    {
                        RecordSink(src.Id, assignMv);
                    }
                    else
                    {
                        disqualified.Add(src.Id);
                    }

                    if (target is not SemanticExpression.Local)
                    {
                        DisqualifyAny(target);
                    }

                    break;

                case SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown", Arguments: var args }
                    when args.Length is 2 or 3
                        && args[0] is SemanticExpression.Local src
                        && definedByLoad.Contains(src.Id)
                        && (args.Length == 2 || AccessPathFacts.TryInteger(args[2], out var off) && off == 0):
                    if (args[1].Type is TypeConstraint.ManagedValue storeMv)
                    {
                        RecordSink(src.Id, storeMv);
                    }
                    else if (args[1].Type is TypeConstraint.ManagedByRef { Type: { } brType })
                    {
                        RecordSink(src.Id, new TypeConstraint.ManagedValue(brType, args[1].Evidence));
                    }
                    else
                    {
                        disqualified.Add(src.Id);
                    }

                    DisqualifyAny(args[1]);
                    break;

                case SemanticStatement.Return { Value: SemanticExpression.Local src }
                    when definedByLoad.Contains(src.Id):
                    if (method.ReturnType is TypeConstraint.ManagedValue returnMv)
                    {
                        RecordSink(src.Id, returnMv);
                    }
                    else
                    {
                        disqualified.Add(src.Id);
                    }

                    break;

                case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }:
                    DisqualifyAny(value);
                    break;

                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        DisqualifyAny(root);
                    }

                    break;
            }
        }

        foreach (var id in disqualified)
        {
            sinks.Remove(id);
        }

        return sinks;

        void RecordSink(int id, TypeConstraint.ManagedValue candidate)
        {
            if (disqualified.Contains(id))
            {
                return;
            }

            if (sinks.TryGetValue(id, out var existing))
            {
                if (!AccessPathFacts.SameType(existing.Type, candidate.Type))
                {
                    disqualified.Add(id);
                    sinks.Remove(id);
                }

                return;
            }

            sinks[id] = candidate;
        }

        void DisqualifyAny(SemanticExpression expression)
        {
            foreach (var local in SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>())
            {
                if (definedByLoad.Contains(local.Id))
                {
                    disqualified.Add(local.Id);
                }
            }
        }
    }

    private static SemanticStatement RewriteStatementLoads(
        SemanticStatement statement,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        Counter count,
        bool exactLoads) =>
        statement switch
        {
            SemanticStatement.Expression exprStmt =>
                RewriteLoadTree(exprStmt.Value, evaluator, resolver, count, exactLoads) is var nextValue
                && ReferenceEquals(nextValue, exprStmt.Value)
                    ? statement
                    : exprStmt with { Value = nextValue },
            SemanticStatement.ConditionalBranch branch =>
                RewriteLoadTree(branch.Condition, evaluator, resolver, count, exactLoads) is var nextCond
                && ReferenceEquals(nextCond, branch.Condition)
                    ? statement
                    : branch with { Condition = nextCond },
            SemanticStatement.Throw thrown =>
                RewriteLoadTree(thrown.Value, evaluator, resolver, count, exactLoads) is var nextEx
                && ReferenceEquals(nextEx, thrown.Value)
                    ? statement
                    : thrown with { Value = nextEx },
            _ => SemanticExpressionRewrite.Statement(
                statement,
                expression => RewriteLoad(expression, evaluator, resolver, count, exactLoads: exactLoads))
        };

    /// <summary>
    /// 自顶向下传递调用 / 构造形参期望值类型（<c>Call.ParameterTypes[i]</c> / <c>NewObject.ParameterTypes[i]</c>）后，
    /// 再自底向上执行 <see cref="RewriteLoad"/>：确保作为 2 寄存器值类型实参传入的 <c>load.compound_part(val T, 0)</c>
    /// （如 <c>AddJoin(..., load.compound_part(edge.Top, 0))</c>、<c>op_Implicit(load.compound_part(_count, 0))</c>）
    /// 能按形参类型还原为整颗 <c>val T</c>，而不会被提前拆成首字段或滞留。
    /// </summary>
    private static SemanticExpression RewriteLoadTree(
        SemanticExpression expression,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        Counter count,
        bool exactLoads,
        TypeConstraint.ManagedValue? expectedTargetType = null)
    {
        switch (expression)
        {
            case SemanticExpression.Call call:
            {
                var receiver = call.Receiver is null ? null : RewriteLoadTree(call.Receiver, evaluator, resolver, count, exactLoads);
                if (receiver is not null
                    && TryResolveValueReceiver(call, receiver, evaluator, resolver) is { } resolvedReceiver)
                {
                    receiver = resolvedReceiver;
                    count.Value++;
                }

                var sret = call.StructureReturn is null ? null : RewriteLoadTree(call.StructureReturn, evaluator, resolver, count, exactLoads);
                var hidden = call.HiddenMethodInfo is null ? null : RewriteLoadTree(call.HiddenMethodInfo, evaluator, resolver, count, exactLoads);
                var argsChanged = false;
                var args = ImmutableArray.CreateBuilder<SemanticExpression>(call.Arguments.Length);
                for (var i = 0; i < call.Arguments.Length; i++)
                {
                    var expectedArg = !call.ParameterTypes.IsDefaultOrEmpty && i < call.ParameterTypes.Length
                        ? call.ParameterTypes[i] as TypeConstraint.ManagedValue
                        : null;
                    var nextArg = RewriteLoadTree(call.Arguments[i], evaluator, resolver, count, exactLoads, expectedArg);
                    argsChanged |= !ReferenceEquals(nextArg, call.Arguments[i]);
                    args.Add(nextArg);
                }

                var rebuilt = !argsChanged
                    && ReferenceEquals(receiver, call.Receiver)
                    && ReferenceEquals(sret, call.StructureReturn)
                    && ReferenceEquals(hidden, call.HiddenMethodInfo)
                        ? call
                        : call with
                        {
                            Receiver = receiver,
                            Arguments = args.MoveToImmutable(),
                            StructureReturn = sret,
                            HiddenMethodInfo = hidden
                        };
                return RewriteLoad(rebuilt, evaluator, resolver, count, assignTargetType: expectedTargetType, exactLoads: exactLoads);
            }
            case SemanticExpression.NewObject created:
            {
                var argsChanged = false;
                var args = ImmutableArray.CreateBuilder<SemanticExpression>(created.Arguments.Length);
                for (var i = 0; i < created.Arguments.Length; i++)
                {
                    var expectedArg = !created.ParameterTypes.IsDefaultOrEmpty && i < created.ParameterTypes.Length
                        ? created.ParameterTypes[i] as TypeConstraint.ManagedValue
                        : null;
                    var nextArg = RewriteLoadTree(created.Arguments[i], evaluator, resolver, count, exactLoads, expectedArg);
                    argsChanged |= !ReferenceEquals(nextArg, created.Arguments[i]);
                    args.Add(nextArg);
                }

                var rebuilt = !argsChanged ? created : created with { Arguments = args.MoveToImmutable() };
                return RewriteLoad(rebuilt, evaluator, resolver, count, assignTargetType: expectedTargetType, exactLoads: exactLoads);
            }
            case SemanticExpression.RuntimeIntrinsic intrinsic when expectedTargetType is not null:
            {
                var argsChanged = false;
                var args = ImmutableArray.CreateBuilder<SemanticExpression>(intrinsic.Arguments.Length);
                for (var i = 0; i < intrinsic.Arguments.Length; i++)
                {
                    var nextArg = RewriteLoadTree(intrinsic.Arguments[i], evaluator, resolver, count, exactLoads);
                    argsChanged |= !ReferenceEquals(nextArg, intrinsic.Arguments[i]);
                    args.Add(nextArg);
                }

                var rebuilt = !argsChanged ? intrinsic : intrinsic with { Arguments = args.MoveToImmutable() };
                return RewriteLoad(rebuilt, evaluator, resolver, count, assignTargetType: expectedTargetType, exactLoads: exactLoads);
            }
            case SemanticExpression.Binary binary:
            {
                var left = RewriteLoadTree(binary.Left, evaluator, resolver, count, exactLoads);
                var right = RewriteLoadTree(binary.Right, evaluator, resolver, count, exactLoads);
                var rebuilt = ReferenceEquals(left, binary.Left) && ReferenceEquals(right, binary.Right)
                    ? binary
                    : binary with { Left = left, Right = right };
                return RewriteLoad(rebuilt, evaluator, resolver, count, assignTargetType: expectedTargetType, exactLoads: exactLoads);
            }
            case SemanticExpression.Unary unary:
            {
                var operand = RewriteLoadTree(unary.Operand, evaluator, resolver, count, exactLoads);
                var rebuilt = ReferenceEquals(operand, unary.Operand) ? unary : unary with { Operand = operand };
                return RewriteLoad(rebuilt, evaluator, resolver, count, assignTargetType: expectedTargetType, exactLoads: exactLoads);
            }
            default:
                return SemanticExpressionRewrite.Expression(
                    expression,
                    node => RewriteLoad(node, evaluator, resolver, count, exactLoads: exactLoads));
        }
    }

    private static SemanticExpression RewriteAssignValue(
        SemanticExpression value,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        Counter count,
        TypeConstraint.ManagedValue? expectedCompoundType,
        TypeConstraint.ManagedValue? assignTargetType,
        int? expectedFloatBits = null,
        bool exactLoads = false)
    {
        // SemanticExpressionRewrite 自底向上先改子节点，可能重建顶层结点（ReferenceEquals 失效）：
        // 先改写子表达式，再对顶层结点带期望值类型调用 RewriteLoad，确保顶层 load.compound / load.compound_part 始终看得见赋值目标类型。
        var childrenRewritten = value switch
        {
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = [.. intrinsic.Arguments.Select(arg => RewriteLoadTree(arg, evaluator, resolver, count, exactLoads))]
            },
            _ => null
        };
        if (childrenRewritten is not null)
        {
            return RewriteLoad(childrenRewritten, evaluator, resolver, count, expectedCompoundType, assignTargetType, expectedFloatBits, exactLoads);
        }

        return RewriteLoadTree(value, evaluator, resolver, count, exactLoads, assignTargetType);
    }

    private static SemanticExpression RewriteLoad(
        SemanticExpression expression,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        Counter count,
        TypeConstraint? expectedCompoundType = null,
        TypeConstraint.ManagedValue? assignTargetType = null,
        int? expectedFloatBits = null,
        bool exactLoads = false)
    {
        if (TrySelectLoad(expression, evaluator, resolver) is { } selected)
        {
            count.Value++;
            return selected;
        }

        if (TryAggregateLoad(expression, evaluator, resolver, assignTargetType) is { } aggregate)
        {
            count.Value++;
            return aggregate;
        }

        // 截断一条 lane（`(int)load.register_lane(v, 1)`，ObscuredInt 的高字低半是 currentCryptoKey）：截下来的那几个字节才是一个字段。
        // 整条 8 字节的 lane 落在 4 字节字段上、高半还有别的字段时，它不是那一个字段（见 AccessPathResolver.AccessBytes）。
        // LowerCore 精确模式（exactLoads）只解内存读写，不提前拆开寄存器 lane（load.register_lane / load.compound_part），
        // 避免在 JoinedRegisterLaneFolding / HfaValuePacking 合并两寄存器聚合之前把第 0 路先折成首字段、拆散配对。
        if (!exactLoads
            && expression is SemanticExpression.Unary { Operator: "truncate", Operand: SemanticExpression.RuntimeIntrinsic { Name: "load.register_lane" or "load.compound_part" } truncatedLane } truncation
            && resolver.SlotWidth(truncation.Type) is (1 or 2 or 4) and var kept
            && TryLaneRead(truncatedLane, evaluator, resolver, (kept, truncation.Type)) is { } narrowField)
        {
            count.Value++;
            return narrowField;
        }

        if (!exactLoads && TryLaneRead(expression, evaluator, resolver, expectedTargetType: assignTargetType) is { } laneField)
        {
            count.Value++;
            return laneField;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" } compoundLoad
            && LoadAddress(compoundLoad, evaluator, out _) is { } compoundAddress
            && TryByteArrayUnalignedLoad(
                compoundAddress,
                compoundLoad.AccessWidth is > 0 and var cw ? cw : 16,
                compoundLoad.Type is TypeConstraint.Unknown && expectedCompoundType is not null ? expectedCompoundType : compoundLoad.Type,
                compoundLoad.Evidence,
                resolver) is { } unalignedCompound)
        {
            count.Value++;
            return unalignedCompound;
        }

        if (expression is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
            || LoadAddress(load, evaluator, out _) is not { } address)
        {
            return expression;
        }

        // 8 字节合并会用到 `<< 32..56`，发射器去掉内层 `(ulong)` 强转时会落成 C# 32 位移位回绕；
        // 8 字节的 byte[] 非对齐读交由下面的 TryByteArrayUnalignedLoad 产出位精确的 Unsafe.ReadUnaligned。
        if (load is { AccessWidth: 2 or 4, Type: not TypeConstraint.Integer { Signedness: Signedness.Signed } }
            && resolver.ResolveMergedBytes(address, load.AccessWidth, load.Type, load.Evidence) is { } merged)
        {
            count.Value++;
            return merged;
        }

        // 早趟在 LowerCore 里先于遗留 UnknownLoadFolding 运行时开启 exactLoads，避免把跨字段的宽读（如 ldr d 读 Vector3 的 x+y）
        // 提前塌缩成首字段 .x 而丢掉高位 lane；末趟 Finish 仍按原有口径兜底。
        var lvalue = ResolveSized(resolver, address, load.Type, load.Evidence, load.AccessWidth, exact: exactLoads);
        if (lvalue is null && expectedFloatBits is 32 or 64)
        {
            var floatAccess = new TypeConstraint.Float(expectedFloatBits.Value, load.Evidence);
            if (ResolveSized(resolver, address, floatAccess, load.Evidence, load.AccessWidth, exact: exactLoads) is { Type: TypeConstraint.Float { Width: var w } } floatLvalue
                && w == expectedFloatBits.Value)
            {
                lvalue = floatLvalue;
            }
        }

        if (lvalue is null)
        {
            // 起点上没有字段、读落在一个更宽的整数 / 枚举字段中间（收窄的位测试）：取那几个字节。
            if (resolver.ResolveFieldInterior(address, load.AccessWidth, load.Type, load.Evidence) is { } interior)
            {
                count.Value++;
                return interior;
            }

            // 对 byte[] 做宽于 1 字节的非对齐类型化读（fixed (byte* p = buf) *(T*)(p + i)）：
            // 用安全、位精确、可直接运行的 Unsafe.ReadUnaligned<T>(ref buf[i]) 表达。
            if (TryByteArrayUnalignedLoad(address, load.AccessWidth, load.Type, load.Evidence, resolver) is { } unalignedRead)
            {
                count.Value++;
                return unalignedRead;
            }

            return expression;
        }

        if (load.AccessWidth >= 2
            && lvalue is SemanticExpression.Field wideField
            && WideAccessEvidence.Read(wideField.Evidence) is null
            && resolver.SlotWidth(wideField.Type) is > 0 and var fieldBytes
            && fieldBytes < load.AccessWidth)
        {
            lvalue = wideField with { Evidence = WideAccessEvidence.Tag(wideField.Evidence, load.AccessWidth, WideFieldOffset(wideField, address.Offset, resolver)) };
        }

        count.Value++;
        return lvalue;
    }

    internal static long WideFieldOffset(SemanticExpression.Field field, long fallback, AccessPathResolver resolver)
    {
        if (field.IsStatic)
        {
            return fallback;
        }

        var owner = field.Receiver?.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } r } => r,
            TypeConstraint.ManagedValue { Type: { } v } => v,
            TypeConstraint.ManagedByRef { Type: { } bv } => bv,
            _ => field.Key.DeclaringType
        };
        return resolver.OffsetOf(owner, field.Key) ?? resolver.OffsetOf(field.Key.DeclaringType, field.Key) ?? fallback;
    }

    private static SemanticStatement RewriteStore(
        SemanticStatement statement,
        AddressEvaluator evaluator,
        AccessPathResolver resolver,
        Counter count)
    {
        if (TryTwoLaneValueStore(statement, evaluator, resolver) is { } whole)
        {
            count.Value++;
            return whole;
        }

        if (statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" } compoundStore
            && TryByteArrayCompoundStore(compoundStore, evaluator, resolver) is { } unalignedCompoundWrite)
        {
            count.Value++;
            return unalignedCompoundWrite;
        }

        if (statement is not SemanticStatement.StoreIntrinsic store
            || store.Name is not "store.unknown"
            || StoreAddress(store, evaluator, out var value, out _) is not { } address)
        {
            return statement;
        }

        if (ResolveSized(resolver, address, StoreAccess(value), store.Evidence, store.AccessWidth, exact: true) is not { } lvalue)
        {
            // Clang 常经通用寄存器搬运浮点槽（`fmov w, s; str w, [dst, #off]` → `store.unknown(bit_cast(f32), dst, off)`）：
            // 按位重解释回同宽浮点类型后若恰好落到浮点槽，直接还原为浮点字段赋值。
            if (value is SemanticExpression.Unary
                {
                    Operator: "bit_cast",
                    Operand: { Type: TypeConstraint.Float { Width: var floatBits } } floatOperand
                }
                && (store.AccessWidth == 0 || store.AccessWidth * 8 == floatBits)
                && ResolveSized(resolver, address, floatOperand.Type, store.Evidence, store.AccessWidth, exact: true) is { Type: TypeConstraint.Float { Width: var slotBits } } floatLvalue
                && slotBits == floatBits
                && !AccessPathResolver.IsReadOnlyRuntimeMember(floatLvalue))
            {
                count.Value++;
                return new SemanticStatement.Assign(floatLvalue, floatOperand, store.Evidence);
            }

            if (TryByteArrayUnalignedStore(address, value, store.AccessWidth, store.Evidence, resolver) is { } unalignedWrite)
            {
                count.Value++;
                return unalignedWrite;
            }

            return statement;
        }

        if (AccessPathResolver.IsReadOnlyRuntimeMember(lvalue))
        {
            return statement;
        }

        count.Value++;
        return new SemanticStatement.Assign(lvalue, Retarget(value, lvalue.Type), store.Evidence);
    }

    private static readonly Model.TypeKey UnsafeHelpersKey = new("mscorlib.dll", "System.Runtime.CompilerServices", "Unsafe");
    private static readonly Model.TypeKey SystemByteKey = new("mscorlib.dll", "System", "Byte");
    private static readonly Model.TypeKey SystemVoidKey = new("mscorlib.dll", "System", "Void");

    /// <summary>地址落在 <c>byte[]</c> 的某个元素 <c>arr[idx]</c> 上时返回该元素表达式。</summary>
    private static SemanticExpression.ArrayElement? ResolveByteArrayElement(
        LinearAddress address,
        AccessPathResolver resolver,
        Evidence.EvidenceSet evidence)
    {
        if (address.Base is null
            || !ManagedArrayType.IsSingleDimensional(address.Base.Type)
            || !ManagedArrayType.TryElement(address.Base.Type, out var parsedElement)
            || parsedElement is not TypeConstraint.Integer { Width: 8, Signedness: Signedness.Unsigned })
        {
            return null;
        }

        var byteAccess = new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
        return resolver.Resolve(address, byteAccess, evidence, out _) is SemanticExpression.ArrayElement { Second: null } element
            ? element
            : null;
    }

    private static (Model.TypeKey Key, TypeConstraint Constraint)? UnalignedTypeFor(
        TypeConstraint type,
        int width,
        AccessPathResolver resolver,
        Evidence.EvidenceSet evidence)
    {
        if (width <= 0)
        {
            width = resolver.SlotWidth(type) ?? 0;
        }

        if (width is not (2 or 4 or 8 or 16))
        {
            return null;
        }

        switch (type)
        {
            case TypeConstraint.Float { Width: 32 } when width == 4:
                return (new Model.TypeKey("mscorlib.dll", "System", "Single"), new TypeConstraint.Float(32, evidence));
            case TypeConstraint.Float { Width: 64 } when width == 8:
                return (new Model.TypeKey("mscorlib.dll", "System", "Double"), new TypeConstraint.Float(64, evidence));
            case TypeConstraint.ManagedValue { Type: { } valueKey } when resolver.ValueSize(valueKey) == width:
                return (valueKey, new TypeConstraint.ManagedValue(valueKey, evidence));
            case TypeConstraint.Enum { Type: { } enumKey, Underlying.Width: var enumBits } when enumBits == width * 8:
                return (enumKey, type);
            case TypeConstraint.Integer { Width: var bits, Signedness: var signedness, IsCharacter: var isChar }
                when bits >= width * 8:
            {
                var effectiveIsChar = isChar && width == 2;
                var name = (width, signedness, effectiveIsChar) switch
                {
                    (2, _, true) => "Char",
                    (2, Signedness.Unsigned, _) => "UInt16",
                    (2, _, _) => "Int16",
                    (4, Signedness.Unsigned, _) => "UInt32",
                    (4, _, _) => "Int32",
                    (8, Signedness.Unsigned, _) => "UInt64",
                    (8, _, _) => "Int64",
                    _ => null
                };
                if (name is null)
                {
                    return null;
                }

                var narrowed = bits == width * 8
                    ? type
                    : new TypeConstraint.Integer(width * 8, signedness == Signedness.Unsigned ? Signedness.Unsigned : Signedness.Signed, evidence, IsCharacter: effectiveIsChar);
                return (new Model.TypeKey("mscorlib.dll", "System", name), narrowed);
            }
            default:
            {
                var name = width switch
                {
                    2 => "Int16",
                    4 => "Int32",
                    8 => "Int64",
                    _ => null
                };
                return name is not null
                    ? (new Model.TypeKey("mscorlib.dll", "System", name), new TypeConstraint.Integer(width * 8, Signedness.Signed, evidence))
                    : null;
            }
        }
    }

    private static SemanticExpression? TryByteArrayUnalignedLoad(
        LinearAddress address,
        int width,
        TypeConstraint loadType,
        Evidence.EvidenceSet evidence,
        AccessPathResolver resolver)
    {
        if (width is not (2 or 4 or 8 or 16)
            || UnalignedTypeFor(loadType, width, resolver, evidence) is not var (typeKey, resultType)
            || ResolveByteArrayElement(address, resolver, evidence) is not { } element)
        {
            return null;
        }

        return new SemanticExpression.Call(
            new Model.MethodKey(UnsafeHelpersKey, "ReadUnaligned", GenericArity: 1, GenericArguments: [typeKey]),
            "Unsafe.ReadUnaligned",
            null,
            [element],
            CallDispatch.Direct,
            resultType,
            evidence,
            [new TypeConstraint.ManagedByRef(SystemByteKey, evidence)])
        {
            GenericArgumentsProven = true
        };
    }

    private static SemanticStatement? TryByteArrayUnalignedStore(
        LinearAddress address,
        SemanticExpression value,
        int width,
        Evidence.EvidenceSet evidence,
        AccessPathResolver resolver)
    {
        if (value is SemanticExpression.RuntimeIntrinsic { Name: not "Default" } or SemanticExpression.Unknown)
        {
            return null;
        }

        var effectiveWidth = width > 0 ? width : resolver.SlotWidth(value.Type) ?? 0;
        if (effectiveWidth is not (2 or 4 or 8 or 16)
            || UnalignedTypeFor(value.Type, effectiveWidth, resolver, evidence) is not var (typeKey, valueType)
            || ResolveByteArrayElement(address, resolver, evidence) is not { } element)
        {
            return null;
        }

        var argument = value;
        if (AccessPathFacts.TryInteger(value, out var raw) && valueType is TypeConstraint.Integer { Width: < 64 } narrowInt)
        {
            object narrowed = narrowInt.Width switch
            {
                16 when narrowInt.IsCharacter => (char)raw,
                16 when narrowInt.Signedness == Signedness.Unsigned => (ushort)raw,
                16 => (short)raw,
                32 when narrowInt.Signedness == Signedness.Unsigned => (uint)raw,
                32 => (int)raw,
                _ => raw
            };
            argument = new SemanticExpression.Constant(narrowed, valueType, value.Evidence);
        }

        var call = new SemanticExpression.Call(
            new Model.MethodKey(UnsafeHelpersKey, "WriteUnaligned", GenericArity: 1, GenericArguments: [typeKey]),
            "Unsafe.WriteUnaligned",
            null,
            [element, argument],
            CallDispatch.Direct,
            new TypeConstraint.ManagedValue(SystemVoidKey, evidence),
            evidence,
            [new TypeConstraint.ManagedByRef(SystemByteKey, evidence), valueType])
        {
            GenericArgumentsProven = true
        };
        return new SemanticStatement.Expression(call, evidence);
    }

    private static SemanticStatement? TryByteArrayCompoundStore(
        SemanticStatement.StoreIntrinsic store,
        AddressEvaluator evaluator,
        AccessPathResolver resolver)
    {
        // 单路 16 字节写（store.compound(v, target[, off])）或两寄存器整颗值写（store.compound(v, register_lane(v, 1), target[, off])）落到 byte[] 上。
        SemanticExpression value;
        SemanticExpression target;
        long offset = 0;
        switch (store.Arguments)
        {
            case [var v, var t]:
                (value, target) = (v, t);
                break;
            case [var v, var t, var off] when AccessPathFacts.TryInteger(off, out var disp):
                (value, target, offset) = (v, t, disp);
                break;
            case [var v, SemanticExpression.RuntimeIntrinsic { Name: "load.register_lane", Arguments: [var laneOf, var lane] }, var t]
                when AccessPathFacts.SameValue(v, laneOf) && AccessPathFacts.TryInteger(lane, out var laneIdx) && laneIdx == 1:
                (value, target) = (v, t);
                break;
            case [var v, SemanticExpression.RuntimeIntrinsic { Name: "load.register_lane", Arguments: [var laneOf, var lane] }, var t, var off]
                when AccessPathFacts.SameValue(v, laneOf) && AccessPathFacts.TryInteger(lane, out var laneIdx) && laneIdx == 1
                    && AccessPathFacts.TryInteger(off, out var disp):
                (value, target, offset) = (v, t, disp);
                break;
            default:
                return null;
        }

        if (value.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
            || resolver.ValueSize(valueType) is not (8 or 16)
            || evaluator.Evaluate(target, offset, out _) is not { } address)
        {
            return null;
        }

        return TryByteArrayUnalignedStore(
            address,
            value,
            resolver.ValueSize(valueType)!.Value,
            store.Evidence,
            resolver);
    }

    internal static LinearAddress? LoadAddress(
        SemanticExpression.RuntimeIntrinsic load,
        AddressEvaluator evaluator,
        out string? failure)
    {
        failure = null;
        if (load.Arguments.Length is < 1 or > 2)
        {
            failure = "arity";
            return null;
        }

        if (load.Arguments.Length == 1)
        {
            return evaluator.Evaluate(load.Arguments[0], out failure);
        }

        if (!AccessPathFacts.TryInteger(load.Arguments[1], out var offset))
        {
            // 寄存器位移（`ldr x9, [x8, x10, lsl #3]`）：地址就是两个实参的和，下标在位移那一侧。
            return evaluator.Evaluate(
                new SemanticExpression.Binary("+", load.Arguments[0], load.Arguments[1], load.Arguments[1].Type, load.Evidence),
                out failure);
        }

        return evaluator.Evaluate(load.Arguments[0], offset, out failure);
    }

    internal static LinearAddress? StoreAddress(
        SemanticStatement.StoreIntrinsic store,
        AddressEvaluator evaluator,
        out SemanticExpression value,
        out string? failure)
    {
        value = null!;
        failure = null;
        long offset = 0;
        if (store.Arguments.Length is not (2 or 3))
        {
            failure = "arity";
            return null;
        }

        value = store.Arguments[0];
        if (store.Arguments.Length == 3 && !AccessPathFacts.TryInteger(store.Arguments[2], out offset))
        {
            // 寄存器位移（`str w9, [x8, x10]`）：和读一样，地址是两个实参的和。
            return evaluator.Evaluate(
                new SemanticExpression.Binary("+", store.Arguments[1], store.Arguments[2], store.Arguments[2].Type, store.Evidence),
                out failure);
        }

        return evaluator.Evaluate(store.Arguments[1], offset, out failure);
    }

    /// <summary>带上访存指令宽度解析：种类未知时宽度区分整颗值类型与它的首个叶子（见 <see cref="AccessPathResolver.AccessBytes"/>）。</summary>
    /// <param name="exact">要的是读写得出值的字段（单条读 / 写的折叠）：越过标量叶子、压到别的字段上的不收（<see cref="AccessPathResolver.ExactWidth"/>）。</param>
    private static SemanticExpression? ResolveSized(
        AccessPathResolver resolver,
        LinearAddress address,
        TypeConstraint access,
        Evidence.EvidenceSet evidence,
        int width,
        bool exact = false)
    {
        resolver.AccessBytes = width;
        resolver.ExactWidth = exact;
        try
        {
            // `ldrsw x25, [x9, #68]`：目的寄存器 64 位，读的是 4 字节。对字段的是读宽，不是寄存器宽。
            var read = width > 0 && access is TypeConstraint.Integer { Width: var bits } integer && bits > width * 8
                ? integer with { Width = width * 8 }
                : access;
            return resolver.Resolve(address, read, evidence, out _);
        }
        finally
        {
            resolver.AccessBytes = 0;
            resolver.ExactWidth = false;
        }
    }

    /// <summary>写入值的种类就是访问种类；常量 0 能写进任何标量槽（null / 0 / 0f / false）。</summary>
    private static TypeConstraint StoreAccess(SemanticExpression value) =>
        AccessPathFacts.TryInteger(value, out var zero) && zero == 0
            ? new TypeConstraint.Unknown(value.Evidence)
            : value.Type;

    private static SemanticExpression Retarget(SemanticExpression value, TypeConstraint slot) =>
        AccessPathFacts.TryInteger(value, out var zero) && zero == 0
            && slot is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
            ? new SemanticExpression.Constant(null, slot, value.Evidence)
            : value;

    /// <summary>
    /// <c>stp x0, x1, [addr, #off]</c>：两个寄存器是同一颗 ≤16 字节值类型的两条 lane（AAPCS64 两寄存器聚合），
    /// 即 <c>store.compound(v, register_lane(v, 1), addr, off)</c>，就是对那个槽的整颗赋值。槽类型必须正好是 v 的类型。
    /// </summary>
    private static SemanticStatement? TryTwoLaneValueStore(
        SemanticStatement statement,
        AddressEvaluator evaluator,
        AccessPathResolver resolver)
    {
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.compound",
                Arguments:
                [
                    { Type: TypeConstraint.ManagedValue { Type: var valueType } } value,
                    SemanticExpression.RuntimeIntrinsic { Name: "load.register_lane", Arguments: [var laneOf, var lane] },
                    var target,
                    var offsetArgument
                ]
            } store
            || !AccessPathFacts.TryInteger(offsetArgument, out var offset))
        {
            return null;
        }

        if (!AccessPathFacts.SameValue(value, laneOf)
            || !AccessPathFacts.TryInteger(lane, out var laneIndex) || laneIndex != 1)
        {
            return null;
        }
        var size = resolver.ValueSize(valueType);
        if (size is not (> 8 and <= 16))
        {
            return null;
        }

        if (evaluator.Evaluate(target, offset, out var evalFailure) is not { } address)
        {
            return null;
        }

        if (resolver.Resolve(address, value.Type, store.Evidence, out var resolveFailure)
            is not { } lvalue)
        {
            return null;
        }

        return new SemanticStatement.Assign(lvalue, value, store.Evidence);
    }

    /// <summary>
    /// 消除 clang 指令调度把循环计数器的纯寄存器递推（<c>iv = iv + 1</c>）提前到「使用预递推指针 <c>p = f(iv)</c> 的访存」之前的乱序：
    /// 在无异常后继的基本块内，若 <c>iv</c> 是非逃逸局部、右值为不读内存不抛异常的纯寄存器算术且依赖自身，
    /// 其后若干非终结语句既不读写 <c>iv</c> 也不改写右值输入，且其中有语句读了块内早先按旧 <c>iv</c> 算出的地址局部 <c>p</c>，
    /// 把 <c>iv</c> 的更新下沉到最后一条这类语句之后——语义完全等价，同时恢复 <c>p</c> 在访存处的寄存器稳定性。
    /// </summary>
    private static SemanticMethod SinkPreIncrementUpdates(SemanticMethod method)
    {
        var byRef = SemanticDefinitions.ByRefArguments(method);
        var addressTakenLocals = new HashSet<int>();
        var lambdaLocals = new HashSet<int>();
        var assignCounts = new Dictionary<int, int>();
        var singleDefs = new Dictionary<int, SemanticExpression>();
        var readCounts = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            SemanticExpression.Local? assignedTarget = null;
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                assignedTarget = target;
                assignCounts[target.Id] = assignCounts.GetValueOrDefault(target.Id) + 1;
                singleDefs[target.Id] = value;
            }

            var skippedTarget = false;
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLoc })
                {
                    addressTakenLocals.Add(addrLoc.Id);
                }

                if (node is SemanticExpression.Lambda lambda)
                {
                    foreach (var loc in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        lambdaLocals.Add(loc.Id);
                    }
                }

                if (node is SemanticExpression.Local locNode)
                {
                    if (!skippedTarget && assignedTarget is not null && ReferenceEquals(locNode, assignedTarget))
                    {
                        skippedTarget = true;
                        continue;
                    }

                    readCounts[locNode.Id] = readCounts.GetValueOrDefault(locNode.Id) + 1;
                }
            }
        }

        // 按方法内全部单赋值局部建反向索引：iv -> 依赖 iv 的单赋值局部集合（支持跨块如 B89 算指针、B90 先自增再写）。
        var dependentsByLocal = new Dictionary<int, HashSet<int>>();
        foreach (var (defId, defVal) in singleDefs)
        {
            if (assignCounts.GetValueOrDefault(defId) != 1)
            {
                continue;
            }

            foreach (var loc in SemanticExpressionWalk.All(defVal).OfType<SemanticExpression.Local>())
            {
                if (loc.Id == defId)
                {
                    continue;
                }

                if (!dependentsByLocal.TryGetValue(loc.Id, out var set))
                {
                    dependentsByLocal[loc.Id] = set = [];
                }

                set.Add(defId);
            }
        }

        Dictionary<int, SemanticBlock>? rewritten = null;
        foreach (var block in method.Blocks)
        {
            if (!block.ExceptionSuccessors.IsEmpty || block.Statements.Length < 3)
            {
                continue;
            }

            var statements = block.Statements.ToBuilder();
            var blockChanged = false;
            for (var k = statements.Count - 2; k >= 0; k--)
            {
                if (statements[k] is not SemanticStatement.Assign { Target: SemanticExpression.Local iv, Value: var rhs } update
                    || iv.Type is TypeConstraint.ManagedByRef
                    || byRef.Contains(iv.Id)
                    || addressTakenLocals.Contains(iv.Id)
                    || lambdaLocals.Contains(iv.Id)
                    || !IsPureRegisterUpdate(rhs)
                    || !dependentsByLocal.TryGetValue(iv.Id, out var dependentLocals))
                {
                    continue;
                }

                var rhsLocals = new HashSet<int>();
                var rhsParams = new HashSet<int>();
                var readsSelf = false;
                foreach (var node in SemanticExpressionWalk.All(rhs))
                {
                    if (node is SemanticExpression.Local loc)
                    {
                        if (loc.Id == iv.Id)
                        {
                            readsSelf = true;
                        }
                        else
                        {
                            rhsLocals.Add(loc.Id);
                        }
                    }
                    else if (node is SemanticExpression.Parameter p)
                    {
                        rhsParams.Add(p.Index);
                    }
                }

                if (!readsSelf)
                {
                    continue;
                }

                var lastDependent = -1;
                for (var m = k + 1; m < statements.Count; m++)
                {
                    var next = statements[m];
                    if (next is SemanticStatement.Branch
                        or SemanticStatement.ConditionalBranch
                        or SemanticStatement.IndirectBranch
                        or SemanticStatement.Return
                        or SemanticStatement.Throw)
                    {
                        break;
                    }

                    // 死标志位 / 未被任何语句读取的纯算术赋值（如折叠条件后留下的 dead nzcv = cmp(n, iv)）不构成真正依赖，允许越过。
                    if (next is SemanticStatement.Assign { Target: SemanticExpression.Local deadTarget, Value: var deadVal }
                        && deadTarget.Type is not TypeConstraint.ManagedByRef
                        && readCounts.GetValueOrDefault(deadTarget.Id) == 0
                        && !byRef.Contains(deadTarget.Id)
                        && !addressTakenLocals.Contains(deadTarget.Id)
                        && !lambdaLocals.Contains(deadTarget.Id)
                        && deadTarget.Id != iv.Id
                        && !rhsLocals.Contains(deadTarget.Id)
                        && IsPureRegisterUpdate(deadVal))
                    {
                        continue;
                    }

                    if (TouchesAny(next, iv.Id, rhsLocals, rhsParams, addressTakenLocals))
                    {
                        break;
                    }

                    if (SemanticExpressionWalk.Roots(next)
                        .SelectMany(SemanticExpressionWalk.All)
                        .OfType<SemanticExpression.Local>()
                        .Any(l => dependentLocals.Contains(l.Id)))
                    {
                        lastDependent = m;
                    }
                }

                if (lastDependent > k)
                {
                    statements.RemoveAt(k);
                    statements.Insert(lastDependent, update);
                    blockChanged = true;
                }
            }

            if (blockChanged)
            {
                rewritten ??= [];
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
            }
        }

        return rewritten is null ? method : SemanticReachability.KeepReachable(method, rewritten);

        static bool IsPureRegisterUpdate(SemanticExpression expr, int depth = 0) => depth <= 16 && expr switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
            SemanticExpression.Binary { Operator: "+" or "-" or "*" or "<<" or ">>" or ">>u" or "&" or "|" or "^" or "compare" } bin =>
                IsPureRegisterUpdate(bin.Left, depth + 1) && IsPureRegisterUpdate(bin.Right, depth + 1),
            SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "truncate" or "int_convert" or "uint_convert" or "cast" or "-" or "~" } un =>
                IsPureRegisterUpdate(un.Operand, depth + 1),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments.Length: 2 } ri =>
                IsPureRegisterUpdate(ri.Arguments[0], depth + 1) && IsPureRegisterUpdate(ri.Arguments[1], depth + 1),
            _ => false
        };

        static bool TouchesAny(SemanticStatement statement, int ivId, HashSet<int> rhsLocals, HashSet<int> rhsParams, HashSet<int> addressTaken)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local written })
            {
                if (written.Id == ivId || rhsLocals.Contains(written.Id))
                {
                    return true;
                }
            }
            else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Parameter writtenParam }
                && rhsParams.Contains(writtenParam.Index))
            {
                return true;
            }
            else if (statement is SemanticStatement.Assign { Target: SemanticExpression.Dereference }
                && rhsLocals.Any(addressTaken.Contains))
            {
                return true;
            }

            if (statement is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence
                && rhsLocals.Any(addressTaken.Contains))
            {
                return true;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                foreach (var byRefLocal in SemanticFlow.ByRefLocals(root))
                {
                    if (byRefLocal == ivId || rhsLocals.Contains(byRefLocal))
                    {
                        return true;
                    }
                }

                foreach (var node in SemanticExpressionWalk.All(root))
                {
                    if (node is SemanticExpression.Local loc && loc.Id == ivId)
                    {
                        return true;
                    }

                    if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLoc }
                        && (addrLoc.Id == ivId || rhsLocals.Contains(addrLoc.Id)))
                    {
                        return true;
                    }

                    if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Parameter addrParam }
                        && rhsParams.Contains(addrParam.Index))
                    {
                        return true;
                    }

                    if (node is SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call)
                    {
                        for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef
                                && call.Arguments[i] is SemanticExpression.Parameter refParam
                                && rhsParams.Contains(refParam.Index))
                            {
                                return true;
                            }
                        }
                    }

                    if (node is SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } created)
                    {
                        for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
                        {
                            if (created.ParameterTypes[i] is TypeConstraint.ManagedByRef
                                && created.Arguments[i] is SemanticExpression.Parameter refParam
                                && rhsParams.Contains(refParam.Index))
                            {
                                return true;
                            }
                        }
                    }
                }
            }

            return false;
        }
    }

    /// <summary>
    /// 值类型实例方法（<c>int.ToString()</c>、<c>Vector3.Normalize()</c>、结构体方法等）在 IL2CPP ARM64 ABI 下
    /// 接收者是指向值存储的托管 byref 指针（如 <c>(this + 64) + 4</c> 即 <c>&amp;this.lastIndex</c>）。
    /// 直接复用 <see cref="AddressEvaluator"/> 与 <see cref="AccessPathResolver"/> 按线性地址把多跳偏移指针还原成托管左值。
    /// </summary>
    private static SemanticExpression? TryResolveValueReceiver(
        SemanticExpression.Call call,
        SemanticExpression receiver,
        AddressEvaluator evaluator,
        AccessPathResolver resolver)
    {
        if (call.Method is not { } target
            || receiver is SemanticExpression.Field
                or SemanticExpression.ArrayElement
                or SemanticExpression.Parameter
                or SemanticExpression.Call
                or SemanticExpression.NewObject
                or SemanticExpression.Constant
            || ExpectedValueReceiverConstraint(target.DeclaringType, resolver, receiver.Evidence) is not { } expected)
        {
            return null;
        }

        if (evaluator.Evaluate(receiver, out _) is not { Base: not null, RuntimeDescriptorOnly: false } address
            || (address.Offset == 0 && address.Terms.Length == 0))
        {
            return null;
        }

        var prevAggregate = resolver.Aggregate;
        var prevBytes = resolver.AccessBytes;
        var prevExact = resolver.ExactWidth;
        resolver.Aggregate = false;
        resolver.AccessBytes = 0;
        resolver.ExactWidth = false;
        try
        {
            var resolved = resolver.Resolve(address, expected, receiver.Evidence, out _);
            return resolved is SemanticExpression.Field or SemanticExpression.ArrayElement
                && MatchesValueReceiverType(resolved.Type, target.DeclaringType, expected, resolver)
                    ? resolved
                    : null;
        }
        finally
        {
            resolver.Aggregate = prevAggregate;
            resolver.AccessBytes = prevBytes;
            resolver.ExactWidth = prevExact;
        }
    }

    private static TypeConstraint? ExpectedValueReceiverConstraint(
        Model.TypeKey declaringType,
        AccessPathResolver resolver,
        Evidence.EvidenceSet evidence)
    {
        if (declaringType.Namespace == "System")
        {
            switch (declaringType.Name)
            {
                case "Boolean": return new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
                case "SByte": return new TypeConstraint.Integer(8, Signedness.Signed, evidence);
                case "Byte": return new TypeConstraint.Integer(8, Signedness.Unsigned, evidence);
                case "Int16": return new TypeConstraint.Integer(16, Signedness.Signed, evidence);
                case "UInt16": return new TypeConstraint.Integer(16, Signedness.Unsigned, evidence);
                case "Char": return new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true);
                case "Int32": return new TypeConstraint.Integer(32, Signedness.Signed, evidence);
                case "UInt32": return new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
                case "Int64": return new TypeConstraint.Integer(64, Signedness.Signed, evidence);
                case "UInt64": return new TypeConstraint.Integer(64, Signedness.Unsigned, evidence);
                case "Single": return new TypeConstraint.Float(32, evidence);
                case "Double": return new TypeConstraint.Float(64, evidence);
                case "Enum": return new TypeConstraint.Unknown(evidence);
            }
        }

        return resolver.Lookup.IsValueType(declaringType, resolver.Context) == true
            ? new TypeConstraint.ManagedValue(declaringType, evidence)
            : null;
    }

    private static bool MatchesValueReceiverType(
        TypeConstraint resolvedType,
        Model.TypeKey declaringType,
        TypeConstraint expected,
        AccessPathResolver resolver) => expected switch
    {
        TypeConstraint.Unknown => resolvedType is TypeConstraint.Enum
            || (resolvedType is TypeConstraint.ManagedValue { Type: var enumKey }
                && resolver.Lookup.FindInstanceFieldByName(enumKey, "value__") is not null),
        TypeConstraint.ManagedValue => resolvedType is TypeConstraint.ManagedValue { Type: var found }
            && AccessPathFacts.SameType(found, declaringType)
            || resolvedType is TypeConstraint.Enum { Type: var enumFound }
            && AccessPathFacts.SameType(enumFound, declaringType),
        TypeConstraint.Integer expectedInt => resolvedType is TypeConstraint.Integer resolvedInt
            && resolvedInt.Width == expectedInt.Width
            && resolvedInt.IsCharacter == expectedInt.IsCharacter
            && (resolvedInt.Signedness == expectedInt.Signedness
                || resolvedInt.Signedness == Signedness.Unknown
                || expectedInt.Signedness == Signedness.Unknown),
        TypeConstraint.Float expectedFloat => resolvedType is TypeConstraint.Float { Width: var w } && w == expectedFloat.Width,
        _ => false
    };

    private sealed class Counter
    {
        public int Value;
    }

    internal static SemanticMethod WithBlocks(SemanticMethod method, IEnumerable<SemanticBlock> blocks)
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
