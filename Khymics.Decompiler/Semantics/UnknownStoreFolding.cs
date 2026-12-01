using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record UnknownStoreFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 <c>store.unknown(value, obj, offset)</c> 和 HFA 的
/// <c>store.compound(value, leftover, obj, offset)</c> 收成字段赋值。
///
/// SSA 降层时地址已经是「对象 + 常量位移」，<c>ResolveField</c> 对不上
/// <c>this+off</c> 那种带 displacement 的访存，就会落成 intrinsic。显示类捕获
/// （<c>display.<>4__this = this</c>、<c>display.transform = t</c>）几乎全是这个形状。
///
/// AAPCS64 下 <c>Vector3</c> 用 <c>stp s0, s1</c> 再 <c>str s2</c>。第一路已经是完整
/// 的属性/调用结果时，后两路只是没恢复的分量寄存器，不能再当成独立字段。
///
/// 语句级 <c>call.unknown(obj+off, v)</c> 是同一条写：事件 <c>+=</c> 的 backing
/// store、写屏障没对上 writeback 局部时都会留下这个 intrinsic。有返回值的赋值
/// 不走这条，避免把真调用收成字段写。
///
/// 只在宿主类型能唯一对上一个实例字段时才折。编译器生成的
/// <c>&lt;&gt;c__DisplayClass</c> 会在程序集里撞名，这时用当前方法的声明类型
/// 当嵌套类的外层来消歧——对不上就原样保留。
/// </summary>
public static class UnknownStoreFolding
{
    /// <param name="memory">镜像的只读段：一路写盖住几个字段时，常量池上的字面量按段里的字节切（见 <see cref="AccessPathFolding.ComputedStoreSlicer"/>）。</param>
    public static UnknownStoreFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression>? reaching = null,
        IConstantMemoryReader? memory = null) =>
        Apply(method, lookup, reaching, null, memory);

    /// <param name="outerCursors">同 UnknownLoadFolding：片段之外收集的游标表。</param>
    internal static UnknownStoreFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, SemanticExpression>? reaching,
        IReadOnlyDictionary<int, ArrayByteCursor>? outerCursors,
        IConstantMemoryReader? memory = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new UnknownStoreFoldingResult(method, 0);
        }

        var originalMethod = method;
        method = AccessPathFolding.MaterializePackedInsertLanes(method, includeStores: true, includeLaneReads: false);
        var zeroRuns = CoalesceZeroRuns(method, lookup);
        method = zeroRuns.Method;
        var throughStorage = StoresThroughStorageLocals(method, lookup);
        method = throughStorage.Method;
        var definitions = SemanticDefinitions.Collect(method);
        WritebackFolding.RememberFieldAddresses(method, definitions);
        SemanticDefinitions.AddMissing(definitions, reaching);
        ArrayAddressing.AddUniformAddresses(method, definitions);
        var cursors = ArrayAddressing.CollectByteCursors(method);
        ArrayAddressing.AddOuterCursors(cursors, outerCursors);
        var paired = PairHfaArrayStores(method, definitions, lookup, cursors);
        if (paired.Folded > 0)
        {
            method = paired.Method;
            definitions = SemanticDefinitions.Collect(method);
            ArrayAddressing.AddUniformAddresses(method, definitions);
            cursors = ArrayAddressing.CollectByteCursors(method);
            ArrayAddressing.AddOuterCursors(cursors, outerCursors);
        }

        var boxedLocals = InstanceOffsetFields.BoxedStackLocals(
            method,
            lookup,
            method.Method.DeclaringType);
        var declaredValueLocals = DeclaredValueLocals(method);
        var incomingStack = IncomingStackArgumentFolding.TryIncomingStackLayout(
            method,
            lookup as IAbiLayoutClassifier,
            lookup);
        // 看穿地址局部时只认在这一句处寄存器还是那颗值的定义（见 SemanticValueStability.RegisterStableDefinitionsAt）。
        var stability = new SemanticValueStability(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        AccessPathFolding.ComputedStoreSlicer? computedSlicer = null;
        var sliced = method;

        // 字节守恒：一条写按指令宽度盖住的每个叶子，折出来的赋值都得写到。只写到一部分的（`str q0, [rot]` 按「一对 float」收成 x、y，
        // z、w 就静默丢了——g2 Cinemachine 的 `impulseRot *= reactionRot`）换成按目标叶子整条重切的结果：每个叶子各自说清是哪几个字节。
        // 切不开就不收，这条写留给后面（语义阶段末尾还会按叶子切一次；再不行留成残留，看得见）。
        bool WritesEveryLeaf(SemanticStatement original, SemanticBlock block, int index, ref FoldedStore fold)
        {
            if (original is not SemanticStatement.StoreIntrinsic wide)
            {
                return true;
            }

            var slicer = computedSlicer ??= new AccessPathFolding.ComputedStoreSlicer(sliced, lookup, memory, reaching, incomingStack);
            if (slicer.Unwritten(wide, block, index, fold.Statements) is not { Count: > 0 } dropped)
            {
                return true;
            }

            var whole = slicer.Whole(wide, block, index);
            if (TraceLaneDrop)
            {
                Console.Error.WriteLine(
                    $"[store-drop] {method.Method}\t{wide.Name}/{wide.AccessWidth}\t{string.Join(",", dropped)}\t{wide.Arguments[0].GetType().Name}:{wide.Arguments[0].Type.GetType().Name}\t{(whole is null ? "kept" : "resliced")}");
            }

            if (whole is null)
            {
                // 宽写若无法证明每个被写字节/叶字段均有对应赋值，绝不允许静默坍缩为单字段 4B 写（防止静默丢弃相邻字段）。
                return false;
            }

            fold = fold with { Statements = [.. whole] };
            return true;
        }

        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var covered = new List<CoveredStore>();
            var assignedValues = new List<SemanticExpression.Field>();
            var elementStores = block.Statements
                .OfType<SemanticStatement.Assign>()
                .Where(assign => assign.Target is SemanticExpression.ArrayElement)
                .ToArray();
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var at = stability.RegisterStableDefinitionsAt(definitions, block.Id, index);
                if (statement is SemanticStatement.StoreIntrinsic store
                    && IsCoveredPlaceholder(
                        store,
                        covered,
                        assignedValues,
                        at,
                        lookup,
                        boxedLocals,
                        method.Method.DeclaringType))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field
                        {
                            Receiver: SemanticExpression.Field parent
                        },
                        Value: var nestedValue
                    }
                    && assignedValues.Any(field =>
                        SameInstanceField(field.Key, parent.Key)
                        && SameReceiver(field.Receiver, parent.Receiver))
                    && ParentAssignCoversNested(
                        statements,
                        parent,
                        nestedValue,
                        at,
                        lookup,
                        method.Method.DeclaringType))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (IsRedundantArrayWriteBarrier(statement, elementStores, at))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic past
                    && IsPastUnboxedValueStore(
                        past,
                        boxedLocals,
                        lookup,
                        method.Method.DeclaringType))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field structField,
                        Value: var structValue
                    }
                    && TrySplitStructLiteralHead(
                        structField,
                        structValue,
                        at,
                        lookup,
                        method.Method.DeclaringType,
                        statement.Evidence) is { } head)
                {
                    foreach (var foldedStatement in head)
                    {
                        statements.Add(foldedStatement);
                    }

                    folded += head.Length;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic structStore
                    && TrySplitStructStoreHead(
                        structStore,
                        at,
                        lookup,
                        method.Method.DeclaringType) is { } storeHead)
                {
                    foreach (var foldedStatement in storeHead)
                    {
                        statements.Add(foldedStatement);
                    }

                    folded += storeHead.Length;
                    changed = true;
                    continue;
                }

                // A zero scalar write can target a byte gap in an unboxed value type.
                // IL2CPP emits these writes when clearing/initialising a bool followed
                // by a naturally-aligned field (for example offsets 17 and 19 in a
                // LanguageCodeDef).  There is no source field to recover, so do not
                // leave a synthetic store.  This is deliberately stricter than the
                // ordinary residue heuristics: require a metadata-complete layout,
                // an explicit instruction width, a literal numeric zero, and prove
                // that every byte in the write is outside every declared field.
                if (statement is SemanticStatement.StoreIntrinsic paddingStore
                    && IsZeroPaddingStore(
                        paddingStore,
                        at,
                        lookup,
                        method.Method.DeclaringType))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                // `p = arr + 34; strh w, [p, #-4]; p += 2`：标量数组游标上的元素写（与读同一套下标换算）。
                if (TryScalarCursorStore(statement, cursors) is { } cursorStore)
                {
                    statements.Add(cursorStore);
                    folded++;
                    changed = true;
                    continue;
                }

                // `str q0, [x1, x2, lsl #3]`：第二路是**托管数组引用**、第三路是**整数下标**。
                // 这条要在 TryFold 之前：3 参 `store.compound` 的默认分派把 (value, leftover,
                // destination) 里的"destination"当成第三路，会把下标当目标。
                if (TryFoldArrayElementStore(statement, at, lookup) is { } elementWrite)
                {
                    statements.Add(elementWrite);
                    folded++;
                    changed = true;
                    continue;
                }

                // `p = arr + 36; stp s0, s1, [p, #-4]; p += 8`：字节游标上的**成对**写
                // （8 字节元素、游标偏在元素中间）。把 (游标, 位移) 换成解析出来的元素、
                // 位移归零，常规折叠就能吃下它 —— 元素是 Vector2 时 TryPackFloatPair
                // 收成 `arr[i] = new Vector2(a, b)`。
                var cursorStatement = RewrittenCursorPair(statement, lookup, cursors) ?? statement;

                var current = index;
                if (TryFold(
                    cursorStatement,
                    method.Method.DeclaringType,
                    at,
                    lookup,
                    cursors,
                    boxedLocals,
                    declaredValueLocals,
                    (target, destination, start, end, whole) => TailWritten(block.Statements, current, target, destination, start, end, whole, at),
                    (wide, landed) => (computedSlicer ??= new AccessPathFolding.ComputedStoreSlicer(sliced, lookup, memory, reaching, incomingStack)).Slice(wide, block, current, landed),
                    (wide, landed, landedOff) =>
                    {
                        var slicer = computedSlicer ??= new AccessPathFolding.ComputedStoreSlicer(sliced, lookup, memory, reaching, incomingStack);
                        return slicer.Whole(wide, block, current, landed, out var allZero, out var width, landedOff) is { Count: > 0 } pieces
                            ? (pieces, allZero, width)
                            : null;
                    }) is { } replacement
                    && !NarrowerThanField(cursorStatement, replacement)
                    && WritesEveryLeaf(cursorStatement, block, current, ref replacement))
                {
                    if (IsDuplicateFieldWrite(statements, replacement))
                    {
                        covered.Add(replacement.Covered);
                        NoteAssigned(assignedValues, replacement.Statements);
                        folded++;
                        changed = true;
                        continue;
                    }

                    foreach (var foldedStatement in replacement.Statements)
                    {
                        if (foldedStatement is SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Field foldedStructField,
                                Value: var foldedStructValue
                            }
                            && TrySplitStructLiteralHead(
                                foldedStructField,
                                foldedStructValue,
                                at,
                                lookup,
                                method.Method.DeclaringType,
                                foldedStatement.Evidence) is { } splitHead)
                        {
                            foreach (var splitStatement in splitHead)
                            {
                                statements.Add(splitStatement);
                            }

                            continue;
                        }

                        statements.Add(foldedStatement);
                        // 这一趟里已经按字段写过的值类型局部算声明过：后面再拆一对成对写时补的 `= Default()` 会把这里写好的字段清掉
                        // （MercuryAPI.CreateDefaultGameInfoParameters：`stp w22, wzr` 先写了 userGameCount，下一对 stp 前补的 Default 把它清成 0）。
                        if (foldedStatement is SemanticStatement.Assign { Target: SemanticExpression.Field written })
                        {
                            SemanticExpression root = written;
                            while (root is SemanticExpression.Field { Receiver: { } inner })
                            {
                                root = inner;
                            }

                            if (root is SemanticExpression.Local declared)
                            {
                                declaredValueLocals.Add(declared.Id);
                            }
                        }
                    }

                    covered.Add(replacement.Covered with { WrittenEnd = WrittenEnd(cursorStatement) });
                    NoteAssigned(assignedValues, replacement.Statements);
                    folded += replacement.Statements.Length;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.StoreIntrinsic residue
                    && (IsInteriorResidueStore(
                            residue,
                            method,
                            at,
                            lookup,
                            method.Method.DeclaringType,
                            cursors)
                        || IsTailOfAssignedStruct(
                            residue,
                            assignedValues,
                            at,
                            lookup,
                            method.Method.DeclaringType)))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { Type: TypeConstraint.ManagedValue } field
                    })
                {
                    if (InvalidatesCoveredStores(statement, covered, assignedValues))
                    {
                        covered.Clear();
                        assignedValues.Clear();
                    }

                    assignedValues.Add(field);
                }
                else if (InvalidatesCoveredStores(statement, covered, assignedValues))
                {
                    covered.Clear();
                    assignedValues.Clear();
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

        folded += paired.Folded + zeroRuns.Folded;
        var foldedMethod = folded == 0
            ? originalMethod
            : SemanticReachability.KeepReachable(method, rewritten);
        var wholeCopied = CoalesceCompleteValueCopies(foldedMethod, lookup, method.Method.DeclaringType);
        folded += wholeCopied.Folded;
        return folded == 0
            ? new UnknownStoreFoldingResult(originalMethod, 0)
            : new UnknownStoreFoldingResult(wholeCopied.Method, folded);
    }

    /// <summary>
    /// 将同一块内把同一源值类型 <c>src:val T</c> 的全部未装箱实例字段逐一写给同一目标值类型槽 <c>dst:val T</c>
    /// 的连续赋值串（如 clang 反向先写尾字段再写头两字段的 24 字节结构体拷贝），合并为整颗结构体赋值 <c>dst = src</c>。
    /// 仅在覆盖 <c>ValueTypeInstanceFields(T)</c> 全部实例字段、源字段与目标字段一一对应、且中间无干扰读/写/调用时触发。
    /// </summary>
    internal static (SemanticMethod Method, int Folded) CoalesceCompleteValueCopies(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        TypeKey context)
    {
        if (lookup is null)
        {
            return (method, 0);
        }

        var definitions = SemanticDefinitions.Collect(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;

        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            var replacements = new Dictionary<int, List<SemanticStatement>>();
            var claimed = new HashSet<int>();

            for (var start = 0; start < statements.Length; start++)
            {
                if (claimed.Contains(start)
                    || !TryFieldCopyPair(statements[start], definitions, out var dstRoot, out var dstType, out var srcRoot, out var firstField))
                {
                    continue;
                }

                if (lookup.ValueTypeInstanceFields(dstType, context) is not { Length: >= 2 } layout)
                {
                    continue;
                }

                var covered = new HashSet<string>(StringComparer.Ordinal) { firstField.Name };
                var indices = new List<int> { start };
                var expectedCount = layout.Length;

                for (var next = start + 1; next < statements.Length && covered.Count < expectedCount; next++)
                {
                    if (claimed.Contains(next))
                    {
                        break;
                    }

                    if (TryFieldCopyPair(statements[next], definitions, out var nextDst, out var nextType, out var nextSrc, out var nextField)
                        && TypeKey.SameDefinition(nextType, dstType)
                        && SemanticDefinitions.StructurallyEqual(nextDst, dstRoot)
                        && SemanticDefinitions.StructurallyEqual(nextSrc, srcRoot))
                    {
                        covered.Add(nextField.Name);
                        indices.Add(next);
                        continue;
                    }

                    // 允许分段写之间夹着纯局部计算、写回地址赋值或写屏障（只要不读 dstRoot 且无其它外部副作用）。
                    if (statements[next] is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var pureVal }
                        && !SemanticExpressionWalk.All(pureVal).Any(n => n is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray)
                        && !SemanticExpressionWalk.All(pureVal).Any(n => SemanticDefinitions.StructurallyEqual(n, dstRoot)))
                    {
                        continue;
                    }

                    if (statements[next] is SemanticStatement.Expression
                        {
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier" }
                        })
                    {
                        continue;
                    }

                    break;
                }

                if (covered.Count != expectedCount
                    || !layout.All(f => covered.Contains(f.Key.Name)))
                {
                    continue;
                }

                var lastIndex = indices[^1];
                foreach (var idx in indices)
                {
                    claimed.Add(idx);
                    replacements[idx] = idx == lastIndex
                        ? [new SemanticStatement.Assign(dstRoot, srcRoot, statements[start].Evidence)]
                        : [];
                }

                folded++;
            }

            if (replacements.Count == 0)
            {
                continue;
            }

            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(statements.Length);
            for (var i = 0; i < statements.Length; i++)
            {
                if (replacements.TryGetValue(i, out var rep))
                {
                    builder.AddRange(rep);
                }
                else
                {
                    builder.Add(statements[i]);
                }
            }

            rewritten[block.Id] = block with { Statements = builder.ToImmutable() };
        }

        return folded == 0
            ? (method, 0)
            : (AccessPathFolding.WithBlocks(method, method.Blocks.Select(b => rewritten.GetValueOrDefault(b.Id, b))), folded);

        static bool TryFieldCopyPair(
            SemanticStatement stmt,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            out SemanticExpression dstRoot,
            out TypeKey structType,
            out SemanticExpression srcRoot,
            out FieldKey fieldKey)
        {
            dstRoot = null!;
            structType = default;
            srcRoot = null!;
            fieldKey = default;
            if (stmt is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var dstKey } } dstRecv } dstField,
                    Value: var rhs
                })
            {
                return false;
            }

            var resolvedRhs = rhs is SemanticExpression.Local loc && defs.TryGetValue(loc.Id, out var def) ? def : rhs;
            if (resolvedRhs is not SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var srcKey } } srcRecv } srcField
                || !TypeKey.SameDefinition(dstKey, srcKey)
                || !FieldKey.SameDefinition(dstField.Key, srcField.Key)
                || SemanticDefinitions.StructurallyEqual(dstRecv, srcRecv))
            {
                return false;
            }

            dstRoot = dstRecv;
            structType = dstKey;
            srcRoot = srcRecv;
            fieldKey = dstField.Key;
            return true;
        }
    }

    /// <summary>
    /// 一次已折叠的写覆盖的字节区间 [Start, End)。<see cref="ZeroTailEnd"/>：目标值类型字段比写进去的值宽
    /// （Vector2 写进 Vector3 字段，发射成 <c>new Vector3(v.x, v.y, 0f)</c>）时，[End, ZeroTailEnd) 这段
    /// 编译器会另用一条 <c>str wzr</c> 清零——那条零写也属于这次赋值。没有零尾时是 <see cref="long.MinValue"/>：
    /// 游标上的位移是负数，用 0 当「没有」会让 [-44, -36) 之后的写都落进「零尾」。
    /// </summary>
    private readonly record struct CoveredStore(
        SemanticExpression Destination,
        long Start,
        long End,
        long ZeroTailEnd = long.MinValue)
    {
        /// <summary>这次写按指令实际写到哪（<see cref="End"/> 可能按字段算到了后面）；没有指令宽度时为空。</summary>
        public long? WrittenEnd { get; init; }
    }

    /// <summary>一次写按指令宽度写到的位移。</summary>
    private static long? WrittenEnd(SemanticStatement statement) =>
        statement is SemanticStatement.StoreIntrinsic { AccessWidth: > 0 } store
            && TryParseStore(store, out _, out _, out _, out var offset)
                ? offset + store.AccessWidth
                : null;

    private readonly record struct FoldedStore(
        ImmutableArray<SemanticStatement> Statements,
        CoveredStore Covered);

    private static FoldedStore? TryFold(
        SemanticStatement statement,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        HashSet<int> boxedLocals,
        HashSet<int>? declaredValueLocals = null,
        Func<SemanticExpression, SemanticExpression, long, long, SemanticExpression, bool>? tailWritten = null,
        Func<SemanticStatement.StoreIntrinsic, SemanticExpression, IReadOnlyList<SemanticStatement>?>? sliceComputed = null,
        Func<SemanticStatement.StoreIntrinsic, SemanticExpression?, long?, (IReadOnlyList<SemanticStatement> Statements, bool AllZero, int Width)?>? sliceWhole = null)
    {
        if (TryParseCallStore(statement, out var callValue, out var callDestination, out var callEvidence)
            && !IsPlaceholder(callValue, definitions))
        {
            if (TryResolveDestination(
                    callDestination,
                    0,
                    definitions,
                    lookup,
                    context,
                    callEvidence,
                    boxedLocals,
                    out var callField))
            {
                return new FoldedStore(
                    [new SemanticStatement.Assign(callField, callValue, callEvidence)],
                    new CoveredStore(
                        callDestination,
                        0,
                        CoverEnd(callField.Type, 0, lookup, context)));
            }

            // 写屏障常是 call.unknown(arr+cursor, v)，字段解析对不上，但和
            // store.unknown(v, arr, cursor) 是同一颗元素。
            if (TryResolveStoreTarget(
                    callDestination,
                    0,
                    callValue,
                    leftover: null,
                    definitions,
                    lookup,
                    context,
                    callEvidence,
                    out var callTarget,
                    cursors,
                    boxedLocals)
                && callTarget is SemanticExpression.ArrayElement)
            {
                return new FoldedStore(
                    [new SemanticStatement.Assign(callTarget, callValue, callEvidence)],
                    new CoveredStore(
                        callDestination,
                        0,
                        CoverEnd(callTarget.Type, 0, lookup, context)));
            }
        }

        if (TryFoldByteCursorStore(
                statement,
                context,
                definitions,
                lookup,
                cursors,
                boxedLocals) is { } cursorStore)
        {
            return cursorStore;
        }

        if (TryFoldIndexedVectorStore(
                statement,
                context,
                definitions,
                lookup,
                cursors) is { } indexed)
        {
            return indexed;
        }

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Type: TypeConstraint.ManagedValue } assigned,
                Value: { Type: TypeConstraint.Float { Width: <= 32 } } scalar
            }
            && TryNarrowScalarIntoHfa(
                assigned,
                scalar,
                leftover: null,
                assigned,
                offset: 0,
                lookup,
                context,
                statement.Evidence) is { } fromAssign)
        {
            return fromAssign;
        }

        if (statement is not SemanticStatement.StoreIntrinsic store
            || !TryParseStore(store, out var value, out var leftover, out var destination, out var offset))
        {
            return null;
        }

        // 有一路是还没解出目标的调用返回值的元素（降层记下了是哪次调用的第几个元素）：值这时还说不清，不是可丢的占位。
        // 现在收，下面按「占位」把那一路丢掉的收法会丢字节（sa TransformSyncer.OnDeserialize 的 `stp s8, s10` 收成了整颗 SyncData = 第 0 路）；
        // 留着，等调用解出、那一路接成元素之后的几趟再收。
        if (IsPendingReturnElement(value, definitions) || leftover is not null && IsPendingReturnElement(leftover, definitions))
        {
            return null;
        }

        // 静态存储（klass->static_fields）上的常数/宽写：统一走 AccessPathFolding.LaneSlicer 按完整静态布局切。
        if (lookup is IStaticFieldLookup { StaticFieldsDisplacement: not null }
            && sliceWhole?.Invoke(store, null, null) is var (staticPieces, staticAllZero, staticWidth)
            && staticPieces.Count > 0
            && staticPieces[0] is SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: true } })
        {
            return new FoldedStore(
                [.. staticPieces],
                new CoveredStore(destination, offset, staticAllZero ? offset : offset + staticWidth));
        }

        // 整颗值类型拷进另一颗值类型的帧变量：`store.unknown(handle:val T`1, slot:val T, 0)`——PiecewiseCopyFolding 把
        // 分几次搬的字节并成了一次整体写。目标是整个变量，不是它偏移 0 上的第一个字段；写成字段会把
        // 24 字节的结构体塞进一枚引用字段。类型按定义比（泛型实例与其定义算同一颗），或体积一致。
        //
        // AAPCS64 的 `stp` / `str q` 第二路经常是旁边那颗走 GPR 的枚举（`store.compound(axis, mode, slot, 0)`）。
        // 那不是目标结构体的高半，不能挡整颗赋值。
        if (offset == 0
            && IsWholeStructLeftover(leftover, value, definitions)
            && RuntimeStructureQueries.IsScalarByRefSlot(
                SemanticDefinitions.Deref(destination, definitions))
            && !RuntimeStructureQueries.IsStructuredManagedValue(
                SemanticDefinitions.Deref(destination, definitions)))
        {
            var slot = SemanticDefinitions.Deref(destination, definitions);
            return new FoldedStore(
                [new SemanticStatement.Assign(slot, value, store.Evidence)],
                new CoveredStore(destination, 0, CoverEnd(value.Type, 0, lookup, context)));
        }

        if (offset == 0
            && IsWholeStructLeftover(leftover, value, definitions)
            && destination is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } slotType } } slotLocal
            && value.Type is TypeConstraint.ManagedValue { Type: { } valueType }
            && !IsPlaceholder(value, definitions)
            && IsSameStructShape(slotType, valueType, lookup))
        {
            // 写比整颗窄（g2 GameCamera.HandleIntroSequence：`str wzr, [sp, #0x78]` 先清 z，`str d0, [sp, #0x70]` 再写 x、y，
            // d0 按约定标成整颗 Vector3）且同块没有别的写补上尾巴：只写盖住的字段，尾巴里先前写的值留着。
            // 收成整颗会拿值的第 2 条 lane（寄存器里的旧内容）盖掉那次 z = 0。
            if (PartialValueCopy(slotLocal, value, leftover, destination, offset, store, definitions, lookup, context, tailWritten) is { } covered)
            {
                return covered;
            }

            return new FoldedStore(
                [new SemanticStatement.Assign(slotLocal, value, store.Evidence)],
                new CoveredStore(destination, 0, CoverEnd(value.Type, 0, lookup, context)));
        }

        // 两路零正好盖满一颗值类型（`stp xzr, xzr` 清 16 字节的 DateTimeOffset / Guid、`stp q0, q0` 清 32 字节）：每个字节都写成 0，
        // 就是整颗 `x = default(T)`。Newtonsoft DateTimeUtils.TryParseDateTimeOffsetIso 失败路径上的 `dt = default`（out 形参）以前留成 store.compound。
        // 只认位移 0、总宽与类型体积严格相等：宽了会盖到别的存储，窄了只是前缀（下面按字段清）。
        if (offset == 0
            && leftover is not null
            && ZeroLaneBytes(value) is { } firstLane
            && ZeroLaneBytes(leftover) is { } secondLane
            && SemanticDefinitions.Deref(destination, definitions) is var zeroedWhole
            && zeroedWhole is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement
            && WholeValueStorageType(zeroedWhole.Type) is { } clearedType
            && lookup.UnboxedInstanceSize(clearedType, context) is { } clearedSize
            && clearedSize == firstLane + secondLane)
        {
            return new FoldedStore(
                [new SemanticStatement.Assign(
                    zeroedWhole,
                    new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(clearedType, store.Evidence), store.Evidence),
                    store.Evidence)],
                new CoveredStore(destination, 0, clearedSize));
        }

        // 双 lane 整颗结构体字段写进同类型整值存储（如 `stp q0, q1, [outParam]` 把 32 字节字段写进 `out TValue value`）：
        // 前半段已折成字段 `obj.Field`，后半段是 `load.compound(obj, off + lane)`。
        if (offset == 0
            && leftover is not null
            && SemanticDefinitions.Deref(destination, definitions) is SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement
            && SemanticDefinitions.Deref(destination, definitions) is var copiedWhole
            && IsSecondHalfOfFieldCopy(leftover, value, copiedWhole, store, definitions, lookup, context))
        {
            return new FoldedStore(
                [new SemanticStatement.Assign(copiedWhole, value, store.Evidence)],
                new CoveredStore(destination, 0, store.AccessWidth > 0 ? store.AccessWidth : CoverEnd(copiedWhole.Type, 0, lookup, context)));
        }

        // stp q0, q0：两颗 16 字节零清掉值类型的一段前缀。覆盖窗口留空，避免后续对同一段写入被当成残渣删掉。
        if (leftover is not null
            && WideZeroBytes(value) is 16
            && WideZeroBytes(leftover) is 16
            && sliceWhole?.Invoke(store, SemanticDefinitions.Deref(destination, definitions), offset) is var (zeroPrefixPieces, _, _))
        {
            return new FoldedStore([.. zeroPrefixPieces], new CoveredStore(destination, offset, offset));
        }

        // `store.compound(X.a, X.b, D.a, 0)`：目标已是窄视图字段，先由统一字节切片按容器布局展开两路。
        if (leftover is not null
            && offset == 0
            && destination is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } } narrowDest
            && narrowDest.Type is not TypeConstraint.ManagedValue
            && sliceWhole?.Invoke(store, narrowDest, 0) is var (narrowPieces, narrowAllZero, narrowWidth)
            && narrowPieces.Count >= 2)
        {
            return new FoldedStore(
                [.. narrowPieces],
                new CoveredStore(destination, offset, narrowAllZero ? offset : offset + narrowWidth));
        }

        if (!TryResolveStoreTarget(
                destination,
                offset,
                value,
                leftover,
                definitions,
                lookup,
                context,
                store.Evidence,
                out var target,
                out var resolvedOffset,
                cursors,
                boxedLocals,
                IsWideCompoundStore(store) ? WideStoreBytes : 0,
                store.AccessWidth))
        {
            // 一次写盖住标量数组的几个元素（落点解析不收它，见 TryResolveStoreTarget）：寄存器里的值是字面量 / 逐 lane 的向量时
            // 在这里就按元素切开，后面认数组初值、计数器的趟看得到每一句元素赋值；别的留给语义阶段末尾按叶子切的那一趟。
            return leftover is null && store.AccessWidth > 0 && sliceComputed?.Invoke(store, destination) is { Count: > 0 } elements
                ? new FoldedStore([.. elements], new CoveredStore(destination, offset, offset + store.AccessWidth))
                : null;
        }

        // ABI 残留的 0 不能收成字段写；但 `flag = false` / `n = 0` / `m10 = 0f`
        // 源码就是立即数 0。clang 用 `str wzr`/`xzr` 写浮点字段，值在 IR 里仍是整数 0。
        if (IsPlaceholder(value, definitions) && !IsScalarZeroAssignment(target))
        {
            return null;
        }

        value = CoerceScalarZero(value, target);

        var coverType = value.Type is TypeConstraint.ManagedValue
            ? value.Type
            : target.Type;
        var coverEnd = CoverEnd(coverType, offset, lookup, context);
        // 值比目标值类型字段窄（Vector2 → Vector3）：字段剩下的尾巴由紧随的 str wzr 清零，也算这次写。
        var zeroTailEnd = target.Type is TypeConstraint.ManagedValue && !ReferenceEquals(coverType, target.Type)
            ? Math.Max(coverEnd, CoverEnd(target.Type, offset, lookup, context))
            : coverEnd;

        // 位移 0 的 2 参 `str q0, [x24]`：目的地本身就是与值同类型、体积正好等于写宽的值类型字段时直接整颗赋值，
        // 否则交由下面的统一字节切片引擎铺开；切不开的整条留给后续整颗拷贝配对。
        if (store is { Name: "store.compound", Arguments.Length: 2 })
        {
            var adopted = SplatAs(target, value, store.AccessWidth, lookup, context) ?? value;
            if (WholeValueTarget(target, adopted, store.AccessWidth, lookup, context) is { } whole)
            {
                return new FoldedStore(
                    [new SemanticStatement.Assign(whole, adopted, store.Evidence)],
                    new CoveredStore(destination, offset, offset + store.AccessWidth));
            }
        }

        // 统一字节级宽写/打包写切片引擎（AccessPathFolding.LaneSlicer）：
        // 取代原 9 个按形状叠加的拆分器（宽拷贝/ext 交换、打包常数/insert/lane_splat、rodata 字面量、stp d/q 对、组件对）。
        // 守卫：保留 HFA 整值 + 分量/噪音 leftover（如 `stp s0, s1` + `str s2` 的 `pos = v`）给后面的整值折叠。
        var derefValue = SemanticDefinitions.Deref(value, definitions);
        var targetBytes = SlotByteSize(target.Type, lookup);
        var isWholeHfaWithLeftover = leftover is not null
            && (IsLeftoverNoise(leftover, definitions)
                || value.Type is TypeConstraint.ManagedValue
                    && (IsComponentOf(leftover, value, definitions)
                        || IsSecondHalfOfFieldCopy(leftover, value, target, store, definitions, lookup, context)
                        || FloatToIntSentinel.SameValue(value, leftover)));
        var isWholeArrayElementQuad = leftover is null
            && target is SemanticExpression.ArrayElement
            && targetBytes == WideStoreBytes
            && IsWideCompoundStore(store);
        var isWiderManagedPrefix = store.AccessWidth > 0
            && target is SemanticExpression.Field { Receiver.Type: TypeConstraint.ManagedReference }
            && ((value.Type is TypeConstraint.ManagedValue { Type: { } valKey }
                    && !ManagedArrayType.IsArray(valKey)
                    && lookup.UnboxedInstanceSize(valKey, context) is { } valSize
                    && valSize > store.AccessWidth)
                || (target.Type is TypeConstraint.ManagedValue { Type: { } tgtKey }
                    && !ManagedArrayType.IsArray(tgtKey)
                    && lookup.UnboxedInstanceSize(tgtKey, context) is { } tgtSize
                    && tgtSize > store.AccessWidth
                    && derefValue is not SemanticExpression.Constant
                    && derefValue is not SemanticExpression.Field
                    && WideAccessEvidence.Read(derefValue.Evidence) is null
                    && derefValue is not SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" or "arm64.ext" or "Default" }
                    && !(derefValue is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "load.unknown", Arguments: [SemanticExpression.Constant, ..] })));
        var preferUnifiedSlice = !isWholeArrayElementQuad && !isWiderManagedPrefix && (leftover is null
            ? (store.AccessWidth > 0 && targetBytes is { } lb && lb < store.AccessWidth)
                || IsWideCompoundStore(store)
                || derefValue is SemanticExpression.RuntimeIntrinsic { Name: "load.compound" or "insert.compound_part" or "arm64.ext" or "arm64.lane_splat" }
                || derefValue is SemanticExpression.Constant { Type: TypeConstraint.Float { Width: 64 } }
                || ValueImageDecoding.TryImage(derefValue, out _, out var imgBytes) && targetBytes is { } lb2 && imgBytes > lb2
                || WideAccessEvidence.Read(derefValue.Evidence) is { Width: var wRead } && targetBytes is { } lb3 && wRead > lb3
                || derefValue.Type is TypeConstraint.Float { Width: >= 64 } && targetBytes is { } lb4 && lb4 < 8
            : !isWholeHfaWithLeftover);
        if (preferUnifiedSlice
            && sliceWhole?.Invoke(store, target, resolvedOffset) is var (slicedPieces, slicedAllZero, slicedWidth)
            && (slicedPieces.Count >= 2
                || derefValue is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" or "arm64.lane_splat" }
                || store is { Name: "store.compound", Arguments.Length: 2 }))
        {
            return new FoldedStore(
                [.. slicedPieces],
                new CoveredStore(destination, offset, slicedAllZero ? offset : offset + slicedWidth));
        }

        // 若单路宽写已由 `insert.compound_part` 构建但切片因底座未知失败，绝不能将其整颗落成 `local = insert(...)` 或首字段写而丢尾字段。
        if (leftover is null
            && derefValue is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" }
            && store.AccessWidth is >= 8)
        {
            return null;
        }

        // 2 参 `str q0, [x24]` 若既非整颗同型赋值也切不开，不能落成「首字段 = 整颗 16 字节值」，留给后续配对。
        if (store is { Name: "store.compound", Arguments.Length: 2 })
        {
            return null;
        }

        // 写得比字段宽、多出来的字节落在后面的字段上且上面统一切片切不开：不能落成首字段写（会静默丢尾字节），留给语义阶段末尾按叶子切。
        if (leftover is null && WritesPastField(target, store.AccessWidth, lookup, context))
        {
            if (target is SemanticExpression.Field { Receiver: SemanticExpression.Local })
            {
                return sliceComputed?.Invoke(store, target) is { Count: > 0 } lanes
                    ? new FoldedStore([.. lanes], new CoveredStore(destination, offset, offset + store.AccessWidth))
                    : null;
            }
        }

        // 整段 HFA 的 stp 两路经常是同一个值（Color 在 s0-s3，compound 的两半都是
        // 那次参数）。字段已经是值类型时，这就是 `obj.field = value`，不是两个标量。
        // leftover 也可以是同一值的后一个 lane：`store.compound(v, v.y, this, off)`。
        // 数组元素同样：`store.compound(vec, vec.y, arr + i*12, 32)` 就是 `arr[i] = vec`。
        // str s0 写在 HFA 起点：值是标量 float，目标却是整颗 Vector3。
        // leftover==null 会被当成「整段写」，变成 `v = clamp`，y/z 丢掉。
        if (TryNarrowScalarIntoHfa(
                target,
                value,
                leftover,
                destination,
                offset,
                lookup,
                context,
                store.Evidence,
                store.AccessWidth) is { } narrowed)
        {
            return narrowed;
        }

        // 一次比落到的字段宽、正好铺满整颗值类型的写，值又是说不出分量的寄存器（AdDisplayConditions：`str x8, [sp, #0x18]` 把 8 字节的
        // float? 整颗写回帧上的局部）：写的是整颗，不是首字段——落成 `t.hasValue = x8` 会把 value 那半丢掉。
        if (leftover is null
            && store.AccessWidth > 0
            && value.Type is TypeConstraint.Integer or TypeConstraint.Unknown
            && SlotByteSize(target.Type, lookup) is { } fieldBytes
            && fieldBytes < store.AccessWidth
            && WholeSlotOfWidth(target, store.AccessWidth, lookup, context) is { } wholeSlot)
        {
            return new FoldedStore(
                [new SemanticStatement.Assign(wholeSlot, value, store.Evidence)],
                new CoveredStore(destination, offset, offset + store.AccessWidth));
        }

        // 首寄存器按约定标成整颗值，写却比那颗值类型窄（ArtifactsManager.ArtifactEquipAction：`stp w1, w25, [elem]` 只抄 12 字节
        // ArtifactItem 的 state、id，count 不动）。同块后面有写补上剩下的字节时（`str x1` + `str w2` 的整颗拷贝）照旧收成整颗、尾巴
        // 随后按冗余抄写删掉；没有，就只按盖住的字段逐个写——收成整颗会把 count 也改掉。
        if (PartialValueCopy(target, value, leftover, destination, offset, store, definitions, lookup, context, tailWritten) is { } partial)
        {
            return partial;
        }

        // 一路写（成对写的一半，或单独一次写）比落到的字段宽、值又不是一颗值类型的整值：这一路盖住了后面的字段，下面几种
        // 「这个字段 = 这一路」的收法会把后面那几个字节丢掉（g1 DiggerRuntimeUsageExample..ctor 字段初值 `stp d0, d1` 每路是两个 4 字节字段，
        // 以前写成 `size = (float)3.05E-05; opacity = (float)insert(...)`，两个 KeyCode 的初值丢了）。宽度按指令（AccessWidth），不按值的类型。
        // 每一路都是字面量或逐 lane 算出来的向量时按目标叶子逐字节切（AccessPathFolding.ComputedStoreSlicer）；切不开（静态存储、写跨出容器）照旧往下走。
        if ((leftover is not null ? PairLane(store) : store.AccessWidth) is > 0 and var writtenBytes
            && value.Type is not TypeConstraint.ManagedValue
            && SlotByteSize(target.Type, lookup) is { } landedBytes
            && landedBytes < writtenBytes
            && sliceComputed?.Invoke(store, target) is { Count: > 0 } computedPieces)
        {
            return new FoldedStore([.. computedPieces], new CoveredStore(destination, offset, offset + store.AccessWidth));
        }

        // 一次写盖到了落点之后的字段上（值类型里、连同外层紧跟着的字段），寄存器里那几个字节又是值的一部分，上面几种拆法都拆不开：
        // 只收落点会把后面的字节静默丢掉（`str d4, [x19, #8]` 写 center.z 与 extents.x，以前只剩 `m_Center.z = …`）。整条留着，末尾按叶子切的那一趟接着认。
        if (leftover is null && CarriesPast(value, target, store.AccessWidth, lookup, context) && WritesPastField(target, store.AccessWidth, lookup, context))
        {
            return null;
        }

        var fieldOffset = target is SemanticExpression.Field resolvedField
            ? FieldOffsetInDeclaringType(resolvedField, lookup, context) ?? resolvedOffset
            : resolvedOffset;

        if (IsLeftoverNoise(leftover, definitions)
                && !IsZeroLaneIntoNextField(target, value, leftover, fieldOffset, definitions, lookup, context, PairLane(store))
            || IsUnrelatedCompoundLane(value, leftover, target, definitions)
                && !(target is SemanticExpression.Field laneField
                    && TryAdjacentLeftoverStore(laneField, value, leftover!, fieldOffset, lookup, context, out _, PairLane(store)))
            || target is SemanticExpression.ArrayElement
                && value.Type is TypeConstraint.ManagedValue
                && SemanticDefinitions.Deref(leftover, definitions).Type
                    is TypeConstraint.Float
            || target.Type is TypeConstraint.ManagedValue
                && leftover is not null
                // 第二路是这颗值的分量，也要落到的就是同一种值才谈得上整颗写（tr LTDescr：`stp s8, s9` 把 Vector3 的 x、y 写进 Rect 开头两个字段，曾输出 `_rect = (Rect)vector3`）。
                && ((IsComponentOf(leftover, value, definitions)
                        || IsSecondHalfOfFieldCopy(leftover, value, target, store, definitions, lookup, context))
                    && !(value.Type is TypeConstraint.ManagedValue { Type: var written } && target.Type is TypeConstraint.ManagedValue { Type: var landed } && !TypeKey.SameDefinition(written, landed))
                    // 下面三种都没有证明第一路就是整颗值：第一路自己只是一枚标量时它只是落点开头那个叶子，照整颗写会把它「赋给」整颗值类型
                    // （g3 CameraFollow.Update：`stp s0, s2, [statics, #0x1c]` 写 x' 和原样的 y，曾收成 `currentPosition = x'`，
                    // 随后被当成剥了首 lane 的向量加法抬成 `currentPosition += deltaOffset`，y 多加了一份——静默错码）。逐路落到叶子的留给后面几条。
                    || !IsFloatScalarIntoValue(value, target)
                        && (FloatToIntSentinel.SameValue(value, leftover)
                            || IsComponentOf(leftover, target, definitions)
                            || target is SemanticExpression.ArrayElement
                                && SemanticDefinitions.Deref(leftover, definitions).Type
                                    is TypeConstraint.Float)))
        {
            if (TraceLaneDrop
                && leftover is not null
                && PairLane(store) is > 0 and var droppedLane
                && target is SemanticExpression.Field { Receiver: not null } keptField
                && lookup.FindInstanceField(keptField.Key.DeclaringType, fieldOffset + droppedLane, context) is { } droppedOnto)
            {
                // 第二路按值的样子算噪音（占位 / MethodInfo）也照样落在一个字段上：单独标出来，核对是不是丢了真写。
                var tag = IsLeftoverNoise(leftover, definitions) ? "noise-drop" : "lane-drop";
                Console.Error.WriteLine($"[{tag}] {context}\t{keptField.Key.Name}@{fieldOffset}\t{droppedOnto.Key.Name}:{droppedOnto.Type.GetType().Name}\t{leftover.Type.GetType().Name}\tlane={droppedLane}\t{SemanticDump.Expression(leftover)}");
            }

            // 多字段值类型目标（如 24B Ticket）绝不能接受较窄的标量值（如 `operation.id`）整颗赋值，否则会静默丢失其余字段并触发 FromPointer。
            if (leftover is null
                && store.AccessWidth > 0
                && target.Type is TypeConstraint.ManagedValue { Type: { } wholeTgtKey }
                && !ManagedArrayType.IsArray(wholeTgtKey)
                && value.Type is not TypeConstraint.ManagedValue
                && value is not SemanticExpression.Constant
                && lookup.UnboxedInstanceSize(wholeTgtKey, context) is { } wholeTgtSize
                && wholeTgtSize > store.AccessWidth)
            {
                return null;
            }

            return new FoldedStore(
                [new SemanticStatement.Assign(target, value, store.Evidence)],
                new CoveredStore(destination, offset, coverEnd, zeroTailEnd));
        }

        if (TryPackFloatPair(
                target,
                value,
                leftover,
                destination,
                offset,
                lookup,
                context,
                store.Evidence) is { } packed)
        {
            return packed;
        }

        // Vector3 / Color / Quaternion 也是 stp s0, s1 写前两个 float。
        // 不能收成 new T(s0, s1)，后面的分量还在；拆成 .x / .y。
        if (TrySplitHfaFloatPair(
                target,
                value,
                leftover,
                destination,
                offset,
                definitions,
                lookup,
                context,
                store.Evidence) is { } split)
        {
            return split;
        }

        // stp s,s 落在非 HFA 的起点（Bounds 里的 Vector3）：两路都是 float 时，
        // 写的是内层前两个分量，不是整颗外层结构。
        if (leftover is not null
            && TryDrillNestedFloatPair(
                target,
                value,
                leftover,
                destination,
                offset,
                lookup,
                context,
                store.Evidence) is { } drilled)
        {
            return drilled;
        }

        // Vector3 槽被当成 Quaternion 用：`stp s2, s3, [slot, #8]` 写的是
        // 源 HFA 的 .z/.w。目标按 12 字节量时 leftover 对不上字段，会漏成
        // store.compound。源两路是同一颗更大 HFA 的相邻 lane 时，按那颗类型写。
        if (TryOverflowHfaPair(
                target,
                value,
                leftover,
                destination,
                offset,
                lookup,
                context,
                store.Evidence) is { } overflow)
        {
            return overflow;
        }

        // 成对 stp 的第二路还是程序值：两个相邻标量，或跨到下一个值类型字段
        // （`point.z` 和紧挨着的 `velocity` 收进同一对寄存器）。
        if (target is not SemanticExpression.Field field
            || leftover is null
            || !TryAdjacentLeftoverStore(field, value, leftover, fieldOffset, lookup, context, out var leftoverTarget, PairLane(store)))
        {
            return null;
        }

        var foldedStatements = ImmutableArray.CreateBuilder<SemanticStatement>();
        // DCE can remove the original `local = Default()` frame definition
        // before the compound store is split into field writes.  Reintroduce a
        // typed declaration for a value-local receiver so the emitter can bind
        // the same object instead of producing Unknown<LogMessage> at reads.
        // 引用类型的接收者（闭包显示类、this）没有这回事：补一句 `= Default()` 就是把它置成 null。
        // 单赋值表没有它不等于没定义：按字段部分写过、或赋过不止一次的值类型局部都不在表里（帧上的结构体变量就是这样）。
        // 方法里整体赋过值、或按字段写过的局部不补；补过一次的也不再补——每补一次就把前面写好的字段清掉一次
        // （FontGradient.ModifyMesh：拷贝里 uv2/uv3、uv0/uv1 两次成对写前各清零一次，最后 SetUIVertex 收到的是原顶点）。
        if (field.Receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedValue } receiver
            && !definitions.ContainsKey(receiver.Id)
            && (declaredValueLocals is null || declaredValueLocals.Add(receiver.Id)))
        {
            foldedStatements.Add(new SemanticStatement.Assign(
                receiver,
                new SemanticExpression.RuntimeIntrinsic(
                    "Default",
                    [],
                    receiver.Type,
                    store.Evidence),
                store.Evidence));
        }

        foldedStatements.Add(new SemanticStatement.Assign(field, value, store.Evidence));
        foldedStatements.Add(new SemanticStatement.Assign(leftoverTarget, CoerceScalarZero(leftover, leftoverTarget), store.Evidence));
        return new FoldedStore(
            foldedStatements.ToImmutable(),
            new CoveredStore(
                destination,
                offset,
                CoverEnd(
                    leftoverTarget.Type,
                    offset + InstanceOffsetFields.Float32Stride,
                    lookup,
                    context)));
    }

    /// <summary>方法里整体赋过值、或按字段写过的局部：它们有定义，成对写拆成字段写时不必补 <c>= Default()</c>。</summary>
    /// <summary>
    /// 一次单值写比它落到的字段窄（`strb w8, [sp, #8]` 收成 8 字节的 `t.bundleId = …`）：那不是这个字段的赋值，只盖了它的低几个字节。
    /// 帧格被栈着色复用时最常见——BackupAdsManager 里装箱 bool 的临时格在 sp+8，同一格后来装一颗 BackupAdsAnalyticsInfo，
    /// 收成字段写之后发射成 `new BackupAdsAnalyticsInfo { bundleId = FromPointer&lt;string&gt;(…) }.bundleId`。
    /// 只挡引用 / 指针字段：比 8 字节窄的写绝不会是一次引用赋值。数值字段照收——帧变量这时的类型可能还是被栈着色带偏的那颗
    /// （GlbBuilder.Build 里 AccessorDef 的 bool 在一颗暂定成 Matrix4x4 的格上落成 `t.m21 = 0`），后面换定型时按位移改回正确的字段。
    /// </summary>
    private static bool NarrowerThanField(SemanticStatement original, FoldedStore replacement) =>
        original is SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: > 0 and < 8 }
        && replacement.Statements is [SemanticStatement.Assign
        {
            Target: SemanticExpression.Field { Type: TypeConstraint.ManagedReference or TypeConstraint.NativePointer }
        }];

    private static HashSet<int> DeclaredValueLocals(SemanticMethod method)
    {
        var declared = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign { Target: var target })
            {
                continue;
            }

            while (target is SemanticExpression.Field { Receiver: { } receiver })
            {
                target = receiver;
            }

            if (target is SemanticExpression.Local local)
            {
                declared.Add(local.Id);
            }
        }

        return declared;
    }

    /// <summary>
    /// 升层把 <c>str qN</c> 标成无 leftover 的 <c>store.compound(v, obj, off)</c>。
    /// </summary>
    private const int WideStoreBytes = 16;

    private static bool IsWideCompoundStore(SemanticStatement.StoreIntrinsic store) =>
        store.Name == "store.compound"
        // 位移 0 时只有 [值, 基址]（`str q0, [x24]`）；stp 至少两颗值加基址，不会是两个实参。
        && (store.Arguments.Length == 2
            || store.Arguments.Length == 3 && !TryConstant(store.Arguments[1], out _));


    /// <summary>两颗值类型是不是同一种形状：同一定义（`AsyncOperationHandle` 与 `AsyncOperationHandle`1` 只差元数）或体积相同。</summary>
    private static bool IsSameStructShape(TypeKey slot, TypeKey value, IInstanceFieldLookup lookup)
    {
        if (TypeKey.SameDefinition(slot, value)
            || CompilerGeneratedNames.SameTypeNameAllowingStrippedArity(slot.FullName, value.FullName))
        {
            return true;
        }

        var slotSize = lookup.UnboxedInstanceSize(slot, slot);
        var valueSize = lookup.UnboxedInstanceSize(value, value);
        return slotSize is > 0 && slotSize == valueSize;
    }

    /// <summary>
    /// 4 字节槽：float、int、枚举。枚举在类型模型里有时是 <c>ManagedValue</c>
    /// 而不是 <c>Enum</c>，未装箱体积仍是 4。
    /// </summary>
    private static bool IsScalarWord(TypeConstraint type, IInstanceFieldLookup lookup) =>
        type is TypeConstraint.Float { Width: 32 }
            or TypeConstraint.Integer { Width: 1 or 32 }
            or TypeConstraint.Enum
        || type is TypeConstraint.ManagedValue { Type: { } key }
            && lookup.UnboxedInstanceSize(key) is 1 or 2 or 4;

    private static int? SlotByteSize(TypeConstraint type, IInstanceFieldLookup lookup) =>
        type switch
        {
            TypeConstraint.Float { Width: 32 } => 4,
            TypeConstraint.Float { Width: 64 } => 8,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.Integer { Width: var width } when width > 0 =>
                Math.Max(1, (width + 7) / 8),
            // Unity 2020–6000 的枚举默认底层是 int，占 4 字节。字节枚举由体积查询覆盖。
            TypeConstraint.Enum { Type: { } key }
                when lookup.UnboxedInstanceSize(key) is int enumSize && enumSize is > 0 and <= 8 =>
                enumSize,
            TypeConstraint.Enum => 4,
            // 枚举经常被建成值类型而不是 Enum。体积是 1/2/4 时按这个字宽，
            // 不要落到下面的 16 字节默认值，否则 str d 的前 4 字节对不上。
            TypeConstraint.ManagedValue { Type: { } key }
                when lookup.UnboxedInstanceSize(key) is int small && small is 1 or 2 or 4 =>
                small,
            TypeConstraint.ManagedValue { Type: { } key }
                when lookup is IValueTypePartLookup parts
                && HomogeneousByteSize(key, parts, context: default) is var bytes
                && bytes > 0 =>
                bytes,
            TypeConstraint.ManagedValue => 16,
            _ => null
        };

    private static int HomogeneousByteSize(
        TypeKey type,
        IValueTypePartLookup parts,
        TypeKey? context)
    {
        var count = 0;
        while (count < InstanceOffsetFields.MaxHfaComponents
            && parts.FindInstanceFieldByLayoutIndex(type, count, context)
                is { Type: TypeConstraint.Float { Width: 32 } })
        {
            count++;
        }

        return count * InstanceOffsetFields.Float32Stride;
    }


    /// <summary>
    /// 8 字节字面量或两车道打包值（<c>hi &lt;&lt; 32</c>、<c>new Vector2(a, b)</c>）经
    /// <c>store.unknown</c> / <c>store.compound</c> 写进尺寸 ≥ 8 的值类型局部或结构体字段头部：
    /// 拆成前两个 4 字节字段的赋值（如 <c>Vector2 → Vector3.{x, y}</c>、
    /// <c>(x &lt;&lt; 32) → SimpleAirplaneSettings.{type, loadPosition.x}</c>）。
    /// </summary>
    private static ImmutableArray<SemanticStatement>? TrySplitStructStoreHead(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (store.Name is not ("store.unknown" or "store.compound")
            || !TryParseStore(store, out var value, out var leftover, out var destination, out var offset)
            || leftover is not null
            || offset < 0
            || lookup is not IValueTypePartLookup parts
            || !TryTwoLanes(SemanticDefinitions.Deref(value, definitions), definitions, store.Evidence, out var low, out var high, out var fromBitShift))
        {
            return null;
        }

        SemanticExpression? target = null;
        TypeKey structType = default;
        if (offset == 0
            && destination is SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } localStruct } } localDest)
        {
            target = localDest;
            structType = localStruct;
        }
        else if (OwnerType(destination, definitions, context, lookup) is { } ownerKey
            && lookup.FindInstanceField(ownerKey, offset, context) is { Type: TypeConstraint.ManagedValue { Type: { } fieldStruct } } binding)
        {
            target = new SemanticExpression.Field(
                binding.Key,
                destination,
                false,
                binding.Type,
                store.Evidence);
            structType = fieldStruct;
        }

        if (target is null
            || lookup.UnboxedInstanceSize(structType, context) is not >= 8)
        {
            return null;
        }

        var words = new List<SemanticExpression.Field>();
        if (!TryCollectLeadingWords(
                structType,
                target,
                lookup,
                parts,
                context,
                store.Evidence,
                words,
                2)
            || words.Count < 2
            || !WordAccepts(words[0].Type, low, lookup, parts, context, fromBitShift)
            || !WordAccepts(words[1].Type, high, lookup, parts, context, fromBitShift))
        {
            return null;
        }

        return
        [
            new SemanticStatement.Assign(words[0], low, store.Evidence),
            new SemanticStatement.Assign(words[1], high, store.Evidence)
        ];
    }

    /// <summary>
    /// 8 字节字面量被当成整颗大结构体赋值。实际只覆盖开头两个 4 字节字段
    /// （枚举 / int / float），后面的字段另有写入。
    /// </summary>
    private static ImmutableArray<SemanticStatement>? TrySplitStructLiteralHead(
        SemanticExpression.Field structField,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (structField.Type is not TypeConstraint.ManagedValue { Type: { } structType }
            || lookup.UnboxedInstanceSize(structType, context) is not >= 8
            || !TryTwoLanes(SemanticDefinitions.Deref(value, definitions), definitions, evidence, out var low, out var high, out var fromBitShift)
            || lookup is not IValueTypePartLookup parts)
        {
            return null;
        }

        var words = new List<SemanticExpression.Field>();
        if (!TryCollectLeadingWords(
                structType,
                structField,
                lookup,
                parts,
                context,
                evidence,
                words,
                2)
            || words.Count < 2
            || !WordAccepts(words[0].Type, low, lookup, parts, context, fromBitShift)
            || !WordAccepts(words[1].Type, high, lookup, parts, context, fromBitShift))
        {
            return null;
        }

        return
        [
            new SemanticStatement.Assign(words[0], low, evidence),
            new SemanticStatement.Assign(words[1], high, evidence)
        ];
    }

    private static bool TryCollectLeadingWords(
        TypeKey type,
        SemanticExpression receiver,
        IInstanceFieldLookup lookup,
        IValueTypePartLookup parts,
        TypeKey context,
        EvidenceSet evidence,
        List<SemanticExpression.Field> words,
        int need,
        int depth = 0)
    {
        if (depth > 4)
        {
            return false;
        }

        for (var index = 0; words.Count < need && index < 6; index++)
        {
            if (parts.FindInstanceFieldByLayoutIndex(type, index, context) is not { } binding)
            {
                return false;
            }

            var field = new SemanticExpression.Field(
                binding.Key,
                receiver,
                false,
                binding.Type,
                evidence);
            if (IsWordSlot(binding.Type) || SingleWordPayload(binding.Type, lookup, parts, context) is not null)
            {
                words.Add(field);
                continue;
            }

            if (binding.Type is TypeConstraint.ManagedValue { Type: { } nested })
            {
                var before = words.Count;
                TryCollectLeadingWords(
                    nested,
                    field,
                    lookup,
                    parts,
                    context,
                    evidence,
                    words,
                    need,
                    depth + 1);
                if (words.Count >= need)
                {
                    return true;
                }

                if (words.Count > before)
                {
                    continue;
                }
            }

            return false;
        }

        return words.Count >= need;
    }

    /// <summary>
    /// 枚举在类型约束里经常还是 <c>ManagedValue</c>，底层只有一个 <c>value__</c>。
    /// 它占一个机器字，不能再往下拆。
    /// </summary>
    private static TypeConstraint? SingleWordPayload(
        TypeConstraint type,
        IInstanceFieldLookup lookup,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        if (type is not TypeConstraint.ManagedValue { Type: { } key }
            || parts.FindInstanceFieldByLayoutIndex(key, 0, context) is not { } inner
            || !IsWordSlot(inner.Type)
            || parts.FindInstanceFieldByLayoutIndex(key, 1, context) is not null)
        {
            return null;
        }

        var size = lookup.UnboxedInstanceSize(key, context);
        if (size is 1 or 2 or 4
            || string.Equals(inner.Key.Name, "value__", StringComparison.Ordinal))
        {
            return inner.Type;
        }

        return null;
    }

    private static bool WordAccepts(
        TypeConstraint fieldType,
        SemanticExpression lane,
        IInstanceFieldLookup lookup,
        IValueTypePartLookup parts,
        TypeKey context,
        bool allowRawWordBits = false)
    {
        if (IsWordSlot(fieldType))
        {
            return LaneFits(fieldType, lane, allowRawWordBits);
        }

        return SingleWordPayload(fieldType, lookup, parts, context) is { } payload
            && LaneFits(payload, lane, allowRawWordBits);
    }

    /// <summary>
    /// 8 字节字面量的两格：<c>insert.compound_part</c> 嵌套，或 <c>new Vector2(a, b)</c>，或 64 位小端移位拼装。
    /// </summary>
    private static bool TryTwoLanes(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        EvidenceSet evidence,
        out SemanticExpression low,
        out SemanticExpression high,
        out bool fromBitShift)
    {
        low = high = null!;
        fromBitShift = false;
        while (value is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" } outerUnary)
        {
            value = SemanticDefinitions.Deref(outerUnary.Operand, definitions);
        }

        if (value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" })
        {
            var lane0 = CompoundLane(value, 0, evidence);
            var lane1 = CompoundLane(value, 1, evidence);
            if (lane0 is SemanticExpression.Constant && lane1 is SemanticExpression.Constant)
            {
                low = lane0;
                high = lane1;
                return true;
            }
        }

        // 带成员名的初始化器里的值各归各的成员，不是一颗寄存器的两格（sa TouchInput..ctor 的 `activeButtonColor = Color.blue`，
        // 常量池字面量切出来是 `new Color { b = 1f, a = 1f }`，以前被当成两格拆成 `.r = 1f; .g = 1f;`）。
        // 位置参数形式的 2 分量值构造（如 `new Vector2(a, b)` 写入 Vector3 偏移 0）两路依次落到前两个 32 位字段。
        if (value is SemanticExpression.NewObject { Arguments.Length: 2, Members.IsDefault: true } created)
        {
            low = created.Arguments[0];
            high = created.Arguments[1];
            return true;
        }

        // 常量池里的 8 字节（`ldr d2, [pool]`）按 double 定了型，装的可能是两个 4 字节字：低字在前（小端）。
        // 64 位整数立即数另有 IsPackedImmediate 把关（两格要像 float 或不大的整数），这里不收。
        // DynamicShadowMap 构造里 shadowDistance = 12.5f、lightDepthCoverageMultiplier = 6f 是一个 0x40C0000041480000，
        // 以前整颗当 double 赋给前一个 float 字段（`(float)8192.001992225647`），后一个字段的写丢了。
        if (value is SemanticExpression.Constant { Type: TypeConstraint.Float { Width: 64 }, Value: double real } wide)
        {
            var bits = unchecked((ulong)BitConverter.DoubleToInt64Bits(real));
            var word = new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
            low = new SemanticExpression.Constant((ulong)(uint)bits, word, wide.Evidence);
            high = new SemanticExpression.Constant((ulong)(uint)(bits >> 32), word, wide.Evidence);
            return true;
        }

        // AAPCS64 小端 8 字节拼装：`hi << 32`（低 32 位为 0）或 `lo | (hi << 32)`（两条相邻 32 位标量字段打成一条 64 位 str）。
        if (TryHighShift32(value, definitions, out var shiftedHigh))
        {
            var word = new TypeConstraint.Integer(32, Signedness.Unsigned, evidence);
            low = new SemanticExpression.Constant(0UL, word, value.Evidence);
            high = shiftedHigh;
            fromBitShift = true;
            return true;
        }

        if (value is SemanticExpression.Binary { Operator: "|" or "or" or "+", Left: var binLeft, Right: var binRight })
        {
            if (TryHighShift32(SemanticDefinitions.Deref(binRight, definitions), definitions, out var rhsHigh)
                && TryLowWord32(SemanticDefinitions.Deref(binLeft, definitions), definitions, out var lhsLow))
            {
                low = lhsLow;
                high = rhsHigh;
                fromBitShift = true;
                return true;
            }

            if (TryHighShift32(SemanticDefinitions.Deref(binLeft, definitions), definitions, out var lhsHigh)
                && TryLowWord32(SemanticDefinitions.Deref(binRight, definitions), definitions, out var rhsLow))
            {
                low = rhsLow;
                high = lhsHigh;
                fromBitShift = true;
                return true;
            }
        }

        return false;
    }

    private static bool TryHighShift32(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression high)
    {
        high = null!;
        if (expression is SemanticExpression.Binary { Operator: "<<" or "shl", Left: var operand, Right: var amount }
            && SemanticConstants.TryInt64(amount, out var shift)
            && shift == 32)
        {
            operand = SemanticDefinitions.Deref(operand, definitions);
            while (operand is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "cast" or "uint_convert" or "int_convert" } u)
            {
                operand = SemanticDefinitions.Deref(u.Operand, definitions);
            }

            high = operand;
            return true;
        }

        return false;
    }

    private static bool TryLowWord32(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression low)
    {
        low = expression;
        if (expression is SemanticExpression.Binary { Operator: "&" or "and", Left: var masked, Right: var mask }
            && SemanticConstants.TryInt64(mask, out var maskBits)
            && (uint)maskBits == uint.MaxValue
            && (maskBits & ~0xFFFF_FFFFL) == 0)
        {
            expression = SemanticDefinitions.Deref(masked, definitions);
        }

        while (expression is SemanticExpression.Unary { Operator: "zero_extend" or "cast" or "uint_convert" or "int_convert" } u)
        {
            expression = SemanticDefinitions.Deref(u.Operand, definitions);
        }

        if (expression is SemanticExpression.Constant constant
            && SemanticConstants.TryInt64(constant, out var bits)
            && bits >= 0
            && bits <= uint.MaxValue)
        {
            low = new SemanticExpression.Constant(
                (ulong)(uint)bits,
                new TypeConstraint.Integer(32, Signedness.Unsigned, constant.Evidence),
                constant.Evidence);
            return true;
        }

        if (expression.Type is TypeConstraint.Float { Width: 32 }
            or TypeConstraint.Integer { Width: <= 32 }
            or TypeConstraint.Enum)
        {
            low = expression;
            return true;
        }

        return false;
    }


    /// <summary>
    /// 父结构体赋值确实铺满了整颗值，后面的子字段才可能是车道残渣。
    /// 8 字节字面量、还没读出的 <c>load.unknown</c> 只覆盖开头，后面的字段写要留着。
    /// 铺满之后，常量 / 调用 / 别的字段读仍是另一次写入。
    /// </summary>
    private static bool ParentAssignCoversNested(
        ImmutableArray<SemanticStatement>.Builder statements,
        SemanticExpression.Field parent,
        SemanticExpression nestedValue,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (parent.Type is not TypeConstraint.ManagedValue { Type: { } key }
            || lookup.UnboxedInstanceSize(key, context) is not int structBytes
            || structBytes < 8)
        {
            return true;
        }

        SemanticExpression? written = null;
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field field,
                    Value: var value
                }
                && SameInstanceField(field.Key, parent.Key)
                && SameReceiver(field.Receiver, parent.Receiver))
            {
                written = value;
            }
        }

        if (written is null)
        {
            return true;
        }

        var concrete = SemanticDefinitions.Deref(written, definitions);
        var bytes = KnownWrittenBytes(concrete, lookup, context);
        if (bytes is not int covered || covered < structBytes)
        {
            return false;
        }

        var nested = SemanticDefinitions.Deref(nestedValue, definitions);
        return nested is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.unknown" or "load.compound" or "load.compound_part" or "insert.compound_part"
        };
    }

    private static int? KnownWrittenBytes(
        SemanticExpression value,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (value is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part"
            })
        {
            return null;
        }

        if (value is SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" } inserted
            && TryTwoLanes(inserted, ImmutableDictionary<int, SemanticExpression>.Empty, inserted.Evidence, out _, out _, out _))
        {
            return 8;
        }

        if (value.Type is TypeConstraint.ManagedValue { Type: { } key }
            && lookup.UnboxedInstanceSize(key, context) is int managed)
        {
            return managed;
        }

        return value.Type switch
        {
            TypeConstraint.Float { Width: 32 } => 4,
            TypeConstraint.Float { Width: 64 } => 8,
            TypeConstraint.Float { Width: 128 } => 16,
            TypeConstraint.Integer { Width: 32 } => 4,
            TypeConstraint.Integer { Width: 64 } => 8,
            _ => null
        };
    }

    private static bool IsWordSlot(TypeConstraint type) =>
        type is TypeConstraint.Float { Width: 32 }
            or TypeConstraint.Integer { Width: 32 }
            or TypeConstraint.Enum;

    private static bool LaneFits(TypeConstraint fieldType, SemanticExpression lane, bool allowRawWordBits = false)
    {
        if (fieldType is TypeConstraint.Float { Width: 32 })
        {
            return lane is SemanticExpression.Constant { Value: float }
                || lane.Type is TypeConstraint.Float { Width: 32 }
                || allowRawWordBits && lane is not SemanticExpression.Constant
                    && lane.Type is TypeConstraint.Integer { Width: 32 } or TypeConstraint.Unknown;
        }

        return fieldType is TypeConstraint.Integer or TypeConstraint.Enum
            && (lane is SemanticExpression.Constant { Value: not float and not double }
                || lane.Type is TypeConstraint.Integer { Width: <= 32 } or TypeConstraint.Enum);
    }


    private static SemanticExpression CompoundLane(
        SemanticExpression value,
        int lane,
        EvidenceSet evidence)
    {
        if (TryInsertedLane(value, lane) is { } inserted)
        {
            return inserted;
        }

        if (lane == 0 && value.Type is TypeConstraint.Float { Width: 32 })
        {
            return value;
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "load.compound_part",
            [
                value,
                new SemanticExpression.Constant(
                    (long)lane,
                    new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                    evidence)
            ],
            new TypeConstraint.Float(32, evidence),
            evidence);
    }


    /// <summary>
    /// 插入链上第 <paramref name="lane"/> 个 32 位格的值。插入的下标以它自己的 lane 宽为单位（见 <see cref="LaneInserts"/>）：
    /// 8 字节的一次插入盖住两个 32 位格，取它的低半 / 高半；没被这串插入写过、或说不清的返回 null。
    /// </summary>
    private static SemanticExpression? TryInsertedLane(SemanticExpression value, int lane) =>
        LaneInserts.At(value, lane * InstanceOffsetFields.Float32Stride, InstanceOffsetFields.Float32Stride, value.Evidence, out var piece) == LaneInserts.Reach.Piece
            ? piece
            : null;

    /// <summary>
    /// <c>stp sN, sM</c> 的第二路是下一个标量字段。第一路若是嵌套 HFA 的最后
    /// 一个分量（<c>tumbleAxis.z</c>），相邻字段在外层结构体上（<c>tumbleSpeed</c>），
    /// 不是 Vector3 自己的下一个分量。
    /// </summary>
    private static bool TryAdjacentScalarStore(
        SemanticExpression.Field field,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticExpression leftoverTarget)
    {
        leftoverTarget = field;
        if (field.Receiver is null || field.Type is TypeConstraint.ManagedValue)
        {
            return false;
        }

        if (lookup.FindAdjacentInstanceField(
                field.Key.DeclaringType,
                field.Key.Name,
                1,
                context) is { Type: TypeConstraint.Float } next)
        {
            leftoverTarget = new SemanticExpression.Field(
                next.Key,
                field.Receiver,
                false,
                next.Type,
                field.Evidence);
            return true;
        }

        if (field.Receiver is not SemanticExpression.Field parent
            || parent.Receiver is null
            || !FieldEndsAtParentBoundary(field, parent, lookup, context, out var parentEndOffset)
            || lookup.FindAdjacentInstanceField(
                parent.Key.DeclaringType,
                parent.Key.Name,
                1,
                context) is not { } sibling
            || !FieldStartsAtOffset(parent.Key.DeclaringType, sibling.Key, parentEndOffset, lookup, context))
        {
            return false;
        }

        leftoverTarget = new SemanticExpression.Field(
            sibling.Key,
            parent.Receiver,
            false,
            sibling.Type,
            field.Evidence);
        if (sibling.Type is TypeConstraint.Float)
        {
            return true;
        }

        // 相邻的是一颗**值类型**：这 4 字节落在它的**第一个分量**上
        // （实测 `RopeVisual::SeedPositionsIfNeeded` 的 `stp s, s`：
        // `this._BL.z` 之后紧挨着 `_BR`，第二路写的是 `_BR.x`）。
        // 判据只有"相邻字段 + 它的布局第 0 个分量是浮点"，与脚本 / 类型名无关。
        if (sibling.Type is TypeConstraint.ManagedValue { Type: { } siblingType }
            && lookup is IValueTypePartLookup parts
            && parts.FindInstanceFieldByLayoutIndex(siblingType, 0, context)
                is { Type: TypeConstraint.Float } first)
        {
            leftoverTarget = new SemanticExpression.Field(
                first.Key,
                leftoverTarget,
                false,
                first.Type,
                field.Evidence);
            return true;
        }

        return false;
    }

    /// <summary>
    /// 证明内层字段 <paramref name="field"/> 紧贴 <paramref name="parent"/> 的末尾（未装箱偏移 + 字段宽 == parent 体积），
    /// 从而 <c>stp</c> 的第二路才能跨到 <paramref name="parent"/> 的下一个兄弟字段；同时返回 <paramref name="parent"/>
    /// 在外层宿主中的结束偏移，用于核对兄弟字段紧挨着它（中间没有填充）。
    /// </summary>
    private static bool FieldEndsAtParentBoundary(
        SemanticExpression.Field field,
        SemanticExpression.Field parent,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out long? parentEndOffset)
    {
        parentEndOffset = null;
        if (parent.Type is not TypeConstraint.ManagedValue { Type: { } parentType })
        {
            return false;
        }

        if (lookup.UnboxedInstanceSize(parentType, context) is { } parentSize
            && parentSize > 0
            && lookup.ValueTypeInstanceFields(parentType, context) is { } innerFields)
        {
            if (SlotByteSize(field.Type, lookup) is not { } fieldWidth || fieldWidth <= 0)
            {
                return false;
            }

            long? innerOffset = null;
            foreach (var item in innerFields)
            {
                if (CompilerGeneratedNames.Same(item.Key.Name, field.Key.Name))
                {
                    innerOffset = item.Offset;
                    break;
                }
            }

            if (innerOffset is null || innerOffset.Value + fieldWidth != parentSize)
            {
                return false;
            }

            if (FieldOffsetInOwner(parent.Key.DeclaringType, parent.Key, lookup, context) is not { } parentOffset)
            {
                return false;
            }

            parentEndOffset = parentOffset + parentSize;
            return true;
        }

        // 仅提供按布局序号查询的最小实现（无字节布局表时）：验证该字段是 parentType 的最后一个布局字段。
        if (lookup is IValueTypePartLookup parts)
        {
            for (var index = 0; parts.FindInstanceFieldByLayoutIndex(parentType, index, context) is { } item; index++)
            {
                if (CompilerGeneratedNames.Same(item.Key.Name, field.Key.Name))
                {
                    return parts.FindInstanceFieldByLayoutIndex(parentType, index + 1, context) is null;
                }
            }
        }

        return false;
    }

    private static bool FieldStartsAtOffset(
        TypeKey owner,
        FieldKey siblingKey,
        long? expectedOffset,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        expectedOffset is null
        || FieldOffsetInOwner(owner, siblingKey, lookup, context) == expectedOffset.Value;

    private static long? FieldOffsetInOwner(
        TypeKey owner,
        FieldKey fieldKey,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (lookup.IsValueType(owner, context) is true)
        {
            if (lookup.ValueTypeInstanceFields(owner, context) is { } fields)
            {
                foreach (var item in fields)
                {
                    if (CompilerGeneratedNames.Same(item.Key.Name, fieldKey.Name))
                    {
                        return item.Offset;
                    }
                }
            }

            return null;
        }

        return lookup.InstanceFieldOffset(fieldKey);
    }

    /// <summary>刚好占一枚 64 位寄存器的槽：托管引用、裸指针、64 位整数 / 双精度。类型未知的 leftover 不算（那可能是 4 字节）。</summary>
    private static bool IsPointerSizedSlot(TypeConstraint type) =>
        type is TypeConstraint.ManagedReference
            or TypeConstraint.NativePointer
            or TypeConstraint.Integer { Width: 64 }
            or TypeConstraint.Float { Width: 64 };

    private static bool IsScalarWord(TypeConstraint type) =>
        type is TypeConstraint.Enum
            or TypeConstraint.Integer { Width: 8 or 16 or 32 };

    /// <summary>
    /// 这一路有没有可能是一枚指针宽的槽：**整颗值类型**一定不是——它其实是被建模成整颗结构体的
    /// （真值是它 0 号字段那个引用），折成字段赋值会写出运行时必抛的 <c>(string)((object)struct)</c>。
    /// 标量与中间值照旧放行（老折法里"标量当引用槽"是引擎别处的建模偏差，动它会把**同一对里的
    /// 另一条正确字段写**一起带走：实测 `TS_Mesh::Combine` 0x141F484 的 `stp` 对
    /// <c>(triangles@80, subMeshes@88)</c> 会整条消失）。
    /// </summary>
    private static bool CanBePointerSized(TypeConstraint type) =>
        type is not TypeConstraint.ManagedValue;

    /// <summary>
    /// stp 第二路：同结构体里下一个 float、两个相邻的指针宽字段，或下一个整段值类型字段。
    /// </summary>
    /// <param name="pairLane">
    /// 成对存储每一路的字节数（<see cref="PairLane"/>），0 表示不知道。知道时第二路只能落在 <c>offset + pairLane</c>：
    /// 下面各条按值的类型猜第二路宽度（4 / 8），<c>stp q0, q1</c> 一路却是 16 字节——第一路盖住了后面的字段，第二路也不在 +8。
    /// </param>
    private static bool TryAdjacentLeftoverStore(
        SemanticExpression.Field field,
        SemanticExpression value,
        SemanticExpression leftover,
        long offset,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticExpression leftoverTarget,
        int pairLane = 0)
    {
        bool Lane(int bytes) => pairLane == 0 || pairLane == bytes;

        // 两路各 4 字节是指令说的（stp wA, wB）时，第二路写的就是那颗寄存器的低 32 位：这个值此刻被定成什么不作数——
        // 调用的返回值还没定型、按 x 寄存器记成 64 位整数（迭代器的 `stp w8, w0, [this, #16]`：<>1__state 和 <>2__current 一次写完，
        // w0 是刚调出来的 int）、或是拆箱出来还挂着装箱对象类型的 4 字节值（`yield return (T)obj`）。不知道一路多宽时才看值的类型。
        bool WordLane(TypeConstraint type) => pairLane == 4 || IsScalarWord(type);

        leftoverTarget = field;
        if (TryAdjacentScalarStore(field, lookup, context, out leftoverTarget)
            && leftover.Type is TypeConstraint.Float { Width: var floatBits }
            && leftoverTarget.Type is TypeConstraint.Float
            && Lane(floatBits / 8))
        {
            return true;
        }

        leftoverTarget = field;

        // `stp xA, xB, [klass->static_fields, #off]`：两个相邻的静态引用一次写完。
        // 静态字段没有接收者。2020–6000 的 static_fields 都是这份偏移表。
        if (Lane(8)
            && field.IsStatic
            && field.Receiver is null
            && IsPointerSizedSlot(field.Type)
            && IsPointerSizedSlot(leftover.Type)
            && lookup is IStaticFieldLookup statics
            && statics.FindAdjacentStaticField(
                field.Key.DeclaringType,
                field.Key.Name,
                1,
                context) is { } staticNext
            && IsPointerSizedSlot(staticNext.Type))
        {
            leftoverTarget = new SemanticExpression.Field(
                staticNext.Key,
                null,
                true,
                staticNext.Type,
                field.Evidence);
            return true;
        }

        // `stp xA, xB, [obj, #off]`：两个相邻的指针宽字段（引用 / 指针 / 64 位标量）一次写完——显示类的两个捕获、
        // 构造函数里连着的两个引用字段都是这样。两个 8 字节字段之间不会有 padding，第二路就是下一个字段。
        if (Lane(8)
            && IsPointerSizedSlot(field.Type)
            && IsPointerSizedSlot(leftover.Type)
            && CanBePointerSized(value.Type)
            && field.Receiver is { } pairOwner
            && lookup.FindAdjacentInstanceField(field.Key.DeclaringType, field.Key.Name, 1, context) is { } pairNext
            && IsPointerSizedSlot(pairNext.Type))
        {
            leftoverTarget = new SemanticExpression.Field(pairNext.Key, pairOwner, false, pairNext.Type, field.Evidence);
            return true;
        }

        // `stp wA, wB, [klass->static_fields, #off]`：两个相邻的 4 字节静态整数 / 枚举一次写完
        // （`CustomLevelManager.levelWeather = w; CustomLevelManager.levelCreativeGameType = 2;`）。紧挨着才算，见 FindAdjacentStaticField。
        if (Lane(4)
            && field.IsStatic
            && field.Receiver is null
            && WordLane(leftover.Type)
            && IsScalarWord(field.Type, lookup)
            && lookup is IStaticFieldLookup wordStatics
            && wordStatics.FindAdjacentStaticField(field.Key.DeclaringType, field.Key.Name, 1, context) is { } staticWord
            && IsScalarWord(staticWord.Type, lookup))
        {
            leftoverTarget = new SemanticExpression.Field(staticWord.Key, null, true, staticWord.Type, field.Evidence);
            return true;
        }

        // stp 的两路寄存器一样宽：第二路是 32 位值（w 寄存器）时两路都是 4 字节，第二路落在 +4
        // （List<T>.Clear 内联的 `stp wzr, w9, [list, #size]` 写的是 _size 和 _version）。
        if (Lane(4)
            && WordLane(leftover.Type)
            && IsScalarWord(field.Type, lookup)
            && field.Receiver is { } wordOwner
            && offset <= long.MaxValue - 4
            && lookup.FindInstanceField(field.Key.DeclaringType, offset + 4, context) is { } wordNext
            && IsScalarWord(wordNext.Type, lookup))
        {
            leftoverTarget = new SemanticExpression.Field(wordNext.Key, wordOwner, false, wordNext.Type, field.Evidence);
            return true;
        }

        // AAPCS64 may pair a 32-bit enum/int at offset N with a reference at
        // the next 8-byte lane (N+8), leaving four bytes of ABI padding.
        // The generic adjacent-field lookup intentionally rejects mixed
        // widths, so use the proven byte offset for this specific lane.
        // 这要求第二路本身是 x 寄存器宽的值：两路 w 寄存器的 stp 第二路在 +4，不在 +8。
        if (Lane(8)
            && IsScalarWord(field.Type, lookup)
            && !IsScalarWord(leftover.Type)
            && field.Receiver is { }
            && offset <= long.MaxValue - 8
            && lookup.FindInstanceField(field.Key.DeclaringType, offset + 8, context)
                is { } mixedNext
            && IsPointerSizedSlot(mixedNext.Type))
        {
            leftoverTarget = new SemanticExpression.Field(
                mixedNext.Key,
                field.Receiver,
                false,
                mixedNext.Type,
                field.Evidence);
            return true;
        }

        if (leftover.Type is not TypeConstraint.ManagedValue leftoverValue)
        {
            return false;
        }

        // 下一个值类型字段要从 offset + pairLane 开始：第一路（这个值类型字段）就得正好一路宽。
        if (pairLane != 0
            && field.Type is TypeConstraint.ManagedValue { Type: { } firstType }
            && lookup.UnboxedInstanceSize(firstType, context) is { } firstSize
            && firstSize != pairLane)
        {
            return false;
        }

        InstanceFieldBinding? next = null;
        SemanticExpression? receiver = null;
        if (field.Receiver is SemanticExpression.Field parent
            && parent.Receiver is not null
            && FieldEndsAtParentBoundary(field, parent, lookup, context, out var parentEndOffset)
            && lookup.FindAdjacentInstanceField(
                parent.Key.DeclaringType,
                parent.Key.Name,
                1,
                context) is { } parentSibling
            && FieldStartsAtOffset(parent.Key.DeclaringType, parentSibling.Key, parentEndOffset, lookup, context))
        {
            next = parentSibling;
            receiver = parent.Receiver;
        }

        next ??= field.Receiver is { } owner
            ? lookup.FindAdjacentInstanceField(
                field.Key.DeclaringType,
                field.Key.Name,
                1,
                context)
            : null;
        receiver ??= field.Receiver;

        if (next is not { Type: TypeConstraint.ManagedValue nextValue } binding
            || receiver is null
            || !TypeKey.SameDefinition(leftoverValue.Type, nextValue.Type))
        {
            leftoverTarget = field;
            return false;
        }

        leftoverTarget = new SemanticExpression.Field(
            binding.Key,
            receiver,
            false,
            binding.Type,
            field.Evidence);
        return true;
    }

    /// <summary>
    /// leftover 是同一颗 HFA 的后一个分量：<c>v.y</c> / <c>compound_part(v, 1)</c>，
    /// 或两寄存器值类型的高字 <c>load.register_lane(v, 1)</c>（<c>stp x0, x1</c> 把
    /// x0/x1 里的 16 字节结构整颗写回）。源码里就是一次字段赋值。
    /// </summary>
    private static bool IsComponentOf(
        SemanticExpression leftover,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        leftover = SemanticDefinitions.Deref(leftover, definitions);
        var aggregate = leftover switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part" or RegisterLanes.Load,
                Arguments.Length: >= 1
            } part => part.Arguments[0],
            SemanticExpression.Field { Receiver: { } receiver } => receiver,
            _ => null
        };
        if (aggregate is null)
        {
            return false;
        }

        // leftover 是 `v.y` 时，v 往往已经赋成 `Random.rotation` 之类；
        // 只 Deref 一侧会拿 Call 去对 Local，HFA 整段 store 就折不回去。
        return SameStorage(aggregate, value, definitions)
            || SameFieldLocation(aggregate, value, definitions);
    }

    /// <summary>
    /// 32 字节等双 16 字节结构体字段的整颗拷贝（<c>ldp q0, q1, [obj, #off]; stp q0, q1, [outParam]</c>）：
    /// 前半段 <c>load.compound(obj, off)</c> 已经先折成字段 <c>obj.Value</c>，后半段仍是 <c>load.compound(obj, off + lane)</c>；
    /// 当两半来自同一接收者的相邻区间且恰好覆盖目标值类型的完整尺寸时，整条 <c>store.compound(obj.Value, highHalf, dst)</c> 就是 <c>dst = obj.Value</c>。
    /// </summary>
    private static bool IsSecondHalfOfFieldCopy(
        SemanticExpression leftover,
        SemanticExpression value,
        SemanticExpression target,
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (WholeValueStorageType(target.Type) is not { } targetType)
        {
            return false;
        }

        var laneBytes = PairLane(store);
        if (laneBytes <= 0)
        {
            return false;
        }

        var derefValue = SemanticDefinitions.Deref(value, definitions);
        if (derefValue is not SemanticExpression.Field { IsStatic: false, Receiver: { } srcReceiver } srcField)
        {
            return false;
        }

        TypeKey? srcValueType = srcField.Type switch
        {
            TypeConstraint.ManagedValue { Type: var v } => v,
            TypeConstraint.ManagedReference { Type: { } r } => r,
            _ => null
        };
        if (srcValueType is not { } srcType
            || !TypeKey.SameDefinition(targetType, srcType))
        {
            return false;
        }

        var concreteTarget = ResolvePositionalTypeParameter(targetType, context);
        if (lookup.UnboxedInstanceSize(concreteTarget, context) is not int totalSize
            || totalSize <= laneBytes
            || totalSize > laneBytes * 2)
        {
            return false;
        }

        var derefLeftover = SemanticDefinitions.Deref(leftover, definitions);
        if (derefLeftover is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound" or "load.unknown",
                Arguments: [var loadBase, var loadOffExpr]
            }
            || !SemanticConstants.TryInt64(loadOffExpr, out var loadOff)
            || loadOff < laneBytes
            || !SameReceiverLoose(srcReceiver, loadBase, definitions))
        {
            return false;
        }

        var expectedStart = loadOff - laneBytes;
        if (FieldOffsetInDeclaringType(srcField, lookup, context) is { } knownOffset)
        {
            return knownOffset == expectedStart;
        }

        var ownerType = srcReceiver.Type switch
        {
            TypeConstraint.ManagedReference { Type: { } r } => r,
            TypeConstraint.ManagedValue { Type: var v } => v,
            _ => srcField.Key.DeclaringType
        };
        return lookup.FindInstanceField(ownerType, expectedStart, context) is { } resolved
            && string.Equals(resolved.Key.Name, srcField.Key.Name, StringComparison.Ordinal);
    }

    private static TypeKey ResolvePositionalTypeParameter(TypeKey key, TypeKey context)
    {
        if (!FactDbSemanticAdapters.IsBareTypeParameter(key))
        {
            return key;
        }

        var index = key.Name == "T"
            ? 0
            : key.Name.Length >= 2 && key.Name[0] == 'T' && int.TryParse(key.Name.AsSpan(1), out var parsed)
                ? parsed
                : -1;
        var contextArgs = PrintedGenericTypeKeys.Normalize(context).Arguments;
        return index >= 0 && index < contextArgs.Length ? contextArgs[index] : key;
    }

    /// <summary>
    /// 同一数组元素上的同一字段。循环里下标表达式经常和字节游标对不上，
    /// 只要求数组相同。
    /// </summary>
    private static bool SameFieldLocation(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (left is not SemanticExpression.Field leftField
            || right is not SemanticExpression.Field rightField
            || leftField.Key.Name != rightField.Key.Name
            || leftField.Key.DeclaringType.Name != rightField.Key.DeclaringType.Name)
        {
            return false;
        }

        return SameReceiverLoose(
            leftField.Receiver,
            rightField.Receiver,
            definitions);
    }

    private static bool SameReceiverLoose(
        SemanticExpression? left,
        SemanticExpression? right,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        if (left is null || right is null)
        {
            return left is null && right is null;
        }

        if (definitions is not null)
        {
            left = SemanticDefinitions.Deref(left, definitions);
            right = SemanticDefinitions.Deref(right, definitions);
        }

        if (left is SemanticExpression.Local first
            && right is SemanticExpression.Local second)
        {
            return first.Id == second.Id;
        }

        if (left is SemanticExpression.ArrayElement leftElement
            && right is SemanticExpression.ArrayElement rightElement)
        {
            return SameReceiverLoose(leftElement.Array, rightElement.Array, definitions);
        }

        if (left is SemanticExpression.Field leftField
            && right is SemanticExpression.Field rightField)
        {
            return leftField.Key.Name == rightField.Key.Name
                && leftField.Key.DeclaringType.Name == rightField.Key.DeclaringType.Name
                && SameReceiverLoose(leftField.Receiver, rightField.Receiver, definitions);
        }

        return left.Equals(right);
    }

    private static bool SameStorage(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SameStoreValue(left, right)
        || SameStoreValue(
            SemanticDefinitions.Deref(left, definitions),
            SemanticDefinitions.Deref(right, definitions))
        || SameStoreValue(left, SemanticDefinitions.Deref(right, definitions))
        || SameStoreValue(SemanticDefinitions.Deref(left, definitions), right);

    private static bool SameStoreValue(SemanticExpression left, SemanticExpression right) =>
        FloatToIntSentinel.SameValue(left, right)
        || left is SemanticExpression.Local firstLocal
            && right is SemanticExpression.Local secondLocal
            && firstLocal.Id == secondLocal.Id
        || left is SemanticExpression.Parameter first
            && right is SemanticExpression.Parameter second
            && first.Index == second.Index;

    /// <summary>
    /// <c>stp s0, s1, [p, #off]</c> 写两颗 float 进 <c>Vector2</c> 这种恰好两路的 HFA。
    /// leftover 不是 `value.y` 结构，而是相邻的另一个标量寄存器。
    /// </summary>
    private static FoldedStore? TryPackFloatPair(
        SemanticExpression target,
        SemanticExpression value,
        SemanticExpression leftover,
        SemanticExpression destination,
        long offset,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (target.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
            || value.Type is not TypeConstraint.Float
            || leftover.Type is not TypeConstraint.Float
            || lookup is not IValueTypePartLookup parts
            || parts.FindInstanceFieldByLayoutIndex(valueType, 0, context)
                is not { Type: TypeConstraint.Float }
            || parts.FindInstanceFieldByLayoutIndex(valueType, 1, context)
                is not { Type: TypeConstraint.Float }
            || parts.FindInstanceFieldByLayoutIndex(valueType, 2, context) is not null)
        {
            return null;
        }

        return new FoldedStore(
            [
                new SemanticStatement.Assign(
                    target,
                    new SemanticExpression.NewObject(
                        valueType,
                        [value, leftover],
                        target.Type,
                        evidence),
                    evidence)
            ],
            new CoveredStore(destination, offset, CoverEnd(target.Type, offset, lookup, context)));
    }

    /// <summary>
    /// 单标量写落在多字段值类型的偏移 0 起点（不仅限于 HFA <c>str s0</c> 写 <c>Vector3.x</c>，
    /// 同样涵盖任意非 HFA 多字段结构体如 24B <c>Ticket { long id; int stepVersion; string key; }</c>
    /// 的 <c>str x8, [obj, #off]</c> 写首字段 <c>id</c>）：
    /// 只有写入宽度不超过首字段且严格小于整颗结构体体积时才收窄到首字段，防止将整个结构覆盖而吞掉其余字段。
    /// </summary>
    private static FoldedStore? TryNarrowScalarIntoHfa(
        SemanticExpression target,
        SemanticExpression value,
        SemanticExpression? leftover,
        SemanticExpression destination,
        long offset,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        int storeAccessWidth = 0)
    {
        if (leftover is not null
            || target.Type is not TypeConstraint.ManagedValue { Type: { } valueType })
        {
            return null;
        }

        if (value.Type is TypeConstraint.Float { Width: <= 32 }
            && lookup is IValueTypePartLookup parts
            && parts.FindInstanceFieldByLayoutIndex(valueType, 0, context)
                is { Type: TypeConstraint.Float } x)
        {
            var xField = new SemanticExpression.Field(x.Key, target, false, x.Type, evidence);
            return new FoldedStore(
                [new SemanticStatement.Assign(xField, value, evidence)],
                new CoveredStore(destination, offset, offset + InstanceOffsetFields.Float32Stride));
        }

        if (lookup.UnboxedInstanceSize(valueType, context) is not int totalSize
            || totalSize <= 0)
        {
            return null;
        }

        var first = lookup.FindInstanceField(valueType, 0, context)
            ?? (lookup is IValueTypePartLookup partLookup
                ? partLookup.FindInstanceFieldByLayoutIndex(valueType, 0, context)
                : null);
        if (first is null
            || SlotByteSize(first.Type, lookup) is not int firstSize
            || firstSize <= 0
            || firstSize >= totalSize
            || (storeAccessWidth > 0 && storeAccessWidth > firstSize)
            || !ScalarValueMatchesFirstField(value, first.Type, firstSize, lookup))
        {
            return null;
        }

        var firstField = new SemanticExpression.Field(first.Key, target, false, first.Type, evidence);
        return new FoldedStore(
            [new SemanticStatement.Assign(firstField, value, evidence)],
            new CoveredStore(destination, offset, offset + firstSize));
    }

    private static bool ScalarValueMatchesFirstField(
        SemanticExpression value,
        TypeConstraint fieldType,
        int fieldBytes,
        IInstanceFieldLookup lookup)
    {
        if (value.Type is TypeConstraint.ManagedValue)
        {
            return false;
        }

        return fieldType switch
        {
            TypeConstraint.Float { Width: var fw } =>
                value.Type is TypeConstraint.Float { Width: var vw } && vw > 0 && vw <= fw,
            TypeConstraint.Integer or TypeConstraint.Enum =>
                value.Type is TypeConstraint.Integer { Width: var vw } && vw > 0 && (vw + 7) / 8 <= fieldBytes
                || value.Type is TypeConstraint.Enum
                || value is SemanticExpression.Constant { Value: bool or sbyte or byte or short or ushort or int or uint or long or ulong },
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer =>
                value.Type is TypeConstraint.ManagedReference or TypeConstraint.NativePointer
                || SemanticConstants.TryInt64(value, out var z) && z == 0,
            _ => false
        };
    }

    /// <summary>
    /// <c>stp s, s</c> 写在非 HFA 的起点：<c>ExportArea.WorldBounds</c> 是 24 字节的
    /// <c>Bounds</c>，低 8 字节是里面 <c>Vector3</c> 的 <c>.x</c> / <c>.y</c>。
    /// 外层对不上两个 float 时，钻进偏移 0 上那颗更大的值类型再拆。
    /// </summary>
    private static FoldedStore? TryDrillNestedFloatPair(
        SemanticExpression target,
        SemanticExpression value,
        SemanticExpression leftover,
        SemanticExpression destination,
        long offset,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (target is not SemanticExpression.Field { Type: TypeConstraint.ManagedValue { Type: { } outer } } field
            || value.Type is not TypeConstraint.Float { Width: <= 32 }
            || leftover.Type is not TypeConstraint.Float { Width: <= 32 }
            || lookup.UnboxedInstanceSize(outer, context) is not int outerSize
            || outerSize <= 8
            || lookup.FindInstanceField(outer, 0, context) is not
            {
                Type: TypeConstraint.ManagedValue { Type: { } innerType }
            } head
            || lookup.UnboxedInstanceSize(innerType, context) is not int innerSize
            || innerSize < 8
            || lookup.FindInstanceField(innerType, 0, context) is not { Type: TypeConstraint.Float } x
            || lookup.FindInstanceField(innerType, InstanceOffsetFields.Float32Stride, context)
                is not { Type: TypeConstraint.Float } y)
        {
            return null;
        }

        var headField = new SemanticExpression.Field(head.Key, field, false, head.Type, evidence);
        return new FoldedStore(
            [
                new SemanticStatement.Assign(
                    new SemanticExpression.Field(x.Key, headField, false, x.Type, evidence),
                    value,
                    evidence),
                new SemanticStatement.Assign(
                    new SemanticExpression.Field(y.Key, headField, false, y.Type, evidence),
                    leftover,
                    evidence)
            ],
            new CoveredStore(destination, offset, offset + InstanceOffsetFields.Float32Stride * 2));
    }

    /// <summary>
    /// <c>stp s0, s1, [statics|#off]</c> 写进三分量以上的 HFA。源码是
    /// <c>v.x = a; v.y = b</c>（第二路常是 <c>v.y + 0</c> 的 SIMD 占位）。
    /// 覆盖窗口只记 8 字节，后面的 <c>str s2</c> 仍是独立的 .z。
    /// </summary>
    private static FoldedStore? TrySplitHfaFloatPair(
        SemanticExpression target,
        SemanticExpression value,
        SemanticExpression leftover,
        SemanticExpression destination,
        long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (target.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
            || value.Type is not TypeConstraint.Float
            || leftover.Type is not TypeConstraint.Float
            || lookup is not IValueTypePartLookup parts)
        {
            return null;
        }

        // 目标已经是整颗 HFA 字段时，offset 是它在宿主里的起点，lane 从 0 起。
        // 目标是槽局部本身时，offset 才是槽内位移（Quaternion 高半在 +8）。
        var start = target is SemanticExpression.Local
            && offset >= InstanceOffsetFields.Float32Stride
            && offset % InstanceOffsetFields.Float32Stride == 0
            ? (int)(offset / InstanceOffsetFields.Float32Stride)
            : 0;
        if (parts.FindInstanceFieldByLayoutIndex(valueType, start, context)
                is not { Type: TypeConstraint.Float } x
            || parts.FindInstanceFieldByLayoutIndex(valueType, start + 1, context)
                is not { Type: TypeConstraint.Float } y
            || start == 0
                && parts.FindInstanceFieldByLayoutIndex(valueType, 2, context) is null)
        {
            return null;
        }

        var xField = new SemanticExpression.Field(x.Key, target, false, x.Type, evidence);
        var yField = new SemanticExpression.Field(y.Key, target, false, y.Type, evidence);
        var assigns = ImmutableArray.CreateBuilder<SemanticStatement>(2);
        assigns.Add(new SemanticStatement.Assign(xField, value, evidence));
        if (!IsNoOpFloatAssign(yField, leftover, definitions))
        {
            assigns.Add(new SemanticStatement.Assign(yField, leftover, evidence));
        }

        return new FoldedStore(
            assigns.ToImmutable(),
            new CoveredStore(destination, offset, offset + InstanceOffsetFields.Float32Stride * 2));
    }

    /// <summary>
    /// 3-float 槽上的 <c>stp</c> 写到第 4 个 float：源两路是同一颗 4-float HFA
    /// 的相邻 lane（<c>q.z</c> / <c>q.w</c>）时，按那颗类型写 .z/.w。
    /// Unity 2020–6000 的 Vector3/Quaternion/Color 都是这条 AAPCS64 形状。
    /// </summary>
    private static FoldedStore? TryOverflowHfaPair(
        SemanticExpression target,
        SemanticExpression value,
        SemanticExpression leftover,
        SemanticExpression destination,
        long offset,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        if (leftover is null
            || lookup is not IValueTypePartLookup parts
            || !TryHfaLane(value, parts, context, out var sourceType, out var firstLane)
            || !TryHfaLane(leftover, parts, context, out var leftoverType, out var secondLane)
            || !TypeKey.SameDefinition(sourceType, leftoverType)
            || secondLane != firstLane + 1
            || firstLane < 0
            || SlotLocal(target, destination) is not { } slot
            // 地址基是数组 / 对象引用或指针（`array + i * 16` 的元素地址）时它不是值类型槽，不能按源的 HFA 类型改写它。
            || slot.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef or TypeConstraint.NativePointer)
        {
            return null;
        }

        var destType = slot.Type is TypeConstraint.ManagedValue { Type: { } typed }
            ? typed
            : sourceType;

        // 槽是外层结构体，源那颗 HFA 是它的一个字段（SyncData.Rotation，`stp s1, s2, [x19, #0x10]`）：按位移解才带着中间那层，别按 lane 号把字段直接挂到外层上（曾写成 `t.y = …`）。
        if (!TypeKey.SameDefinition(destType, sourceType)
            && offset > 0
            && InstanceOffsetFields.Resolve(destType, offset, slot, lookup, context, evidence) is { Key.DeclaringType: var firstOwner } nestedFirst
            && TypeKey.SameDefinition(firstOwner, sourceType)
            && InstanceOffsetFields.Resolve(destType, offset + InstanceOffsetFields.Float32Stride, slot, lookup, context, evidence) is { } nestedSecond)
        {
            return new FoldedStore(
                [
                    new SemanticStatement.Assign(nestedFirst, value, evidence),
                    new SemanticStatement.Assign(nestedSecond, leftover, evidence)
                ],
                new CoveredStore(destination, offset, offset + InstanceOffsetFields.Float32Stride * 2));
        }

        var destCount = CountFloatLanes(destType, parts, context);
        var sourceCount = CountFloatLanes(sourceType, parts, context);
        if (sourceCount < 2 || firstLane + 1 >= sourceCount)
        {
            return null;
        }

        var writeType = destCount > firstLane + 1 ? destType : sourceType;
        if (CountFloatLanes(writeType, parts, context) <= firstLane + 1)
        {
            return null;
        }

        if (parts.FindInstanceFieldByLayoutIndex(writeType, firstLane, context)
                is not { Type: TypeConstraint.Float } first
            || parts.FindInstanceFieldByLayoutIndex(writeType, secondLane, context)
                is not { Type: TypeConstraint.Float } second)
        {
            return null;
        }

        var receiver = slot.Type is TypeConstraint.ManagedValue { Type: { } current }
            && TypeKey.SameDefinition(current, writeType)
            ? slot
            : slot with { Type = new TypeConstraint.ManagedValue(writeType, slot.Evidence) };
        return new FoldedStore(
            [
                new SemanticStatement.Assign(
                    new SemanticExpression.Field(first.Key, receiver, false, first.Type, evidence),
                    value,
                    evidence),
                new SemanticStatement.Assign(
                    new SemanticExpression.Field(second.Key, receiver, false, second.Type, evidence),
                    leftover,
                    evidence)
            ],
            new CoveredStore(destination, offset, offset + InstanceOffsetFields.Float32Stride * 2));
    }

    private static SemanticExpression.Local? SlotLocal(
        SemanticExpression target,
        SemanticExpression destination)
    {
        // 目标解到了别处（`items[i].x`：目的地局部是 `items + i * 12` 这枚整数地址）时，目的地只是指向那里的指针，
        // 不是值类型槽本身；按源的 HFA 类型改写它就成了 `(Vector3)地址.x = …`。槽写时目标就落在这颗局部上。
        if (destination is SemanticExpression.Local dest)
        {
            var root = target;
            while (root is SemanticExpression.Field { Receiver: { } receiver })
            {
                root = receiver;
            }

            return root is SemanticExpression.Local { Id: var rootId } && rootId == dest.Id ? dest : null;
        }

        return target switch
        {
            SemanticExpression.Local local => local,
            SemanticExpression.Field { Receiver: SemanticExpression.Local receiver } => receiver,
            _ => null
        };
    }

    private static bool TryHfaLane(
        SemanticExpression expression,
        IValueTypePartLookup parts,
        TypeKey context,
        out TypeKey owner,
        out int index)
    {
        owner = default;
        index = -1;
        switch (expression)
        {
            case SemanticExpression.Field { Receiver: { Type: TypeConstraint.ManagedValue { Type: { } type } } } field:
                for (var lane = 0; lane < 4; lane++)
                {
                    if (parts.FindInstanceFieldByLayoutIndex(type, lane, context)
                            is { } bound
                        && CompilerGeneratedNames.Same(bound.Key.Name, field.Key.Name))
                    {
                        owner = type;
                        index = lane;
                        return true;
                    }
                }

                return false;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments: [var receiver, var lane, ..]
            } when receiver.Type is TypeConstraint.ManagedValue { Type: { } partOwner }
                && SemanticConstants.TryInt64(lane, out var part)
                && part is >= 0 and <= 3:
                owner = partOwner;
                index = (int)part;
                return true;
            default:
                return false;
        }
    }

    private static int CountFloatLanes(
        TypeKey owner,
        IValueTypePartLookup parts,
        TypeKey context)
    {
        var count = 0;
        while (count < 4
            && parts.FindInstanceFieldByLayoutIndex(owner, count, context)
                is { Type: TypeConstraint.Float })
        {
            count++;
        }

        return count;
    }

    /// <summary>
    /// 这一路自己只是一枚标量 float，落点却是一颗值类型：它是落点开头的那个叶子，不是整颗值。
    /// 「首寄存器即整值」的约定下代表整颗值的那枚记号定成值类型本身（或还说不出类型），不会定成标量。
    /// 整数 / 枚举 / double 的标量同理，但逐路落到叶子的那几条规则现在只管 float（<see cref="TrySplitHfaFloatPair"/> 一族），先不动。
    /// </summary>
    private static bool IsFloatScalarIntoValue(SemanticExpression value, SemanticExpression target) =>
        value.Type is TypeConstraint.Float { Width: <= 32 }
        && target.Type is TypeConstraint.ManagedValue;

    /// <summary>
    /// SIMD 第二路经常是 <c>v.y + 0</c>：源码只改 .x / .z，y 被一起打进 stp。
    /// </summary>
    private static bool IsNoOpFloatAssign(
        SemanticExpression target,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        value = SemanticDefinitions.Deref(value, definitions);
        if (SameAssignable(target, value))
        {
            return true;
        }

        return value is SemanticExpression.Binary binary
            && binary.Operator is "+" or "+f" or "add" or "fadd"
            && (IsNumericZero(binary.Right) && SameAssignable(target, binary.Left)
                || IsNumericZero(binary.Left) && SameAssignable(target, binary.Right));
    }

    private static bool SameAssignable(SemanticExpression left, SemanticExpression right)
    {
        if (SameStoreValue(left, right) || Equals(left, right))
        {
            return true;
        }

        return left is SemanticExpression.Field first
            && right is SemanticExpression.Field second
            && first.Key.Name == second.Key.Name
            && first.IsStatic == second.IsStatic
            && TypeKey.SameDefinition(first.Key.DeclaringType, second.Key.DeclaringType)
            && (first.Receiver is null && second.Receiver is null
                || first.Receiver is { } leftReceiver
                    && second.Receiver is { } rightReceiver
                    && SameAssignable(leftReceiver, rightReceiver));
    }

    private static bool IsNumericZero(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value }
        && value switch
        {
            0 or 0L or 0UL or 0f or 0d or 0u => true,
            float real => real == 0,
            double real => real == 0,
            _ => false
        };

    private static void NoteAssigned(
        List<SemanticExpression.Field> assigned,
        ImmutableArray<SemanticStatement> statements)
    {
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { Type: TypeConstraint.ManagedValue } field
                })
            {
                assigned.Add(field);
            }
        }
    }

    /// <summary>值类型局部、值类型数组元素，或它们上面一路值类型字段。</summary>
    private static bool IsValuePath(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local => true,
            SemanticExpression.ArrayElement { Type: TypeConstraint.ManagedValue } => true,
            SemanticExpression.Field { IsStatic: false, Type: TypeConstraint.ManagedValue, Receiver: { } receiver } => IsValuePath(receiver),
            _ => false
        };

    /// <summary>
    /// 标量元素（数值、bool、char、引用、指针）的字节数；值类型元素（有字段可落）为 null。值类型元素常被定成引用形（<c>ref Vector3</c>），按 metadata 认回值类型。
    /// </summary>
    private static int? ScalarElementBytes(TypeConstraint element, IInstanceFieldLookup lookup, TypeKey context) =>
        ArrayAddressing.RefineValueElement(element, lookup, context) switch
        {
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: var bits } => bits / 8,
            TypeConstraint.Float { Width: var bits } => bits / 8,
            TypeConstraint.Enum { Underlying.Width: var bits } => bits / 8,
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            _ => null
        };

    private static bool WritesPastField(SemanticExpression target, int written, IInstanceFieldLookup lookup, TypeKey context)
    {
        // 数组元素、对象字段上的这种写后面还有按相邻 lane 补全的趟；值类型局部（帧槽）没有。
        if (written <= 0
            || target is not SemanticExpression.Field { Receiver: { } receiver, Key: var key, Type: var type }
            || !IsValuePath(receiver))
        {
            return false;
        }

        TypeKey? holder = receiver.Type is TypeConstraint.ManagedValue { Type: var value } ? value : null;
        int? measured = type switch
        {
            TypeConstraint.Float { Width: var bits } => bits / 8,
            TypeConstraint.Integer { Width: 1 } => 1,
            TypeConstraint.Integer { Width: var bits } => bits / 8,
            TypeConstraint.ManagedValue { Type: var nested } => lookup.UnboxedInstanceSize(nested, context),
            _ => null
        };
        if (holder is not { } owner || measured is not { } width || width >= written)
        {
            return false;
        }

        var start = -1L;
        for (var offset = 0L; offset < 4096 && start < 0; offset++)
        {
            if (lookup.FindInstanceField(owner, offset, context) is { } found && found.Key.Name == key.Name)
            {
                start = offset;
            }
        }

        if (start < 0)
        {
            return false;
        }

        // 一次写满整颗（8 字节的 float? 一次 `str x`）是整颗的寄存器映像，不是切字段：归整颗赋值那条路。
        var size = lookup.UnboxedInstanceSize(owner, context);
        if (!(start == 0 && size <= written))
        {
            for (var offset = start + width; offset < start + written; offset++)
            {
                if (lookup.FindInstanceField(owner, offset, context) is not null)
                {
                    return true;
                }
            }
        }

        // 写出了这颗值类型的尾巴：多出来的字节落在外层紧跟着它的字段（`str d4, [x19, #8]` 从 center.z 写到 extents.x）
        // 或值类型数组的下一个元素（`str q0` 从 array[7].z 写到 array[8]）上，绝不能坍缩成单字段写而静默丢弃尾部字节。
        return size is { } inner
            && start + written > inner
            && (receiver is SemanticExpression.ArrayElement || WritesPastField(receiver, (int)(start + written), lookup, context));
    }

    /// <summary>
    /// 落点之后那几个字节是不是这次写的内容。值类型的值只到它自己的体积为止（<c>str q0</c> 写一颗 12 字节的 Vector3，第 4 条 lane 不是它的，
    /// 编译器只在那几个字节没人要时才这么写）；别的寄存器值指令写了多少就是多少——定的型比指令窄（<c>str d0</c> 的值定成 f32）时
    /// 多出来的是零或下一条 lane，照样写了出去。
    /// </summary>
    private static bool CarriesPast(SemanticExpression value, SemanticExpression target, int written, IInstanceFieldLookup lookup, TypeKey context)
    {
        var landed = target.Type is TypeConstraint.ManagedValue { Type: var field } ? lookup.UnboxedInstanceSize(field, context) : SlotByteSize(target.Type, lookup);
        var carried = value.Type is TypeConstraint.ManagedValue { Type: var whole } ? Math.Min(lookup.UnboxedInstanceSize(whole, context) ?? written, written) : written;
        return landed is { } bytes && carried > bytes;
    }

    private static bool InvalidatesCoveredStores(
        SemanticStatement statement,
        IReadOnlyList<CoveredStore> covered,
        IReadOnlyList<SemanticExpression.Field> assignedValues)
    {
        if (covered.Count == 0 && assignedValues.Count == 0)
        {
            return false;
        }

        if (statement is SemanticStatement.MemoryFence or SemanticStatement.Throw)
        {
            return true;
        }

        var assignedTarget = statement is SemanticStatement.Assign assign ? assign.Target : null;
        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            if (expr is SemanticExpression.Call call && !KnownPureCalls.IsPure(call))
            {
                return true;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: ['c', 'a', 'l', 'l', '.', ..],
                    Operation: not (RuntimeOperation.Box or RuntimeOperation.WriteBarrier)
                })
            {
                return true;
            }

            if (expr is SemanticExpression.NewObject { Type: TypeConstraint.ManagedReference })
            {
                return true;
            }

            // 读取或修改已覆盖目标接收者的任何字段/访存，意味着前一次整结构赋值已结束，后续写入是独立语句。
            if (!ReferenceEquals(expr, assignedTarget))
            {
                if (expr is SemanticExpression.Field { Receiver: { } readRecv }
                    && (covered.Any(range => SameReceiver(readRecv, range.Destination))
                        || assignedValues.Any(field => SameReceiver(readRecv, field.Receiver))))
                {
                    return true;
                }

                if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: >= 1 } load
                    && (covered.Any(range => SameReceiver(load.Arguments[0], range.Destination))
                        || assignedValues.Any(field => SameReceiver(load.Arguments[0], field.Receiver))))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool IsCoveredPlaceholder(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyList<CoveredStore> covered,
        IReadOnlyList<SemanticExpression.Field> assignedValues,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        HashSet<int> boxedLocals,
        TypeKey context)
    {
        if (!TryParseStore(store, out var value, out var leftover, out var destination, out var offset))
        {
            return false;
        }

        // 整段 HFA 已经覆盖的范围内，后两个 float 的 str 不论是不是占位、
        // 也不论能不能对上 Color.b 这种嵌套字段，都是同一件事。
        // 但覆盖窗口不能吞掉下一个独立字段：宽 compound 按 16 字节算时，
        // 12 字节的 Vector3 后面紧贴的下一个值会被误伤。
        // 跨到下一个字段的 stp 例外：leftover 是邻接的另一个值，不是这颗 HFA 的尾巴。
        // 窄值写进宽值类型字段之后、字段尾巴上的清零（`deltaOffset = input` 之后的 `str wzr, [statics, #24]`）。
        // 零尾得真的比区间长：游标上的位移是负数（`stur wzr, [p, #-0x24]`），以前没登记零尾的区间默认 0，
        // [-44, -36) 后面的 -36 也「落在零尾里」，紧跟着的那条 `.z = 0` 就被当成上一笔的尾巴吞了。
        if (leftover is null
            && IsPlaceholder(value, definitions)
            && covered.Any(range =>
                range.ZeroTailEnd > range.End
                && offset >= range.End
                && offset < range.ZeroTailEnd
                && SameReceiver(destination, range.Destination)))
        {
            return true;
        }

        // 盖住它的是一个标量字段时不是谁的尾巴：`ldur q [x, #4]` + `ldr w [x, #20]` 搬结构体，那一块切在引用字段（清零写过的 [16, 24)）中间，
        // 吞掉就丢了这个引用的高半。零写吞了不丢东西（`strb wzr` + `stur wzr` 清 bool 连后面的填充）。
        if (covered.Any(range =>
            offset > range.Start
            && offset < range.End
            && SameReceiver(destination, range.Destination)
            && (IsPlaceholder(value, definitions)
                || offset < (range.WrittenEnd ?? long.MaxValue)
                    && SemanticDefinitions.Deref(value, definitions) is not SemanticExpression.Constant
                    && !(OwnerType(destination, definitions, context, lookup) is { } coveredOwner
                        && lookup.FindInstanceField(coveredOwner, range.Start, context) is { Type: not TypeConstraint.ManagedValue }))))
        {
            if ((IsLeftoverNoise(leftover, definitions)
                    || IsComponentOf(leftover, value, definitions))
                && !StartsInstanceField(
                    destination,
                    offset,
                    boxedLocals,
                    definitions,
                    lookup,
                    context))
            {
                return true;
            }
        }

        if (!IsPlaceholder(value, definitions)
            || leftover is not null && !IsLeftoverNoise(leftover, definitions))
        {
            return false;
        }

        if (OwnerType(destination, definitions, context, lookup) is { } owner
            && lookup.FindInstanceField(owner, offset, context) is not null)
        {
            return false;
        }

        // 整段 HFA 已经收成 `this._field = v` 之后，AAPCS64 还会再 str 后两个
        // float。偏移对不上独立字段，但是相对那个值类型字段 +4/+8/+12。
        if (OwnerType(destination, definitions, context, lookup) is not { } host)
        {
            return false;
        }

        foreach (var stride in new long[] { 4, 8, 12 })
        {
            if (offset < stride)
            {
                continue;
            }

            if (lookup.FindInstanceField(host, offset - stride, context)
                is not { Type: TypeConstraint.ManagedValue } start)
            {
                continue;
            }

            if (assignedValues.Any(field =>
                    SameInstanceField(field.Key, start.Key)
                    && SameReceiver(
                        PreferNamedReceiver(destination, definitions) ?? destination,
                        PreferNamedReceiver(field.Receiver, definitions) ?? field.Receiver)))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// Drop a literal zero store whose complete byte range is padding in an
    /// unboxed value type.  A missing field match alone is not enough: a store
    /// can land in the middle of a field, and an unknown access width must never
    /// be guessed.  CompleteUnboxedInstanceFields is the single metadata gate
    /// that proves that every declared field (including explicit aliases) was
    /// recovered before we classify a gap as padding.
    /// </summary>
    private static bool IsPaddingRoundTripLoad(
        SemanticExpression value,
        SemanticExpression destination,
        long offset,
        int width,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression.Local>? blockLocalCopies = null)
    {
        var source = SemanticDefinitions.Deref(value, definitions);
        while (source is SemanticExpression.Unary { Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert" } unary)
        {
            source = SemanticDefinitions.Deref(unary.Operand, definitions);
        }

        if (source is not SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var loadBase, .. var rest] } load
            || rest.Length > 1
            || load.AccessWidth > 0 && load.AccessWidth != width)
        {
            return false;
        }

        var loadOffset = 0L;
        if (rest.Length == 1 && !SemanticConstants.TryInt64(SemanticDefinitions.Deref(rest[0], definitions), out loadOffset))
        {
            return false;
        }

        if (loadOffset != offset)
        {
            return false;
        }

        var peeledLoad = PeelLocalCopies(loadBase, definitions, blockLocalCopies);
        var peeledStore = PeelLocalCopies(destination, definitions, blockLocalCopies);
        if (SemanticDefinitions.StructurallyEqual(peeledLoad, peeledStore))
        {
            return true;
        }

        var loadOwner = SemanticDefinitions.Deref(loadBase, definitions);
        var storeOwner = SemanticDefinitions.Deref(destination, definitions);
        return SemanticDefinitions.StructurallyEqual(loadOwner, storeOwner)
            || SemanticDefinitions.StructurallyEqual(loadBase, destination);
    }

    private static SemanticExpression PeelLocalCopies(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, SemanticExpression.Local>? blockLocalCopies = null)
    {
        var seen = new HashSet<int>();
        while (expression is SemanticExpression.Local local && seen.Add(local.Id))
        {
            if (blockLocalCopies is not null && blockLocalCopies.TryGetValue(local.Id, out var copied))
            {
                expression = copied;
                continue;
            }

            if (definitions.TryGetValue(local.Id, out var rhs) && rhs is SemanticExpression.Local)
            {
                expression = rhs;
                continue;
            }

            break;
        }

        return expression;
    }

    private static bool IsZeroPaddingStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (store.Name != "store.unknown"
            || store.AccessWidth <= 0
            || !TryParseStore(store, out var value, out var leftover, out var destination, out var offset)
            || leftover is not null
            || offset < 0)
        {
            return false;
        }

        // 零填充写，或 clang 改写结构体窄字段时为了保留相邻未声明填充字节做的原样回写
        // (`t = load.unknown(s, off); store.unknown(t, s, off)`，[off, off + width) 完全落在对齐填充区间内)。
        var isZero = IsKnownNumericZero(value, definitions);
        if (!isZero && !IsPaddingRoundTripLoad(value, destination, offset, store.AccessWidth, definitions))
        {
            return false;
        }

        var width = store.AccessWidth;
        if (offset > int.MaxValue || width > int.MaxValue - offset)
        {
            return false;
        }

        // Mirror the address peeling used by TryResolveStoreTarget. A writeback
        // or ptr.add can bake an additional displacement into the destination;
        // testing the raw offset against the owner's fields would otherwise
        // classify a real field byte as padding.
        var ownerExpression = destination;
        var effectiveOffset = offset;
        if (WritebackFolding.TryPeelFieldAddress(
                destination,
                definitions,
                out var peeledOwner,
                out var peeledOffset))
        {
            ownerExpression = peeledOwner;
            try
            {
                effectiveOffset = checked(effectiveOffset + peeledOffset);
            }
            catch (OverflowException)
            {
                return false;
            }
        }
        else if (TryAddress(
                     SemanticDefinitions.Deref(destination, definitions),
                     out var addressedOwner,
                     out var addressedOffset))
        {
            ownerExpression = addressedOwner;
            try
            {
                effectiveOffset = checked(effectiveOffset + addressedOffset);
            }
            catch (OverflowException)
            {
                return false;
            }
        }

        var owner = OwnerType(ownerExpression, definitions, context, lookup);
        // 值类型数组的元素（`arr + 32 + i·元素宽 + 位移`，常经强度削减的元素游标 `p = arr + i·宽` 写）：元素也是一颗未装箱的值，
        // 位移换算到元素里再比。就地往元素里构造结构体时填充字节同样被清零（spine MeshGenerator 往 SubmeshInstruction[] 里添一项，
        // `strh wzr, [x8, #57]; strb wzr, [x8, #59]` 清 bool 后面的三个填充字节）；这几句留着，游标局部和它的指针算式也跟着留在输出里。
        if (ArrayAddressing.TrySlot(destination, offset, definitions, lookup, context, out _, out _, out var withinElement, out var element)
            && element is TypeConstraint.ManagedValue { Type: var elementKey })
        {
            owner = elementKey;
            effectiveOffset = withinElement;
        }

        if (owner is null)
        {
            return false;
        }

        var totalSize = lookup.UnboxedInstanceSize(owner.Value, context);
        if (totalSize is not int total
            || total <= 0
            || effectiveOffset < 0
            || effectiveOffset > total
            || effectiveOffset + width > total)
        {
            return false;
        }

        var fields = lookup.CompleteUnboxedInstanceFields(owner.Value, context);
        if (fields is null)
        {
            return false;
        }

        // Treat each field as an occupied byte interval. If any field width is
        // unknown or outside the enclosing value, metadata is not complete for
        // this decision and the original store must survive.
        var end = checked((int)effectiveOffset + width);
        foreach (var (fieldOffset, field) in fields)
        {
            var fieldWidth = PaddingFieldBytes(field.Type, lookup, context);
            if (fieldOffset < 0
                || fieldWidth is not > 0
                || fieldOffset > total - fieldWidth)
            {
                return false;
            }

            var fieldEnd = fieldOffset + fieldWidth;
            if (effectiveOffset < fieldEnd && fieldOffset < end)
            {
                return false;
            }
        }

        return true;
    }

    private static int? PaddingFieldBytes(
        TypeConstraint type,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        type switch
        {
            // Do not use SlotByteSize's conservative 16-byte fallback for an
            // unknown nested value. A padding decision must have an actual
            // metadata size for every aggregate field.
            TypeConstraint.ManagedValue { Type: { } key } =>
                lookup.UnboxedInstanceSize(key, context),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            TypeConstraint.Float { Width: var width } when width > 0 =>
                Math.Max(1, (width + 7) / 8),
            TypeConstraint.Integer { Width: var width } when width > 0 =>
                Math.Max(1, (width + 7) / 8),
            TypeConstraint.Enum { Underlying.Width: var width } when width > 0 =>
                Math.Max(1, (width + 7) / 8),
            TypeConstraint.Enum => 4,
            _ => null
        };

    private static bool IsKnownNumericZero(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var value = SemanticDefinitions.Deref(expression, definitions);
        return value is SemanticExpression.Constant { Value: var raw }
            && IsNumericZero(raw);
    }

    private static FoldedStore? TryFoldIndexedVectorStore(
        SemanticStatement statement,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors)
    {
        if (statement is not SemanticStatement.StoreIntrinsic store
            || store.Name is not ("store.unknown" or "store.compound")
            || store.Arguments.Length < 3
            || TryConstant(store.Arguments[^1], out _))
        {
            return null;
        }

        var value = store.Arguments[0];
        var destination = store.Name == "store.compound" && store.Arguments.Length >= 4
            ? store.Arguments[2]
            : store.Arguments[1];
        var indexExpression = store.Arguments[^1];
        if (!IsPlaceholder(value, definitions)
            && ArrayAddressing.LastDimensionElement(destination, indexExpression, definitions, lookup, context, store.Evidence) is { } lastDimension)
        {
            return new FoldedStore(
                [new SemanticStatement.Assign(lastDimension, value, store.Evidence)],
                new CoveredStore(destination, 0, CoverEnd(lastDimension.Type, 0, lookup, context)));
        }

        if (IsPlaceholder(value, definitions)
            || !ArrayAddressing.TryIndexedVector(
                destination,
                indexExpression,
                definitions,
                lookup,
                context,
                out var array,
                out var index,
                out var elementType,
                cursors)
            || !ScalarElementWidthAgrees(elementType, store.AccessWidth)
            || (array.Type is TypeConstraint.NativePointer && !PointerScalarCategoryAgrees(elementType, value.Type)))
        {
            return null;
        }

        var slot = new SemanticExpression.ArrayElement(
            array,
            index,
            elementType,
            store.Evidence);
        return new FoldedStore(
            [new SemanticStatement.Assign(slot, value, store.Evidence)],
            new CoveredStore(destination, 0, CoverEnd(elementType, 0, lookup, context)));
    }

    /// <summary>
    /// 非 HFA 的 16 字节参数在 AAPCS64 里占两个 GPR。<c>stur x1</c> 已经收成
    /// <c>field = value</c> 之后，<c>stur x2, [obj, #field+8]</c> 会剩下一条
    /// 没有值的 <c>store.unknown(obj, off)</c>。偏移落在刚赋过的值类型内部，就是同一颗赋值的尾巴。
    /// </summary>
    private static bool IsTailOfAssignedStruct(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyList<SemanticExpression.Field> assignedValues,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (store.Name != "store.unknown"
            || store.Arguments.Length != 2
            || !TryConstant(store.Arguments[1], out var offset)
            || offset is <= 0 or > 4096
            || OwnerType(store.Arguments[0], definitions, context, lookup) is not { } owner)
        {
            return false;
        }

        for (var delta = 1; delta < 32; delta++)
        {
            if (lookup.FindInstanceField(owner, offset - delta, context) is not
                {
                    Type: TypeConstraint.ManagedValue { Type: { } fieldType },
                    Key: var key
                } 
                || lookup.UnboxedInstanceSize(fieldType, context) is not int size
                || delta >= size)
            {
                continue;
            }

            if (assignedValues.Any(field =>
                    SameInstanceField(field.Key, key)
                    && SameReceiver(field.Receiver, store.Arguments[0])))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 写屏障目的址被剥开之后，内部游标上的 <c>load.unknown</c> 会当成值再
    /// <c>store.unknown</c> 回去。偏移对不上任何字段——那是元素末尾的 ABI
    /// 残渣，源码已经按字段写回了。
    /// </summary>
    private static bool IsInteriorResidueStore(
        SemanticStatement.StoreIntrinsic store,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors)
    {
        if (!TryParseStore(store, out var value, out var leftover, out var destination, out var offset)
            || leftover is not null && !IsLeftoverNoise(leftover, definitions))
        {
            return false;
        }

        if (!ArrayAddressing.TrySlot(
                destination,
                offset,
                definitions,
                lookup,
                context,
                out var array,
                out _,
                out var fieldOffset,
                out var elementType,
                cursors)
            || fieldOffset == 0
            || ArrayAddressing.ElementKey(elementType) is not { } elementKey
            || lookup.FindInstanceField(elementKey, fieldOffset, context) is not null)
        {
            return false;
        }

        if (!IsInteriorPointerLoad(value, definitions, lookup, context, cursors, out var sourceArray)
            || !SameReceiverLoose(array, sourceArray, definitions))
        {
            return false;
        }

        return HasElementFieldWrite(method, array, definitions);
    }

    private static bool IsInteriorPointerLoad(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticExpression array)
    {
        array = value;
        var current = SemanticDefinitions.Deref(value, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        var extra = 0L;
        if (load.Arguments.Length >= 2
            && SemanticConstants.TryInt64(load.Arguments[1], out var offset))
        {
            extra = offset;
        }

        return ArrayAddressing.TrySlot(
                SemanticDefinitions.Deref(load.Arguments[0], definitions),
                extra,
                definitions,
                lookup,
                context,
                out array,
                out _,
                out var fieldOffset,
                out _,
                cursors)
            && fieldOffset != 0;
    }

    private static bool HasElementFieldWrite(
        SemanticMethod method,
        SemanticExpression array,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var dest = SemanticDefinitions.Deref(array, definitions);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { Receiver: { } receiver }
                })
            {
                continue;
            }

            var current = receiver;
            for (var depth = 0; depth < 4; depth++)
            {
                if (current is SemanticExpression.ArrayElement element
                    && SameReceiverLoose(element.Array, dest, definitions))
                {
                    return true;
                }

                if (current is not SemanticExpression.Field { Receiver: { } nested })
                {
                    break;
                }

                current = nested;
            }
        }

        return false;
    }

    /// <summary>
    /// <c>store.unknown(v, arr, cursor)</c>：第三实参是字节游标而不是常量位移。
    /// 合成 <c>arr + cursor</c> 再按元素区起点收成 <c>arr[i] = v</c>。
    /// </summary>
    private static FoldedStore? TryFoldByteCursorStore(
        SemanticStatement statement,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        HashSet<int> boxedLocals)
    {
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments.Length: 3
            } store
            || SemanticConstants.TryInt64(store.Arguments[2], out _)
            || !ArrayAddressing.IsCollectedCursor(store.Arguments[2], cursors)
            || !ArrayAddressing.IsArrayTyped(store.Arguments[1], definitions))
        {
            return null;
        }

        var value = store.Arguments[0];
        var destination = ArrayAddressing.AddOffset(store.Arguments[1], store.Arguments[2]);
        if (!TryResolveStoreTarget(
                destination,
                0,
                value,
                leftover: null,
                definitions,
                lookup,
                context,
                store.Evidence,
                out var target,
                cursors,
                boxedLocals,
                writtenBytes: store.AccessWidth)
            || IsPlaceholder(value, definitions) && !IsScalarZeroAssignment(target))
        {
            return null;
        }

        return new FoldedStore(
            [new SemanticStatement.Assign(target, value, store.Evidence)],
            new CoveredStore(
                destination,
                0,
                CoverEnd(target.Type, 0, lookup, context)));
    }

    /// <summary>
    /// AAPCS64 把 16 字节 HFA（Color / Vector4 / Quaternion）写成两次
    /// <c>stp s0,s1</c>。源码是 <c>arr[i] = new T(a,b,c,d)</c>。位移可以是
    /// 游标后自增留下的负数（<c>[p, #-16]</c> / <c>[p, #-8]</c>），只要窗口
    /// 正好盖住一个元素。
    /// </summary>
    private static UnknownStoreFoldingResult PairHfaArrayStores(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors)
    {
        var context = method.Method.DeclaringType;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (index + 1 < block.Statements.Length
                    && (TryPairHfaArrayStores(
                            block.Statements[index],
                            block.Statements[index + 1],
                            definitions,
                            lookup,
                            context,
                            cursors,
                            out var assigned)
                        || TryPairVector3ArrayStores(
                            block.Statements[index],
                            block.Statements[index + 1],
                            definitions,
                            lookup,
                            context,
                            cursors,
                            out assigned)))
                {
                    statements.Add(assigned);
                    index++;
                    folded++;
                    changed = true;
                    continue;
                }

                statements.Add(block.Statements[index]);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_STORE") == "1")
        {
            var remaining = 0;
            foreach (var block in method.Blocks)
            {
                var statements = rewritten.TryGetValue(block.Id, out var changed)
                    ? changed.Statements
                    : block.Statements;
                foreach (var statement in statements)
                {
                    if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" })
                    {
                        remaining++;
                    }
                }
            }

            Console.Error.WriteLine($"[store:exit] {method.Method} 剩余={remaining} 折掉={folded}");
        }

        return rewritten.Count == 0
            ? new UnknownStoreFoldingResult(method, 0)
            : new UnknownStoreFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    /// <summary>
    /// clang 把相邻几个字段的清零并成跨字段、不按字段边界对齐的几次宽写：<c>stur xzr, [x19, #0x34]; stur xzr, [x19, #0x3c];
    /// stur xzr, [x19, #0x44]</c> 一起清掉 int position、引用 target / Collider、int region。单看每一次都盖到半个字段，按字段解不出；
    /// 同一对象上的一串清零按字节区间求并，整段盖住的字段各写成 0 / null / default，只盖到填充的字节不用写；有字段只被盖住一部分，
    /// 或这一段里查不到字段，就整串不动。一串之间只能夹着既不读这个对象、也不调用的语句（对象别的字段的写、寄存器运算）。
    /// 字段布局来自 metadata，与 Unity / metadata 版本无关。
    ///
    /// 每次清零先换算到根对象上的区间再比：clang 实现一段 memset 常用重叠的两次写（<c>str q1, [x0, #0x4c0]; add x9, x0, #0x4b8; stur xzr, [x9, #0x16]</c>
    /// 清 [0x4c0, 0x4d6)，第二次的头两个字节又盖一遍前一个 float 的高半），前一次已按字段解开（<c>this.f = 0</c>，基址 this），后一次的基址是内部指针局部。
    /// 以前按基址局部结构相等串，这两次串不到一起，后一次单看盖到半个 float，留成 <c>store.unknown</c>（AnyRPG InputManager.HandleLevelLoad）。
    /// </summary>
    private static (SemanticMethod Method, int Folded) CoalesceZeroRuns(SemanticMethod method, IInstanceFieldLookup lookup)
    {
        var context = method.Method.DeclaringType;
        var definitions = SemanticDefinitions.Collect(method);
        (SemanticExpression Base, long Start, long End) Rooted((SemanticExpression Base, long Start, long End) span) =>
            TryAddress(SemanticDefinitions.Deref(span.Base, definitions), out var root, out var baked)
                ? (root, span.Start + baked, span.End + baked)
                : span;
        // 指向这个对象（本身，或定义是它加一个位移的内部指针局部）。
        bool Aliases(SemanticExpression candidate, SemanticExpression root) =>
            SemanticDefinitions.StructurallyEqual(candidate, root)
            || TryAddress(SemanticDefinitions.Deref(candidate, definitions), out var inner, out _) && SemanticDefinitions.StructurallyEqual(inner, root);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements;
            var replacements = new Dictionary<int, ImmutableArray<SemanticStatement>>();
            for (var index = 0; index < statements.Length; index++)
            {
                if (replacements.ContainsKey(index)
                    || (ZeroStoreSpan(statements[index]) ?? ZeroFieldSpan(statements[index], lookup, context)) is not { } unrooted)
                {
                    continue;
                }

                var first = Rooted(unrooted);

                var run = new List<(int Index, long Start, long End)> { (index, first.Start, first.End) };
                var raw = ZeroStoreSpan(statements[index]) is not null;
                var between = new List<int>();
                var residues = new Dictionary<int, SemanticStatement>();
                for (var next = index + 1; next < statements.Length; next++)
                {
                    if (ZeroStoreSpan(statements[next]) is { } stored
                        && Rooted(stored) is var more
                        && SemanticDefinitions.StructurallyEqual(more.Base, first.Base))
                    {
                        run.Add((next, more.Start, more.End));
                        raw = true;
                        continue;
                    }

                    // 成对写的一条 lane 也是这串清零（`stp q1, q0, [x, #0x20]`，q1 是 0）：另一条留成一次单写。
                    if (ZeroLaneOfPair(statements[next]) is var (pairBase, pairStart, pairEnd, residue)
                        && Rooted((pairBase, pairStart, pairEnd)) is var (laneBase, laneStart, laneEnd)
                        && SemanticDefinitions.StructurallyEqual(laneBase, first.Base))
                    {
                        run.Add((next, laneStart, laneEnd));
                        residues[next] = residue;
                        raw = true;
                        continue;
                    }

                    // 已经按字段解开的那几次清零（宽写的整字段部分在降层就拆成了 `x.f = 0`）也是这串的一部分：
                    // `str xzr, [x, #0x58]` 清 f(0x58)、g(0x5c)，`stur xzr, [x, #0x5e]` 再盖 g 的高半与后面几个字段。
                    if (ZeroFieldSpan(statements[next], lookup, context) is { } zeroed
                        && Rooted(zeroed) is var field
                        && SemanticDefinitions.StructurallyEqual(field.Base, first.Base))
                    {
                        run.Add((next, field.Start, field.End));
                        continue;
                    }

                    // 同一对象上写别处的单写（`str x8, [x0, #0x40]` 或 2 参位移 0 的 `str v1, [x0]` 排在几次清零中间）：
                    // 只要不和已有的清零重叠，清零提到它前面先后没有差别。
                    if (statements[next] is SemanticStatement.StoreIntrinsic { Name: "store.unknown", AccessWidth: > 0 and var storeWidth, Arguments: [SemanticExpression.Local or SemanticExpression.Constant, var storeBase, .. var storeRest] }
                        && (storeRest.Length == 0 || storeRest.Length == 1 && SemanticConstants.TryInt64(storeRest[0], out _))
                        && (storeRest.Length == 0 ? 0L : SemanticConstants.TryInt64(storeRest[0], out var sAt) ? sAt : 0L) is var storedAt
                        && Rooted((storeBase, storedAt, storedAt + storeWidth)) is var (single, singleStart, singleEnd)
                        && SemanticDefinitions.StructurallyEqual(single, first.Base)
                        && !run.Any(item => item.Start < singleEnd && singleStart < item.End))
                    {
                        continue;
                    }

                    if (!LeavesObjectUnread(statements[next], first.Base, candidate => Aliases(candidate, first.Base)))
                    {
                        break;
                    }

                    between.Add(next);
                }

                // 区间都已按根对象算（基址自己带着位移，clang 为连续清零一串字段先算出 `x8 = this + 488`）：
                // 以前按基址局部的类型从偏移 0 算（它沿用了 this 的类型），清零落到了对象开头那几个字段上（`x8.m_CachedPtr = 0`，静默错码）。
                // 根可以是对象，也可以是一颗值类型的值（结构体局部、按地址传进来的大结构体形参、ref 结构体）：值类型的位移从值的起点算，
                // 与往内层结构体里走时同一口径。以前只认对象，结构体局部上跨字段的清零（Cinemachine CameraState.Default 末尾三次
                // `stur q0, [x19, #0xb4…]` 清四个 CustomBlendable）一直留成 store.compound。
                var receiver = first.Base;
                if (!raw
                    || receiver.Type switch
                    {
                        TypeConstraint.ManagedReference { Type: { } reference } => reference,
                        TypeConstraint.ManagedValue { Type: var value } when lookup.IsValueType(value) == true => value,
                        TypeConstraint.ManagedByRef { Type: { } referenced } when lookup.IsValueType(referenced) == true => referenced,
                        _ => (TypeKey?)null
                    } is not { } owner)
                {
                    continue;
                }

                // 一串清零正好盖满一整颗值类型的存储（值类型局部 / 形参 / 字段 / 元素，或值类型方法的 this）：源码是整颗 `x = default`，
                // 不是逐字段清（Newtonsoft ConvertUtils.DecimalTryParse 的 `stp xzr, xzr, [x19]` 清 out decimal value，逐字段写出来是 decimal 的私有字段，
                // CS1061；联合布局里逐字段也清不全）。整颗写不看字段表，先于逐字段判。
                var whole = WholeValueZeroed(owner, receiver, run, lookup, context);
                var fields = whole is null ? CoveredByZeroRun(owner, receiver, run, lookup, context, statements[index].Evidence) : null;
                if (whole is null && fields is not { Count: > 0 }
                    // 串中间别的语句写了将被并到最前面的字段：挪过去会改写这个字段的先后（整颗写时是这颗值里的任何字段）。
                    || between.Any(at => statements[at] is SemanticStatement.Assign { Target: SemanticExpression.Field target }
                        && (whole is not null
                            ? WritesInto(target, receiver)
                            : fields!.Any(covered =>
                                SemanticDefinitions.StructurallyEqual(target, covered)
                                || WritesInto(target, covered)
                                || WritesInto(covered, target)))))
                {
                    continue;
                }

                var evidence = statements[index].Evidence;
                replacements[run[0].Index] = whole is not null
                    ? [new SemanticStatement.Assign(receiver, new SemanticExpression.RuntimeIntrinsic("Default", [], new TypeConstraint.ManagedValue(whole.Value, evidence), evidence), evidence)]
                    : [.. fields!.Select(field => (SemanticStatement)new SemanticStatement.Assign(
                        field,
                        ZeroValue(field.Type, lookup, context, evidence),
                        evidence))];
                foreach (var (other, _, _) in run.Skip(1))
                {
                    replacements[other] = residues.TryGetValue(other, out var residue) ? [residue] : [];
                }

                folded++;
            }

            if (replacements.Count == 0)
            {
                continue;
            }

            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(statements.Length);
            for (var index = 0; index < statements.Length; index++)
            {
                if (replacements.TryGetValue(index, out var replacement))
                {
                    builder.AddRange(replacement);
                }
                else
                {
                    builder.Add(statements[index]);
                }
            }

            rewritten[block.Id] = block with { Statements = builder.ToImmutable() };
        }

        return folded == 0
            ? (method, 0)
            : (AccessPathFolding.WithBlocks(method, method.Blocks.Select(block => rewritten.GetValueOrDefault(block.Id, block))), folded);
    }

    /// <summary>已经解成字段（含嵌套值类型字段链）的一次清零（<c>x.a.b = 0</c>）盖住的 [起点, 终点)，位移与 store 同一口径（引用类型含对象头，值类型从 0 起）。</summary>
    private static (SemanticExpression Base, long Start, long End)? ZeroFieldSpan(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false } field,
                Value: SemanticExpression.Constant constant
            }
            || !WholeValueZeroing.IsZero(constant, constructors: null)
            || ZeroedFieldSize(field.Type, lookup, context) is not { } size)
        {
            return null;
        }

        long totalOffset = 0;
        SemanticExpression? current = field;
        for (var depth = 0; depth < 6 && current is SemanticExpression.Field { IsStatic: false, Receiver: { } recv } step; depth++)
        {
            if (ZeroFieldOffset(step, lookup, context) is not { } stepOffset)
            {
                return null;
            }

            totalOffset += stepOffset;
            if (recv is SemanticExpression.Local or SemanticExpression.Parameter)
            {
                return (recv, totalOffset, totalOffset + size);
            }

            // 只有嵌套值类型字段与外层共享同一块连续存储；引用类型字段的偏移属于另一个堆对象。
            if (recv is SemanticExpression.Field { Type: TypeConstraint.ManagedValue })
            {
                current = recv;
                continue;
            }

            return null;
        }

        return null;
    }

    private static long? ZeroFieldOffset(
        SemanticExpression.Field field,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        var valueOwner = field.Receiver?.Type switch
        {
            TypeConstraint.ManagedValue { Type: var v } when lookup.IsValueType(v, context) is true => (TypeKey?)v,
            TypeConstraint.ManagedByRef { Type: { } b } when lookup.IsValueType(b, context) is true => b,
            TypeConstraint.ManagedReference { Type: { } r } when field.Receiver is SemanticExpression.Parameter { Index: < 0 } && lookup.IsValueType(r, context) is true => r,
            _ => null
        };
        if (valueOwner is { } owner
            && lookup.ValueTypeInstanceFields(owner, context) is { Length: > 0 } fields)
        {
            foreach (var item in fields)
            {
                if (FieldKey.SameDefinition(item.Key, field.Key))
                {
                    return item.Offset;
                }
            }
        }

        return lookup.InstanceFieldOffset(field.Key);
    }

    /// <summary>一次全零写（<c>store.unknown(0, base, off)</c> / <c>store.compound(0, 0, base, off)</c>）盖住的 [起点, 终点)。</summary>
    private static (SemanticExpression Base, long Start, long End)? ZeroStoreSpan(SemanticStatement statement)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", AccessWidth: > 0 } store
            || store.Arguments.Length < 2)
        {
            return null;
        }

        var addressCount = store.Arguments.Length >= 3 && SemanticConstants.TryInt64(store.Arguments[^1], out _) ? 2 : 1;
        var offset = addressCount == 2 && SemanticConstants.TryInt64(store.Arguments[^1], out var displacement) ? displacement : 0;
        var values = store.Arguments[..^addressCount];
        return values.Length > 0
            && values.All(value => value is SemanticExpression.Constant constant
                && SemanticConstants.TryInt64(constant, out var bits)
                && bits == 0)
            && store.Arguments[^addressCount] is SemanticExpression.Local or SemanticExpression.Parameter
                ? (store.Arguments[^addressCount], offset, offset + store.AccessWidth)
                : null;
    }

    /// <summary>这句不读 <paramref name="basis"/> 指向的对象、也不调用：别的字段的写、寄存器运算、局部赋值。</summary>
    /// <param name="aliases">指向这个对象的表达式（对象本身，或它的内部指针）：经它们的读都算读这个对象。</param>
    private static bool LeavesObjectUnread(SemanticStatement statement, SemanticExpression basis, Func<SemanticExpression, bool> aliases)
    {
        if (statement is not SemanticStatement.Assign assign)
        {
            return false;
        }

        if (assign.Target is SemanticExpression.Field { Receiver: { } receiver } targetField
            && !SemanticDefinitions.StructurallyEqual(receiver, basis)
            && !WritesInto(targetField, basis))
        {
            return false;
        }

        if (assign.Target is not (SemanticExpression.Field or SemanticExpression.Local))
        {
            return false;
        }

        return !SemanticExpressionWalk.All(assign.Value).Any(node => node switch
        {
            SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray => true,
            SemanticExpression.Field { Receiver: { } read } => aliases(read),
            SemanticExpression.RuntimeIntrinsic { Name: var name } intrinsic => name.StartsWith("call.", StringComparison.Ordinal)
                || name.StartsWith("load.", StringComparison.Ordinal) && name != "load.compound_part"
                    && intrinsic.Arguments.Length > 0 && aliases(intrinsic.Arguments[0]),
            _ => false
        });
    }

    /// <summary>成对写里恰好一条 lane 是 0：那条盖住的区间，和只写另一条的单写。</summary>
    private static (SemanticExpression Base, long Start, long End, SemanticStatement Residue)? ZeroLaneOfPair(SemanticStatement statement)
    {
        if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.compound", AccessWidth: > 0 and var width, Arguments: [var low, var high, var basis, var at] } store
            || basis is not (SemanticExpression.Local or SemanticExpression.Parameter)
            || !SemanticConstants.TryInt64(at, out var offset)
            || width % 2 != 0)
        {
            return null;
        }

        var lane = width / 2;
        var lowZero = low is SemanticExpression.Constant && SemanticConstants.TryInt64(low, out var lowBits) && lowBits == 0;
        var highZero = high is SemanticExpression.Constant && SemanticConstants.TryInt64(high, out var highBits) && highBits == 0;
        if (lowZero == highZero)
        {
            return null;
        }

        var kept = lowZero ? high : low;
        var keptAt = lowZero ? offset + lane : offset;
        var zeroAt = lowZero ? offset : offset + lane;
        return (
            basis,
            zeroAt,
            zeroAt + lane,
            store with
            {
                Name = lane >= 16 ? "store.compound" : "store.unknown",
                Arguments = [kept, basis, new SemanticExpression.Constant(keptAt, at.Type, at.Evidence)],
                AccessWidth = lane
            });
    }

    /// <summary>字段写落在 <paramref name="receiver"/> 这颗值里（沿值类型字段往外走到它）。</summary>
    private static bool WritesInto(SemanticExpression.Field target, SemanticExpression receiver)
    {
        SemanticExpression current = target;
        while (current is SemanticExpression.Field { Receiver: { } inner })
        {
            if (SemanticDefinitions.StructurallyEqual(inner, receiver))
            {
                return true;
            }

            current = inner;
        }

        return false;
    }

    /// <summary>
    /// 一串清零把一整颗值类型的存储从头到尾盖满（区间按值的起点算，并起来正好是 [0, 体积)）：那颗值类型。接收者得是值本身
    /// （值类型的局部、形参、字段、元素，或值类型方法的 this），对象引用不算（清掉对象的所有字段不是把引用置空）。
    /// </summary>
    private static TypeKey? WholeValueZeroed(
        TypeKey owner,
        SemanticExpression receiver,
        List<(int Index, long Start, long End)> run,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (lookup.IsValueType(owner, context) != true
            || receiver is not (SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field or SemanticExpression.ArrayElement)
            || lookup.UnboxedInstanceSize(owner, context) is not (> 0 and var size))
        {
            return null;
        }

        long reached = 0;
        foreach (var (_, start, end) in run.OrderBy(item => item.Start))
        {
            if (start > reached)
            {
                return null;
            }

            reached = Math.Max(reached, end);
        }

        return reached == size ? owner : null;
    }

    /// <summary>
    /// 一串清零的字节区间并起来之后，被整段盖住的字段（按位移排好）：值类型字段只盖住一部分时往里走，写到它里面被盖住的成员
    /// （<c>stur q0, [x, #4]</c> 跨过填充从内层结构体中间开始）。有基础类型的字段只被盖住一部分、并起来的区间里一个字段都查不到，
    /// 或字段体积量不出来，返回 null。
    /// </summary>
    private static List<SemanticExpression.Field>? CoveredByZeroRun(
        TypeKey owner,
        SemanticExpression receiver,
        List<(int Index, long Start, long End)> run,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence)
    {
        var spans = new List<(long Start, long End)>();
        foreach (var (_, start, end) in run.OrderBy(item => item.Start))
        {
            if (spans.Count > 0 && start <= spans[^1].End)
            {
                spans[^1] = (spans[^1].Start, Math.Max(spans[^1].End, end));
            }
            else
            {
                spans.Add((start, end));
            }
        }

        var fields = new List<SemanticExpression.Field>();
        return CollectCovered(owner, receiver, spans, lookup, context, evidence, fields, 0) && fields.Count > 0 ? fields : null;
    }

    private static bool CollectCovered(
        TypeKey owner,
        SemanticExpression receiver,
        List<(long Start, long End)> spans,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        List<SemanticExpression.Field> fields,
        int depth)
    {
        var last = spans.Max(span => span.End);
        var cursor = Math.Max(0, spans.Min(span => span.Start) - 256);
        while (cursor < last)
        {
            if (lookup.FindInstanceField(owner, cursor, context) is not { } found)
            {
                // 查不到可能是填充，也可能是显式布局里同一位移上有几个重叠成员（decimal 的 lo / Low64）：后者跳过就把这几个字节的清零丢了。
                if (spans.Any(span => span.Start <= cursor && cursor < span.End)
                    && lookup.InstanceFieldsAt(owner, cursor, context) is { Count: >= 2 })
                {
                    return false;
                }

                cursor++;
                continue;
            }

            if (ZeroedFieldSize(found.Type, lookup, context) is not { } size)
            {
                return false;
            }

            var (from, to) = (cursor, cursor + size);
            cursor = to;
            var touching = spans.Where(span => span.Start < to && from < span.End).ToList();
            if (touching.Count == 0)
            {
                continue;
            }

            var field = new SemanticExpression.Field(found.Key, receiver, false, found.Type, evidence);
            if (touching.Any(span => span.Start <= from && to <= span.End))
            {
                fields.Add(field);
                continue;
            }

            if (depth >= 4
                || found.Type is not TypeConstraint.ManagedValue { Type: { } inner }
                || !CollectCovered(inner, field, [.. touching.Select(span => (Math.Max(span.Start, from) - from, Math.Min(span.End, to) - from))], lookup, context, evidence, fields, depth + 1))
            {
                return false;
            }
        }

        return true;
    }

    private static int? ZeroedFieldSize(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) =>
        type switch
        {
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => 8,
            TypeConstraint.Float { Width: 32 } => 4,
            TypeConstraint.Float { Width: 64 } => 8,
            TypeConstraint.Integer { Width: var width } when width > 0 => Math.Max(1, (width + 7) / 8),
            TypeConstraint.Enum { Type: { } key } => lookup.UnboxedInstanceSize(key, context) is int size and > 0 ? size : 4,
            TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key, context),
            _ => null
        };

    private static bool TryPairHfaArrayStores(
        SemanticStatement first,
        SemanticStatement second,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticStatement assigned)
    {
        assigned = first;
        if (first is not SemanticStatement.StoreIntrinsic firstStore
            || second is not SemanticStatement.StoreIntrinsic secondStore
            || !TryParseStore(firstStore, out var firstLow, out var firstHigh, out var firstDest, out var firstOffset)
            || !TryParseStore(secondStore, out var secondLow, out var secondHigh, out var secondDest, out var secondOffset)
            || firstHigh is null
            || secondHigh is null
            || !FloatToIntSentinel.SameValue(firstDest, secondDest)
            || Math.Abs(firstOffset - secondOffset) != InstanceOffsetFields.Float32Stride * 2)
        {
            return false;
        }

        var start = Math.Min(firstOffset, secondOffset);
        var low = firstOffset <= secondOffset ? firstLow : secondLow;
        var mid = firstOffset <= secondOffset ? firstHigh : secondHigh;
        var high = firstOffset <= secondOffset ? secondLow : firstLow;
        var last = firstOffset <= secondOffset ? secondHigh : firstHigh;
        if (!TryHfaArrayWindow(
                firstDest,
                start,
                definitions,
                lookup,
                context,
                cursors,
                out var array,
                out var index,
                out var element))
        {
            return false;
        }

        if (ArrayAddressing.ElementKey(element) is { } elementKey
            && lookup.UnboxedInstanceSize(elementKey, context) is 16
            && lookup is IValueTypePartLookup parts
            && parts.FindInstanceFieldByLayoutIndex(elementKey, 0, context)
                is { Type: TypeConstraint.Float }
            && parts.FindInstanceFieldByLayoutIndex(elementKey, 3, context)
                is { Type: TypeConstraint.Float })
        {
            assigned = new SemanticStatement.Assign(
                new SemanticExpression.ArrayElement(array, index, element, firstStore.Evidence),
                new SemanticExpression.NewObject(
                    elementKey,
                    [low, mid, high, last],
                    element,
                    firstStore.Evidence),
                firstStore.Evidence);
            return true;
        }

        // 开放 T[]、步长 16：四路 float 若正好是同一颗 16 字节 HFA 的 0..3 号字段，
        // 源码是 arr[i] = that。Color / Quaternion / Vector4 都走这两次 stp。
        if (TryParentHfa(low, mid, high, last, definitions, lookup, context, out var parent, out var parentType))
        {
            var typed = new TypeConstraint.ManagedValue(parentType, firstStore.Evidence);
            assigned = new SemanticStatement.Assign(
                new SemanticExpression.ArrayElement(array, index, typed, firstStore.Evidence),
                parent,
                firstStore.Evidence);
            return true;
        }

        return false;
    }

    private static bool TryParentHfa(
        SemanticExpression low,
        SemanticExpression mid,
        SemanticExpression high,
        SemanticExpression last,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        out SemanticExpression parent,
        out TypeKey parentType)
    {
        parent = null!;
        parentType = default;
        if (!TryFloatField(low, definitions, out var first)
            || !TryFloatField(mid, definitions, out var second)
            || !TryFloatField(high, definitions, out var third)
            || !TryFloatField(last, definitions, out var fourth)
            || first.Receiver is not { } receiver
            || !SameValueReceiver(receiver, second.Receiver)
            || !SameValueReceiver(receiver, third.Receiver)
            || !SameValueReceiver(receiver, fourth.Receiver)
            || TypeKeyOf(receiver.Type) is not { } owner
            || lookup.UnboxedInstanceSize(owner, context) is not 16)
        {
            return false;
        }

        var lanes = new[] { first, second, third, fourth };
        for (var index = 0; index < lanes.Length; index++)
        {
            if (lookup.FindInstanceField(owner, index * 4, context) is not { } expected
                || !string.Equals(expected.Key.Name, lanes[index].Key.Name, StringComparison.Ordinal))
            {
                return false;
            }
        }

        parent = receiver;
        parentType = owner;
        return true;
    }

    private static bool TryFloatField(
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Field field)
    {
        var current = SemanticDefinitions.Deref(value, definitions);
        if (current is SemanticExpression.Field { Type: TypeConstraint.Float { Width: <= 32 } } found
            && found.Receiver is not null)
        {
            field = found;
            return true;
        }

        field = null!;
        return false;
    }

    private static TypeKey? TypeKeyOf(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: { } key } => key,
        TypeConstraint.ManagedReference { Type: { } key } => key,
        _ => null
    };

    private static readonly TypeKey Vector3Type =
        new("UnityEngine.CoreModule.dll", "UnityEngine", "Vector3");

    /// <summary>
    /// 12 字节 HFA（<c>Vector3</c>）在数组里是 <c>stp s0,s1</c> 再 <c>str s2</c>。
    /// 开放 <c>T[]</c> 没有字段布局，元素宽 12 且这三路都是 float32 时就是
    /// <c>arr[i] = new Vector3(x, y, z)</c>。2020–6000 的 AAPCS64 都这样存 Vector3。
    /// </summary>
    private static bool TryPairVector3ArrayStores(
        SemanticStatement first,
        SemanticStatement second,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticStatement assigned)
    {
        assigned = first;
        if (first is not SemanticStatement.StoreIntrinsic firstStore
            || second is not SemanticStatement.StoreIntrinsic secondStore
            || !TryParseStore(firstStore, out var firstValue, out var firstLeftover, out var firstDest, out var firstOffset)
            || !TryParseStore(secondStore, out var secondValue, out var secondLeftover, out var secondDest, out var secondOffset)
            || !FloatToIntSentinel.SameValue(firstDest, secondDest))
        {
            return false;
        }

        SemanticExpression x;
        SemanticExpression y;
        SemanticExpression z;
        long start;
        if (firstLeftover is not null
            && secondLeftover is null
            && secondOffset == firstOffset + InstanceOffsetFields.Float32Stride * 2)
        {
            x = firstValue;
            y = firstLeftover;
            z = secondValue;
            start = firstOffset;
        }
        else if (secondLeftover is not null
            && firstLeftover is null
            && firstOffset == secondOffset + InstanceOffsetFields.Float32Stride * 2)
        {
            x = secondValue;
            y = secondLeftover;
            z = firstValue;
            start = secondOffset;
        }
        else
        {
            return false;
        }

        if (!IsFloat32(x) || !IsFloat32(y) || !IsFloat32(z)
            || !TryHfaArrayWindow(
                firstDest,
                start,
                definitions,
                lookup,
                context,
                cursors,
                out var array,
                out var index,
                out var element)
            || !IsVector3Element(element, firstDest, definitions, lookup, context))
        {
            return false;
        }

        var vector = new TypeConstraint.ManagedValue(Vector3Type, firstStore.Evidence);
        assigned = new SemanticStatement.Assign(
            new SemanticExpression.ArrayElement(array, index, vector, firstStore.Evidence),
            new SemanticExpression.NewObject(
                Vector3Type,
                [x, y, z],
                vector,
                firstStore.Evidence),
            firstStore.Evidence);
        return true;
    }

    private static bool IsFloat32(SemanticExpression value) =>
        value.Type is TypeConstraint.Float { Width: <= 32 };

    private static bool IsVector3Element(
        TypeConstraint element,
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (ArrayAddressing.ElementKey(element) is { Name: "Vector3" } key
            && lookup.UnboxedInstanceSize(key, context) is 12)
        {
            return true;
        }

        return ArrayAddressing.IsOpenTypeParameter(element)
            && ArrayAddressing.TryAddressScale(address, definitions, out var scale)
            && scale == 12;
    }

    /// <summary>
    /// 16 字节 HFA 的一对 <c>stp</c>：窗口要么对准元素头，要么指针停在
    /// 元素中间（Color+12），负立即数补前面的分量。
    /// </summary>
    private static bool TryHfaArrayWindow(
        SemanticExpression dest,
        long start,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey? context,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors,
        out SemanticExpression array,
        out SemanticExpression index,
        out TypeConstraint element)
    {
        array = null!;
        index = null!;
        element = new TypeConstraint.Unknown(dest.Evidence);
        if (ArrayAddressing.TrySlot(
                dest,
                start,
                definitions,
                lookup,
                context,
                out array,
                out index,
                out var fieldOffset,
                out element,
                cursors)
            && fieldOffset == 0)
        {
            return true;
        }

        return ArrayAddressing.TrySlot(
                dest,
                0,
                definitions,
                lookup,
                context,
                out array,
                out index,
                out var parked,
                out element,
                cursors)
            && parked is 4 or 8 or 12
            && start == -parked;
    }


    internal static bool TryParseStore(
        SemanticStatement.StoreIntrinsic store,
        out SemanticExpression value,
        out SemanticExpression? leftover,
        out SemanticExpression destination,
        out long offset)
    {
        value = null!;
        leftover = null;
        destination = null!;
        offset = 0;
        switch (store.Name, store.Arguments.Length)
        {
            case ("store.unknown", 3) when TryConstant(store.Arguments[2], out offset):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                return true;
            case ("store.unknown", 2):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                return true;
            case ("store.compound", 4) when TryConstant(store.Arguments[3], out offset):
                value = store.Arguments[0];
                leftover = store.Arguments[1];
                destination = store.Arguments[2];
                return true;
            case ("store.compound", 3) when TryConstant(store.Arguments[2], out offset)
                && !TryConstant(store.Arguments[1], out _):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                return true;
            case ("store.compound", 3):
                value = store.Arguments[0];
                leftover = store.Arguments[1];
                destination = store.Arguments[2];
                return true;
            // `str q0, [x24]`：一颗 16 字节寄存器、位移 0，降层只给值和基址两个实参。
            case ("store.compound", 2):
                value = store.Arguments[0];
                destination = store.Arguments[1];
                return true;
            default:
                return false;
        }
    }


    /// <summary>一次写盖住几个字节：值类型按体积，指针 / 引用按 8，量不出按 8。</summary>
    /// <summary>
    /// 经地址局部的写：<c>store(v, L)</c>，L 只在这一句里用到、它唯一的定义是一处存储（字段 / 数组元素）——按 IR 的按引用地址约定，
    /// 那样的局部代表那处存储的地址（读折叠把 <c>20 + 返回缓冲</c> 认成 <c>result.WorldBounds.m_Extents.z</c>）：这一句就是给那处存储赋值。
    /// 以前没人收，L 随后被定成那处存储的值类型（f32），收尾时成了「读字段的值再往那个值上写」：
    /// g2 TerrainGLBExporter.BuildExportArea 的 `float z3 = …extents.z; store.unknown(z2, z3)`，读到的是未定义局部（152g 起；之前靠
    /// FramePointerAddressFolding「f32 出现在地址位置就是 sp」这条按形状的猜测碰巧落了地）。
    /// 存储的根要在写的那一刻还是同一处：值类型局部 / 形参 / this / 静态字段本身就是存储，引用要是单次定义的局部或形参；不含调用、内建。
    /// 写宽要等于那处存储的宽度（窄写只写了一部分，交给按字节切的路径）。
    /// </summary>
    private static (SemanticMethod Method, int Folded) StoresThroughStorageLocals(SemanticMethod method, IInstanceFieldLookup lookup)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var reads = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var node in SemanticExpressionWalk.All(statement))
            {
                if (node is SemanticExpression.Local { Id: var id })
                {
                    reads[id] = reads.GetValueOrDefault(id) + 1;
                }
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written } })
            {
                reads[written] = reads.GetValueOrDefault(written) - 1;
            }
        }

        bool Stable(SemanticExpression expression, int depth) =>
            depth < 12
            && expression switch
            {
                SemanticExpression.Field { IsStatic: true } => true,
                SemanticExpression.Field { Receiver: { } receiver } field => field.Receiver.Type is TypeConstraint.ManagedValue
                    ? Stable(receiver, depth + 1) || receiver is SemanticExpression.Local or SemanticExpression.Parameter
                    : Root(receiver),
                SemanticExpression.ArrayElement element => Root(element.Array)
                    && element.Second is null
                    && (element.Index is SemanticExpression.Constant or SemanticExpression.Parameter
                        || element.Index is SemanticExpression.Local { Id: var index } && definitions.ContainsKey(index)),
                _ => false
            };

        // 引用（对象、数组）根：写的那一刻它还指着定义时的那个对象。
        bool Root(SemanticExpression expression) =>
            expression switch
            {
                SemanticExpression.Parameter => true,
                SemanticExpression.Local { Id: var id } => definitions.ContainsKey(id),
                SemanticExpression.Field { IsStatic: true } => true,
                _ => false
            };

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                if (statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", AccessWidth: > 0 and var width } store
                    || store.Arguments.Length is not (2 or 3)
                    || store.Arguments.Length == 3 && !(SemanticConstants.TryInt64(store.Arguments[2], out var offset) && offset == 0)
                    || store.Arguments[1] is not SemanticExpression.Local { Id: var address }
                    || reads.GetValueOrDefault(address) != 1
                    || !definitions.TryGetValue(address, out var definition)
                    || definition is not (SemanticExpression.Field or SemanticExpression.ArrayElement)
                    || SemanticExpressionWalk.All(definition).Any(node => node is SemanticExpression.Call or SemanticExpression.RuntimeIntrinsic)
                    || !Stable(definition, 0)
                    || WidthOf(definition, lookup, method.Method.DeclaringType) != width
                    || WidthOf(store.Arguments[0], lookup, method.Method.DeclaringType) != width)
                {
                    statements?.Add(statement);
                    continue;
                }

                statements ??= block.Statements[..index].ToBuilder();
                statements.Add(new SemanticStatement.Assign(definition, store.Arguments[0], store.Evidence));
                folded++;
            }

            if (statements is not null)
            {
                rewritten[block.Id] = new SemanticBlock(block.Id, statements.ToImmutable(), block.ExceptionSuccessors);
            }
        }

        if (folded == 0)
        {
            return (method, 0);
        }

        var result = new SemanticMethod(method.Method, method.IsStatic, method.ReturnType, method.Parameters) { EntryBlockId = method.EntryBlockId };
        foreach (var block in method.Blocks)
        {
            result.AddBlock(rewritten.GetValueOrDefault(block.Id) ?? block);
        }

        foreach (var item in method.Diagnostics.Items)
        {
            result.Diagnostics.Add(item);
        }

        return (result, folded);
    }

    private static int WidthOf(SemanticExpression value, IInstanceFieldLookup lookup, TypeKey context) =>
        value.Type switch
        {
            TypeConstraint.ManagedValue { Type: { } key }
                when lookup.UnboxedInstanceSize(key, context) is { } size && size > 0 => size,
            TypeConstraint.Float { Width: > 0 } floating => floating.Width / 8,
            TypeConstraint.Integer { Width: > 0 } integer => integer.Width / 8,
            _ => 8
        };

    /// 成对写在**字节游标**上（`p = arr + 36; p += 8`）时，把 <c>(游标, 位移)</c> 换成解析出来的
    /// <c>arr[i]</c>、位移归零。判据只有"游标能按步长解成元素"（`ArrayAddressing` 那一套），
    /// 与脚本 / 类型名 / Unity 版本无关；解不出来返回 <c>null</c>，语句原样往下走。
    /// </summary>
    private static SemanticStatement? RewrittenCursorPair(
        SemanticStatement statement,
        IInstanceFieldLookup? lookup,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors)
    {
        if (cursors is null
            || statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.compound",
                Arguments: [var value, _, SemanticExpression.Local cursor, var displacement]
            } pair
            || !SemanticConstants.TryInt64(displacement, out var offset)
            || !TryCursorElement(cursor, pair.Evidence, cursors, lookup, offset, out var element))
        {
            return null;
        }

        return pair with
        {
            Arguments =
            [
                pair.Arguments[0],
                pair.Arguments[1],
                element,
                new SemanticExpression.Constant(
                    0L,
                    new TypeConstraint.Integer(64, Signedness.Signed, pair.Evidence),
                    pair.Evidence)
            ]
        };
    }

    /// <summary>
    /// 字节游标上的元素：<c>arr[i]</c>（游标偏在元素中间时用负位移补回来）。
    /// **不能用 <c>UnknownLoadFolding.TryScalarCursorElement</c>**：它按
    /// <c>ElementByteSize</c> 量元素，而 <c>ManagedArrayType.TryElement</c> 对结构体数组
    /// （<c>Vector2[]</c>）给的是**托管引用**，量出的体积对不上步长就直接返回 null。
    /// 这里按"查得到未装箱体积就是值类型"纠正元素种类，与脚本 / 类型名无关。
    /// </summary>
    private static bool TryCursorElement(
        SemanticExpression cursor,
        EvidenceSet evidence,
        IReadOnlyDictionary<int, ArrayByteCursor> cursors,
        IInstanceFieldLookup? lookup,
        long offset,
        out SemanticExpression.ArrayElement element)
    {
        element = null!;
        // 游标每轮都在走：没有配上同步递增的下标就说不出第几颗，常量下标会把整个循环写成同一颗。
        if (cursor is not SemanticExpression.Local local
            || !cursors.TryGetValue(local.Id, out var byteCursor)
            || byteCursor.Array is not { } array
            || byteCursor.IndexId is not { } pairedId
            || byteCursor.Stride <= 0
            || ManagedArrayType.RankOf(array.Type) != 1
            || !ManagedArrayType.TryElement(array.Type, out var rawElement)
            || ArrayAddressing.ElementKey(rawElement) is not { } elementKey)
        {
            return false;
        }

        var delta = byteCursor.Origin - ManagedArrayType.VectorOffset + offset;
        if (delta % byteCursor.Stride != 0)
        {
            return false;
        }

        var shift = delta / byteCursor.Stride;
        SemanticExpression index = new SemanticExpression.Local(
            pairedId,
            "i",
            new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            evidence);
        if (shift != 0)
        {
            index = new SemanticExpression.Binary(
                shift > 0 ? "+" : "-",
                index,
                new SemanticExpression.Constant(
                    Math.Abs(shift),
                    new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                    evidence),
                index.Type,
                evidence);
        }

        var kind = lookup?.UnboxedInstanceSize(elementKey, null) is not null
            ? (TypeConstraint)new TypeConstraint.ManagedValue(elementKey, evidence)
            : new TypeConstraint.ManagedReference(elementKey, evidence);
        element = new SemanticExpression.ArrayElement(array, index, kind, evidence);
        return true;
    }

    /// <summary>
    /// <c>arr[i] = value</c>：<c>store.compound(value, arr, index)</c> 的第二路是**托管数组引用**、
    /// 第三路是**整数下标**，一次写整颗元素（`Vector4` / `Quaternion` 的 16 字节 <c>str q</c>）。
    /// 判据只有"数组引用 + 整数下标 + 值形状对得上元素"，与脚本 / 类型名 / Unity 版本无关。
    /// </summary>
    /// <summary>
    /// 元素是标量（整数 / 浮点 / 枚举）时，一次写正好是一个元素才是 <c>a[i] = v</c>：<c>str w8, [name, i, lsl #1]</c> 一次写两个 char，
    /// 写成 <c>name[i] = v</c> 就漏了一个（静默错码）。按指令的访问宽度（字节）判；宽度不知道（0）、bool、结构体元素不在此列。
    /// </summary>
    private static bool ScalarElementWidthAgrees(TypeConstraint elementType, int accessWidth) =>
        accessWidth <= 0
        || (elementType switch
        {
            TypeConstraint.Enum { Underlying.Width: var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Integer { Width: > 0 and var bits } => Math.Max(1, bits / 8),
            TypeConstraint.Float { Width: var bits } => bits / 8,
            _ => 0
        }) is var size && (size <= 0 || size == accessWidth);

    /// <summary>
    /// 非托管指针（如 <c>int*</c>）按元素下标赋值 <c>ptr[i] = value</c> 时，写入值的标量类别必须与指针元素一致：
    /// 往 <c>int*</c> 写 <c>float</c> 或结构体是按位重解释（<c>*(float*)(ptr + i) = v</c>），落成 <c>ptr[i] = (int)v</c> 会发生数值截断错码。
    /// </summary>
    private static bool PointerScalarCategoryAgrees(TypeConstraint elementType, TypeConstraint valueType) =>
        (elementType, valueType) switch
        {
            (TypeConstraint.Integer or TypeConstraint.Enum, TypeConstraint.Float) => false,
            (TypeConstraint.Float, TypeConstraint.Integer or TypeConstraint.Enum) => false,
            (TypeConstraint.Integer or TypeConstraint.Enum or TypeConstraint.Float, TypeConstraint.ManagedValue) => false,
            _ => true
        };

    private static SemanticStatement? TryFoldArrayElementStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup)
    {
        if (statement is not SemanticStatement.StoreIntrinsic
            {
                Name: "store.compound",
                Arguments: [var value, var array, var index]
            })
        {
            return null;
        }

        var arrayType = SemanticDefinitions.Deref(array, definitions).Type;
        if (!ManagedArrayType.IsSingleDimensional(arrayType)
            || arrayType is not TypeConstraint.ManagedReference { Type: { Name.Length: > 2 } arrayKey })
        {
            return null;
        }

        // 第三路必须是**变量**下标：常量第三路在这个形状里是**字节位移**
        // （`str q0, [arr, #32]` = 头 32 字节之后的第一颗元素），那由常量那条路管，
        // 当成下标会得到 `arr[32]` 这种错位数（实测 TMPro 的 `array[0] = new Keyframe(...)`）。
        if (TryConstant(index, out _))
        {
            return null;
        }

        var indexType = SemanticDefinitions.Deref(index, definitions).Type;
        if (indexType is not TypeConstraint.Integer && index.Type is not TypeConstraint.Integer)
        {
            return null;
        }

        // 元素键：数组键去掉 `[]`。值的形状要能当整颗元素：引用元素对引用值，
        // 值类型元素对同键的值类型（`Vector4.zero`）；对不上就不动。
        var elementKey = arrayKey with { Name = arrayKey.Name[..^2] };
        TypeConstraint? element = arrayType switch
        {
            _ when value.Type is TypeConstraint.ManagedValue { Type: { } stored }
                && TypeKey.SameDefinition(stored, elementKey) =>
                new TypeConstraint.ManagedValue(elementKey, value.Evidence),
            _ when value.Type is TypeConstraint.ManagedReference { Type: { } storedRef }
                && TypeKey.SameDefinition(storedRef, elementKey) =>
                new TypeConstraint.ManagedReference(elementKey, value.Evidence),
            _ when lookup?.UnboxedInstanceSize(elementKey, null) is not null
                && value.Type is TypeConstraint.ManagedValue =>
                new TypeConstraint.ManagedValue(elementKey, value.Evidence),
            _ => null
        };
        if (element is null)
        {
            return null;
        }

        return new SemanticStatement.Assign(
            new SemanticExpression.ArrayElement(array, index, element, statement.Evidence),
            value,
            statement.Evidence);
    }

    /// <summary>
    /// 没用返回值的 <c>call.unknown(obj+off, v)</c> 就是一次字段写：事件
    /// <c>+=</c> 的 backing store、写屏障没对上 writeback 局部时，都是这个形状。
    /// 真正的调用会把结果赋给局部，不走这条。
    /// </summary>
    private static bool TryParseCallStore(
        SemanticStatement statement,
        out SemanticExpression value,
        out SemanticExpression destination,
        out EvidenceSet evidence)
    {
        value = null!;
        destination = null!;
        evidence = EvidenceSet.Empty;
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.RuntimeIntrinsic
                {
                    Name: "call.unknown" or "call.indirect",
                    Arguments.Length: 2
                } call
            })
        {
            return false;
        }

        if (call.Arguments.Any(argument =>
                argument is SemanticExpression.RuntimeIntrinsic { Name: { } name }
                && name.StartsWith("metadata.", StringComparison.Ordinal)))
        {
            return false;
        }

        destination = call.Arguments[0];
        value = call.Arguments[1];
        evidence = call.Evidence;
        return true;
    }

    /// <summary>
    /// <c>Il2CppCodeGenWriteBarrier(arr + cursor, v)</c> 紧跟已经收成的
    /// <c>arr[i] = v</c>。游标是负步长或 <c>(i &lt;&lt; k)+32</c> 时 <see cref="ArrayAddressing.TrySlot"/>
    /// 对不上，不能再把屏障收成第二次元素写。源码里没有这句调用。
    /// </summary>
    private static bool IsRedundantArrayWriteBarrier(
        SemanticStatement statement,
        IReadOnlyList<SemanticStatement.Assign> elementStores,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (elementStores.Count == 0
            || !TryParseCallStore(statement, out var value, out var destination, out _))
        {
            return false;
        }

        if (!TryArrayFromPointer(
                SemanticDefinitions.Deref(destination, definitions),
                definitions,
                out var array))
        {
            return false;
        }

        return elementStores.Any(store =>
            store.Target is SemanticExpression.ArrayElement element
            && SameReceiver(element.Array, array)
            && SameStoredValue(store.Value, value, definitions));
    }

    private static bool TryArrayFromPointer(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array)
    {
        array = null!;
        switch (address)
        {
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add:
                if (ArrayAddressing.IsArrayTyped(add.Arguments[0], definitions))
                {
                    array = add.Arguments[0];
                    return true;
                }

                if (ArrayAddressing.IsArrayTyped(add.Arguments[1], definitions))
                {
                    array = add.Arguments[1];
                    return true;
                }

                return false;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary:
                if (ArrayAddressing.IsArrayTyped(binary.Left, definitions))
                {
                    array = binary.Left;
                    return true;
                }

                if (ArrayAddressing.IsArrayTyped(binary.Right, definitions))
                {
                    array = binary.Right;
                    return true;
                }

                return false;
            default:
                return false;
        }
    }

    private static bool SameStoredValue(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var first = SemanticDefinitions.Deref(left, definitions);
        var second = SemanticDefinitions.Deref(right, definitions);
        if (first.Equals(second))
        {
            return true;
        }

        return first is SemanticExpression.Local a
            && second is SemanticExpression.Local b
            && a.Id == b.Id;
    }

    private static bool SameValueReceiver(SemanticExpression? left, SemanticExpression? right)
    {
        if (SameReceiver(left, right))
        {
            return true;
        }

        return left is SemanticExpression.Field first
            && right is SemanticExpression.Field second
            && first.IsStatic == second.IsStatic
            && string.Equals(first.Key.Name, second.Key.Name, StringComparison.Ordinal)
            && TypeKey.SameDefinition(first.Key.DeclaringType, second.Key.DeclaringType)
            && SameValueReceiver(first.Receiver, second.Receiver);
    }

    private static bool SameReceiver(SemanticExpression? left, SemanticExpression? right) =>
        (left, right) switch
        {
            (null, null) => true,
            (null, _) or (_, null) => false,
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            _ => false
        };

    /// <summary>
    /// 对不上字段、位移又已经越过未装箱 <c>sizeof(T)</c> 的 store，是相邻栈槽 /
    /// Add 快路径第二份拷贝，不是这个值类型上的字段。
    /// </summary>
    private static bool IsPastUnboxedValueStore(
        SemanticStatement.StoreIntrinsic store,
        HashSet<int> boxedLocals,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (!TryParseStore(store, out _, out _, out var destination, out var offset))
        {
            return false;
        }

        offset = InstanceOffsetFields.UnboxStackOffset(destination, offset, boxedLocals);
        if (destination is not SemanticExpression.Local
            || destination.Type is not TypeConstraint.ManagedValue value
            || !ArrayAddressing.TryElementStride(value, lookup, context, out var stride)
            || stride <= 0)
        {
            return false;
        }

        return offset >= stride;
    }

    private static bool StartsInstanceField(
        SemanticExpression destination,
        long offset,
        HashSet<int> boxedLocals,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        offset = InstanceOffsetFields.UnboxStackOffset(destination, offset, boxedLocals);
        return OwnerType(destination, definitions, context, lookup) is { } owner
            && lookup.FindInstanceField(owner, offset, context) is not null;
    }

    private static long CoverEnd(
        TypeConstraint type,
        long offset,
        IInstanceFieldLookup lookup,
        TypeKey context) =>
        ArrayAddressing.TryElementStride(type, lookup, context, out var stride) && stride > 0
            ? offset + stride
            : type is TypeConstraint.ManagedValue ? offset + 16 : offset + 8;

    private static bool IsScalarZeroAssignment(SemanticExpression target) =>
        target.Type is TypeConstraint.Integer
            or TypeConstraint.Enum
            or TypeConstraint.Float
            or TypeConstraint.ManagedReference;

    private static SemanticExpression CoerceScalarZero(
        SemanticExpression value,
        SemanticExpression target)
    {
        if (target.Type is not TypeConstraint.Float width
            || value is not SemanticExpression.Constant constant
            || value.Type is TypeConstraint.Float
            || !IsNumericZero(constant.Value))
        {
            return value;
        }

        return new SemanticExpression.Constant(
            width.Width >= 64 ? 0d : 0f,
            width,
            value.Evidence);
    }

    private static bool IsNumericZero(object? raw) =>
        raw is 0 or 0L or 0UL or 0f or 0d
            or (int and 0)
            or (uint and 0)
            or (long and 0)
            or (ulong and 0)
            or (float and 0)
            or (double and 0);

    private static bool IsWritebackAddress(SemanticExpression? expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback
        };

    /// <summary>
    /// compound 第二路经常是 ABI 残渣：0、未知，或直接 ABI 末尾那格
    /// 隐藏 <c>MethodInfo*</c>。后者不是相邻字段的值。
    /// </summary>
    /// <summary>
    /// stp 的第二路是 wzr / xzr（常量 0）、正好落在目标后面那个字段上：两路硬件都写，那是一次真的清零
    /// （源码 <c>x = 0</c> / <c>= null</c>），不是 ABI 占位。迭代器里 <c>stp w8, wzr, [this, #0x38]</c> 写的就是
    /// <c>&lt;total&gt;5__3 = n; &lt;visibleCount&gt;5__4 = 0</c>，丢掉第二路，跨 yield 的计数就没有初值。
    /// 落在填充上（后面没有字段）时写不写看不出来，照旧当噪声。
    /// </summary>
    private static bool IsZeroLaneIntoNextField(
        SemanticExpression target,
        SemanticExpression value,
        SemanticExpression? leftover,
        long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        int pairLane = 0) =>
        leftover is not null
        && SemanticDefinitions.Deref(leftover, definitions) is SemanticExpression.Constant { Value: not null } constant
        && IsNumericZero(constant.Value)
        && target is SemanticExpression.Field field
        && TryAdjacentLeftoverStore(field, value, leftover, offset, lookup, context, out var next, pairLane)
        && IsScalarZeroAssignment(next);

    /// <summary>
    /// <c>IL2CPP_TRACE_LANEDROP=1</c>：成对写只收了第一路、第二路被当成无关值丢掉，而它落的位置上明明有字段——那是一次丢掉的写（<c>[lane-drop]</c>）。
    /// 另按字节对账（<c>[store-drop]</c>）：一条写折成的那几句赋值，没写到它按指令宽度盖住的哪几个叶子字段。
    /// </summary>
    private static readonly bool TraceLaneDrop = Environment.GetEnvironmentVariable("IL2CPP_TRACE_LANEDROP") == "1";

    /// <summary>IL2CPP_TRACE_WIDECOPY=1：宽写按字段逐个拷没成的现场。</summary>

    /// <summary>
    /// 成对存储每一路的字节数（ARM ARM STP：第二个寄存器写在 <c>[addr + 寄存器宽]</c>）：写宽的一半；不知道写宽时为 0。
    /// </summary>
    private static int PairLane(SemanticStatement.StoreIntrinsic store) =>
        store.AccessWidth is > 0 and var width && width % 2 == 0 ? width / 2 : 0;

    private static bool IsLeftoverNoise(
        SemanticExpression? leftover,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        leftover is null
        || IsPlaceholder(leftover, definitions)
        || MethodInfoCallFolding.IsCompilerHiddenMethodInfo(leftover, definitions);

    /// <summary>
    /// clang 常把两个无关寄存器捆进一次 <c>stp</c>：第一路是目标标量字段，
    /// 第二路是旁边还活着的引用 / 另一颗结构体。那不是相邻字段的值。
    /// 调用处先排除第二路恰好落在下一个字段上、类型也对得上的情形（<c>point.z</c> 和紧挨着的 <c>velocity</c>）：
    /// 那是相邻字段的写，当成无关会把它丢掉。
    /// </summary>
    private static bool IsUnrelatedCompoundLane(
        SemanticExpression value,
        SemanticExpression? leftover,
        SemanticExpression target,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (leftover is null
            || target.Type is not (TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum))
        {
            return false;
        }

        var lane = SemanticDefinitions.Deref(leftover, definitions);
        if (lane.Type is not (TypeConstraint.ManagedReference
            or TypeConstraint.NativePointer
            or TypeConstraint.ManagedValue))
        {
            return false;
        }

        return value.Type is TypeConstraint.Float
            or TypeConstraint.Integer
            or TypeConstraint.Enum
            or TypeConstraint.Unknown;
    }


    /// <summary>
    /// 整颗写到的那颗值类型：解出来的目的地，或沿「它是外层值类型的首字段」往外找，类型与值相同、体积正好等于写宽的那一层。
    /// </summary>
    private static SemanticExpression? WholeValueTarget(
        SemanticExpression target,
        SemanticExpression value,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (value.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
            || ManagedArrayType.IsArray(valueType)
            || lookup.UnboxedInstanceSize(valueType, context) != width)
        {
            return null;
        }

        for (SemanticExpression? current = target; current is not null;)
        {
            if (current.Type is TypeConstraint.ManagedValue { Type: { } slotType } && TypeKey.SameDefinition(slotType, valueType))
            {
                return current;
            }

            current = current is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: { Type: TypeConstraint.ManagedValue { Type: { } owner } } receiver
                } field
                && lookup.FindInstanceField(owner, 0, context) is { } first
                && string.Equals(first.Key.Name, field.Key.Name, StringComparison.Ordinal)
                    ? receiver
                    : null;
        }

        return null;
    }

    /// <summary>目标或它的首字段链往上，体积正好是 <paramref name="width"/> 的那一颗值类型。</summary>
    private static SemanticExpression? WholeSlotOfWidth(
        SemanticExpression target,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        for (SemanticExpression? current = target; current is not null;)
        {
            if (current.Type is TypeConstraint.ManagedValue { Type: { } slotType }
                && !ManagedArrayType.IsArray(slotType)
                && lookup.UnboxedInstanceSize(slotType, context) == width)
            {
                return current;
            }

            current = current is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: { } owner } } receiver } field
                && lookup.FindInstanceField(owner, 0, context) is { } head
                && string.Equals(head.Key.Name, field.Key.Name, StringComparison.Ordinal)
                    ? receiver
                    : null;
        }

        return null;
    }

    /// <summary>
    /// 一次比整颗值类型窄的写，值是同一颗值类型（寄存器约定：首寄存器 / 首 lane 代表整颗值）：只写了前 W 字节。
    /// 堆上的槽（字段、数组元素）在同块里没有别的写补上 [W, 体积)（见 <see cref="TailWritten"/>）时，按盖住的字段逐个写：单写时各字段取值的同位移分量，
    /// 成对写时前一路取值的分量、后一路就是第二颗寄存器。前一路要由整字段铺满、后一路要正好一颗字段，否则不动。
    /// </summary>
    private static FoldedStore? PartialValueCopy(
        SemanticExpression target,
        SemanticExpression value,
        SemanticExpression? leftover,
        SemanticExpression destination,
        long offset,
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        Func<SemanticExpression, SemanticExpression, long, long, SemanticExpression, bool>? tailWritten)
    {
        var width = store.AccessWidth;
        if (tailWritten is null
            || width <= 0
            || target.Type is not TypeConstraint.ManagedValue { Type: { } slotType }
            || value.Type is not TypeConstraint.ManagedValue { Type: { } valueType }
            || ManagedArrayType.IsArray(slotType)
            || !IsSameStructShape(slotType, valueType, lookup)
            || lookup.UnboxedInstanceSize(slotType, context) is not int size
            || width >= size
            || leftover is not null && (PairLane(store) is not > 0 || !IsComponentOf(leftover, value, definitions))
            || tailWritten(target, destination, offset + width, offset + size, value))
        {
            return null;
        }

        var lane = leftover is null ? width : PairLane(store);
        var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
        for (var at = 0; at < lane;)
        {
            if (InstanceOffsetFields.Resolve(slotType, at, target, lookup, context, store.Evidence) is not { } slot
                || InstanceOffsetFields.Resolve(valueType, at, value, lookup, context, store.Evidence) is not { } part
                || FieldBytes(slot.Type, lookup, context) is not int bytes
                || bytes <= 0
                || at + bytes > lane)
            {
                return null;
            }

            statements.Add(new SemanticStatement.Assign(slot, part, store.Evidence));
            at += bytes;
        }

        if (leftover is not null)
        {
            if (InstanceOffsetFields.Resolve(slotType, lane, target, lookup, context, store.Evidence) is not { } high
                || FieldBytes(high.Type, lookup, context) != lane)
            {
                return null;
            }

            statements.Add(new SemanticStatement.Assign(high, CoerceScalarZero(leftover, high), store.Evidence));
        }

        return new FoldedStore(statements.ToImmutable(), new CoveredStore(destination, offset, offset + width));
    }

    /// <summary>字段占几个字节：值类型按未装箱体积，引用 / 指针 8，标量按字宽。</summary>
    private static int? FieldBytes(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: { } key } => lookup.UnboxedInstanceSize(key, context),
            TypeConstraint.ManagedReference or TypeConstraint.NativePointer => 8,
            _ => SlotByteSize(type, lookup)
        };

    /// <summary>
    /// 同块别的语句有没有写到 <paramref name="target"/>（落在 <paramref name="destination"/> 上）的 [<paramref name="start"/>, <paramref name="end"/>)：
    /// 同一目的址、位移落进这段的写，或对 <paramref name="target"/> 某个字段的赋值。数组元素按「同一个数组、下标看穿拷贝和宽度转换后相同」认：
    /// g2 TextPopEffect.Update 的 `vertices[vertexIndex + j]` 头一次写解成 `vertices[t]`（内层循环的计数局部），补 z 那次写在 `vertices[x13]`，x13 = sign_extend(t)。
    /// 在 <paramref name="current"/> 之后的写什么值都算（整颗赋值多写的尾巴随后被盖掉）；之前的写要写的就是 <paramref name="whole"/> 的分量——
    /// 调度把尾巴排到了头前面（trench LogoCinematic.Start 的 `new Keyframe[] { new Keyframe(…), … }`：28 字节的 Keyframe 先写 m_OutWeight，
    /// 再 `str q` 写前 16 字节），别的值不算：整颗赋值会把它盖掉。之后的写只在这中间没有语句用到 <paramref name="target"/> 时才算：
    /// 先被读走、取了址（g2 GameCamera 那颗 Vector3 交给 Internal_FromEulerRad）再补尾巴，用到的仍是旧尾巴。
    /// </summary>
    private static bool TailWritten(
        ImmutableArray<SemanticStatement> statements,
        int current,
        SemanticExpression target,
        SemanticExpression destination,
        long start,
        long end,
        SemanticExpression whole,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var used = false;
        for (var index = 0; index < statements.Length; index++)
        {
            if (index == current)
            {
                continue;
            }

            SemanticExpression? written = null;
            switch (statements[index])
            {
                case SemanticStatement.StoreIntrinsic other
                    when TryParseStore(other, out var otherValue, out _, out var otherDestination, out var otherOffset)
                        && otherOffset < end
                        && otherOffset + Math.Max(other.AccessWidth, 1) > start
                        && SemanticDefinitions.StructurallyEqual(otherDestination, destination):
                    written = otherValue;
                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Field field, Value: var assigned }:
                    for (SemanticExpression? receiver = field.Receiver; receiver is not null;
                        receiver = (receiver as SemanticExpression.Field)?.Receiver)
                    {
                        if (SemanticDefinitions.StructurallyEqual(receiver, target) || SameElement(receiver, target, definitions))
                        {
                            written = assigned;
                            break;
                        }
                    }

                    break;
            }

            if (written is not null && (index > current ? !used : IsComponentOf(written, whole, definitions)))
            {
                return true;
            }

            used |= index > current && Mentions(statements[index], target);
        }

        return false;
    }

    /// <summary>语句里出现了 <paramref name="target"/>：读它、取它的址，或写它别的部分。</summary>
    private static bool Mentions(SemanticStatement statement, SemanticExpression target) =>
        SemanticExpressionWalk.All(statement).Any(expression => SemanticDefinitions.StructurallyEqual(expression, target));

    private static bool SameElement(
        SemanticExpression left,
        SemanticExpression right,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        left is SemanticExpression.ArrayElement { Second: null } first
        && right is SemanticExpression.ArrayElement { Second: null } second
        && SemanticDefinitions.StructurallyEqual(first.Array, second.Array)
        && (BareIndex(first.Index, definitions) is var leftIndexExpression
            && BareIndex(second.Index, definitions) is var rightIndexExpression
            && (SemanticConstants.TryInt64(leftIndexExpression, out var leftIndex) && SemanticConstants.TryInt64(rightIndexExpression, out var rightIndex)
                ? leftIndex == rightIndex
                : SemanticDefinitions.StructurallyEqual(leftIndexExpression, rightIndexExpression)));

    /// <summary>下标去掉宽度转换、沿单一定义的拷贝看进去（至多几层）。</summary>
    private static SemanticExpression BareIndex(SemanticExpression index, IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        for (var depth = 0; depth < 6; depth++)
        {
            switch (index)
            {
                case SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "truncate" } widened:
                    index = widened.Operand;
                    continue;
                case SemanticExpression.Local local
                    when definitions.TryGetValue(local.Id, out var defined)
                        && defined is SemanticExpression.Local or SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "truncate" }:
                    index = defined;
                    continue;
            }

            break;
        }

        return index;
    }

    /// <summary>
    /// 寄存器广播（<c>fmov v0.4s, #1.0</c>）本身没有类型，降层写进内存时先记成 <c>new Vector4(s, s, s, s)</c>。写到的地方
    /// （目标或它的首字段链往上）是一颗体积正好等于写宽、每个字段都是 4 字节 float 的值类型时，这次写就是那个类型的同一个广播：
    /// UIButtonImage 构造里 <c>add x9, x19, #0x118; str q0, [x9]</c> 是 <c>secondaryColor = new Color(1f, 1f, 1f, 1f)</c>。
    /// 只认各 lane 是同一个值的广播：别的打包值按构造实参的顺序不一定是内存布局。
    /// </summary>
    private static SemanticExpression? SplatAs(
        SemanticExpression target,
        SemanticExpression value,
        int width,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (value is not SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, CollectionItems.IsDefaultOrEmpty: true, Arguments: [var lane, ..] arguments } created
            || created.Type is not TypeConstraint.ManagedValue
            || lane.Type is not TypeConstraint.Float { Width: 32 }
            || !arguments.All(argument => ReferenceEquals(argument, lane)
                || argument is SemanticExpression.Constant { Value: float same } && lane is SemanticExpression.Constant { Value: float first } && same.Equals(first)))
        {
            return null;
        }

        for (SemanticExpression? current = target; current is not null;)
        {
            if (current.Type is TypeConstraint.ManagedValue { Type: { } slotType } slot
                && !TypeKey.SameDefinition(slotType, created.ObjectType)
                && lookup.UnboxedInstanceSize(slotType, context) == width
                && lookup.ValueTypeInstanceFields(slotType, context) is { Length: > 0 } fields
                && fields.Length == arguments.Length
                && fields.Select((field, index) => field.Offset == index * 4 && field.Type is TypeConstraint.Float { Width: 32 }).All(match => match))
            {
                return new SemanticExpression.NewObject(slotType, arguments, slot, created.Evidence);
            }

            current = current is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: { } owner } } receiver } field
                && lookup.FindInstanceField(owner, 0, context) is { } head
                && string.Equals(head.Key.Name, field.Key.Name, StringComparison.Ordinal)
                    ? receiver
                    : null;
        }

        return null;
    }


    /// <summary>值类型 <paramref name="owner"/> 未装箱布局里 [<paramref name="from"/>, <paramref name="to"/>) 这段字节不属于任何字段（对齐填充）。</summary>
    internal static bool IsPaddingRange(TypeKey owner, long from, long to, IInstanceFieldLookup lookup, TypeKey context)
    {
        if (lookup.UnboxedInstanceSize(owner, context) is not int size
            || to > size
            || lookup.CompleteUnboxedInstanceFields(owner, context) is not { } fields)
        {
            return false;
        }

        foreach (var (fieldOffset, field) in fields)
        {
            if (PaddingFieldBytes(field.Type, lookup, context) is not { } fieldWidth || fieldWidth <= 0)
            {
                return false;
            }

            if (from < fieldOffset + fieldWidth && fieldOffset < to)
            {
                return false;
            }
        }

        return true;
    }


    private static bool IsWholeStructLeftover(
        SemanticExpression? leftover,
        SemanticExpression value,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        IsLeftoverNoise(leftover, definitions)
        || leftover is not null
            && SemanticDefinitions.Deref(leftover, definitions).Type is TypeConstraint.Enum
            && !IsComponentOf(leftover, value, definitions)
        // 第二路是同一颗值的高位寄存器字（AAPCS64 两寄存器聚合的 x1/x2 一对）：这一对写的就是整颗 16 字节。
        // 两边是同一个局部时就是同一颗值；展开成定义再比，调用（`x0 = GetFirstAppLaunchDate()` 的 DateTime?）两次不算同一个值。
        || leftover is not null
            && RegisterLanes.TryLoadLane(SemanticDefinitions.Deref(leftover, definitions), out var laneSource, out var lane)
            && lane == 1
            && (SemanticDefinitions.StructurallyEqual(laneSource, value)
                || SemanticDefinitions.StructurallyEqual(
                    SemanticDefinitions.Deref(laneSource, definitions),
                    SemanticDefinitions.Deref(value, definitions)));


    /// <summary>
    /// 清零写进字段的值。枚举即使定型成 <c>ManagedValue</c> 也是整数（ECMA-335 II.14.3：唯一的实例字段 <c>value__</c>），
    /// 给 0 常量、发射时按字段类型落成成员名；结构体、引用是 <c>default</c>（赋给引用时发射成 null）。
    /// </summary>
    private static SemanticExpression ZeroValue(TypeConstraint type, IInstanceFieldLookup lookup, TypeKey context, EvidenceSet evidence) =>
        type is TypeConstraint.Float or TypeConstraint.Integer or TypeConstraint.Enum
            || type is TypeConstraint.ManagedValue { Type: { } key }
                && lookup.ValueTypeInstanceFields(key, context) is { } layout
                && ValueImageDecoding.IsEnumLayout(layout)
            ? new SemanticExpression.Constant(0L, type, evidence)
            : new SemanticExpression.RuntimeIntrinsic("Default", [], type, evidence);


    /// <summary>零常数这一路写了几个字节（按常数的位宽：xzr 8、wzr 4、q 寄存器 16）；不是零常数为 null。</summary>
    private static int? ZeroLaneBytes(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: var raw } && IsZeroBits(raw)
            ? expression.Type switch
            {
                TypeConstraint.Integer { Width: 32 or 64 or 128 } integer => integer.Width / 8,
                TypeConstraint.Float { Width: 32 or 64 or 128 } floating => floating.Width / 8,
                _ => null
            }
            : null;

    /// <summary>整颗值类型的存储（值类型局部 / 字段 / 元素，或值类型的 byref 形参）：它的值类型键；枚举、基元不算。</summary>
    private static TypeKey? WholeValueStorageType(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: { } key } when key.Namespace != "System" || key.Name is not ("Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr") => key,
            TypeConstraint.ManagedByRef { Type: { } key } when key.Namespace != "System" || key.Name is not ("Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double" or "IntPtr" or "UIntPtr") => key,
            _ => null
        };

    private static int? WideZeroBytes(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: var raw } || !IsZeroBits(raw))
        {
            return null;
        }

        return expression.Type switch
        {
            TypeConstraint.Integer { Width: 128 } => 16,
            TypeConstraint.Float { Width: 128 } => 16,
            _ => null
        };
    }

    private static bool IsZeroBits(object? value) => value switch
    {
        0 or 0L or 0UL or 0f or 0d => true,
        int number => number == 0,
        uint number => number == 0,
        long number => number == 0,
        ulong number => number == 0,
        float number => number == 0,
        double number => number == 0,
        _ => false
    };

    private static bool IsPendingReturnElement(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(expression, definitions) is SemanticExpression.Unknown { Reason: var reason }
        && LateHfaReturnElementFolding.Producer(reason) is not null;

    private static bool IsPlaceholder(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var value = SemanticDefinitions.Deref(expression, definitions);
        return value switch
        {
            SemanticExpression.Unknown => true,
            SemanticExpression.Constant { Value: null } => true,
            SemanticExpression.Constant { Value: 0 or 0L or 0UL or 0f or 0d } => true,
            SemanticExpression.Constant { Value: int integer } => integer == 0,
            SemanticExpression.Constant { Value: uint integer } => integer == 0,
            SemanticExpression.Constant { Value: long integer } => integer == 0,
            SemanticExpression.Constant { Value: ulong integer } => integer == 0,
            SemanticExpression.Constant { Value: float number } => number == 0,
            SemanticExpression.Constant { Value: double number } => number == 0,
            _ => false
        };
    }

    private static long? FieldOffsetInDeclaringType(SemanticExpression.Field field, IInstanceFieldLookup lookup, TypeKey context) =>
        lookup.ValueTypeInstanceFields(field.Key.DeclaringType, context) is { } fields
            ? fields.FirstOrDefault(candidate => candidate.Key.Name == field.Key.Name) is { } found ? found.Offset : null
            : lookup.InstanceFieldOffset(field.Key);

    private static bool TryResolveStoreTarget(
        SemanticExpression destination,
        long offset,
        SemanticExpression value,
        SemanticExpression? leftover,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        out SemanticExpression target,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors = null,
        HashSet<int>? boxedLocals = null,
        int accessBytes = 0,
        int writtenBytes = 0) =>
        TryResolveStoreTarget(
            destination,
            offset,
            value,
            leftover,
            definitions,
            lookup,
            context,
            evidence,
            out target,
            out _,
            cursors,
            boxedLocals,
            accessBytes,
            writtenBytes);

    private static bool TryResolveStoreTarget(
        SemanticExpression destination,
        long offset,
        SemanticExpression value,
        SemanticExpression? leftover,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        out SemanticExpression target,
        out long resolvedOffset,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors = null,
        HashSet<int>? boxedLocals = null,
        int accessBytes = 0,
        int writtenBytes = 0)
    {
        target = null!;
        var originalOffset = offset;
        var current = destination;
        if (WritebackFolding.TryPeelFieldAddress(
                destination,
                definitions,
                out var peeledOwner,
                out var peeledOffset))
        {
            current = peeledOwner;
            offset = originalOffset + peeledOffset;
        }
        else if (TryAddress(current, out var addressed, out var baked)
            || TryAddress(SemanticDefinitions.Deref(current, definitions), out addressed, out baked))
        {
            current = addressed;
            offset += baked;
        }

        resolvedOffset = offset;

        // 目的地**已经是数组元素**（`arr[i]`，字节游标那条路解出来的）：位移归零时它就是目标，
        // 不用再过一遍指针→元素的换算。
        if (current is SemanticExpression.ArrayElement existingElement && offset == originalOffset)
        {
            target = existingElement;
            return true;
        }

        if (ArrayAddressing.TryRectangularSlot(
                current,
                offset,
                definitions,
                lookup,
                context,
                out var array,
                out var index,
                out var column,
                out var fieldOffset,
                out var elementType)
            || ArrayAddressing.TrySlot(
                current,
                offset,
                definitions,
                lookup,
                context,
                out array,
                out index,
                out fieldOffset,
                out elementType,
                cursors))
        {
            // 元素是标量（整数 / 浮点 / 枚举）时，一次写正好是一个元素才是 `a[i] = v`：`str w8, [name, i, lsl #1]` 一次写两个 char，
            // 写成 name[i] = v 就漏了一个（静默错码）。按指令宽度判。
            // 非托管指针（如 int* Ptr）上存异类标量（如 float）是按位重解释（*(float*)(Ptr + i) = v），绝不能落成 int* 下标强转截断（Ptr[i] = (int)v）。
            var storeBytes = writtenBytes > 0 ? writtenBytes : accessBytes;
            if (!ScalarElementWidthAgrees(elementType, storeBytes)
                || (array.Type is TypeConstraint.NativePointer && !PointerScalarCategoryAgrees(elementType, value.Type)))
            {
                return false;
            }

            var slot = new SemanticExpression.ArrayElement(
                array,
                index,
                elementType,
                evidence,
                column);
            // 写进去的值本身就是元素类型的一颗结构体（`arr[i] = (ObscuredInt)0`，x0/x1 两寄存器）：
            // 那是整个元素，不是元素偏移 0 处的第一个字段。元素类型约束还没定成值类型时
            // 也按值的类型与元素键名对。
            // str q（16 字节、没有第二路）落在元素起点，且元素未装箱体积正好是这次写的宽度：
            // Color / Vector4 / Quaternion 都是这样。值这时往往还是 load.compound，
            // 类型对不上元素，不能因此收成偏移 0 的 .r / .x。
            // 写宽已知、比元素窄（tr LeanAudio 的 `str q0` 只写 28 字节 Keyframe 的前 16 字节）：只盖住元素开头那几个字段，写进去的
            // 别的值类型（这里是按四个 float 拼成的 Vector4）既不是整个元素，也不是偏移 0 上的第一个字段。以前按「值与元素都是值类型」
            // 收成 `keys[i] = (Keyframe)vector4`，把后面已写好的字段一并盖掉。不收，留给按叶子字段切的 SliceLeftoverStores。
            if (fieldOffset == 0
                && accessBytes > 0
                && value.Type is TypeConstraint.ManagedValue { Type: var narrowValue }
                && ArrayAddressing.ElementKey(elementType) is { } narrowKey
                && !TypeKey.SameDefinition(narrowValue, narrowKey)
                && lookup.UnboxedInstanceSize(narrowKey, context) is int elementBytes
                && accessBytes < elementBytes)
            {
                return false;
            }

            var coversWholeElement = fieldOffset == 0
                && accessBytes > 0
                && ArrayAddressing.ElementKey(elementType) is { } coveredKey
                && lookup.UnboxedInstanceSize(coveredKey, context) == accessBytes;
            // 指令的写宽比元素窄、值又是别种值类型：写的是元素开头的成员（`stur w10, [x0, #38]` 把 Range 写进 6 字节
            // `(Range, bool, bool)` 的 Item1），下面「值与元素都是值类型」不能把它算成整颗。
            // 写宽不知道时看值的体积：`colorKeys[i] = color`，Color 比 GradientColorKey 短，写的是它开头的成员（CS0029，整颗写也把 time 算进去了）。
            var narrowerValue = fieldOffset == 0
                && value.Type is TypeConstraint.ManagedValue { Type: var writtenValue }
                && ArrayAddressing.ElementKey(elementType) is { } writtenKey
                && !TypeKey.SameDefinition(writtenValue, writtenKey)
                && lookup.UnboxedInstanceSize(writtenKey, context) is { } writtenElement
                && (writtenBytes > 0
                    ? writtenBytes < writtenElement
                    : lookup.UnboxedInstanceSize(writtenValue, context) is { } writtenSize && writtenSize < writtenElement);
            var wholeElement = coversWholeElement || fieldOffset == 0 && !narrowerValue
                && (leftover is not null
                    && !IsLeftoverNoise(leftover, definitions)
                    && value.Type is TypeConstraint.ManagedValue
                    || TypeConstraintShape.Same(value.Type, elementType)
                    || value.Type is TypeConstraint.ManagedValue
                        && elementType is TypeConstraint.ManagedValue
                    || value.Type is TypeConstraint.ManagedValue { Type: { } valueKey }
                        && ArrayAddressing.ElementKey(elementType) is { } elementKeyForValue
                        && TypeKey.SameDefinition(elementKeyForValue, valueKey)
                    // 第二路是同一个值的高字：x0/x1 一对写的就是整颗 16 字节元素，
                    // 值的类型此时还没定下来也一样。
                    || leftover is not null
                        && RegisterLanes.TryLoadLane(
                            SemanticDefinitions.Deref(leftover, definitions),
                            out var laneSource,
                            out var laneIndex)
                        && laneIndex == 1
                        && SemanticDefinitions.StructurallyEqual(laneSource, value));
            if (wholeElement)
            {
                target = slot;
                return true;
            }

            // 只有内联值类型数组元素才有元素内字段偏移；引用类型数组槽里存的是 8 字节对象指针，不可直接按字段偏移下钻。
            if (elementType is TypeConstraint.ManagedValue
                && ArrayAddressing.ElementKey(elementType) is { } elementKey
                && InstanceOffsetFields.Resolve(
                    elementKey,
                    fieldOffset,
                    slot,
                    lookup,
                    context,
                    evidence,
                    narrowerValue && value.Type is TypeConstraint.ManagedValue { Type: var memberType } ? memberType : null) is { } component)
            {
                // 非托管指针（如 SimulationMessage* message）越过结构体尾部访问变长负载区（message[1].Capacity 实为 float 载荷）：
                // 若解出的字段标量类别与写入值矛盾（int 字段写入 float），拒绝当成结构体字段写，留给指针按位重解释。
                if (array.Type is TypeConstraint.NativePointer && !PointerScalarCategoryAgrees(component.Type, value.Type))
                {
                    return false;
                }

                target = component with
                {
                    Evidence = UnknownMemoryProof.ForField(
                        component.Evidence,
                        slot,
                        elementKey,
                        fieldOffset,
                        component.Type,
                        lookup,
                        context,
                        accessBytes,
                        component.Key.Name)
                };
                return true;
            }

            // 元素本身是一个标量（int[]、float[]、引用数组）、这次写又比它宽：写的是从这颗起的几颗相邻元素
            // （`movi v0.2s, #2; stur d0, [arr, #0x24]` 是 `arr[1] = 2; arr[2] = 2;`）。收成这一颗就把后面那几颗的写丢了
            // （game_9 Player.ResetValues，静默错码）。不认，留给按叶子逐元素切的那一路（切不开就留成看得见的写）。
            if (fieldOffset == 0
                && Math.Max(accessBytes, writtenBytes) is > 0 and var wide
                && ScalarElementBytes(elementType, lookup, context) is { } scalarBytes
                && wide > scalarBytes)
            {
                return false;
            }

            if (fieldOffset == 0)
            {
                target = slot;
                return true;
            }

            return false;
        }

        if (TryResolveDestination(
                destination,
                originalOffset,
                definitions,
                lookup,
                context,
                evidence,
                boxedLocals ?? [],
                out var field))
        {
            // 写进去的是一颗值类型整值，同偏移解到的却是另一种值类型的字段（外层结构体：SyncData 开头就是 Position）：
            // 目标是里层类型对得上的那个字段。按外层收是类型错的整颗写——sa TransformSyncer.OnDeserialize 的
            // `stp s8, s10` 写 Position 的 x、y，曾收成 `m_currentSyncData = (SyncData)position`。里层没有这种字段时照旧。
            var inner = field;
            for (var depth = 0;
                 depth < 4
                 && value.Type is TypeConstraint.ManagedValue { Type: { } valueKey }
                 && inner.Type is TypeConstraint.ManagedValue { Type: { } innerKey }
                 && !TypeKey.SameDefinition(valueKey, innerKey)
                 && InstanceOffsetFields.Resolve(innerKey, 0, inner, lookup, context, evidence, valueKey)
                     is { Type: TypeConstraint.ManagedValue } nested;
                 depth++)
            {
                inner = nested;
            }

            // 写进去的是一枚引用，同偏移解到的却是值类型字段：结构体逐段拷的第一段（`List<T>.Enumerator` 按 `_list`、`_index`、`_version` 拆开搬），写的是它开头的引用成员。
            // 落成整颗字段不光类型错，这次写还会把字段提回的局部定成 List<T>（g4 JSONArray.get_Children 的 `list._current = …; list.MoveNext()`）。
            if (value.Type is TypeConstraint.ManagedReference && LeadingReferenceMember(field, lookup, context) is { } member)
            {
                field = member;
            }

            // 写宽比里层字段宽就不往里落：多出来的字节不属于那个字段。值的类型可能来自「宽读命名成首字段」：g3 DebugLogMessageListItem.Initialize
            // 的 `ldp q1, q0` 整块读 LogMessage、`stur q1` 写回，q1 被叫成 `logMessage.logType`，落到 4 字节的 logType 上，后 8 字节的 time 整个丢了。
            if (value.Type is TypeConstraint.ManagedValue { Type: { } wanted }
                && inner.Type is TypeConstraint.ManagedValue { Type: { } landed }
                && TypeKey.SameDefinition(wanted, landed)
                && !(accessBytes > 0 && lookup.UnboxedInstanceSize(landed, context) is { } landedSize && accessBytes > landedSize))
            {
                field = inner;
            }

            target = field with
            {
                Evidence = UnknownMemoryProof.ForField(
                    field.Evidence,
                    destination,
                    field.Key.DeclaringType,
                    originalOffset,
                    field.Type,
                    lookup,
                    context,
                    accessBytes,
                    field.Key.Name)
            };
            return true;
        }

        return false;
    }

    /// <summary>值类型字段开头那个引用成员（沿首字段往里走）；开头不是引用就没有。</summary>
    private static SemanticExpression.Field? LeadingReferenceMember(SemanticExpression.Field field, IInstanceFieldLookup lookup, TypeKey context)
    {
        var current = field;
        for (var depth = 0; depth < 4; depth++)
        {
            if (current.Type is not TypeConstraint.ManagedValue { Type: var type }
                || lookup.ValueTypeInstanceFields(type, context) is not { Length: > 0 } fields)
            {
                return null;
            }

            var first = fields.MinBy(item => item.Offset)!;
            current = new SemanticExpression.Field(first.Key, current, false, first.Type, field.Evidence);
            if (first.Type is TypeConstraint.ManagedReference)
            {
                return current;
            }
        }

        return null;
    }

    private static bool TryResolveDestination(
        SemanticExpression destination,
        long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey context,
        EvidenceSet evidence,
        HashSet<int> boxedLocals,
        out SemanticExpression.Field field)
    {
        field = default!;
        var extra = offset;
        var current = destination;
        long baked = 0;
        SemanticExpression? matchedAddress = null;
        if (TryAddress(current, out var addressed, out baked))
        {
            matchedAddress = current;
            current = addressed;
            offset += baked;
        }
        else if (TryAddress(
                     SemanticDefinitions.Deref(current, definitions),
                     out addressed,
                     out baked))
        {
            matchedAddress = SemanticDefinitions.Deref(current, definitions);
            current = addressed;
            offset += baked;
        }

        offset = InstanceOffsetFields.UnboxStackOffset(current, offset, boxedLocals);

        if (OwnerType(current, definitions, context, lookup) is { } owner)
        {
            var receiver = TypedReceiver(
                PreferNamedReceiver(destination, definitions) ?? current,
                owner);
            if (InstanceOffsetFields.Resolve(
                    owner,
                    offset,
                    receiver,
                    lookup,
                    context,
                    evidence) is { } resolved)
            {
                field = resolved;
                return true;
            }

            // writeback 把指针停在引用字段上；随后 store 的 extra 可能是同一
            // 对象上另一个字段的绝对偏移（bool 打在指针字段前面，149 < 152）。
            // 相对位移对不上、且 extra 落在 writeback 指针之前时才退回绝对偏移。
            // ptr.add 仍只走相对：16+8=24，不能把 extra=8 偷成别的字段。
            if (IsWritebackAddress(matchedAddress)
                && extra > 0
                && extra < baked
                && InstanceOffsetFields.Resolve(
                    owner,
                    extra,
                    receiver,
                    lookup,
                    context,
                    evidence) is { } absolute)
            {
                field = absolute;
                return true;
            }
        }

        return TryResolveStaticDestination(
            current,
            offset,
            definitions,
            lookup,
            context,
            evidence,
            out field);
    }

    /// <summary>
    /// <c>klass-&gt;static_fields + off</c>。写屏障经常是
    /// <c>call.unknown(load.unknown(typeof(T), static_fields), value)</c>，
    /// 源码就是一次静态字段赋值。
    /// </summary>
    private static bool TryResolveStaticDestination(
        SemanticExpression destination,
        long offset,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        TypeKey? context,
        EvidenceSet evidence,
        out SemanticExpression.Field field)
    {
        field = default!;
        if (lookup is not IStaticFieldLookup staticLookup)
        {
            return false;
        }

        var current = SemanticDefinitions.Deref(destination, definitions);
        var fieldOffset = offset;
        if (staticLookup.StaticFieldsDisplacement is not null)
        {
            if (RuntimeStructureQueries.TryStaticStorageOwner(
                    current,
                    definitions,
                    staticLookup,
                    context) is { } owner)
            {
                return TryStaticField(
                    staticLookup,
                    lookup,
                    owner,
                    fieldOffset,
                    context,
                    evidence,
                    out field);
            }

            if (current is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: >= 2
                } load
                && TryConstant(load.Arguments[1], out var extra)
                && RuntimeStructureQueries.TryStaticStorageOwner(
                    load.Arguments[0],
                    definitions,
                    staticLookup,
                    context) is { } nested)
            {
                return TryStaticField(
                    staticLookup,
                    lookup,
                    nested,
                    fieldOffset + extra,
                    context,
                    evidence,
                    out field);
            }
        }

        return false;
    }

    private static bool TryStaticField(
        IStaticFieldLookup statics,
        IInstanceFieldLookup instances,
        TypeKey owner,
        long offset,
        TypeKey? context,
        EvidenceSet evidence,
        out SemanticExpression.Field field)
    {
        if (InstanceOffsetFields.ResolveStatic(
                statics,
                instances,
                owner,
                offset,
                context,
                evidence) is not { } resolved)
        {
            field = default!;
            return false;
        }

        field = resolved;
        return true;
    }

    /// <summary>
    /// 标量数组字节游标上的常量位移写。值不能比元素宽（一次 <c>str x</c> 写四个 char 不是元素写），
    /// 寄存器里抬到 32 位的窄写放行。
    /// </summary>
    private static SemanticStatement? TryScalarCursorStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, ArrayByteCursor>? cursors)
    {
        // 位移 0 的写（`strh wzr, [x24]`）降层只给值和基址两个实参，与 TryParseStore 同一口径。
        long offset = 0;
        if (cursors is null
            || statement is not SemanticStatement.StoreIntrinsic { Name: "store.unknown", Arguments.Length: 2 or 3 } store
            || store.Arguments[1] is not SemanticExpression.Local
            || store.Arguments.Length == 3 && !SemanticConstants.TryInt64(store.Arguments[2], out offset)
            || RuntimeStructureQueries.TryScalarCursorElement(store.Arguments[1], store.Evidence, cursors, offset)
                is not SemanticExpression.ArrayElement element
            || FrameSlotPromotion.Width(element.Type) is not { } elementSize
            || (store.AccessWidth > 0 && store.AccessWidth > elementSize))
        {
            return null;
        }

        var value = store.Arguments[0];
        if (FrameSlotPromotion.Width(value.Type) is { } valueSize && valueSize > Math.Max(4, elementSize))
        {
            return null;
        }

        return new SemanticStatement.Assign(element, value, store.Evidence);
    }

    private static bool IsDuplicateFieldWrite(
        ImmutableArray<SemanticStatement>.Builder statements,
        FoldedStore replacement)
    {
        if (statements.Count == 0
            || replacement.Statements.Length != 1
            || replacement.Statements[0] is not SemanticStatement.Assign next
            || statements[^1] is not SemanticStatement.Assign previous
            || !Equals(previous.Value, next.Value))
        {
            return false;
        }

        return (previous.Target, next.Target) switch
        {
            (SemanticExpression.Field left, SemanticExpression.Field right) =>
                left.IsStatic == right.IsStatic
                && SameInstanceField(left.Key, right.Key)
                && SameReceiver(left.Receiver, right.Receiver),
            (SemanticExpression.ArrayElement left, SemanticExpression.ArrayElement right) =>
                SameReceiver(left.Array, right.Array)
                && Equals(left.Index, right.Index)
                && Equals(left.Second, right.Second),
            _ => false
        };
    }

    private static bool SameInstanceField(FieldKey left, FieldKey right) =>
        left.Name == right.Name
        && TypeKey.SameDefinition(left.DeclaringType, right.DeclaringType);

    /// <summary>
    /// 写进的宿主带上字段所属的类型。值类型局部本身就是那块存储（帧槽恢复出来的 <c>t</c>），字段直接写在它身上，
    /// 仍是值；只有拿着地址的寄存器 / 形参才是指向宿主的引用。
    /// </summary>
    /// <remarks>
    /// 接收者本身是类型形参 T、宿主是它的类约束（<see cref="LayoutKey"/>）时不改：约束类的成员在 T 上直接可见（<c>pooled.position</c>），
    /// 改成约束类会让发射端以为这里要把 T 转过去，写出 <c>((Base&lt;T&gt;)(object)pooled).position</c>。
    /// </remarks>
    private static SemanticExpression TypedReceiver(SemanticExpression expression, TypeKey owner) =>
        expression switch
        {
            { Type: TypeConstraint.ManagedReference { Type: { } parameter } }
                when FactDbSemanticAdapters.IsBareTypeParameter(parameter) && !parameter.Equals(owner) => expression,
            SemanticExpression.Local { Type: TypeConstraint.ManagedValue } local => local with
            {
                Type = new TypeConstraint.ManagedValue(owner, local.Evidence)
            },
            SemanticExpression.Local local => local with
            {
                Type = new TypeConstraint.ManagedReference(owner, local.Evidence)
            },
            SemanticExpression.Parameter parameter => parameter with
            {
                Type = new TypeConstraint.ManagedReference(owner, parameter.Evidence)
            },
            _ => expression
        };

    /// <summary>
    /// 顺着地址表达式走到局部/参数就停，不跟进 <c>new T()</c>。
    /// writeback 局部（<c>x = store_writeback(obj, off)</c>）要回到 obj。
    /// 值类型局部是存储本身：<c>t = v; t.z = …</c> 改的是拷贝 t，不能顺着拷贝走到 v
    /// （DOTweenAnimation 把装箱用的栈槽写成了 <c>vector.z = …</c>）；拿着地址的指针拷贝才是同一块。
    /// </summary>
    private static SemanticExpression? PreferNamedReceiver(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = expression;
        for (var depth = 0; depth < 6 && current is not null; depth++)
        {
            switch (current)
            {
                case SemanticExpression.Local local
                    when definitions.TryGetValue(local.Id, out var definition)
                    && TryAddress(definition, out var addressed, out _):
                    current = addressed;
                    continue;
                case SemanticExpression.Local local
                    when local.Type is not TypeConstraint.ManagedValue
                    && definitions.TryGetValue(local.Id, out var definition)
                    && definition is SemanticExpression.Local or SemanticExpression.Parameter:
                    current = definition;
                    continue;
                case SemanticExpression.Local or SemanticExpression.Parameter:
                    return current;
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: WritebackFolding.StoreWriteback
                        or WritebackFolding.AddressWriteback
                        or "ptr.add"
                        or "arm64.add",
                    Arguments.Length: >= 1
                } intrinsic:
                    current = TryAddress(intrinsic, out var peeled, out _)
                        ? peeled
                        : intrinsic.Arguments[0];
                    continue;
                case SemanticExpression.Binary { Operator: "+" or "add" } binary
                    when TryAddress(binary, out var sum, out _):
                    current = sum;
                    continue;
                default:
                    return null;
            }
        }

        return current is SemanticExpression.Local or SemanticExpression.Parameter
            ? current
            : null;
    }

    /// <summary>
    /// 把"地址表达式"剥成 <c>(宿主, 常量偏移)</c>。
    ///
    /// **递归剥到底**：写回（`str x,[x19,#0x28]!` 之后 <c>x19 = this + 0x28</c>）、
    /// 指针加、指针加常量、常量减都累积进同一个偏移——`ldr/str` 打在
    /// <c>this + 196</c> 之上再 <c>-4</c> 的访存，合起来才是字段 192。
    /// 只剥一层就会把 196 当成字段偏移（实测产物里 `store.compound(this, 196L)`
    /// 这类残留多半就是这么来的）。判据只有指针算术本身，与脚本、Unity 版本无关。
    /// </summary>
    internal static bool TryAddress(
        SemanticExpression expression,
        out SemanticExpression owner,
        out long offset)
    {
        var current = expression;
        var total = 0L;
        var peeled = false;
        for (var depth = 0; depth < 8; depth++)
        {
            if (!TryPeelAddressStep(ref current, ref total))
            {
                break;
            }

            peeled = true;
        }

        owner = current;
        offset = total;
        return peeled;
    }

    /// <summary>剥掉一层地址算术，把常量折进 <paramref name="total"/>。</summary>
    private static bool TryPeelAddressStep(ref SemanticExpression current, ref long total)
    {
        switch (current)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when TryConstant(binary.Right, out var addedRight):
                total += addedRight;
                current = binary.Left;
                return true;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when TryConstant(binary.Left, out var addedLeft):
                total += addedLeft;
                current = binary.Right;
                return true;
            case SemanticExpression.Binary { Operator: "-" or "sub" } binary
                when TryConstant(binary.Right, out var subtracted):
                total -= subtracted;
                current = binary.Left;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: WritebackFolding.StoreWriteback
                    or WritebackFolding.AddressWriteback
                    or "ptr.add"
                    or "arm64.add",
                Arguments.Length: >= 2
            } add when TryConstant(add.Arguments[1], out var intrinsicOffset):
                total += intrinsicOffset;
                current = add.Arguments[0];
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } swapped when TryConstant(swapped.Arguments[0], out var swappedOffset):
                total += swappedOffset;
                current = swapped.Arguments[1];
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 字段按哪个类型的布局排：类型形参按它的类约束（共享实现里 T 上的字段访问就是按约束类的布局编的，见
    /// <see cref="IInstanceFieldLookup.ConstraintClassOf"/>；<c>where T : Enum</c> 的实参可以是值类型，不算），与
    /// <c>AccessPathResolver.ObjectLayoutOwner</c> 同一条。以前这一趟把形参一律排除，带类约束的 T 上的写解不出宿主
    /// （UIElements <c>PointerEventBase&lt;T&gt;.GetPooled</c> 里 Vector2 写进 Vector3 字段开头那几句）。
    /// 没有类约束的形参照旧排除——它的布局说不清。
    /// </summary>
    private static TypeKey? LayoutKey(TypeKey key, IInstanceFieldLookup? lookup) =>
        FactDbSemanticAdapters.IsBareTypeParameter(key)
        && lookup?.ConstraintClassOf(key) is { } constraint
        && constraint is not { Namespace: "System", Name: "Enum" }
            ? constraint
            : IsOpenTypeParameter(key) ? null : key;

    private static bool IsOpenTypeParameter(TypeKey key) =>
        key.Assembly.Length == 0
        && key.Namespace.Length == 0
        && (key.Name == "T"
            || key.Name.StartsWith("T", StringComparison.Ordinal)
                && int.TryParse(key.Name.AsSpan(1), out _));

    private static TypeKey? FieldOwnerKey(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: { } key } => key,
            TypeConstraint.ManagedByRef { Type: { } key } => key,
            _ => null
        };

    private static string? PropertyStem(string name)
    {
        if (name.StartsWith("get_", StringComparison.Ordinal) && name.Length > 4)
        {
            return name[4..];
        }

        return string.IsNullOrEmpty(name) ? null : name;
    }

    private static TypeKey? ClosedFieldOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? context,
        IInstanceFieldLookup lookup)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is SemanticExpression.Field { Receiver: { } fieldReceiver } field
            && OwnerType(fieldReceiver, definitions, context, lookup) is { } fieldOwner
            && lookup.FindInstanceFieldByName(fieldOwner, field.Key.Name, context) is { } named
            && FieldOwnerKey(named.Type) is { } fromField
            && LayoutKey(fromField, lookup) is { } fieldLayout)
        {
            return fieldLayout;
        }

        if (current is SemanticExpression.Call { Receiver: { } callReceiver } call
            && PropertyStem(call.Method?.Name ?? call.DisplayName) is { } stem
            && OwnerType(callReceiver, definitions, context, lookup) is { } callOwner
            && lookup.FindInstanceFieldByName(callOwner, stem, context) is { } property
            && FieldOwnerKey(property.Type) is { } fromProperty
            && LayoutKey(fromProperty, lookup) is { } propertyLayout)
        {
            return propertyLayout;
        }

        return null;
    }

    private static TypeKey? OwnerType(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        TypeKey? context,
        IInstanceFieldLookup? lookup = null)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        // 按值在寄存器里传的小结构体形参不是地址：经它的写是经首个寄存器字里的指针写（`span[i] = v`），不是写它自己的字段（见 UnknownLoadFolding.IsRegisterPassedValue）。
        if (RuntimeStructureQueries.IsRegisterPassedValue(current, lookup, context))
        {
            return null;
        }

        var declared = current switch
        {
            SemanticExpression.NewObject created => created.ObjectType,
            SemanticExpression.Field { Type: TypeConstraint.ManagedValue { Type: { } value } } => value,
            SemanticExpression.Field { Type: TypeConstraint.ManagedReference { Type: { } reference } } => reference,
            { Type: TypeConstraint.ManagedReference { Type: { } type } } => type,
            { Type: TypeConstraint.ManagedValue { Type: var type } } when type is { } valueType => valueType,
            SemanticExpression.RuntimeIntrinsic intrinsic
                when FactDbVirtualDispatchResolver.TryParseTypeUsageName(
                    intrinsic.Name,
                    out var assembly,
                    out var fullName) =>
                FactDbVirtualDispatchResolver.TypeKeyFromFullName(assembly, fullName),
            _ => (TypeKey?)null
        };
        var typed = declared is { } candidate ? LayoutKey(candidate, lookup) : null;
        // List<T>.Find 的共享实例声明返回 object。谓词是 Predicate<T> 时，
        // 写进这个结果的字段属于 T，不是 System.Object。
        if (current is SemanticExpression.Call elementCall
            && (typed is null || IsBareObject(typed))
            && SharedGenericUseFolding.RecoverCollectionElement(elementCall, definitions) is { } element)
        {
            return element;
        }

        if (typed is not null)
        {
            return typed;
        }

        if (lookup is not null
            && ClosedFieldOwner(expression, definitions, context, lookup) is { } closed)
        {
            return closed;
        }

        return current is SemanticExpression.Parameter { Index: -1 }
            && context is { Name.Length: > 0 }
            ? context
            : null;
    }

    private static bool IsBareObject(TypeKey? type) =>
        type is { Name: "Object", Namespace: "System" or "" };

    private static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(expression, out value);
}
