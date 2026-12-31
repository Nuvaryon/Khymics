using System.Collections.Generic;
using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record WritebackFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 折掉字段写入后的 GC 写屏障，并把 writeback 地址上的再读收成字段。
///
/// ARM64 上 il2cpp 写托管引用字段常是 <c>str Xt,[Xn,#off]!</c>：值半已经降成
/// <c>this._field = v</c>，基址半却落成 <c>arm64.address_writeback</c> /
/// <c>arm64.store_writeback</c>。随后的 <c>Il2CppCodeGenWriteBarrier</c> 没有
/// runtime-facts 时就是 <c>call.unknown(writeback, value)</c>。源码里没有写屏障，
/// 它只是运行期簿记；<see cref="DeadLocalElimination"/> 又故意不删 <c>call.*</c>
/// （要保住没解析到名字的 <c>.ctor</c>），于是屏障和 writeback 局部一起留下。
///
/// 判据：
/// 1. <c>call.unknown</c> / <c>call.indirect</c> / <c>il2cpp.write_barrier</c>
///    的某一个实参是 writeback 地址，没有 <c>metadata.method</c>——那才是写屏障，
///    不是普通调用。Goto 方法里同一个局部可能先被 Unknown 占位再被 writeback
///    赋值，ABI 占位实参也可能还挂在调用上，这两处都按形状认，不要求单赋值、
///    不卡死 2–3 个实参；
    /// 2. <c>load.unknown(writeback)</c> 收成与之配对的字段。
    ///    <c>store_writeback</c> 配最近的前一次字段写；<c>address_writeback</c>
    ///    配最近的后一次字段写（写屏障跟在那次写后面）。
    /// 3. 两实参 <c>store_writeback(ToPointer(arr)+off, 32)</c> 是跳过
    ///    <c>kIl2CppSizeOfArray</c> 的地址递推，值半已经是旁边的元素写。
    ///    收成 <c>ptr.add</c>，负位移的 <c>sub sp</c> 不动。
    /// </summary>
public static class WritebackFolding
{
    public const string AddressWriteback = "arm64.address_writeback";
    public const string StoreWriteback = "arm64.store_writeback";

    /// <summary>
    /// 前变址访存留下的基址（<c>strb wzr, [x8, #16]!</c> 之后的 x8）只是原基址加一个常数。经它的读写直接写成原基址的位移，
    /// 后面按基址类型找字段的各趟就不用每趟都认一遍写回。只认有托管类型的稳定基址（形参，或只写一次的局部），
    /// 只写一次的写回局部：还在往前走的是游标，归游标那几趟。
    /// </summary>
    internal static SemanticMethod RebaseAccesses(SemanticMethod method)
    {
        var assigned = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .ToList();
        var uncovered = DefinitionCoverage.Uncovered(method);
        var byRef = SemanticDefinitions.ByRefArguments(method);
        var excluded = new HashSet<int>(uncovered);
        excluded.UnionWith(byRef);
        foreach (var node in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLoc })
            {
                excluded.Add(addrLoc.Id);
            }
            else if (node is SemanticExpression.Lambda lambda && !lambda.Body.IsDefaultOrEmpty)
            {
                foreach (var loc in lambda.Body.SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
                {
                    excluded.Add(loc.Id);
                }
            }
        }

        var counts = assigned
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .ToDictionary(group => group.Key, group => group.Count());
        var rebased = new Dictionary<int, (SemanticExpression Base, long Step)>();
        foreach (var assign in assigned)
        {
            if (assign is
                {
                    Target: SemanticExpression.Local target,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: AddressWriteback or StoreWriteback,
                        Arguments: [var written, var step]
                    }
                }
                && counts[target.Id] == 1
                && !excluded.Contains(target.Id)
                && TryConstant(step, out var distance)
                && ((written.Type is TypeConstraint.ManagedReference or TypeConstraint.ManagedByRef
                        && !ManagedArrayType.IsArray(written.Type))
                    || distance > 0)
                && (written is SemanticExpression.Parameter
                    || written is SemanticExpression.Local { Id: var source } && counts.GetValueOrDefault(source) == 1 && !excluded.Contains(source)))
            {
                rebased[target.Id] = (written, distance);
            }
        }

        var changed = false;
        var blocks = method.Blocks.Select(block =>
        {
            var statements = block.Statements.Select(statement =>
            {
                var next = Rebase(statement);
                changed |= !ReferenceEquals(next, statement);
                return next;
            }).ToImmutableArray();
            return block with { Statements = statements };
        }).ToList();
        return changed ? SemanticReachability.WithBlocks(method, blocks) : method;

        bool TryInlineOrLocalRebase(SemanticExpression address, out (SemanticExpression Base, long Step) resolved)
        {
            if (address is SemanticExpression.Local local && rebased.TryGetValue(local.Id, out resolved))
            {
                return true;
            }

            if (address is SemanticExpression.RuntimeIntrinsic
                {
                    Name: AddressWriteback or StoreWriteback,
                    Arguments: [var inlineBase, var inlineStep]
                }
                && TryConstant(inlineStep, out var inlineDistance)
                && inlineDistance > 0
                && (inlineBase is SemanticExpression.Parameter
                    || inlineBase is SemanticExpression.Local { Id: var src } && counts.GetValueOrDefault(src) == 1 && !excluded.Contains(src)))
            {
                resolved = (inlineBase, inlineDistance);
                return true;
            }

            resolved = default;
            return false;
        }

        SemanticStatement Rebase(SemanticStatement statement)
        {
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments.Length: >= 2 } store)
            {
                var hasOffset = store.Arguments.Length >= 3 && TryConstant(store.Arguments[^1], out _);
                var at = hasOffset ? store.Arguments.Length - 2 : store.Arguments.Length - 1;
                if (TryInlineOrLocalRebase(store.Arguments[at], out var target))
                {
                    TryConstant(store.Arguments[^1], out var displacement);
                    var total = target.Step + (hasOffset ? displacement : 0);
                    return store with
                    {
                        Arguments =
                        [
                            .. store.Arguments[..at],
                            target.Base,
                            new SemanticExpression.Constant(total, new TypeConstraint.Integer(64, Signedness.Signed, store.Evidence), store.Evidence)
                        ]
                    };
                }
            }

            return SemanticExpressionRewrite.Statement(statement, expression =>
                expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var addr, .. var rest] } load
                && rest.Length <= 1
                && TryInlineOrLocalRebase(addr, out var target)
                && (rest.Length == 0 || TryConstant(rest[0], out _))
                    ? load with
                    {
                        Arguments =
                        [
                            target.Base,
                            new SemanticExpression.Constant(
                                target.Step + (rest.Length == 1 && TryConstant(rest[0], out var displacement) ? displacement : 0),
                                new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence),
                                load.Evidence)
                        ]
                    }
                    : expression);
        }
    }

    /// <summary>
    /// 晚趟写屏障、状态机与数组游标均已归约完毕后，任何残留的正偏移二元 <c>arm64.store_writeback(basis, offset)</c>
    /// （<c>offset &gt; 0</c>，绝非负偏移开栈）的值半早已独立落为内存写，该表达式语义恒等于更新后地址 <c>ptr.add(basis, offset)</c>，
    /// 同时顺带折叠嵌套在 <c>load.unknown</c> / <c>store.unknown</c> 基址上的常量位移，彻底消除裸 <c>arm64.store_writeback</c> 残留。
    /// </summary>
    public static SemanticMethod LowerSurvivingPositiveStoreWritebacks(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var changed = false;
        var blocks = method.Blocks.Select(block =>
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            foreach (var stmt in block.Statements)
            {
                var next = SemanticExpressionRewrite.Statement(stmt, expr =>
                {
                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: StoreWriteback,
                            Arguments: [var basis, var immediate]
                        } wb
                        && TryConstant(immediate, out var offset)
                        && offset > 0)
                    {
                        return new SemanticExpression.RuntimeIntrinsic(
                            "ptr.add",
                            [basis, immediate],
                            wb.Type,
                            wb.Evidence);
                    }

                    if (expr is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: [var loadBase, var disp]
                        } load
                        && TryConstant(disp, out var d2)
                        && TryExtractPositivePtrAdd(loadBase, definitions, out var rootBase, out var d1))
                    {
                        return load with
                        {
                            Arguments =
                            [
                                rootBase,
                                new SemanticExpression.Constant(d1 + d2, new TypeConstraint.Integer(64, Signedness.Signed, load.Evidence), load.Evidence)
                            ]
                        };
                    }

                    return expr;
                });

                if (next is SemanticStatement.StoreIntrinsic
                    {
                        Name: "store.unknown" or "store.compound",
                        Arguments.Length: >= 3
                    } store
                    && TryConstant(store.Arguments[^1], out var sd2)
                    && TryExtractPositivePtrAdd(store.Arguments[^2], definitions, out var sRoot, out var sd1))
                {
                    next = store with
                    {
                        Arguments =
                        [
                            .. store.Arguments[..^2],
                            sRoot,
                            new SemanticExpression.Constant(sd1 + sd2, new TypeConstraint.Integer(64, Signedness.Signed, store.Evidence), store.Evidence)
                        ]
                    };
                }

                changed |= !ReferenceEquals(next, stmt);
                builder.Add(next);
            }

            return block with { Statements = builder.MoveToImmutable() };
        }).ToList();

        return changed ? SemanticReachability.WithBlocks(method, blocks) : method;

        static bool TryExtractPositivePtrAdd(
            SemanticExpression address,
            IReadOnlyDictionary<int, SemanticExpression> defs,
            out SemanticExpression root,
            out long step)
        {
            var resolved = address is SemanticExpression.Local loc && defs.TryGetValue(loc.Id, out var def)
                ? def
                : address;
            if (resolved is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ptr.add" or StoreWriteback or AddressWriteback,
                    Arguments: [var innerBase, var delta]
                }
                && TryConstant(delta, out step)
                && step > 0
                && innerBase is SemanticExpression.Local or SemanticExpression.Parameter)
            {
                root = innerBase;
                return true;
            }

            root = null!;
            step = 0;
            return false;
        }
    }

    /// <summary>
    /// 64 位 il2cpp 里 List/Stack 紧跟对象头的三槽：<c>_items</c>/<c>_array</c>@16、
    /// <c>_size</c>/<c>_count</c>@24、<c>_version</c>@28。writeback 基址若已经是
    /// 其中一颗字段，<c>address_writeback(list._version, -12)</c> 就是
    /// <c>list+16</c>（<c>_items</c>）。布局来自 runtime，不绑脚本。
    /// </summary>
    internal static bool TryKnownInstanceOffset(FieldKey field, out long offset) =>
        TryKnownInstanceOffset(field, out offset, lookup: null, pointerSize: 8);

    internal static bool TryKnownInstanceOffset(
        FieldKey field,
        out long offset,
        IInstanceFieldLookup? lookup,
        int pointerSize)
    {
        if (!IsKnownListOrStackType(field.DeclaringType))
        {
            offset = -1;
            return false;
        }

        if (lookup?.InstanceFieldOffset(field.DeclaringType, field, field.DeclaringType) is { } metaOffset and >= 0)
        {
            offset = metaOffset;
            return true;
        }

        var (itemsOffset, sizeOffset, versionOffset) = CollectionCountFolding.ResolveListOffsets(lookup, pointerSize);
        offset = field.Name switch
        {
            "_items" or "_array" => itemsOffset,
            "_size" or "_count" => sizeOffset,
            "_version" => versionOffset,
            _ => -1
        };
        return offset >= 0;
    }

    private static bool IsKnownListOrStackType(TypeKey declaringType) =>
        (declaringType.Namespace is "System.Collections.Generic" or "")
        && (declaringType.Name is "List" or "List`1" or "Stack" or "Stack`1");

    internal static bool TryPeelFieldAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression owner,
        out long offset) =>
        TryPeelFieldAddress(expression, definitions, out owner, out offset, lookup: null, pointerSize: 8);

    internal static bool TryPeelFieldAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression owner,
        out long offset,
        IInstanceFieldLookup? lookup,
        int pointerSize)
    {
        owner = null!;
        offset = 0;
        var current = SemanticDefinitions.Deref(expression, definitions);
        if (current is not SemanticExpression.RuntimeIntrinsic
            {
                Name: AddressWriteback or StoreWriteback or "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } add
            || !TryConstant(add.Arguments[1], out offset))
        {
            return false;
        }

        if (!TryCollectionFieldBase(
                add.Arguments[0],
                definitions,
                out owner,
                out var fieldOffset,
                lookup,
                pointerSize))
        {
            return false;
        }

        offset += fieldOffset;
        return TryKnownInstanceOffsetFromDisplacement(offset, lookup, pointerSize);
    }

    /// <summary>
    /// writeback 基址经常还是局部：<c>x8 = list._version</c>、
    /// <c>x8 = 1 + list._version</c> 或 <c>x8 = list + 28</c>。先剥到对象和字段位移。
    /// </summary>
    private static bool TryCollectionFieldBase(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression owner,
        out long offset,
        IInstanceFieldLookup? lookup = null,
        int pointerSize = 8)
    {
        owner = null!;
        offset = 0;
        if (TryKnownCollectionField(expression, definitions, out var field, lookup, pointerSize))
        {
            owner = field.Receiver!;
            return TryKnownInstanceOffset(field.Key, out offset, lookup, pointerSize);
        }

        var bound = PeelCollectionIncrement(
            SemanticDefinitions.Deref(expression, definitions),
            definitions);
        if (bound is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or AddressWriteback or StoreWriteback,
                Arguments.Length: >= 2
            } add
            && TryConstant(add.Arguments[1], out offset)
            && TryKnownInstanceOffsetFromDisplacement(offset, lookup, pointerSize))
        {
            owner = SemanticDefinitions.Deref(add.Arguments[0], definitions);
            return owner is SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Field;
        }

        if (bound is SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            if (TryConstant(binary.Right, out offset) && TryKnownInstanceOffsetFromDisplacement(offset, lookup, pointerSize))
            {
                owner = SemanticDefinitions.Deref(binary.Left, definitions);
                return owner is SemanticExpression.Local or SemanticExpression.Parameter
                    or SemanticExpression.Field;
            }

            if (TryConstant(binary.Left, out offset) && TryKnownInstanceOffsetFromDisplacement(offset, lookup, pointerSize))
            {
                owner = SemanticDefinitions.Deref(binary.Right, definitions);
                return owner is SemanticExpression.Local or SemanticExpression.Parameter
                    or SemanticExpression.Field;
            }
        }

        return false;
    }

    internal static bool TryKnownCollectionField(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Field field) =>
        TryKnownCollectionField(expression, definitions, out field, lookup: null, pointerSize: 8);

    internal static bool TryKnownCollectionField(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression.Field field,
        IInstanceFieldLookup? lookup,
        int pointerSize)
    {
        field = default!;
        var bound = PeelCollectionIncrement(
            SemanticDefinitions.Deref(expression, definitions),
            definitions);
        if (bound is SemanticExpression.Field { Receiver: { }, IsStatic: false } candidate
            && TryKnownInstanceOffset(candidate.Key, out _, lookup, pointerSize))
        {
            field = candidate;
            return true;
        }

        return false;
    }

    /// <summary>
    /// <c>1 + list._version</c> 仍是那颗字段的左值：寄存器先算递推，writeback
    /// 再拿同一个寄存器当 <c>&amp;field</c>。只剥一次 ±1，避免把计数器本身收成字段。
    /// </summary>
    private static SemanticExpression PeelCollectionIncrement(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            return expression;
        }

        SemanticExpression inner;
        if (IsOne(binary.Left))
        {
            inner = binary.Right;
        }
        else if (IsOne(binary.Right))
        {
            inner = binary.Left;
        }
        else
        {
            return expression;
        }

        inner = SemanticDefinitions.Deref(inner, definitions);
        return inner is SemanticExpression.Field { Receiver: { }, IsStatic: false } field
            && TryKnownInstanceOffset(field.Key, out _)
            ? field
            : expression;
    }

    private static bool IsOne(SemanticExpression expression) =>
        TryConstant(expression, out var value) && value == 1;

    private static bool TryKnownInstanceOffsetFromDisplacement(long offset, IInstanceFieldLookup? lookup = null, int pointerSize = 8)
    {
        var (itemsOffset, sizeOffset, versionOffset) = CollectionCountFolding.ResolveListOffsets(lookup, pointerSize);
        return offset == itemsOffset || offset == sizeOffset || offset == versionOffset;
    }

    internal static bool IsWriteback(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: AddressWriteback or StoreWriteback
        };

    /// <summary>
    /// Collect 会丢掉多次赋值的局部。同一寄存器先写 <c>1 + list._version</c>
    /// 再写 <c>list._version</c> 仍是那颗字段；writeback 若总能剥成同一颗
    /// 字段地址，也补回定义。
    /// </summary>
    internal static void RememberFieldAddresses(
        SemanticMethod method,
        IDictionary<int, SemanticExpression> definitions) =>
        RememberFieldAddresses(method, definitions, lookup: null, pointerSize: 8);

    internal static void RememberFieldAddresses(
        SemanticMethod method,
        IDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup? lookup,
        int pointerSize)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(definitions);
        var snapshot = (IReadOnlyDictionary<int, SemanticExpression>)definitions;
        var changed = true;
        while (changed)
        {
            changed = false;
            changed |= RememberStableAssigns(
                method,
                definitions,
                value => TryKnownCollectionField(value, snapshot, out _, lookup, pointerSize));
            changed |= RememberStableAssigns(
                method,
                definitions,
                value => TryPeelFieldAddress(value, snapshot, out _, out _, lookup, pointerSize));
        }
    }

    private static bool RememberStableAssigns(
        SemanticMethod method,
        IDictionary<int, SemanticExpression> definitions,
        Func<SemanticExpression, bool> accept)
    {
        var found = new Dictionary<int, List<SemanticExpression>>();
        var poisoned = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local,
                    Value: { } value
                })
            {
                continue;
            }

            if (!accept(value))
            {
                if (!(value is SemanticExpression.Local same && same.Id == local.Id))
                {
                    poisoned.Add(local.Id);
                }

                continue;
            }

            if (!found.TryGetValue(local.Id, out var values))
            {
                values = [];
                found[local.Id] = values;
            }

            values.Add(value);
        }

        var added = false;
        foreach (var (id, values) in found)
        {
            if (poisoned.Contains(id)
                || definitions.ContainsKey(id)
                || !TryStableRepresentative(
                    values,
                    (IReadOnlyDictionary<int, SemanticExpression>)definitions,
                    out var representative))
            {
                continue;
            }

            definitions[id] = representative;
            added = true;
        }

        return added;
    }

    private static bool TryStableRepresentative(
        IReadOnlyList<SemanticExpression> values,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression representative)
    {
        representative = default!;
        SemanticExpression? found = null;
        foreach (var value in values)
        {
            SemanticExpression current = value;
            if (TryKnownCollectionField(value, definitions, out var field))
            {
                current = field;
            }
            else if (TryPeelFieldAddress(value, definitions, out _, out _))
            {
                current = value;
            }

            if (found is null)
            {
                found = current;
                continue;
            }

            if (!SemanticDefinitions.StructurallyEqual(found, current))
            {
                return false;
            }
        }

        if (found is null)
        {
            return false;
        }

        representative = found;
        return true;
    }

    public static WritebackFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? lookup = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, lookup);
        var objectHeaderSize = SemanticLayoutHelper.ResolveObjectHeaderSize(method, lookup);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, lookup);
        var definitions = SemanticDefinitions.Collect(method);
        RememberFieldAddresses(method, definitions, lookup, pointerSize);
        var writebackLocals = WritebackLocals(method, definitions);
        var barrierReloads = BuildBarrierReloadContext(method, pointerSize);
        var fieldStoreLocals = FieldStoreLocalIds(method, definitions);
        var fieldStores = FieldStoreSites(method, definitions);
        var fields = PairFields(method, definitions, writebackLocals, lookup);
        var localAssignments = LocalAssignments(method);
        var asFields = FieldsAssignedAs(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var changed = false;
            for (var statementIndex = 0; statementIndex < block.Statements.Length; statementIndex++)
            {
                var statement = block.Statements[statementIndex];
                if (TryRecoverFieldStore(
                        statement,
                        definitions,
                        writebackLocals,
                        fields,
                        localAssignments,
                        asFields,
                        out var recovered))
                {
                    statements.Add(recovered);
                    folded++;
                    changed = true;
                    continue;
                }

                if (IsWriteBarrier(
                        statement, definitions, writebackLocals, fieldStoreLocals, fieldStores, objectHeaderSize, pointerSize))
                {
                    folded++;
                    changed = true;
                    continue;
                }

                var replacement = Rewrite(statement, definitions, writebackLocals, fields, barrierReloads, block.Id, statementIndex, lookup, pointerSize, coreLib, ref folded);
                if (!ReferenceEquals(replacement, statement))
                {
                    changed = true;
                }

                statements.Add(replacement);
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
        var wrapped = WrapSingleFieldStructReturn(current, lookup, pointerSize, out var wraps);
        return wraps == 0 && folded == 0
            ? new WritebackFoldingResult(method, 0)
            : new WritebackFoldingResult(wrapped, folded + wraps);
    }

    private sealed record FieldSite(
        FieldKey Key,
        SemanticExpression? Receiver,
        bool IsStatic,
        TypeConstraint Type,
        string ReceiverId,
        int Position,
        bool IsStore,
        SemanticExpression? StoreValue,
        long? Offset = null);

    private static IReadOnlyDictionary<WritebackKey, FieldSite> PairFields(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IInstanceFieldLookup? lookup)
    {
        var sites = new List<(FieldSite Site, int BlockId, int StmtIndex)>();
        var writebacks = new List<(WritebackKey Key, int Position, int BlockId, int StmtIndex, bool IsStoreWriteback)>();
        var position = 0;
        var cfg = SemanticCfg.Build(method);
        foreach (var block in method.Blocks)
        {
            for (var stmtIndex = 0; stmtIndex < block.Statements.Length; stmtIndex++)
            {
                var statement = block.Statements[stmtIndex];
                var beforeCount = writebacks.Count;
                var tempWritebacks = new List<(WritebackKey Key, int Position, bool IsStoreWriteback)>();
                CollectWritebacks(statement, definitions, writebackLocals, position, tempWritebacks);
                foreach (var wb in tempWritebacks)
                {
                    writebacks.Add((wb.Key, wb.Position, block.Id, stmtIndex, wb.IsStoreWriteback));
                }

                _ = beforeCount;
                foreach (var field in Fields(statement))
                {
                    if (field.IsStatic || ReceiverId(field.Receiver, definitions) is not { } receiverId)
                    {
                        continue;
                    }

                    var isStore = statement is SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Field target,
                            Value: { } stored
                        }
                        && ReferenceEquals(target, field);
                    sites.Add((new FieldSite(
                        field.Key,
                        field.Receiver,
                        field.IsStatic,
                        field.Type,
                        receiverId,
                        position,
                        isStore,
                        isStore && statement is SemanticStatement.Assign assign
                            ? assign.Value
                            : null,
                        lookup?.InstanceFieldOffset(field.Key) ?? ValueFieldOffset(field, lookup, method.Method.DeclaringType)),
                        block.Id,
                        stmtIndex));
                }

                position++;
            }
        }

        // 预先缓存块间 CFG 可达性：仅在同一控制流路径上可达的写回与字段站点才允许配对，避免跨互斥分支错配。
        var reachableFrom = new Dictionary<int, HashSet<int>>();
        bool CanReach(int fromBlock, int toBlock)
        {
            if (fromBlock == toBlock)
            {
                return true;
            }

            if (!reachableFrom.TryGetValue(fromBlock, out var seen))
            {
                seen = [];
                var work = new Queue<int>();
                work.Enqueue(fromBlock);
                while (work.Count > 0)
                {
                    var cur = work.Dequeue();
                    foreach (var next in cfg.SuccessorsOf(cur, includeExceptions: true))
                    {
                        if (seen.Add(next))
                        {
                            work.Enqueue(next);
                        }
                    }
                }

                reachableFrom[fromBlock] = seen;
            }

            return seen.Contains(toBlock);
        }

        var paired = new Dictionary<WritebackKey, FieldSite>();
        var context = method.Method.DeclaringType;
        var allSites = sites.Select(entry => entry.Site).ToList();
        foreach (var (key, writebackPosition, wbBlock, wbIndex, isStoreWriteback) in writebacks)
        {
            var reachableSites = sites
                .Where(entry => isStoreWriteback
                    ? (entry.BlockId == wbBlock ? entry.StmtIndex < wbIndex : CanReach(entry.BlockId, wbBlock))
                    : (entry.BlockId == wbBlock
                        ? entry.StmtIndex != wbIndex
                        : CanReach(wbBlock, entry.BlockId) || CanReach(entry.BlockId, wbBlock)))
                .Select(entry => entry.Site)
                .ToList();
            if (PickField(reachableSites, key.ReceiverId, key.Offset, writebackPosition, isStoreWriteback, FieldAt(key.ReceiverId, key.Offset)) is { } field)
            {
                paired.TryAdd(key, field);
            }
        }

        return paired;

        // 写回地址就是「接收者 + 位移」：那上面是哪个字段由布局答（接收者的类型取自同一接收者上已经解出来的字段访问）。
        // 反查位移（<see cref="IInstanceFieldLookup.InstanceFieldOffset"/>）对泛型、值类型不表态，按位移正查字段却答得出——
        // 降层就是靠它把那些访存认成字段的。
        FieldKey? FieldAt(string receiverId, long offset)
        {
            if (lookup is null)
            {
                return null;
            }

            foreach (var site in allSites)
            {
                if (site.ReceiverId != receiverId)
                {
                    continue;
                }

                var owner = site.Receiver?.Type switch
                {
                    TypeConstraint.ManagedReference reference => reference.Type,
                    TypeConstraint.ManagedValue value => value.Type,
                    TypeConstraint.ManagedByRef byRef => byRef.Type,
                    _ => null
                };
                if (owner is { } known)
                {
                    return lookup.FindInstanceField(known, offset, context)?.Key;
                }
            }

            return null;
        }
    }

    /// <summary>
    /// 接收者是一颗值类型的值（结构体局部、经 x8 交回的返回值）时字段相对值起点的位移：写回的位移也是从值的起点算的
    /// （<c>str xzr, [x21, #8]!</c>，x21 是值的地址）。<see cref="IInstanceFieldLookup.InstanceFieldOffset"/> 只答引用类型；
    /// 查不出时这些字段写只能按远近配，配到的是写回前最近的那次字段写，不一定是写回那个位移上的字段
    /// （UniTask.FromResult：<c>source / result / token</c> 三次清零之后的写回在 +8（result），最近的一次写是 token）。
    /// </summary>
    private static long? ValueFieldOffset(SemanticExpression.Field field, IInstanceFieldLookup? lookup, TypeKey context) =>
        field.Receiver?.Type is TypeConstraint.ManagedValue { Type: var owner }
        && lookup?.ValueTypeInstanceFields(owner, context) is { } fields
        && fields.Where(candidate => candidate.Key.Name == field.Key.Name).ToList() is [var only]
            ? only.Offset
            : null;

    private static FieldSite? PickField(
        IReadOnlyList<FieldSite> sites,
        string receiverId,
        long offset,
        int writebackPosition,
        bool isStoreWriteback,
        FieldKey? expected = null)
    {
        // 写回地址上是哪个字段，布局答得出（<paramref name="expected"/>）就只认那个字段的读写：别的字段的读写不可能是经这个地址做的，
        // 离得再近也不配。按远近配是猜：异步状态机收尾处 `ldr x21, [x20, #0x38]!` 留下的地址是 result 字段的，最近的后一次字段写却是
        // `state = -2`，写屏障就被当成了 `state = null`（错码）。布局答不出时才轮到下面的反查位移与远近。
        //
        // 字段的偏移查得出时必须就是写回的偏移：clang 读字段时用前变址写回把地址留在 callee-saved 寄存器里，隔一大段代码
        // 才经它写同一个字段并发写屏障（Car.UpdateUpgrades 的 `ldr x8, [x21, #0x90]!` … `wheels = …ToArray()`），中间夹着
        // 别的字段写（`_wheelsAreHubs = incremental`）。只按远近配会把屏障配到那次写上，屏障又被当成真正的存储：
        // `_wheelsAreHubs = ToArray(…)`（错码）。偏移对得上的字段写一个都没有时按远近：写回本身不一定是那个字段的地址
        // （AdnAdData.Update 读 @41 的字节字段时前变址写回 x8 = this + 41，屏障经 x8 + 7 写的是下一个字段 AdNetwork）。
        // 按远近只配偏移查不出的字段写：偏移查得出、又对不上写回偏移的字段写不可能是经这个地址写的。AdnAdData.Update 的
        // `ldr x11, [x8, #0x29]!` 写回 x8 = this + 41，经 x8 写的是 Cpm（Nullable<double> @40）的填充和 value 的首字节，
        // 配到最近的 AdNetwork（@32）就成了 `AdNetwork = <Cpm 的字节>`（错码）。
        var receiverSites = sites
            .Where(site => site.ReceiverId == receiverId
                && !(site.Receiver is { Type: var rt } && ManagedArrayType.IsArray(rt)))
            .ToArray();
        var exact = receiverSites
            .Where(site => site.Offset == offset
                || (expected is { } key && site.Key.Name == key.Name && site.Key.DeclaringType == key.DeclaringType))
            .ToArray();
        var same = expected is not null || exact.Any(site => site.IsStore) ? exact : receiverSites.Where(site => site.Offset is null).ToArray();
        if (same.Length == 0)
        {
            return null;
        }

        if (isStoreWriteback)
        {
            return same
                .Where(site => site.IsStore && site.Position < writebackPosition)
                .OrderByDescending(site => site.Position)
                .FirstOrDefault();
        }

        return same
            .Where(site => site.IsStore && site.Position > writebackPosition)
            .OrderBy(site => site.Position)
            .FirstOrDefault()
            ?? same
                .Where(site => !site.IsStore && site.Position != writebackPosition)
                .OrderBy(site => Math.Abs(site.Position - writebackPosition))
                .FirstOrDefault();
    }

    private static void CollectWritebacks(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        int position,
        List<(WritebackKey Key, int Position, bool IsStoreWriteback)> writebacks)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            } assign
            && TryWriteback(assign.Value, definitions, writebackLocals, out var assigned))
        {
            writebacks.Add((
                new WritebackKey(assigned.ReceiverId, assigned.Offset, local.Id),
                position,
                assigned.IsStoreWriteback));
            writebacks.Add((
                new WritebackKey(assigned.ReceiverId, assigned.Offset, LocalId: null),
                position,
                assigned.IsStoreWriteback));
            return;
        }

        foreach (var expression in Roots(statement))
        {
            CollectWritebacks(expression, definitions, writebackLocals, position, writebacks);
        }
    }

    private static void CollectWritebacks(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        int position,
        List<(WritebackKey Key, int Position, bool IsStoreWriteback)> writebacks)
    {
        if (TryWriteback(expression, definitions, writebackLocals, out var writeback))
        {
            writebacks.Add((
                new WritebackKey(writeback.ReceiverId, writeback.Offset, LocalId: null),
                position,
                writeback.IsStoreWriteback));
        }

        foreach (var child in Children(expression))
        {
            CollectWritebacks(child, definitions, writebackLocals, position, writebacks);
        }
    }

    /// <summary>
    /// ARM64 上 <c>str Xt,[Xn,#off]!</c> 的值半有时没落成字段写，只留下
    /// writeback 地址和随后的 <c>Il2CppCodeGenWriteBarrier(dest, value)</c>。
    /// 已经配对到字段、且屏障里的 value 与那次字段写不是同一个值时，屏障才是
    /// 真正的那次存储；源码就是 <c>this._field = value</c>。
    /// </summary>
    private static bool TryRecoverFieldStore(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        IReadOnlyDictionary<int, IReadOnlyList<SemanticExpression>> localAssignments,
        IReadOnlySet<FieldKey> asFields,
        out SemanticStatement.Assign store)
    {
        store = default!;
        var value = statement switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign assign => assign.Value,
            _ => null
        };
        if (value is not SemanticExpression.RuntimeIntrinsic intrinsic
            || intrinsic.Name is not ("call.unknown" or "call.indirect" or "il2cpp.write_barrier")
            || intrinsic.Arguments.Any(argument => IsMetadataUsage(argument, definitions))
            || CountMeaningfulArguments(intrinsic.Arguments, definitions) > 2
            || !TryBarrierPayload(
                intrinsic.Arguments,
                definitions,
                writebackLocals,
                out var writeback,
                out var payload)
            || IsHeaderOrLanePayload(payload, definitions, localAssignments)
            || !TryResolve(writeback, fields, out var site)
            // GC 写屏障仅对托管引用槽（或尚未定型的槽）发射：绝不可改写已知标量/枚举/数组 Length 字段（如 navMove 的 waypoints.Length）。
            || site.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum
            || (site.Receiver is { Type: var siteReceiverType } && ManagedArrayType.IsArray(siteReceiverType))
            || (intrinsic.Name != "il2cpp.write_barrier"
                && site.Type is not TypeConstraint.ManagedReference and not TypeConstraint.Unknown)
            || asFields.Contains(site.Key)
            || site.StoreValue is SemanticExpression.Unary { Operator: "as" }
            || site.StoreValue is { } stored
                && (SameBarrierValue(stored, payload, definitions)
                    || RecomputedOrNull(stored, payload, definitions, localAssignments)))
        {
            return false;
        }

        store = new SemanticStatement.Assign(
            new SemanticExpression.Field(
                site.Key,
                site.Receiver,
                site.IsStatic,
                site.Type,
                statement.Evidence.Union(payload.Evidence)),
            payload,
            statement.Evidence);
        return true;
    }

    private static bool TryBarrierPayload(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        out Writeback writeback,
        out SemanticExpression payload)
    {
        writeback = default;
        payload = default!;
        var foundWriteback = false;
        foreach (var argument in arguments)
        {
            if (TryWriteback(argument, definitions, writebackLocals, out var dest))
            {
                if (foundWriteback)
                {
                    return false;
                }

                writeback = dest;
                foundWriteback = true;
                continue;
            }

            var current = SemanticDefinitions.Deref(argument, definitions);
            if (current is SemanticExpression.Unknown
                || current is SemanticExpression.RuntimeIntrinsic { Name: "Default" })
            {
                continue;
            }

            if (LooksLikePointer(current))
            {
                return false;
            }

            payload = argument;
        }

        return foundWriteback && payload is not null;
    }

    /// <summary>
    /// 对象头 / SIMD 首 lane 不是字段值。IsInstSealed 的真臂常落成
    /// <c>load.compound_part(obj, 0)</c>，写屏障会把它当 value 再递一次；
    /// 真正的引用已经写在配对字段上了。φ 汇合的局部 Collect 不记定义，要看全部赋值。
    /// </summary>
    private static bool IsHeaderOrLanePayload(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, IReadOnlyList<SemanticExpression>> localAssignments)
    {
        expression = PeelConversions(expression);
        if (IsHeaderOrLane(expression, definitions))
        {
            return true;
        }

        if (expression is not SemanticExpression.Local local
            || !localAssignments.TryGetValue(local.Id, out var assigned)
            || assigned.Count == 0)
        {
            return false;
        }

        var meaningful = 0;
        foreach (var value in assigned)
        {
            var current = PeelConversions(value);
            if (current is SemanticExpression.Unknown)
            {
                continue;
            }

            meaningful++;
            if (!IsHeaderOrLane(current, definitions) && !IsZeroLike(current))
            {
                return false;
            }
        }

        return meaningful > 0;
    }

    private static SemanticExpression PeelConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4; depth++)
        {
            if (expression is not SemanticExpression.Unary unary
                || !IsNumericConversion(unary.Operator))
            {
                return expression;
            }

            expression = unary.Operand;
        }

        return expression;
    }

    private static bool IsNumericConversion(string op) =>
        op is "float_convert" or "sign_extend" or "zero_extend" or "truncate";

    /// <summary>
    /// 内联 <c>IsInstSealed</c> 已经把真臂收成 <c>field = obj as T</c>。
    /// 写屏障的 value 还可能是同一结果的 SIMD 首 lane / φ(as, 0)，
    /// 不能再把那次屏障恢复成一次字段写，否则会盖掉 <c>as</c>。
    /// </summary>
    private static HashSet<FieldKey> FieldsAssignedAs(SemanticMethod method)
    {
        var keys = new HashSet<FieldKey>(FieldKey.ByDeclaringAndName);
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field field,
                    Value: SemanticExpression.Unary { Operator: "as" }
                })
            {
                keys.Add(field.Key);
            }
        }

        return keys;
    }

    private static bool IsHeaderOrLane(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        return current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound" or "load.compound_part",
                Arguments.Length: >= 1
            } load
            && (load.Arguments.Length < 2
                || SemanticConstants.TryInt64(load.Arguments[1], out var offset)
                    && offset == 0);
    }

    private static bool IsWriteBarrier(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        HashSet<int> fieldStoreLocals,
        IReadOnlyList<(string ReceiverId, SemanticExpression Value)> fieldStores,
        int objectHeaderSize,
        int pointerSize)
    {
        var value = statement switch
        {
            SemanticStatement.Expression expression => expression.Value,
            SemanticStatement.Assign assign => assign.Value,
            _ => null
        };
        return value is SemanticExpression.RuntimeIntrinsic intrinsic
            && IsWriteBarrier(
                intrinsic, definitions, writebackLocals, fieldStoreLocals, fieldStores, objectHeaderSize, pointerSize);
    }

    private static bool IsWriteBarrier(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        HashSet<int> fieldStoreLocals,
        IReadOnlyList<(string ReceiverId, SemanticExpression Value)> fieldStores,
        int objectHeaderSize,
        int pointerSize)
    {
        if (intrinsic.Arguments.Length < 2)
        {
            return false;
        }

        if (intrinsic.Name is "il2cpp.write_barrier")
        {
            // 已经定名的屏障不一定还挂在 writeback 局部上。
            // `Il2CppCodeGenWriteBarrier((Il2CppObject**)(this+off), null)` 和刚才的字段写是同一次存储。
            return HasSingleWriteback(intrinsic.Arguments, definitions, writebackLocals)
                || IsFieldAddressBarrier(intrinsic.Arguments, definitions, fieldStores, objectHeaderSize, pointerSize)
                || IsNullDestBarrier(intrinsic.Arguments, definitions, fieldStoreLocals);
        }

        if (intrinsic.Name is not ("call.unknown" or "call.indirect"))
        {
            return false;
        }

        if (intrinsic.Arguments.Any(argument => IsMetadataUsage(argument, definitions)))
        {
            return false;
        }

        // sincosf 有两个 out 指针加角度，不是写屏障。写屏障只有 dest / value，
        // 多出来的只能是 ABI 占位或同一个 value 被猜进两个寄存器。dest 已经是
        // writeback 时，value 被误定成 float（HFA / 0f 假臂）仍是屏障，不能因为
        // 类型就把整句留下。
        if (CountMeaningfulArguments(intrinsic.Arguments, definitions) > 2)
        {
            return false;
        }

        var writebackDest = IsWritebackDestBarrier(
            intrinsic.Arguments, definitions, writebackLocals);
        if (!writebackDest
            && intrinsic.Arguments.Any(argument =>
                SemanticDefinitions.Deref(argument, definitions).Type is TypeConstraint.Float))
        {
            return false;
        }

        return writebackDest
            || IsDuplicateValueBarrier(intrinsic.Arguments, definitions, fieldStoreLocals)
            || IsFieldAddressBarrier(intrinsic.Arguments, definitions, fieldStores, objectHeaderSize, pointerSize)
            || IsNullDestBarrier(intrinsic.Arguments, definitions, fieldStoreLocals);
    }

    private static int CountMeaningfulArguments(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var unique = new List<SemanticExpression>();
        foreach (var argument in arguments)
        {
            var current = SemanticDefinitions.Deref(argument, definitions);
            if (current is SemanticExpression.Unknown
                || current is SemanticExpression.RuntimeIntrinsic { Name: "Default" })
            {
                continue;
            }

            if (unique.Any(existing => SameBarrierValue(existing, current, definitions)))
            {
                continue;
            }

            unique.Add(current);
        }

        return unique.Count;
    }

    /// <summary>
    /// 写屏障是 <c>Il2CppCodeGenWriteBarrier(dest, value)</c>。dest 是 writeback
    /// 地址，value 是刚写入的引用或 0。另一个栈指针不是 value。
    /// </summary>
    private static bool IsWritebackDestBarrier(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals)
    {
        var writebacks = 0;
        foreach (var argument in arguments)
        {
            if (TryWriteback(argument, definitions, writebackLocals, out _))
            {
                writebacks++;
                continue;
            }

            var current = SemanticDefinitions.Deref(argument, definitions);
            if (current is SemanticExpression.Unknown
                || current is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                || IsZeroLike(current))
            {
                continue;
            }

            // 另一个栈地址是 sincos 的 out 指针，不是屏障的 value。
            if (LooksLikePointer(current))
            {
                return false;
            }
        }

        return writebacks == 1;
    }

    private static bool LooksLikePointer(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Binary { Operator: "+" or "add" or "-" or "sub" } binary
                when SemanticConstants.TryInt64(binary.Left, out _)
                    || SemanticConstants.TryInt64(binary.Right, out _) =>
                true,
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub"
                    or AddressWriteback or StoreWriteback
            } => true,
            _ => false
        };

    /// <summary>
    /// <c>Il2CppCodeGenWriteBarrier(void** dest, void* value)</c> 在没有 writeback
    /// 寻址时会落成 <c>call.unknown(obj+off, value)</c>。源码里的字段写已经收成
    /// <c>this._field = v</c>，这句只是把同一地址再告诉 GC。
    /// dest 必须是对象内部、8 字节对齐的地址，且 value 对得上这次字段写。
    /// </summary>
    private static bool IsFieldAddressBarrier(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyList<(string ReceiverId, SemanticExpression Value)> fieldStores,
        int objectHeaderSize = 16,
        int pointerSize = 8)
    {
        if (arguments.Length != 2
            || fieldStores.Count == 0
            || !TryFieldAddress(
                SemanticDefinitions.Deref(arguments[0], definitions),
                definitions,
                out var receiverId,
                out var offset)
            || offset < objectHeaderSize
            || offset % pointerSize != 0)
        {
            return false;
        }

        var stored = arguments[1];
        foreach (var site in fieldStores)
        {
            if (site.ReceiverId == receiverId && SameBarrierValue(site.Value, stored, definitions))
            {
                return true;
            }
        }

        return false;
    }

    private static bool TryFieldAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out string receiverId,
        out long offset)
    {
        receiverId = "";
        offset = 0;
        SemanticExpression? owner = null;
        expression = PeelAddress(expression, definitions);
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when TryConstant(binary.Right, out offset):
                owner = binary.Left;
                break;
            case SemanticExpression.Binary { Operator: "+" or "add" } binary
                when TryConstant(binary.Left, out offset):
                owner = binary.Right;
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or AddressWriteback or StoreWriteback,
                Arguments.Length: >= 2
            } add
                when TryConstant(add.Arguments[1], out offset):
                owner = add.Arguments[0];
                break;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add",
                Arguments.Length: >= 2
            } swapped
                when TryConstant(swapped.Arguments[0], out offset):
                owner = swapped.Arguments[1];
                break;
        }

        if (owner is null)
        {
            return false;
        }

        owner = PeelAddress(owner, definitions);
        if (ReceiverId(owner, definitions) is not { } id)
        {
            return false;
        }

        receiverId = id;
        return true;
    }

    private static bool SameBarrierValue(
        SemanticExpression stored,
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var left = SemanticDefinitions.Deref(stored, definitions);
        var right = SemanticDefinitions.Deref(argument, definitions);
        // 寄存器代入之后两边都是同一个式子（`Array.Empty()`、`a.Length != 0 ? a : null`）：实参数组不是同一个对象，record 的相等认不出来。
        if (left.Equals(right) || Structuring.StructuralEquality.Equal(left, right))
        {
            return true;
        }

        // 同一个空数组，一边已经按赋值目标定了类型实参。
        if (left is SemanticExpression.Call firstEmpty && ArrayEmptyFolding.IsEmptyCall(firstEmpty)
            && right is SemanticExpression.Call secondEmpty && ArrayEmptyFolding.IsEmptyCall(secondEmpty))
        {
            return true;
        }

        if (left is SemanticExpression.Local a
            && right is SemanticExpression.Local b
            && a.Id == b.Id)
        {
            return true;
        }

        return IsZeroLike(left) && IsZeroLike(right);
    }

    /// <summary>
    /// 屏障的 value 是汇合出来的局部，每次赋值要么就是那次字段写的值再求一遍，要么是空臂的 0：il2cpp 把 <c>f = (T)x</c>
    /// 的 Castclass 在 <c>Il2CppCodeGenWriteBarrier(&amp;f, (T)x)</c> 的实参里又写了一遍（vm 的 IsInst 是外部调用，clang 合不掉），
    /// 空臂两次都是 null。屏障本身不存值，那次存储已经是配对的字段写。<c>(T)x</c> 与 <c>x as T</c> 按同一次转换看。
    /// </summary>
    private static bool RecomputedOrNull(
        SemanticExpression stored,
        SemanticExpression payload,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, IReadOnlyList<SemanticExpression>> localAssignments)
    {
        static SemanticExpression Conversion(SemanticExpression value) =>
            value is SemanticExpression.Unary { Operator: "as" } converted ? converted with { Operator = "cast" } : value;

        var value = Conversion(SemanticDefinitions.Deref(stored, definitions));
        return value is SemanticExpression.Unary { Operator: "cast" }
            && PeelConversions(payload) is SemanticExpression.Local local
            && localAssignments.TryGetValue(local.Id, out var assigned)
            && assigned.Any(item => !IsZeroLike(item))
            && assigned.All(item => IsZeroLike(item)
                || SemanticDefinitions.StructurallyEqual(Conversion(SemanticDefinitions.Deref(item, definitions)), value));
    }

    private static bool IsZeroLike(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } ||
        expression is SemanticExpression.Constant { Value: null or 0 or 0L or 0UL or 0U or 0f or 0d or false }
        || expression is SemanticExpression.Constant { Value: float single } && single == 0
        || expression is SemanticExpression.Constant { Value: double number } && number == 0;

    private static List<(string ReceiverId, SemanticExpression Value)> FieldStoreSites(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var sites = new List<(string ReceiverId, SemanticExpression Value)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver },
                    Value: { } value
                }
                || ReceiverId(receiver, definitions) is not { } id)
            {
                continue;
            }

            sites.Add((id, value));
        }

        return sites;
    }

    /// <summary>
    /// 写屏障有时落成 <c>call.unknown(v, v)</c>：两个实参是同一个即将写入字段的值，
    /// 地址半没恢复成 writeback 局部。源码里没有这句。
    /// </summary>
    private static bool IsDuplicateValueBarrier(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> fieldStoreLocals)
    {
        if (arguments.Length < 2 || fieldStoreLocals.Count == 0)
        {
            return false;
        }

        int? id = null;
        foreach (var argument in arguments)
        {
            if (!TryLocalId(argument, definitions, out var local))
            {
                return false;
            }

            if (id is null)
            {
                id = local;
                continue;
            }

            if (id != local)
            {
                return false;
            }
        }

        return id is { } matched && fieldStoreLocals.Contains(matched);
    }

    /// <summary>
    /// 写回地址被收成 0 时，屏障落成 <c>call.unknown(0, value)</c>。
    /// <c>Il2CppCodeGenWriteBarrier</c> 对空 dest 是空操作，源码里没有这句。
    /// 必须已经看见同一颗引用被写成字段，避免误伤真的 <c>Foo(null, x)</c>。
    /// </summary>
    private static bool IsNullDestBarrier(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> fieldStoreLocals)
    {
        if (arguments.Length < 2
            || fieldStoreLocals.Count == 0
            || !IsZeroLike(SemanticDefinitions.Deref(arguments[0], definitions))
            || !TryLocalId(arguments[1], definitions, out var id)
            || !fieldStoreLocals.Contains(id))
        {
            return false;
        }

        for (var index = 2; index < arguments.Length; index++)
        {
            if (SemanticDefinitions.Deref(arguments[index], definitions)
                is not SemanticExpression.Unknown)
            {
                return false;
            }
        }

        return true;
    }

    private static HashSet<int> FieldStoreLocalIds(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var ids = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field,
                    Value: { } value
                })
            {
                continue;
            }

            if (TryLocalId(value, definitions, out var id))
            {
                ids.Add(id);
            }
        }

        return ids;
    }

    private static bool TryLocalId(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out int id)
    {
        var current = expression;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is SemanticExpression.Local local)
            {
                if (definitions.TryGetValue(local.Id, out var next)
                    && next is SemanticExpression.Local)
                {
                    current = next;
                    continue;
                }

                id = local.Id;
                return true;
            }

            id = -1;
            return false;
        }

        id = -1;
        return false;
    }

    private static bool HasSingleWriteback(
        ImmutableArray<SemanticExpression> arguments,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals)
    {
        var found = 0;
        foreach (var argument in arguments)
        {
            if (TryWriteback(argument, definitions, writebackLocals, out _))
            {
                found++;
            }
        }

        return found == 1;
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        BarrierReloadContext barrierReloads,
        int blockId,
        int statementIndex,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        ref int folded)
    {
        return statement switch
        {
            SemanticStatement.Assign assign => Maybe(
                assign,
                assign with
                {
                    Target = Rewrite(assign.Target, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded),
                    Value = Rewrite(assign.Value, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
                },
                assign.Target,
                assign.Value),
            SemanticStatement.Expression expression => Maybe(
                expression,
                expression with
                {
                    Value = Rewrite(expression.Value, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
                },
                expression.Value),
            SemanticStatement.Return { Value: { } value } returnStatement => Maybe(
                returnStatement,
                returnStatement with
                {
                    Value = Rewrite(value, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
                },
                value),
            SemanticStatement.Throw thrown => Maybe(
                thrown,
                thrown with
                {
                    Value = Rewrite(thrown.Value, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
                },
                thrown.Value),
            SemanticStatement.ConditionalBranch branch => Maybe(
                branch,
                branch with
                {
                    Condition = Rewrite(branch.Condition, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
                },
                branch.Condition),
            SemanticStatement.IndirectBranch branch => Maybe(
                branch,
                branch with
                {
                    Target = Rewrite(branch.Target, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
                },
                branch.Target),
            SemanticStatement.StoreIntrinsic store => RewriteStore(
                store,
                definitions,
                writebackLocals,
                fields,
                barrierReloads,
                blockId,
                statementIndex,
                lookup,
                pointerSize,
                coreLib,
                ref folded),
            _ => statement
        };
    }

    private static SemanticStatement RewriteStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        BarrierReloadContext barrierReloads,
        int blockId,
        int statementIndex,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        ref int folded)
    {
        if (TryFoldStore(store, definitions, writebackLocals, fields, lookup, pointerSize, coreLib, out var assign))
        {
            folded++;
            return assign with
            {
                Value = Rewrite(assign.Value, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
            };
        }

        var arguments = Rewrite(store.Arguments, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded);
        return arguments.Equals(store.Arguments)
            ? store
            : store with { Arguments = arguments };
    }

    /// <summary>
    /// <c>str Xt,[Xn,#off]!</c> 的地址半已经是 writeback 局部时，值半会落成
    /// <c>store.unknown(v, writeback)</c>——字段解析只看 displacement，对不上
    /// <c>this+off</c>。writeback 已经和同接收者上最近的字段配对过，这里按那个
    /// 配对收成 <c>this._field = v</c>。
    /// </summary>
    private static bool TryFoldStore(
        SemanticStatement.StoreIntrinsic store,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        out SemanticStatement.Assign assign)
    {
        assign = default!;
        if (store.Name is not "store.unknown"
            || store.Arguments.Length is not (2 or 3))
        {
            return false;
        }

        var extra = 0L;
        if (store.Arguments.Length == 3
            && !TryConstant(store.Arguments[2], out extra))
        {
            return false;
        }

        if (TryWriteback(store.Arguments[1], definitions, writebackLocals, out var writeback)
            && extra == 0
            && TryResolve(writeback, fields, out var site))
        {
            assign = new SemanticStatement.Assign(
                new SemanticExpression.Field(
                    site.Key,
                    site.Receiver,
                    site.IsStatic,
                    site.Type,
                    store.Evidence),
                store.Arguments[0],
                store.Evidence);
            return true;
        }

        if (!TryPeelFieldAddress(store.Arguments[1], definitions, out var owner, out var offset, lookup, pointerSize)
            || !TryKnownCollectionFieldAt(owner, offset + extra, store.Evidence, lookup, pointerSize, coreLib, out var peeled))
        {
            return false;
        }

        assign = new SemanticStatement.Assign(peeled, store.Arguments[0], store.Evidence);
        return true;
    }

    private static SemanticStatement Maybe(
        SemanticStatement original,
        SemanticStatement replacement,
        params SemanticExpression[] before)
    {
        var after = replacement switch
        {
            SemanticStatement.Assign assign => new[] { assign.Target, assign.Value },
            SemanticStatement.Expression expression => [expression.Value],
            SemanticStatement.Return { Value: { } value } => [value],
            SemanticStatement.Throw thrown => [thrown.Value],
            SemanticStatement.ConditionalBranch branch => [branch.Condition],
            SemanticStatement.IndirectBranch branch => [branch.Target],
            _ => Array.Empty<SemanticExpression>()
        };
        return before.Length == after.Length
            && before.Zip(after, ReferenceEquals).All(same => same)
                ? original
                : replacement;
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        BarrierReloadContext barrierReloads,
        int blockId,
        int statementIndex,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            var replacement = Rewrite(builder[index], definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded);
            if (!ReferenceEquals(replacement, builder[index]))
            {
                builder[index] = replacement;
                changed = true;
            }
        }

        return changed ? builder.ToImmutable() : expressions;
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        BarrierReloadContext barrierReloads,
        int blockId,
        int statementIndex,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        ref int folded)
    {
        if (TryBarrierReload(expression, barrierReloads, blockId, statementIndex, out var payload))
        {
            folded++;
            return payload;
        }

        if (TryFoldLoad(expression, definitions, writebackLocals, fields, lookup, pointerSize, coreLib, out var field))
        {
            folded++;
            return field;
        }

        if (TryArrayHeaderWriteback(expression, definitions) is { } dataPointer)
        {
            folded++;
            return Rewrite(dataPointer, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded);
        }

        // 字段写和写屏障都配过了。剩下的 address_writeback(p, n) 就是
        // 前/后变址之后的新指针，和 ptr.add 同一件事。留给后面的字段折叠认 base+off。
        if (TryUpdatedAddress(expression) is { } updated)
        {
            folded++;
            return Rewrite(updated, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded);
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded),
                Right = Rewrite(binary.Right, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
            },
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? RewriteReceiver(nested, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
            },
            SemanticExpression.Field nestedField => nestedField with
            {
                Receiver = nestedField.Receiver is { } receiver
                    ? Rewrite(receiver, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded),
                Index = Rewrite(element.Index, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(created.Arguments, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
            },
            SemanticExpression.NewArray array => array with
            {
                Length = Rewrite(array.Length, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded),
                ExtraLengths = Rewrite(array.ExtraLengths, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded),
                Elements = Rewrite(array.Elements, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                RewriteArguments(intrinsic, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded),
            _ => expression
        };
    }

    private static SemanticExpression RewriteArguments(
        SemanticExpression.RuntimeIntrinsic intrinsic,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        BarrierReloadContext barrierReloads,
        int blockId,
        int statementIndex,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        ref int folded)
    {
        var arguments = Rewrite(intrinsic.Arguments, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded);
        return arguments.Equals(intrinsic.Arguments)
            ? intrinsic
            : intrinsic with { Arguments = arguments };
    }

    private static bool TryFoldLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        out SemanticExpression.Field field)
    {
        field = default!;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: >= 1
            } load)
        {
            return false;
        }

        var extra = 0L;
        if (load.Arguments.Length >= 2 && !TryConstant(load.Arguments[1], out extra))
        {
            return false;
        }

        if (TryWriteback(load.Arguments[0], definitions, writebackLocals, out var writeback)
            && extra == 0
            && TryResolve(writeback, fields, out var site))
        {
            field = new SemanticExpression.Field(
                site.Key,
                site.Receiver,
                site.IsStatic,
                site.Type,
                load.Evidence);
            return true;
        }

        return TryPeelFieldAddress(load.Arguments[0], definitions, out var owner, out var offset, lookup, pointerSize)
            && TryKnownCollectionFieldAt(owner, offset + extra, load.Evidence, lookup, pointerSize, coreLib, out field);
    }

    internal static bool TryKnownCollectionFieldAt(
        SemanticExpression owner,
        long offset,
        EvidenceSet evidence,
        out SemanticExpression.Field field) =>
        TryKnownCollectionFieldAt(owner, offset, evidence, lookup: null, pointerSize: 8, coreLib: "mscorlib.dll", out field);

    internal static bool TryKnownCollectionFieldAt(
        SemanticExpression owner,
        long offset,
        EvidenceSet evidence,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        out SemanticExpression.Field field)
    {
        field = default!;
        if (!TryKnownFieldName(owner, offset, lookup, pointerSize, coreLib, out var name, out var declaring))
        {
            return false;
        }

        field = new SemanticExpression.Field(
            new FieldKey(declaring, name),
            owner,
            false,
            CollectionFieldType(name, owner, evidence),
            evidence);
        return true;
    }

    private static bool TryKnownFieldName(
        SemanticExpression owner,
        long offset,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        out string name,
        out TypeKey declaring)
    {
        declaring = CollectionDeclaringType(owner, coreLib);
        var (itemsOffset, sizeOffset, versionOffset) = CollectionCountFolding.ResolveListOffsets(lookup, pointerSize);
        if (offset == itemsOffset)
        {
            name = declaring.Name.StartsWith("Stack", StringComparison.Ordinal) ? "_array" : "_items";
        }
        else if (offset == sizeOffset)
        {
            name = "_size";
        }
        else if (offset == versionOffset)
        {
            name = "_version";
        }
        else
        {
            name = "";
        }

        return name.Length > 0
            && (declaring.Name.StartsWith("List`", StringComparison.Ordinal)
                || declaring.Name.StartsWith("Stack", StringComparison.Ordinal)
                || WellKnownBclMembers.HasInlinedCountAtListSizeOffset(declaring));
    }

    private static TypeKey CollectionDeclaringType(SemanticExpression owner, string coreLib)
    {
        if (owner.Type is TypeConstraint.ManagedReference { Type: { } typed }
            && WellKnownBclMembers.HasInlinedCountAtListSizeOffset(typed))
        {
            return typed;
        }

        if (owner is SemanticExpression.Field field)
        {
            if (field.Type is TypeConstraint.ManagedReference { Type: { } fieldType }
                && WellKnownBclMembers.HasInlinedCountAtListSizeOffset(fieldType))
            {
                return fieldType;
            }

            if (WellKnownBclMembers.HasInlinedCountAtListSizeOffset(field.Key.DeclaringType)
                || field.Key.DeclaringType.Name.StartsWith("List`", StringComparison.Ordinal))
            {
                return field.Key.DeclaringType;
            }
        }

        return new TypeKey(coreLib, "System.Collections.Generic", "List`1");
    }

    private static TypeConstraint CollectionFieldType(
        string name,
        SemanticExpression owner,
        EvidenceSet evidence) =>
        name is "_items" or "_array"
            ? owner.Type
            : new TypeConstraint.Integer(32, Signedness.Signed, evidence);

    /// <summary>
    /// 值类型实例方法的 this 按地址传：`str w0, [x8, #72]!` 之后 `x8.ToString()`——x8 是 &obj.field，
    /// 源码是 `obj.field.ToString()`（写完再读同一个字段）。接收者不是 writeback 地址就照常改写。
    /// </summary>
    private static SemanticExpression RewriteReceiver(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        BarrierReloadContext barrierReloads,
        int blockId,
        int statementIndex,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        string coreLib,
        ref int folded)
    {
        if (TryWritebackField(receiver, definitions, writebackLocals, fields, out var field))
        {
            folded++;
            return field;
        }

        return Rewrite(receiver, definitions, writebackLocals, fields, barrierReloads, blockId, statementIndex, lookup, pointerSize, coreLib, ref folded);
    }

    /// <summary>writeback 地址（局部或 intrinsic 本身）配上的字段。</summary>
    private static bool TryWritebackField(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        out SemanticExpression.Field field)
    {
        field = default!;
        // 装箱 / 值类型调用折叠会把接收者包成 `(int)x8`：剥掉转换再认地址。
        while (expression is SemanticExpression.Unary { Operator: "cast" or "int_convert" or "uint_convert" or "truncate" or "sign_extend" or "zero_extend" } unary)
        {
            expression = unary.Operand;
        }

        if (!TryWriteback(expression, definitions, writebackLocals, out var writeback)
            || !TryResolve(writeback, fields, out var site)
            || site.Type is not (TypeConstraint.ManagedValue or TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum))
        {
            return false;
        }

        field = new SemanticExpression.Field(site.Key, site.Receiver, site.IsStatic, site.Type, expression.Evidence);
        return true;
    }

    private static bool TryResolve(
        Writeback writeback,
        IReadOnlyDictionary<WritebackKey, FieldSite> fields,
        out FieldSite site)
    {
        // 多分支对同一 writeback 局部赋了不同接收者的地址（如 B200: x20#8784 + 24、B216: x20#9136 + 24）：
        // 写屏障仍可按 writeback 识别，但绝不能用其中某一条臂的接收者改写汇合后的访存（否则另一条臂产生未定义/错误对象写）。
        if (writeback.ConflictingReceiver)
        {
            site = null!;
            return false;
        }

        if (writeback.LocalId is { } localId
            && fields.TryGetValue(
                new WritebackKey(writeback.ReceiverId, writeback.Offset, localId),
                out site!))
        {
            return true;
        }

        return fields.TryGetValue(
            new WritebackKey(writeback.ReceiverId, writeback.Offset, LocalId: null),
            out site!);
    }

    private readonly record struct WritebackKey(string ReceiverId, long Offset, int? LocalId);

    private readonly record struct Writeback(
        string ReceiverId,
        long Offset,
        int? LocalId,
        bool IsStoreWriteback,
        bool ConflictingReceiver = false);

    private static Dictionary<int, IReadOnlyList<SemanticExpression>> LocalAssignments(
        SemanticMethod method)
    {
        var values = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!values.TryGetValue(local.Id, out var assigned))
            {
                assigned = [];
                values[local.Id] = assigned;
            }

            assigned.Add(assign.Value);
        }

        return values.ToDictionary(
            entry => entry.Key,
            entry => (IReadOnlyList<SemanticExpression>)entry.Value);
    }

    /// <summary>
    /// Goto 方法里同一个局部常先被 Unknown 占位，再被 writeback 赋值；
    /// <see cref="SemanticDefinitions.Collect"/> 会把这种多赋值丢掉。
    /// 只要非占位定义里只有 writeback，这个局部就还是写屏障的目的地址。
    /// </summary>
    private static Dictionary<int, Writeback> WritebackLocals(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var values = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!values.TryGetValue(local.Id, out var assigned))
            {
                assigned = [];
                values[local.Id] = assigned;
            }

            assigned.Add(assign.Value);
        }

        var result = new Dictionary<int, Writeback>();
        foreach (var (id, assigned) in values)
        {
            Writeback? found = null;
            var conflict = false;
            var conflictingReceiver = false;
            foreach (var value in assigned)
            {
                if (value is SemanticExpression.Unknown
                    || value is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                    || IsZeroLike(value))
                {
                    continue;
                }

                if (!TryWritebackDirect(value, definitions, id, out var writeback))
                {
                    conflict = true;
                    break;
                }

                if (found is { } existing)
                {
                    if (existing.Offset != writeback.Offset
                        || existing.IsStoreWriteback != writeback.IsStoreWriteback)
                    {
                        conflict = true;
                        break;
                    }

                    if (!string.Equals(existing.ReceiverId, writeback.ReceiverId, StringComparison.Ordinal))
                    {
                        conflictingReceiver = true;
                    }
                }

                found = writeback;
            }

            if (!conflict && found is { } unique)
            {
                result[id] = conflictingReceiver ? unique with { ConflictingReceiver = true } : unique;
            }
        }

        return result;
    }

    private static bool TryWriteback(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, Writeback> writebackLocals,
        out Writeback writeback)
    {
        if (TryWritebackDirect(
            SemanticDefinitions.Deref(expression, definitions),
            definitions,
            expression is SemanticExpression.Local local ? local.Id : null,
            out writeback))
        {
            return true;
        }

        if (expression is SemanticExpression.Local reused
            && writebackLocals.TryGetValue(reused.Id, out writeback))
        {
            return true;
        }

        writeback = default;
        return false;
    }

    private static bool TryWritebackDirect(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int? localId,
        out Writeback writeback)
    {
        writeback = default;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: AddressWriteback or StoreWriteback,
                Arguments.Length: >= 2
            } intrinsic
            || !TryConstant(intrinsic.Arguments[1], out var offset))
        {
            return false;
        }

        // 基址对不上字段也仍然是写屏障的目的地址：Goto 方法里 this 常是
        // 「多结果未建模」的 Unknown，不能因此把整条 writeback 丢掉。
        var receiverId = ReceiverId(intrinsic.Arguments[0], definitions)
            ?? (intrinsic.Arguments[0] is SemanticExpression.Local local
                ? $"l{local.Id}"
                : "unknown");
        writeback = new Writeback(
            receiverId,
            offset,
            localId,
            string.Equals(intrinsic.Name, StoreWriteback, StringComparison.Ordinal));
        return true;
    }

    private static string? ReceiverId(
        SemanticExpression? expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is null)
        {
            return null;
        }

        // 先认表达式自己的局部/参数身份。Deref 成 NewObject 之后再按类型编号，
        // 字段站点和 writeback 会对不上——`x = new T(); x.f = v; load(store_writeback(x))`
        // 是显示类捕获的常见形状。
        if (expression is SemanticExpression.Local local)
        {
            return $"l{local.Id}";
        }

        if (expression is SemanticExpression.Parameter parameter)
        {
            return $"p{parameter.Index}";
        }

        return SemanticDefinitions.Deref(expression, definitions) switch
        {
            SemanticExpression.Parameter derefParameter => $"p{derefParameter.Index}",
            SemanticExpression.Local derefLocal => $"l{derefLocal.Id}",
            _ => null
        };
    }

    private static bool IsMetadataUsage(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        return SemanticDefinitions.Deref(expression, definitions)
            is SemanticExpression.RuntimeIntrinsic intrinsic
            && (intrinsic.Name.StartsWith("metadata.", StringComparison.Ordinal)
                || intrinsic.Name.StartsWith("got.", StringComparison.Ordinal));
    }

    /// <summary>
    /// 两实参 <c>store_writeback(arrPtr, 32)</c> 是 <c>add x, #kIl2CppSizeOfArray</c>。
    /// 值半已经降成元素写；负位移是开栈，不能收。位移更大时（<c>str x, [items + i*40, #64]!</c>：数组头 32 + 元素里第 32 字节的字段）
    /// 写回的基址同样就是 <c>arrPtr + off</c>，落在元素数据里；之后相对它的读写（g1 FurnitureHandler 的 <c>[x8, #-4]</c>）才按元素解得开。
    /// </summary>
    private static SemanticExpression? TryArrayHeaderWriteback(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: StoreWriteback,
                Arguments: [var basis, var immediate]
            }
            || !TryConstant(immediate, out var offset)
            || offset < ManagedArrayType.VectorOffset
            || !IsArrayObjectPointer(basis, definitions))
        {
            return null;
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "ptr.add",
            [basis, immediate],
            expression.Type,
            expression.Evidence);
    }

    private static bool IsArrayObjectPointer(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = PeelManagedPointer(SemanticDefinitions.Deref(expression, definitions));
        if (ManagedArrayType.IsSingleDimensional(current.Type)
            || ManagedArrayType.IsSingleDimensional(
                SemanticDefinitions.Deref(current, definitions).Type))
        {
            return true;
        }

        if (current is SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            return IsArrayObjectPointer(binary.Left, definitions)
                || IsArrayObjectPointer(binary.Right, definitions);
        }

        if (current is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ptr.add" or "arm64.add" or StoreWriteback or AddressWriteback,
                Arguments.Length: >= 2
            } add)
        {
            return IsArrayObjectPointer(add.Arguments[0], definitions)
                || IsArrayObjectPointer(add.Arguments[1], definitions);
        }

        return false;
    }

    /// <summary>
    /// 屏障地址常被收成 <c>(long)(ToPointer(this) + off)</c>。转换和 ToPointer 都不是地址运算。
    /// </summary>
    private static SemanticExpression PeelAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = SemanticDefinitions.Deref(expression, definitions);
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Unary
                {
                    Operator: "cast" or "int_convert" or "uint_convert" or "truncate" or "sign_extend" or "zero_extend"
                } unary)
            {
                current = SemanticDefinitions.Deref(unary.Operand, definitions);
                continue;
            }

            var peeled = PeelManagedPointer(current);
            if (ReferenceEquals(peeled, current))
            {
                return current;
            }

            current = SemanticDefinitions.Deref(peeled, definitions);
        }

        return current;
    }

    private static SemanticExpression PeelManagedPointer(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ToPointer" or "to.pointer" or "FromPointer" or "from.pointer",
                Arguments: [var inner]
            } => inner,
            SemanticExpression.Call
            {
                DisplayName: "ToPointer" or "to.pointer",
                Arguments: [var argument]
            } => argument,
            _ => expression
        };

    /// <summary>
    /// <c>address_writeback(p, n)</c> 的结果是更新后的地址，不是写进去的值。
    /// 负位移（<c>sp - frame</c>）同样是加法。
    /// </summary>
    private static SemanticExpression? TryUpdatedAddress(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: AddressWriteback,
                Arguments: [var basis, var displacement]
            }
            || !TryConstant(displacement, out var offset))
        {
            return null;
        }

        var evidence = expression.Evidence;
        var integer = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
        var type = basis.Type is TypeConstraint.Integer
            or TypeConstraint.NativePointer
            or TypeConstraint.ManagedReference
            or TypeConstraint.ManagedByRef
            ? basis.Type
            : integer;
        return new SemanticExpression.Binary(
            "+",
            basis,
            new SemanticExpression.Constant(offset, integer, evidence),
            type,
            evidence);
    }

    private static bool TryConstant(SemanticExpression expression, out long value) =>
        SemanticConstants.TryInt64(expression, out value);

    private static IEnumerable<SemanticExpression.Field> Fields(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign assign)
        {
            foreach (var field in Fields(assign.Target))
            {
                yield return field;
            }

            foreach (var field in Fields(assign.Value))
            {
                yield return field;
            }

            yield break;
        }

        foreach (var root in Roots(statement))
        {
            foreach (var field in Fields(root))
            {
                yield return field;
            }
        }
    }

    private static IEnumerable<SemanticExpression.Field> Fields(SemanticExpression expression)
    {
        if (expression is SemanticExpression.Field field)
        {
            yield return field;
        }

        foreach (var child in Children(expression))
        {
            foreach (var nested in Fields(child))
            {
                yield return nested;
            }
        }
    }

    private static IEnumerable<SemanticExpression> Roots(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign assign => [assign.Target, assign.Value],
            SemanticStatement.Expression expression => [expression.Value],
            SemanticStatement.Return { Value: { } value } => [value],
            SemanticStatement.Throw thrown => [thrown.Value],
            SemanticStatement.ConditionalBranch branch => [branch.Condition],
            SemanticStatement.IndirectBranch branch => [branch.Target],
            SemanticStatement.StoreIntrinsic store => store.Arguments,
            _ => []
        };

    /// <summary>直接子表达式：与 <see cref="SemanticExpressionWalk.Children"/> 同一份清单（自己列一份时漏了数组各维长度、初始化器、二维下标），lambda 体除外。</summary>
    private static IEnumerable<SemanticExpression> Children(SemanticExpression expression) =>
        // lambda 体是另一个方法里执行的，不算宿主这一句的读写。
        expression is SemanticExpression.Lambda ? [] : SemanticExpressionWalk.Children(expression);

    private static IEnumerable<SemanticExpression> Wrap(SemanticExpression? expression) =>
        expression is null ? [] : [expression];

    /// <summary>
    /// <c>Il2CppCodeGenWriteBarrier(sp+N, value)</c> 把 value 写进那个地址。
    /// 随后 <c>ldr [sp, #N]</c> 就是 value。位移 0 的 writeback 仍走字段配对。
    /// </summary>
    private sealed record BarrierWrite(
        int BlockId,
        int StatementIndex,
        int LocalId,
        long Offset,
        SemanticExpression Payload,
        HashSet<int> PayloadLocals,
        HashSet<int> PayloadParams,
        bool ReadsMemory);

    private sealed class BarrierReloadContext(
        IReadOnlyList<BarrierWrite> writes,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        Lazy<Dictionary<int, HashSet<int>>> dominators,
        int pointerSize)
    {
        public IReadOnlyList<BarrierWrite> Writes { get; } = writes;
        public IReadOnlyDictionary<int, SemanticBlock> Blocks { get; } = blocks;
        public IReadOnlyDictionary<int, List<int>> Predecessors { get; } = predecessors;
        public Lazy<Dictionary<int, HashSet<int>>> Dominators { get; } = dominators;
        public int PointerSize { get; } = pointerSize;
    }

    private static BarrierReloadContext BuildBarrierReloadContext(SemanticMethod method, int pointerSize)
    {
        var writes = new List<BarrierWrite>();
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method, includeExceptionEdges: true);
        var dominators = new Lazy<Dictionary<int, HashSet<int>>>(() => SemanticDominators.WithExceptionEdges(method));
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var value = statement switch
                {
                    SemanticStatement.Expression expression => expression.Value,
                    SemanticStatement.Assign assign => assign.Value,
                    _ => null
                };
                if (value is not SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "il2cpp.write_barrier",
                        Arguments.Length: 2
                    } barrier)
                {
                    continue;
                }

                SemanticExpression payload;
                int local;
                long offset;
                if (TryOffsetAddress(barrier.Arguments[0], out local, out offset) && offset != 0)
                {
                    payload = barrier.Arguments[1];
                }
                else if (TryOffsetAddress(barrier.Arguments[1], out local, out offset) && offset != 0)
                {
                    payload = barrier.Arguments[0];
                }
                else
                {
                    continue;
                }

                var payloadLocals = new HashSet<int>();
                var payloadParams = new HashSet<int>();
                var readsMemory = false;
                foreach (var node in SemanticExpressionWalk.All(payload))
                {
                    switch (node)
                    {
                        case SemanticExpression.Local pl:
                            payloadLocals.Add(pl.Id);
                            break;
                        case SemanticExpression.Parameter pp:
                            payloadParams.Add(pp.Index);
                            break;
                        case SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference:
                        case SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] }:
                            readsMemory = true;
                            break;
                    }
                }

                writes.Add(new BarrierWrite(block.Id, index, local, offset, payload, payloadLocals, payloadParams, readsMemory));
            }
        }

        return new BarrierReloadContext(writes, blocks, predecessors, dominators, pointerSize);
    }

    private static bool TryBarrierReload(
        SemanticExpression expression,
        BarrierReloadContext barrierReloads,
        int useBlockId,
        int useStmtIndex,
        out SemanticExpression payload)
    {
        payload = default!;
        if (barrierReloads.Writes.Count == 0
            || expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: 1 or 2
            } load
            || FrameByteIntervals.IsVolatileOrAcquireLoad(load)
            || (load.AccessWidth > 0 && load.AccessWidth != barrierReloads.PointerSize)
            || !TryOffsetAddress(load.Arguments[0], out var local, out var offset))
        {
            return false;
        }

        if (load.Arguments.Length == 2)
        {
            if (!TryConstant(load.Arguments[1], out var extra))
            {
                return false;
            }

            offset += extra;
        }

        if (offset == 0)
        {
            return false;
        }

        BarrierWrite? best = null;
        foreach (var candidate in barrierReloads.Writes)
        {
            if (candidate.LocalId != local || candidate.Offset != offset)
            {
                continue;
            }

            var dominates = candidate.BlockId == useBlockId
                ? candidate.StatementIndex < useStmtIndex
                : barrierReloads.Dominators.Value.TryGetValue(useBlockId, out var useDoms)
                    && useDoms.Contains(candidate.BlockId);
            if (!dominates)
            {
                continue;
            }

            if (best is null
                || (candidate.BlockId == best.BlockId
                    ? candidate.StatementIndex > best.StatementIndex
                    : (barrierReloads.Dominators.Value.TryGetValue(candidate.BlockId, out var candDoms)
                        && candDoms.Contains(best.BlockId))))
            {
                best = candidate;
            }
        }

        if (best is null || HasInterveningClobber(barrierReloads, best, useBlockId, useStmtIndex))
        {
            return false;
        }

        payload = best.Payload;
        return true;
    }

    private static bool HasInterveningClobber(
        BarrierReloadContext context,
        BarrierWrite write,
        int useBlockId,
        int useStmtIndex)
    {
        var pointerSize = context.PointerSize;

        bool StatementClobbers(SemanticStatement statement)
        {
            if (statement is SemanticStatement.MemoryFence or SemanticStatement.Throw)
            {
                return true;
            }

            if (statement is SemanticStatement.Assign { Target: var target })
            {
                switch (target)
                {
                    case SemanticExpression.Local assignedLocal
                        when assignedLocal.Id == write.LocalId || write.PayloadLocals.Contains(assignedLocal.Id):
                        return true;
                    case SemanticExpression.Parameter assignedParam
                        when write.PayloadParams.Contains(assignedParam.Index):
                        return true;
                    case SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Dereference:
                        return true;
                }
            }

            if (statement is SemanticStatement.StoreIntrinsic store)
            {
                if (!TryStoreSlot(store, pointerSize, out var storeLocal, out var storeOffset, out var storeWidth))
                {
                    return true;
                }

                if (storeLocal != write.LocalId)
                {
                    return true;
                }

                if (storeOffset < write.Offset + pointerSize && write.Offset < storeOffset + storeWidth)
                {
                    return true;
                }

                return false;
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                switch (expr)
                {
                    case SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.NewArray:
                        return true;
                    case SemanticExpression.RuntimeIntrinsic { Name: "il2cpp.write_barrier", Arguments.Length: 2 } barrier:
                        if ((TryOffsetAddress(barrier.Arguments[0], out var bLocal, out var bOffset)
                                || TryOffsetAddress(barrier.Arguments[1], out bLocal, out bOffset))
                            && (bLocal != write.LocalId || (bOffset < write.Offset + pointerSize && write.Offset < bOffset + pointerSize)))
                        {
                            return true;
                        }

                        break;
                    case SemanticExpression.RuntimeIntrinsic { Name: ['c', 'a', 'l', 'l', '.', ..] or "memset" or "memcpy" }:
                        return true;
                }
            }

            return false;
        }

        if (write.BlockId == useBlockId)
        {
            if (!context.Blocks.TryGetValue(useBlockId, out var sameBlock))
            {
                return true;
            }

            for (var index = write.StatementIndex + 1; index < useStmtIndex; index++)
            {
                if (StatementClobbers(sameBlock.Statements[index]))
                {
                    return true;
                }
            }

            return false;
        }

        if (!context.Blocks.TryGetValue(useBlockId, out var useBlock))
        {
            return true;
        }

        for (var index = 0; index < useStmtIndex; index++)
        {
            if (StatementClobbers(useBlock.Statements[index]))
            {
                return true;
            }
        }

        var visited = new HashSet<int> { useBlockId };
        var stack = new Stack<int>();
        if (context.Predecessors.TryGetValue(useBlockId, out var initialIncoming))
        {
            foreach (var pred in initialIncoming)
            {
                stack.Push(pred);
            }
        }

        while (stack.Count > 0)
        {
            var blockId = stack.Pop();
            if (!visited.Add(blockId) || !context.Blocks.TryGetValue(blockId, out var current))
            {
                continue;
            }

            if (blockId == write.BlockId)
            {
                for (var index = write.StatementIndex + 1; index < current.Statements.Length; index++)
                {
                    if (StatementClobbers(current.Statements[index]))
                    {
                        return true;
                    }
                }

                continue;
            }

            for (var index = 0; index < current.Statements.Length; index++)
            {
                if (StatementClobbers(current.Statements[index]))
                {
                    return true;
                }
            }

            if (context.Predecessors.TryGetValue(blockId, out var incoming))
            {
                foreach (var pred in incoming)
                {
                    stack.Push(pred);
                }
            }
        }

        return false;
    }

    private static bool TryStoreSlot(
        SemanticStatement.StoreIntrinsic store,
        int pointerSize,
        out int local,
        out long offset,
        out int width)
    {
        local = 0;
        offset = 0;
        width = FrameByteIntervals.ConservativeStoreWidth(store, pointerSize: pointerSize);
        if (store.Arguments.Length < 2)
        {
            return false;
        }

        var addrIndex = store.KnownAddressStart is { } known && known >= 0 && known < store.Arguments.Length
            ? known
            : FrameByteIntervals.ValueOperandCount(store);
        if (addrIndex < 0 || addrIndex >= store.Arguments.Length)
        {
            return false;
        }

        if (!TryOffsetAddress(store.Arguments[addrIndex], out local, out offset))
        {
            return false;
        }

        if (addrIndex + 1 < store.Arguments.Length)
        {
            if (addrIndex + 2 == store.Arguments.Length && TryConstant(store.Arguments[addrIndex + 1], out var extra))
            {
                offset += extra;
                return true;
            }

            return false;
        }

        return true;
    }

    private static bool TryOffsetAddress(
        SemanticExpression expression,
        out int local,
        out long offset)
    {
        local = 0;
        offset = 0;
        switch (expression)
        {
            case SemanticExpression.Local bare:
                local = bare.Id;
                return true;
            case SemanticExpression.Binary { Operator: "+", Left: SemanticExpression.Local left, Right: var right }
                when TryConstant(right, out offset):
                local = left.Id;
                return true;
            case SemanticExpression.Binary { Operator: "+", Left: var leftValue, Right: SemanticExpression.Local right }
                when TryConstant(leftValue, out offset):
                local = right.Id;
                return true;
            default:
                return false;
        }
    }

    /// <summary>
    /// 只含一个字段的值类型按那个字段返回：<c>new PlayerActions(this)</c>
    /// 在寄存器里就是那颗引用。字段类型对不上、后面还有字段，就不包。
    /// </summary>
    private static SemanticMethod WrapSingleFieldStructReturn(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        int pointerSize,
        out int wrapped)
    {
        wrapped = 0;
        if (lookup is null
            || method.ReturnType is not TypeConstraint.ManagedValue { Type: { } key }
            || lookup.FindInstanceField(key, 0, method.Method.DeclaringType) is not { } field
            || FieldStep(field.Type, pointerSize) is not { } step
            || step <= 0
            || lookup.FindInstanceField(key, step, method.Method.DeclaringType) is not null
            || HasAdditionalInstanceFields(key, field, step, lookup, method.Method.DeclaringType))
        {
            return method;
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changed = false;
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Return { Value: { } value } returned
                    && SameType(value.Type, field.Type))
                {
                    statements.Add(returned with
                    {
                        Value = new SemanticExpression.NewObject(
                            key,
                            [value],
                            method.ReturnType,
                            returned.Evidence)
                    });
                    wrapped++;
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

        return wrapped == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool HasAdditionalInstanceFields(
        TypeKey key,
        InstanceFieldBinding firstField,
        int firstStep,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (lookup.CompleteUnboxedInstanceFields(key, context) is { Count: > 0 } allFields)
        {
            return allFields.Count != 1;
        }

        if (lookup.UnboxedInstanceSize(key, context) is > 0 and var totalSize)
        {
            if (totalSize <= firstStep)
            {
                return false;
            }

            for (long offset = firstStep; offset < totalSize; offset++)
            {
                if (lookup.FindInstanceField(key, offset, context) is { } other
                    && !string.Equals(other.Key.Name, firstField.Key.Name, StringComparison.Ordinal))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static int? FieldStep(TypeConstraint type, int pointerSize = 8) => type switch
    {
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerSize,
        TypeConstraint.Integer { Width: 1 } => 1,
        TypeConstraint.Integer { Width: > 0 } integer => Math.Max(1, (integer.Width + 7) / 8),
        TypeConstraint.Float { Width: > 0 } floating => Math.Max(1, floating.Width / 8),
        TypeConstraint.Enum { Underlying.Width: > 0 } enumeration => Math.Max(1, (enumeration.Underlying.Width + 7) / 8),
        _ => null
    };

    private static bool SameType(TypeConstraint left, TypeConstraint right) =>
        left is TypeConstraint.ManagedReference { Type: { } leftType }
            && right is TypeConstraint.ManagedReference { Type: { } rightType }
            && leftType.Equals(rightType)
        || left is TypeConstraint.Integer { Width: var leftBits }
            && right is TypeConstraint.Integer { Width: var rightBits }
            && leftBits == rightBits
        || left is TypeConstraint.Float { Width: var leftWidth }
            && right is TypeConstraint.Float { Width: var rightWidth }
            && leftWidth == rightWidth;
}
