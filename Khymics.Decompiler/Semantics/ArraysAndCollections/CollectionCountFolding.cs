using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record CollectionCountFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把集合 <c>Count</c> 的内联读折回属性。
///
/// 64 位 il2cpp 里 <c>List&lt;T&gt;</c> / <c>Stack&lt;T&gt;</c> 的实例布局是确定的
/// （<c>Il2CppObject</c> 头 16 字节之后 <c>_items</c>/<c>_array</c>@16、<c>_size</c>@24）。
/// 源码写 <c>collection.Count</c>，getter 被内联成读后备字段或 <c>ldr w, [x, #24]</c>。
/// 已经折成 <c>._size</c> / <c>._count</c> 时按 BCL 字段名收；裸偏移必须先证明
/// 接收者是 List/Stack，绝不能只凭 24 去猜——数组 <c>Length</c>、Queue 的 head
/// 都可能落在附近。
/// </summary>
public static class CollectionCountFolding
{
    public const long ListSizeOffset = 24;
    public const long ListVersionOffset = 28;
    internal const long DefaultListItemsOffset = 16;

    /// <summary>
    /// 按元数据真实布局解析 <c>System.Collections.Generic.List&lt;T&gt;</c> 的 <c>_items</c>/<c>_size</c>/<c>_version</c> 偏移
    /// （兼容 Mono <c>mscorlib.dll</c> 与 Unity 6000.5+ CoreCLR <c>System.Private.CoreLib.dll</c>）；
    /// 合成单测缺少 BCL 元数据时回退到默认 64 位偏移（16/24/28）。
    /// </summary>
    internal static (long Items, long Size, long Version) ResolveListOffsets(IInstanceFieldLookup? lookup, int pointerSize = 8)
    {
        var ptr = (lookup as IAbiLayoutClassifier)?.PointerSize is > 0 and var abiPtr
            ? abiPtr
            : (lookup as IStaticFieldLookup)?.PointerSize is > 0 and var sPtr
                ? (int)sPtr
                : pointerSize;
        var defaultItems = (long)ptr * 2;
        var defaultSize = (long)ptr * 3;
        var defaultVersion = defaultSize + 4;
        if (lookup is null)
        {
            return (defaultItems, defaultSize, defaultVersion);
        }

        foreach (var asm in new[] { "System.Private.CoreLib.dll", "mscorlib.dll", string.Empty })
        {
            var listKey = new TypeKey(asm, "System.Collections.Generic", "List`1");
            var items = lookup.InstanceFieldOffset(listKey, new FieldKey(listKey, "_items"));
            var size = lookup.InstanceFieldOffset(listKey, new FieldKey(listKey, "_size"));
            var version = lookup.InstanceFieldOffset(listKey, new FieldKey(listKey, "_version"));
            if (items is > 0 || size is > 0 || version is > 0)
            {
                return (
                    items ?? defaultItems,
                    size ?? defaultSize,
                    version ?? defaultVersion);
            }
        }

        return (defaultItems, defaultSize, defaultVersion);
    }

    /// <summary>
    /// 被调方法自己的体正好是这里认的形状（反内联提升模板时就会分析它）：折成对自身的调用
    /// 是无限递归，不收。
    /// </summary>
    public static CollectionCountFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fieldLookup = null,
        IAbiLayoutClassifier? abi = null)
    {
        var result = ApplyCore(method, fieldLookup, abi);
        return result.Folded > 0 && SelfCallGuard.Introduced(method, result.Method)
            ? new CollectionCountFoldingResult(method, 0)
            : result;
    }

    private static CollectionCountFoldingResult ApplyCore(
        SemanticMethod method,
        IInstanceFieldLookup? fieldLookup,
        IAbiLayoutClassifier? abi)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerSize = SemanticLayoutHelper.ResolvePointerSize(method, fieldLookup, abi);
        var listOffsets = ResolveListOffsets(fieldLookup, pointerSize);
        var coreLib = SemanticLayoutHelper.CoreLibAssembly(method, fieldLookup);
        var definitions = SemanticDefinitions.Collect(method);
        return ApplyWithDefinitions(method, fieldLookup, definitions, listOffsets, coreLib);
    }

    private static CollectionCountFoldingResult ApplyWithDefinitions(
        SemanticMethod method,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib)
    {
        var lists = ListLocals(method);
        var (uniqueReceiver, uniqueType) = UniqueListUsage(method, coreLib);

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            if (TryRewriteBlockClearTail(
                    method,
                    block.Id,
                    statements,
                    uniqueReceiver,
                    uniqueType,
                    coreLib,
                    ref folded))
            {
                changed = true;
            }
            else
            {
                for (var index = 0; index < statements.Count; index++)
                {
                    if (Rewrite(statements[index], lists, fieldLookup, definitions, listOffsets, coreLib, ref folded) is not { } replacement
                        || ReferenceEquals(replacement, statements[index]))
                    {
                        continue;
                    }

                    statements[index] = replacement;
                    changed = true;
                }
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
        var cleared = FoldCfgListClears(current, lists, listOffsets, coreLib, ref folded);
        return folded == 0
            ? new CollectionCountFoldingResult(method, 0)
            : new CollectionCountFoldingResult(cleared, folded);
    }

    private static SemanticStatement? Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        ref int folded)
    {
        return statement switch
        {
            SemanticStatement.Assign assign => new SemanticStatement.Assign(
                assign.Target,
                Rewrite(assign.Value, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                assign.Evidence),
            SemanticStatement.Expression expression =>
                TryListClearIntrinsic(expression.Value, lists, definitions, listOffsets, coreLib, expression.Evidence, ref folded)
                ?? new SemanticStatement.Expression(
                    Rewrite(expression.Value, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                    expression.Evidence),
            SemanticStatement.Return { Value: { } value } returnStatement =>
                new SemanticStatement.Return(
                    Rewrite(value, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                    returnStatement.Evidence),
            SemanticStatement.Throw throwStatement => new SemanticStatement.Throw(
                Rewrite(throwStatement.Value, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                throwStatement.Evidence),
            SemanticStatement.ConditionalBranch branch => new SemanticStatement.ConditionalBranch(
                Rewrite(branch.Condition, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                branch.TrueBlock,
                branch.FalseBlock,
                branch.Evidence),
            SemanticStatement.IndirectBranch branch => new SemanticStatement.IndirectBranch(
                Rewrite(branch.Target, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                branch.Evidence),
            SemanticStatement.StoreIntrinsic store =>
                TryListClearIntrinsic(
                    new SemanticExpression.RuntimeIntrinsic(
                        store.Name,
                        store.Arguments,
                        new TypeConstraint.Unknown(store.Evidence),
                        store.Evidence),
                    lists,
                    definitions,
                    listOffsets,
                    coreLib,
                    store.Evidence,
                    ref folded)
                // 用 with 保住 AccessWidth：后面按写宽拆成对 / 宽写（stp q, q 一次 32 字节）的趟要看它。
                ?? store with { Arguments = Rewrite(store.Arguments, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded) },
            _ => statement
        };
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], lists, fieldLookup, definitions, listOffsets, coreLib, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        ref int folded)
    {
        if (TryCountProperty(expression, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded) is { } counted)
        {
            return counted;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: >= 2
            } load
            && IsOffset(load.Arguments[1], listOffsets.Size)
            && SizeOffsetCollectionReceiver(load.Arguments[0], lists) is { } sized)
        {
            folded++;
            // 二进制里只是一次 `_size` 读（内联的 getter），按内联访问器记：后面各趟与字段读同账，不当成可能改写别处的真调用。
            return new SemanticExpression.Call(
                new MethodKey(sized.Type, "get_Count"),
                "get_Count",
                sized.Receiver,
                [],
                CallDispatch.Direct,
                new TypeConstraint.Integer(32, Signedness.Signed, load.Evidence),
                load.Evidence)
            {
                InlinedAccessor = InlinedAccessorKind.Getter,
                InlinedField = new FieldKey(sized.Type, "_size")
            };
        }

        return expression switch
        {
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                Right = Rewrite(binary.Right, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded)
            },
            SemanticExpression.Call call => ItemCall(
                call with
                {
                    Receiver = call.Receiver is { } nested
                        ? Rewrite(nested, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded)
                        : null,
                    Arguments = Rewrite(call.Arguments, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded)
                },
                lists,
                fieldLookup,
                ref folded),
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? Rewrite(nested, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                Index = Rewrite(element.Index, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(created.Arguments, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded)
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteStatements(lambda.Body, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded)
            },
            SemanticExpression.NewArray array => array with
            {
                Length = Rewrite(array.Length, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                ExtraLengths = Rewrite(array.ExtraLengths, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
                Elements = Rewrite(array.Elements, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(intrinsic.Arguments, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticStatement> RewriteStatements(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        var changed = false;
        for (var index = 0; index < builder.Count; index++)
        {
            if (Rewrite(builder[index], lists, fieldLookup, definitions, listOffsets, coreLib, ref folded) is not { } replacement
                || ReferenceEquals(replacement, builder[index]))
            {
                continue;
            }

            builder[index] = replacement;
            changed = true;
        }

        if (StripRedundantArrayClear(builder, lists, definitions, listOffsets, ref folded))
        {
            changed = true;
        }

        return changed ? builder.ToImmutable() : body;
    }

    private static readonly TypeKey ICollectionType = new("mscorlib.dll", "System.Collections", "ICollection");

    private static Dictionary<int, TypeKey> ListLocals(SemanticMethod method)
    {
        var lists = new Dictionary<int, TypeKey>();
        // 按全方法到达定义格分析每个局部：
        // 若一个局部至少有一条非空定义，且全部非空非占位定义都是 List<T>/Stack<T>（偏移 24 均为 _size），
        // 则即使不同分支来自不同泛型实参的调用返回值（如 switch 各臂分别赋 List<A> / List<B> / List<C> 汇成 IList），
        // 偏移 24 读仍严格等价于 .Count（同类用原 TypeKey，异构闭合实例用 ICollection）。
        var assignmentsByLocal = new Dictionary<int, List<SemanticExpression>>();
        var directCalls = new Dictionary<int, TypeKey>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                if (!assignmentsByLocal.TryGetValue(local.Id, out var list))
                {
                    assignmentsByLocal[local.Id] = list = [];
                }

                list.Add(value);
                Collect(value, directCalls);
            }
            else
            {
                foreach (var expression in Expressions(statement))
                {
                    Collect(expression, directCalls);
                }
            }
        }

        // 先登记「直接由明确尺寸集合构造/字段/调用定义」且没有冲突定义的局部，再经拷贝与条件选择做不动点传播。
        for (var round = 0; round < 8; round++)
        {
            var changed = false;
            foreach (var (localId, values) in assignmentsByLocal)
            {
                if (lists.ContainsKey(localId))
                {
                    continue;
                }

                if (TryResolveAllSizeOffsetDefinitions(localId, values, lists, out var resolved))
                {
                    lists[localId] = resolved;
                    changed = true;
                }
            }

            if (!changed)
            {
                break;
            }
        }

        // 兜底保留：局部直接作为 List<T>/Stack<T> 实例方法的接收者使用（且未在赋值分析中出现明确非集合定义）时照常登记。
        foreach (var (localId, type) in directCalls)
        {
            lists.TryAdd(localId, type);
        }

        // 若某局部在部分路径上仅来自直接调用接收者种子（形参/未显式赋值局部），再通过纯拷贝链传播给后继副本。
        var copies = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local
                && assign.Value is SemanticExpression.Local)
            .Select(assign => (
                Target: ((SemanticExpression.Local)assign.Target).Id,
                Source: ((SemanticExpression.Local)assign.Value).Id))
            .ToArray();
        for (var round = 0; round < 8; round++)
        {
            var changed = false;
            foreach (var (target, source) in copies)
            {
                if (!assignmentsByLocal.TryGetValue(target, out var targetDefs))
                {
                    continue;
                }

                if (lists.TryGetValue(source, out var type)
                    && targetDefs.All(rhs => IsNeutralCollectionInit(rhs)
                        || (rhs is SemanticExpression.Local copy && (copy.Id == target || lists.ContainsKey(copy.Id)))
                        || DirectSizeOffsetCollectionType(rhs) is not null)
                    && lists.TryAdd(target, type))
                {
                    changed = true;
                }
            }

            if (!changed)
            {
                break;
            }
        }

        return lists;
    }

    private static bool TryResolveAllSizeOffsetDefinitions(
        int localId,
        List<SemanticExpression> values,
        IReadOnlyDictionary<int, TypeKey> known,
        out TypeKey resolved)
    {
        resolved = default;
        TypeKey? first = null;
        var heterogeneous = false;
        var sawConcrete = false;

        foreach (var rhs in values)
        {
            if (IsNeutralCollectionInit(rhs))
            {
                continue;
            }

            if (rhs is SemanticExpression.Local self && self.Id == localId)
            {
                continue;
            }

            if (!TryExtractSizeOffsetType(rhs, localId, known, out var rhsType, out var rhsHeterogeneous))
            {
                return false;
            }

            sawConcrete = true;
            if (rhsHeterogeneous || TypeKey.SameDefinition(rhsType, ICollectionType))
            {
                heterogeneous = true;
            }
            else if (first is null)
            {
                first = rhsType;
            }
            else if (!first.Value.Equals(rhsType))
            {
                heterogeneous = true;
            }
        }

        if (!sawConcrete)
        {
            return false;
        }

        resolved = heterogeneous || first is null ? ICollectionType : first.Value;
        return true;
    }

    private static bool TryExtractSizeOffsetType(
        SemanticExpression expression,
        int selfLocalId,
        IReadOnlyDictionary<int, TypeKey> known,
        out TypeKey type,
        out bool heterogeneous)
    {
        type = default;
        heterogeneous = false;

        if (DirectSizeOffsetCollectionType(expression) is { } direct)
        {
            type = direct;
            return true;
        }

        if (expression is SemanticExpression.Local local && known.TryGetValue(local.Id, out var fromLocal))
        {
            type = fromLocal;
            heterogeneous = TypeKey.SameDefinition(fromLocal, ICollectionType);
            return true;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "cselect" or "ssa.select",
                Arguments: [_, var whenTrue, var whenFalse]
            })
        {
            var trueNeutral = IsNeutralCollectionInit(whenTrue) || (whenTrue is SemanticExpression.Local lt && lt.Id == selfLocalId);
            var falseNeutral = IsNeutralCollectionInit(whenFalse) || (whenFalse is SemanticExpression.Local lf && lf.Id == selfLocalId);
            if (trueNeutral && falseNeutral)
            {
                return false;
            }

            TypeKey? tKey = null;
            TypeKey? fKey = null;
            var tHet = false;
            var fHet = false;
            if (!trueNeutral)
            {
                if (!TryExtractSizeOffsetType(whenTrue, selfLocalId, known, out var tk, out tHet))
                {
                    return false;
                }

                tKey = tk;
            }

            if (!falseNeutral)
            {
                if (!TryExtractSizeOffsetType(whenFalse, selfLocalId, known, out var fk, out fHet))
                {
                    return false;
                }

                fKey = fk;
            }

            heterogeneous = tHet || fHet || (tKey is not null && fKey is not null && !tKey.Value.Equals(fKey.Value));
            type = heterogeneous ? ICollectionType : (tKey ?? fKey)!.Value;
            return true;
        }

        return false;
    }

    private static bool IsNeutralCollectionInit(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" or "Default" }
        || expression is SemanticExpression.Constant { Value: null }
        || IsZero(expression);

    private static TypeKey? DirectSizeOffsetCollectionType(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.NewObject created when IsSizeOffsetCollection(created.ObjectType) => created.ObjectType,
            SemanticExpression.Field field when FieldSizeOffsetCollectionType(field) is { } fieldType => fieldType,
            _ when expression.Type is TypeConstraint.ManagedReference { Type: { } type } && IsSizeOffsetCollection(type) => type,
            _ => null
        };

    private static void Collect(SemanticExpression expression, Dictionary<int, TypeKey> lists)
    {
        switch (expression)
        {
            case SemanticExpression.Call call:
                if (call.Receiver is SemanticExpression.Local receiver
                    && call.Method is { } method
                    && IsSizeOffsetCollection(method.DeclaringType))
                {
                    lists.TryAdd(receiver.Id, method.DeclaringType);
                }

                if (call.Receiver is { } nested)
                {
                    Collect(nested, lists);
                }

                foreach (var argument in call.Arguments)
                {
                    Collect(argument, lists);
                }

                break;
            case SemanticExpression.Binary binary:
                Collect(binary.Left, lists);
                Collect(binary.Right, lists);
                break;
            case SemanticExpression.Unary unary:
                Collect(unary.Operand, lists);
                break;
            case SemanticExpression.Field field:
                if (field.Receiver is { } fieldReceiver)
                {
                    Collect(fieldReceiver, lists);
                }

                break;
            case SemanticExpression.ArrayElement element:
                Collect(element.Array, lists);
                Collect(element.Index, lists);
                if (element.Second is { } trailing)
                {
                    Collect(trailing, lists);
                }

                break;
            case SemanticExpression.NewObject created:
                foreach (var argument in created.Arguments)
                {
                    Collect(argument, lists);
                }

                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                foreach (var argument in intrinsic.Arguments)
                {
                    Collect(argument, lists);
                }

                break;
        }
    }

    private static IEnumerable<SemanticExpression> Expressions(SemanticStatement statement)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
                yield return assign.Value;
                break;
            case SemanticStatement.Expression expression:
                yield return expression.Value;
                break;
            case SemanticStatement.Return { Value: { } value }:
                yield return value;
                break;
            case SemanticStatement.Throw throwStatement:
                yield return throwStatement.Value;
                break;
            case SemanticStatement.ConditionalBranch branch:
                yield return branch.Condition;
                break;
            case SemanticStatement.StoreIntrinsic store:
                foreach (var argument in store.Arguments)
                {
                    yield return argument;
                }

                break;
        }
    }

    /// <summary>
    /// 共享泛型的 <c>get_Item</c> / <c>Pop</c> / <c>Peek</c> / <c>Dequeue</c>
    /// 在 metadata 里返回 <c>object</c>。接收者已经是构造后的集合时，元素就是 T——
    /// 否则发射端会凭空写成 <c>(List&lt;string&gt;)stack.Pop()</c>。
    /// </summary>
    private static SemanticExpression ItemCall(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        ref int folded)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        if (CollectionType(call.Receiver, lists, call.Method) is not { } type
            || WellKnownBclMembers.ElementType(type, name) is not { } element
            || TypeConstraintShape.Same(
                call.Type,
                ConstraintFromKey(element, call.Evidence, fieldLookup)))
        {
            return call;
        }

        folded++;
        var item = ConstraintFromKey(element, call.Evidence, fieldLookup);
        return call with
        {
            Type = item,
            Method = call.Method is { } method
                ? method with { DeclaringType = type }
                : null
        };
    }

    private static TypeKey? CollectionType(
        SemanticExpression? receiver,
        IReadOnlyDictionary<int, TypeKey> lists,
        MethodKey? method)
    {
        switch (receiver)
        {
            case SemanticExpression.Local local when lists.TryGetValue(local.Id, out var known):
                return known;
            case SemanticExpression.Field
            {
                Type: TypeConstraint.ManagedReference { Type: { } fieldType }
            } when WellKnownBclMembers.IsBclCollection(fieldType):
                return fieldType;
            case SemanticExpression.Parameter
            {
                Type: TypeConstraint.ManagedReference { Type: { } parameterType }
            } when WellKnownBclMembers.IsBclCollection(parameterType):
                return parameterType;
            default:
                return method?.DeclaringType is { } declared
                    && WellKnownBclMembers.IsBclCollection(declared)
                        ? declared
                        : null;
        }
    }

    private static TypeConstraint ConstraintFromKey(
        TypeKey key,
        EvidenceSet evidence,
        IInstanceFieldLookup? fieldLookup = null) =>
        key.FullName switch
        {
            "System.Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            "System.Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
            "System.SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
            "System.Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
            "System.UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
            "System.Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
            "System.UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
            "System.Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            "System.UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            "System.Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "System.Single" => new TypeConstraint.Float(32, evidence),
            "System.Double" => new TypeConstraint.Float(64, evidence),
            "System.String" => new TypeConstraint.ManagedReference(key, evidence),
            _ => fieldLookup?.FindInstanceField(key, 0) is not null
                ? new TypeConstraint.ManagedValue(key, evidence)
                : new TypeConstraint.ManagedReference(key, evidence)
        };

    /// <summary>
    /// <c>Clear()</c> 被内联成一次复合写：<c>_size@24 = 0</c> 且 <c>_version@28++</c>。
    /// 源码里就是 <c>list.Clear()</c>，拆开写偏移既不可读也编不过。
    /// </summary>
    private static SemanticStatement? TryListClearIntrinsic(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        EvidenceSet evidence,
        ref int folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "store.compound",
                Arguments.Length: 4
            } store
            || !IsZero(store.Arguments[0])
            || !IsIncrement(store.Arguments[1], definitions)
            || !IsOffset(store.Arguments[3], listOffsets.Size)
            || !TryClearDestination(store.Arguments[2], lists, coreLib, out var destination, out var listType))
        {
            return null;
        }

        // 24/28 这对布局就是 List._size / _version。字段类型还没标成 List`1
        // 时（script 侧常是裸 ManagedReference）也按 Clear 收，不能等定型。
        // 接收者可以是局部，也可以是已经折成的字段（this._items）。
        folded++;
        return new SemanticStatement.Expression(
            new SemanticExpression.Call(
                new MethodKey(listType, "Clear"),
                "Clear",
                destination,
                [],
                CallDispatch.Direct,
                new TypeConstraint.ManagedValue(
                    new TypeKey(coreLib, "System", "Void"),
                    store.Evidence),
                store.Evidence),
            store.Evidence);
    }

    /// <summary>
    /// 引用类型 <c>List.Clear</c> 内联后，<c>_size/_version</c> 的复合写会先收成
    /// <c>list.Clear()</c>，后面还留着 <c>if (oldSize &gt; 0) Array.Clear(_items, 0, oldSize)</c>。
    /// 源码里就是这一次 Clear，不能把 Array.Clear 再写出来。
    /// </summary>
    private static SemanticMethod StripInlinedArrayClear(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        ref int folded)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var inheritedExceptions = new Dictionary<int, ImmutableArray<int>>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var incoming = IncomingClearedReceivers(
                method,
                blocks,
                predecessors,
                block.Id,
                lists);
            var strippedArrayClear = StripRedundantArrayClear(method, block.Id, statements, lists, definitions, incoming, listOffsets, ref folded);
            if (strippedArrayClear && !block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                // 内联 List.Clear() 时异常边（如 lock 的 finally）挂在可能抛异常的 Array.Clear 块上，而 list.Clear() 被折进了前驱的 _size/_version 块。
                // 删掉 Array.Clear 并消掉该分支时，必须把原异常边继承给执行 list.Clear() 的块，否则 list.Clear() 会掉出 try/lock 区域。
                PropagateClearExceptionEdge(blocks, predecessors, block.Id, block.ExceptionSuccessors, inheritedExceptions, lists);
            }

            var changed = strippedArrayClear;
            if (SimplifyEmptyClearBranch(statements, method, block.Id, lists, definitions, predecessors, listOffsets, incoming))
            {
                changed = true;
            }

            if (!changed)
            {
                continue;
            }

            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                statements.ToImmutable(),
                block.ExceptionSuccessors);
        }

        foreach (var (targetId, exceptions) in inheritedExceptions)
        {
            var current = rewritten.GetValueOrDefault(targetId) ?? blocks[targetId];
            if (current.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                rewritten[targetId] = new SemanticBlock(current.Id, current.Statements, exceptions);
            }
        }

        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static void PropagateClearExceptionEdge(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        int startBlockId,
        ImmutableArray<int> exceptions,
        Dictionary<int, ImmutableArray<int>> inherited,
        IReadOnlyDictionary<int, TypeKey> lists)
    {
        var visited = new HashSet<int> { startBlockId };
        var queue = new Queue<int>();
        if (predecessors.TryGetValue(startBlockId, out var direct))
        {
            foreach (var pred in direct)
            {
                queue.Enqueue(pred);
            }
        }

        while (queue.Count > 0)
        {
            var currentId = queue.Dequeue();
            if (!visited.Add(currentId) || !blocks.TryGetValue(currentId, out var current))
            {
                continue;
            }

            if (current.Statements.Any(s => s is SemanticStatement.Expression { Value: SemanticExpression.Call call } && IsListClearCall(call, lists)))
            {
                if (current.ExceptionSuccessors.IsDefaultOrEmpty && !inherited.ContainsKey(currentId))
                {
                    inherited[currentId] = exceptions;
                }

                continue;
            }

            // 沿纯跳板或只读 `_items` 字段的过渡块继续向上找执行 list.Clear() 的块。
            if (current.Statements.All(s =>
                    s is SemanticStatement.Branch
                    || s is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Field { Key.Name: "_items" } })
                && predecessors.TryGetValue(currentId, out var more))
            {
                foreach (var pred in more)
                {
                    queue.Enqueue(pred);
                }
            }
        }
    }

    private static bool StripRedundantArrayClear(
        ImmutableArray<SemanticStatement>.Builder statements,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        ref int folded) =>
        StripRedundantArrayClear(null, -1, statements, lists, definitions, [], listOffsets, ref folded);

    /// <summary>
    /// 同一语句序列里的 <c>list.Clear()</c>，加上已经支配当前块的 Clear。
    /// 不能看见方法里「某处清过」就删——另一条路径上的 <c>Array.Clear(_items)</c>
    /// 可能是用户代码。
    /// </summary>
    private static bool StripRedundantArrayClear(
        SemanticMethod? method,
        int blockId,
        ImmutableArray<SemanticStatement>.Builder statements,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyList<SemanticExpression> incomingCleared,
        (long Items, long Size, long Version) listOffsets,
        ref int folded)
    {
        var cleared = ClearedReceivers(statements, lists);
        foreach (var receiver in incomingCleared)
        {
            if (!cleared.Any(existing => SameListReceiver(existing, receiver)))
            {
                cleared.Add(receiver);
            }
        }

        if (cleared.Count == 0)
        {
            return false;
        }

        var changed = false;
        for (var index = statements.Count - 1; index >= 0; )
        {
            if (!IsArrayClearOfWithItems(statements[index], cleared, lists, out var countLocal, out var itemsLocal, definitions, listOffsets.Items))
            {
                index--;
                continue;
            }

            statements.RemoveAt(index);
            folded++;
            changed = true;
            RemoveDeadSizeLoad(method, blockId, statements, countLocal, lists, definitions, listOffsets.Size);
            RemoveDeadItemsLoad(method, blockId, statements, itemsLocal, lists, definitions, listOffsets.Items);
            index = Math.Min(index, statements.Count) - 1;
        }

        return changed;
    }

    private static SemanticMethod FoldCfgListClears(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeKey> lists,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        ref int folded)
    {
        var current = method;
        for (var round = 0; round < 6; round++)
        {
            var before = folded;
            var definitions = SemanticDefinitions.Collect(current);
            current = DistributeVersionBumpAcrossRefCheck(current, lists, definitions, listOffsets, coreLib, ref folded);
            definitions = SemanticDefinitions.Collect(current);
            current = FoldSplitVersionAndSizeZero(current, lists, definitions, listOffsets, coreLib, ref folded);
            definitions = SemanticDefinitions.Collect(current);
            current = StripInlinedArrayClear(current, lists, definitions, listOffsets, ref folded);
            definitions = SemanticDefinitions.Collect(current);
            current = CollapseRefCheckClearDiamond(current, lists, definitions, coreLib, ref folded);
            if (folded == before)
            {
                break;
            }
        }

        return current;
    }

    private static SemanticMethod DistributeVersionBumpAcrossRefCheck(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        ref int folded)
    {
        if (method.Blocks.Count < 3)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = Predecessors(method);
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            if (rewritten.ContainsKey(block.Id)
                || block.Statements.Length == 0
                || block.Statements[^1] is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock
                || !IsRuntimeHelpersRefCheck(branch.Condition, definitions)
                || !predecessors.TryGetValue(branch.TrueBlock, out var tPreds) || tPreds.Length != 1
                || !predecessors.TryGetValue(branch.FalseBlock, out var fPreds) || fPreds.Length != 1
                || rewritten.ContainsKey(branch.TrueBlock)
                || rewritten.ContainsKey(branch.FalseBlock)
                || !blocks.TryGetValue(branch.TrueBlock, out var trueBlock)
                || !blocks.TryGetValue(branch.FalseBlock, out var falseBlock))
            {
                continue;
            }

            if (!TryLocateDominatingVersionBump(
                    block,
                    blocks,
                    predecessors,
                    rewritten,
                    lists,
                    definitions,
                    listOffsets.Version,
                    coreLib,
                    out var bumpBlock,
                    out var bumpIndex,
                    out var bumpReceiver,
                    out var bumpType,
                    out var versionTemp))
            {
                continue;
            }

            if (!TryUpgradeArmSizeZeroToClear(
                    method, blocks, predecessors, trueBlock, bumpReceiver, bumpType, lists, definitions, listOffsets, coreLib,
                    out var updatedTrue, out var extraTrue)
                || !TryUpgradeArmSizeZeroToClear(
                    method, blocks, predecessors, falseBlock, bumpReceiver, bumpType, lists, definitions, listOffsets, coreLib,
                    out var updatedFalse, out var extraFalse))
            {
                continue;
            }

            var headBuilder = bumpBlock.Statements.ToBuilder();
            headBuilder.RemoveAt(bumpIndex);
            RemoveDeadVersionLoad(method, bumpBlock.Id, headBuilder, versionTemp, lists, definitions, listOffsets.Version);
            rewritten[bumpBlock.Id] = bumpBlock with { Statements = headBuilder.ToImmutable() };
            rewritten[trueBlock.Id] = updatedTrue;
            rewritten[falseBlock.Id] = updatedFalse;
            if (extraTrue is { } et)
            {
                rewritten[et.Id] = et;
            }

            if (extraFalse is { } ef)
            {
                rewritten[ef.Id] = ef;
            }

            folded++;
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static bool TryLocateDominatingVersionBump(
        SemanticBlock branchBlock,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        IReadOnlyDictionary<int, SemanticBlock> rewritten,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long versionOffset,
        string coreLib,
        out SemanticBlock bumpBlock,
        out int bumpIndex,
        out SemanticExpression bumpReceiver,
        out TypeKey bumpType,
        out SemanticExpression.Local? versionTemp)
    {
        bumpBlock = branchBlock;
        bumpIndex = -1;
        bumpReceiver = null!;
        bumpType = default;
        versionTemp = null;

        var trailingStatements = new List<SemanticStatement>();
        var current = branchBlock;
        for (var hops = 0; hops < 4; hops++)
        {
            if (rewritten.ContainsKey(current.Id))
            {
                return false;
            }

            var lastScanIndex = current.Statements.Length - 2;
            for (var i = lastScanIndex; i >= 0; i--)
            {
                if (TryMatchListVersionBump(current.Statements[i], lists, definitions, versionOffset, coreLib, out var recv, out var lType, out var vTmp))
                {
                    for (var j = i + 1; j <= lastScanIndex; j++)
                    {
                        if (InvalidatesClearedReceiver(current.Statements[j], recv, lists)
                            || ReadsListVersion(current.Statements[j], recv, versionOffset))
                        {
                            return false;
                        }
                    }

                    foreach (var trailing in trailingStatements)
                    {
                        if (InvalidatesClearedReceiver(trailing, recv, lists)
                            || ReadsListVersion(trailing, recv, versionOffset))
                        {
                            return false;
                        }
                    }

                    bumpBlock = current;
                    bumpIndex = i;
                    bumpReceiver = recv;
                    bumpType = lType;
                    versionTemp = vTmp;
                    return true;
                }
            }

            for (var k = lastScanIndex; k >= 0; k--)
            {
                trailingStatements.Add(current.Statements[k]);
            }

            if (!predecessors.TryGetValue(current.Id, out var preds)
                || preds.Length != 1
                || !blocks.TryGetValue(preds[0], out var predBlock)
                || predBlock.Statements.Length == 0
                || predBlock.Statements[^1] is not SemanticStatement.Branch { TargetBlock: var nextId }
                || nextId != current.Id
                || !predBlock.ExceptionSuccessors.SequenceEqual(branchBlock.ExceptionSuccessors))
            {
                break;
            }

            current = predBlock;
        }

        return false;
    }

    private static bool TryUpgradeArmSizeZeroToClear(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        SemanticBlock armBlock,
        SemanticExpression expectedReceiver,
        TypeKey fallbackListType,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        out SemanticBlock updatedArm,
        out SemanticBlock? updatedChild)
    {
        updatedArm = armBlock;
        updatedChild = null;
        for (var i = 0; i < armBlock.Statements.Length; i++)
        {
            var stmt = armBlock.Statements[i];
            if (stmt is SemanticStatement.Expression { Value: SemanticExpression.Call call }
                && IsListClearCall(call, lists)
                && SameListReceiver(call.Receiver!, expectedReceiver))
            {
                return true;
            }

            if (TryMatchListSizeZero(stmt, lists, definitions, listOffsets.Size, coreLib, out var sizeRecv, out var sizeType)
                && SameListReceiver(sizeRecv, expectedReceiver))
            {
                var resolvedType = IsList(sizeType) ? sizeType : fallbackListType;
                var builder = armBlock.Statements.ToBuilder();
                builder[i] = MakeListClearCallStatement(resolvedType, expectedReceiver, coreLib, stmt.Evidence);
                updatedArm = armBlock with { Statements = builder.ToImmutable() };
                return true;
            }

            if (stmt is SemanticStatement.ConditionalBranch condBranch
                && IsSizeTestCondition(condBranch.Condition, lists, definitions, listOffsets.Size, out _)
                && TryStripSunkSizeZeroInPositiveArm(
                    blocks, predecessors, condBranch, expectedReceiver, lists, definitions, listOffsets, coreLib,
                    out var strippedChild, out var resolvedChildType))
            {
                var resolvedType = IsList(resolvedChildType) ? resolvedChildType : fallbackListType;
                var builder = armBlock.Statements.ToBuilder();
                builder.Insert(i, MakeListClearCallStatement(resolvedType, expectedReceiver, coreLib, stmt.Evidence));
                updatedArm = armBlock with { Statements = builder.ToImmutable() };
                updatedChild = strippedChild;
                return true;
            }

            if (InvalidatesClearedReceiver(stmt, expectedReceiver, lists))
            {
                return false;
            }
        }

        _ = method;
        return false;
    }

    private static bool TryStripSunkSizeZeroInPositiveArm(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        SemanticStatement.ConditionalBranch branch,
        SemanticExpression expectedReceiver,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        out SemanticBlock strippedArm,
        out TypeKey listType)
    {
        strippedArm = null!;
        listType = default;
        var clearedProbe = new List<SemanticExpression> { expectedReceiver };
        foreach (var (candidateId, otherId) in new[] { (branch.TrueBlock, branch.FalseBlock), (branch.FalseBlock, branch.TrueBlock) })
        {
            if (candidateId == otherId
                || !predecessors.TryGetValue(candidateId, out var preds) || preds.Length != 1
                || !blocks.TryGetValue(candidateId, out var candidate))
            {
                continue;
            }

            var sizeZeroIdx = -1;
            var sawArrayClear = false;
            TypeKey foundType = default;
            var valid = true;
            for (var i = 0; i < candidate.Statements.Length; i++)
            {
                var s = candidate.Statements[i];
                if (sizeZeroIdx < 0
                    && TryMatchListSizeZero(s, lists, definitions, listOffsets.Size, coreLib, out var r, out var lt)
                    && SameListReceiver(r, expectedReceiver))
                {
                    sizeZeroIdx = i;
                    foundType = lt;
                    continue;
                }

                if (IsArrayClearOf(s, clearedProbe, lists, out _, definitions, listOffsets.Items))
                {
                    sawArrayClear = true;
                    continue;
                }

                if (s is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local,
                        Value: SemanticExpression.Field { Key.Name: "_items", Receiver: { } itemsRecv }
                    } && SameListReceiver(itemsRecv, expectedReceiver))
                {
                    continue;
                }

                if (s is SemanticStatement.Branch jump && jump.TargetBlock == otherId)
                {
                    continue;
                }

                if (s is SemanticStatement.Return { Value: null }
                    && blocks.TryGetValue(otherId, out var otherBlk)
                    && otherBlk.Statements is [SemanticStatement.Return { Value: null }])
                {
                    continue;
                }

                valid = false;
                break;
            }

            if (valid && sizeZeroIdx >= 0 && sawArrayClear)
            {
                var builder = candidate.Statements.ToBuilder();
                builder.RemoveAt(sizeZeroIdx);
                strippedArm = candidate with { Statements = builder.ToImmutable() };
                listType = foundType;
                return true;
            }
        }

        return false;
    }

    private static SemanticMethod FoldSplitVersionAndSizeZero(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        ref int folded)
    {
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = Predecessors(method);
        var rewritten = new Dictionary<int, SemanticBlock>();

        foreach (var block in method.Blocks)
        {
            if (rewritten.ContainsKey(block.Id))
            {
                continue;
            }

            var statements = block.Statements.ToBuilder();
            var blockChanged = false;
            SemanticBlock? extraChild = null;

            for (var i = 0; i < statements.Count; i++)
            {
                var localDefs = BuildPrefixDefinitions(statements, i, definitions);
                if (!TryMatchListVersionBump(statements[i], lists, localDefs, listOffsets.Version, coreLib, out var bumpRecv, out var bumpType, out var versionTemp))
                {
                    continue;
                }

                var matchedIdx = -1;
                var matchedIsExistingClear = false;
                var matchedType = bumpType;
                for (var j = i + 1; j < statements.Count; j++)
                {
                    var next = statements[j];
                    if (next is SemanticStatement.Expression { Value: SemanticExpression.Call call }
                        && IsListClearCall(call, lists)
                        && SameListReceiver(call.Receiver!, bumpRecv))
                    {
                        matchedIdx = j;
                        matchedIsExistingClear = true;
                        if (call.Method is { DeclaringType: var dt } && IsList(dt))
                        {
                            matchedType = dt;
                        }

                        break;
                    }

                    if (TryMatchListSizeZero(next, lists, definitions, listOffsets.Size, coreLib, out var szRecv, out var szType)
                        && SameListReceiver(szRecv, bumpRecv))
                    {
                        matchedIdx = j;
                        if (IsList(szType))
                        {
                            matchedType = szType;
                        }

                        break;
                    }

                    if (next is SemanticStatement.ConditionalBranch condBranch
                        && j == statements.Count - 1
                        && IsSizeTestCondition(condBranch.Condition, lists, definitions, listOffsets.Size, out _)
                        && !rewritten.ContainsKey(condBranch.TrueBlock)
                        && !rewritten.ContainsKey(condBranch.FalseBlock)
                        && TryStripSunkSizeZeroInPositiveArm(
                            blocks, predecessors, condBranch, bumpRecv, lists, definitions, listOffsets, coreLib,
                            out var strippedChild, out var childType))
                    {
                        var sunkBumpLocal = statements[i] is SemanticStatement.Assign { Value: var sunkBumpRhs }
                            && UnwrapCast(sunkBumpRhs) is SemanticExpression.Local sbl
                            ? sbl
                            : null;
                        var sunkEvidence = statements[i].Evidence;
                        var resolved = IsList(childType) ? childType : matchedType;
                        statements[i] = MakeListClearCallStatement(resolved, bumpRecv, coreLib, sunkEvidence);
                        if (sunkBumpLocal is { } liveSunkVer)
                        {
                            var beforeCount = statements.Count;
                            RemoveBlockDeadIncrement(statements, i, liveSunkVer.Id, bumpRecv, localDefs, listOffsets.Version);
                            var adjustedClearIdx = statements.Count < beforeCount ? i - 1 : i;
                            if (IsLocalReadAnywhere(method, block.Id, statements, liveSunkVer.Id))
                            {
                                var reloadSunkVersion = new SemanticStatement.Assign(
                                    liveSunkVer,
                                    new SemanticExpression.Field(
                                        new FieldKey(resolved, "_version"),
                                        bumpRecv,
                                        false,
                                        liveSunkVer.Type,
                                        sunkEvidence),
                                    sunkEvidence);
                                statements.Insert(adjustedClearIdx + 1, reloadSunkVersion);
                            }
                        }

                        RemoveDeadVersionLoad(method, block.Id, statements, versionTemp, lists, definitions, listOffsets.Version);
                        extraChild = strippedChild;
                        folded++;
                        blockChanged = true;
                        matchedIdx = -2;
                        break;
                    }

                    if (InvalidatesClearedReceiver(next, bumpRecv, lists)
                        || ReadsListVersion(next, bumpRecv, listOffsets.Version))
                    {
                        break;
                    }
                }

                if (matchedIdx == -2)
                {
                    break;
                }

                if (matchedIdx < 0)
                {
                    for (var j = i - 1; j >= 0; j--)
                    {
                        var prev = statements[j];
                        if (TryMatchListSizeZero(prev, lists, definitions, listOffsets.Size, coreLib, out var szRecv, out var szType)
                            && SameListReceiver(szRecv, bumpRecv))
                        {
                            matchedIdx = j;
                            if (IsList(szType))
                            {
                                matchedType = szType;
                            }

                            break;
                        }

                        if (InvalidatesClearedReceiver(prev, bumpRecv, lists)
                            || ReadsListVersion(prev, bumpRecv, listOffsets.Version))
                        {
                            break;
                        }
                    }
                }

                if (matchedIdx < 0)
                {
                    continue;
                }

                var assignedBumpLocal = statements[i] is SemanticStatement.Assign { Value: var bumpRhs }
                    && UnwrapCast(bumpRhs) is SemanticExpression.Local bl
                    ? bl
                    : null;
                if (!matchedIsExistingClear)
                {
                    statements[matchedIdx] = MakeListClearCallStatement(matchedType, bumpRecv, coreLib, statements[matchedIdx].Evidence);
                }

                var clearIdx = matchedIdx > i ? matchedIdx - 1 : matchedIdx;
                var bumpEvidence = statements[i].Evidence;
                statements.RemoveAt(i);
                if (assignedBumpLocal is { } liveVerLocal)
                {
                    var beforeIncCount = statements.Count;
                    RemoveBlockDeadIncrement(statements, clearIdx, liveVerLocal.Id, bumpRecv, localDefs, listOffsets.Version);
                    if (statements.Count < beforeIncCount)
                    {
                        clearIdx--;
                    }

                    if (IsLocalReadAnywhere(method, block.Id, statements, liveVerLocal.Id))
                    {
                        var reloadVersion = new SemanticStatement.Assign(
                            liveVerLocal,
                            new SemanticExpression.Field(
                                new FieldKey(matchedType, "_version"),
                                bumpRecv,
                                false,
                                liveVerLocal.Type,
                                bumpEvidence),
                            bumpEvidence);
                        var maxInsert = statements.Count > 0
                            && statements[^1] is SemanticStatement.Branch or SemanticStatement.ConditionalBranch or SemanticStatement.Return or SemanticStatement.Throw
                            ? statements.Count - 1
                            : statements.Count;
                        statements.Insert(Math.Clamp(clearIdx + 1, 0, maxInsert), reloadVersion);
                    }
                }

                RemoveDeadVersionLoad(method, block.Id, statements, versionTemp, lists, definitions, listOffsets.Version);
                folded++;
                blockChanged = true;
                i = -1;
            }

            if (blockChanged)
            {
                rewritten[block.Id] = block with { Statements = statements.ToImmutable() };
                if (extraChild is not null)
                {
                    rewritten[extraChild.Id] = extraChild;
                }
            }
        }

        return rewritten.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static SemanticMethod CollapseRefCheckClearDiamond(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        string coreLib,
        ref int folded)
    {
        if (method.Blocks.Count < 3)
        {
            return method;
        }

        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = Predecessors(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var candidateDeadRefLocals = new HashSet<int>();

        foreach (var block in method.Blocks)
        {
            if (rewritten.ContainsKey(block.Id)
                || block.Statements.Length == 0
                || block.Statements[^1] is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock
                || !IsRuntimeHelpersRefCheck(branch.Condition, definitions, out var refCheckLocal))
            {
                continue;
            }

            if (!TryTraceSingleClearArm(method, blocks, predecessors, branch.TrueBlock, lists, coreLib,
                    out var recv1, out var type1, out var ev1, out var exit1, out var exc1)
                || !TryTraceSingleClearArm(method, blocks, predecessors, branch.FalseBlock, lists, coreLib,
                    out var recv2, out var type2, out _, out var exit2, out var exc2)
                || !SameListReceiver(recv1, recv2)
                || !TryUnifyClearContinuation(blocks, exit1, exit2, branch.Evidence, out var canonicalExit))
            {
                continue;
            }

            var resolvedType = IsList(type1) && !HasErasedTypeArg(type1) ? type1 : IsList(type2) ? type2 : type1;
            var builder = block.Statements.ToBuilder();
            builder[^1] = MakeListClearCallStatement(resolvedType, recv1, coreLib, ev1);
            builder.Add(canonicalExit);
            var exceptions = !block.ExceptionSuccessors.IsDefaultOrEmpty
                ? block.ExceptionSuccessors
                : !exc1.IsDefaultOrEmpty
                    ? exc1
                    : exc2;
            rewritten[block.Id] = new SemanticBlock(block.Id, builder.ToImmutable(), exceptions);
            if (refCheckLocal is { } condLoc)
            {
                candidateDeadRefLocals.Add(condLoc.Id);
            }

            folded++;
        }

        if (rewritten.Count == 0)
        {
            return method;
        }

        var collapsed = SemanticReachability.KeepReachable(method, rewritten);
        if (candidateDeadRefLocals.Count == 0)
        {
            return collapsed;
        }

        var stillRead = new HashSet<int>();
        foreach (var blk in collapsed.Blocks)
        {
            foreach (var s in blk.Statements)
            {
                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local t, Value: var v })
                {
                    foreach (var l in SemanticExpressionWalk.All(v).OfType<SemanticExpression.Local>())
                    {
                        stillRead.Add(l.Id);
                    }

                    _ = t;
                }
                else
                {
                    foreach (var l in SemanticExpressionWalk.All(s).OfType<SemanticExpression.Local>())
                    {
                        stillRead.Add(l.Id);
                    }
                }
            }
        }

        candidateDeadRefLocals.ExceptWith(stillRead);
        if (candidateDeadRefLocals.Count == 0)
        {
            return collapsed;
        }

        var cleaned = new Dictionary<int, SemanticBlock>();
        foreach (var blk in collapsed.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? b = null;
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                if (blk.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: var rhs }
                    && candidateDeadRefLocals.Contains(dst.Id)
                    && IsRuntimeHelpersRefCheck(rhs, null, out _))
                {
                    b ??= blk.Statements.ToBuilder();
                    continue;
                }

                if (b is not null)
                {
                    // b was initialized from full Statements; rebuild cleanly below
                }
            }

            if (b is not null)
            {
                var kept = blk.Statements.Where(st =>
                    !(st is SemanticStatement.Assign { Target: SemanticExpression.Local dst, Value: var rhs }
                        && candidateDeadRefLocals.Contains(dst.Id)
                        && IsRuntimeHelpersRefCheck(rhs, null, out _))).ToImmutableArray();
                cleaned[blk.Id] = blk with { Statements = kept };
            }
        }

        return cleaned.Count == 0 ? collapsed : SemanticReachability.KeepReachable(collapsed, cleaned);
    }

    private static bool HasErasedTypeArg(TypeKey key) =>
        key.Arguments.IsDefaultOrEmpty
        || key.Arguments.Any(a => a is { Namespace: "System", Name: "Object" });

    private static bool TryTraceSingleClearArm(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        int startBlockId,
        IReadOnlyDictionary<int, TypeKey> lists,
        string coreLib,
        out SemanticExpression receiver,
        out TypeKey listType,
        out EvidenceSet evidence,
        out SemanticStatement exitStatement,
        out ImmutableArray<int> inheritedExceptions)
    {
        receiver = null!;
        listType = default;
        evidence = EvidenceSet.Empty;
        exitStatement = null!;
        inheritedExceptions = default;

        var visited = new HashSet<int>();
        var currentId = startBlockId;
        var deadLocals = new List<int>();
        var sawClear = false;

        while (visited.Add(currentId))
        {
            if (!predecessors.TryGetValue(currentId, out var preds)
                || preds.Length != 1
                || !blocks.TryGetValue(currentId, out var block)
                || block.Statements.Length == 0)
            {
                return false;
            }

            if (inheritedExceptions.IsDefaultOrEmpty && !block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                inheritedExceptions = block.ExceptionSuccessors;
            }

            SemanticStatement.Branch? nextJump = null;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var stmt = block.Statements[i];
                if (stmt is SemanticStatement.Expression { Value: SemanticExpression.Call call }
                    && IsListClearCall(call, lists))
                {
                    if (sawClear)
                    {
                        return false;
                    }

                    sawClear = true;
                    receiver = call.Receiver!;
                    listType = call.Method is { DeclaringType: var dt } && IsList(dt)
                        ? dt
                        : TryClearDestination(receiver, lists, coreLib, out _, out var destType)
                            ? destType
                            : new TypeKey(coreLib, "System.Collections.Generic", "List`1");
                    evidence = stmt.Evidence;
                    continue;
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tempLocal, Value: var val }
                    && ConditionEvaluation.Analyze(val) == ConditionEffects.Registers)
                {
                    deadLocals.Add(tempLocal.Id);
                    continue;
                }

                if (i == block.Statements.Length - 1 && stmt is SemanticStatement.Branch jump)
                {
                    nextJump = jump;
                    continue;
                }

                if (i == block.Statements.Length - 1 && stmt is SemanticStatement.Return { Value: null } ret)
                {
                    exitStatement = ret;
                    return sawClear && ItemsLocalsUnusedOutside(method, visited, deadLocals);
                }

                return false;
            }

            if (nextJump is null)
            {
                return false;
            }

            if (!predecessors.TryGetValue(nextJump.TargetBlock, out var targetPreds) || targetPreds.Length != 1)
            {
                exitStatement = nextJump;
                return sawClear && ItemsLocalsUnusedOutside(method, visited, deadLocals);
            }

            currentId = nextJump.TargetBlock;
        }

        return false;
    }

    private static bool TryUnifyClearContinuation(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticStatement exit1,
        SemanticStatement exit2,
        EvidenceSet evidence,
        out SemanticStatement canonicalExit)
    {
        canonicalExit = null!;
        var target1 = ResolveEmptyBranchTarget(blocks, exit1);
        var target2 = ResolveEmptyBranchTarget(blocks, exit2);
        if (target1 is { } t1 && target2 is { } t2 && t1 == t2)
        {
            canonicalExit = new SemanticStatement.Branch(t1, evidence);
            return true;
        }

        if (ResolvesToVoidReturn(blocks, exit1) && ResolvesToVoidReturn(blocks, exit2))
        {
            canonicalExit = exit1 is SemanticStatement.Branch ? exit1 : exit2;
            return true;
        }

        return false;
    }

    private static int? ResolveEmptyBranchTarget(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticStatement exit)
    {
        if (exit is not SemanticStatement.Branch jump)
        {
            return null;
        }

        var current = jump.TargetBlock;
        var visited = new HashSet<int>();
        while (visited.Add(current)
            && blocks.TryGetValue(current, out var block)
            && block.ExceptionSuccessors.IsDefaultOrEmpty
            && block.Statements is [SemanticStatement.Branch next])
        {
            current = next.TargetBlock;
        }

        return current;
    }

    private static bool ResolvesToVoidReturn(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticStatement exit)
    {
        if (exit is SemanticStatement.Return { Value: null })
        {
            return true;
        }

        return ResolveEmptyBranchTarget(blocks, exit) is { } target
            && blocks.TryGetValue(target, out var block)
            && block.Statements is [SemanticStatement.Return { Value: null }];
    }

    private static bool IsRuntimeHelpersRefCheck(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
        => IsRuntimeHelpersRefCheck(condition, definitions, out _);

    private static bool IsRuntimeHelpersRefCheck(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression.Local? conditionLocal)
    {
        conditionLocal = null;
        var current = UnwrapCast(condition);
        for (var depth = 0; depth < 6; depth++)
        {
            if (current is SemanticExpression.Local loc
                && definitions is not null
                && definitions.TryGetValue(loc.Id, out var defined))
            {
                conditionLocal ??= loc;
                current = UnwrapCast(defined);
                continue;
            }

            if (current is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
            {
                current = UnwrapCast(inner);
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" or "cmp.eq" or "cmp.ne" } cmp)
            {
                if (IsZero(UnwrapCast(cmp.Right)) || IsOne(UnwrapCast(cmp.Right)))
                {
                    current = UnwrapCast(cmp.Left);
                    continue;
                }

                if (IsZero(UnwrapCast(cmp.Left)) || IsOne(UnwrapCast(cmp.Left)))
                {
                    current = UnwrapCast(cmp.Right);
                    continue;
                }
            }

            break;
        }

        return current is SemanticExpression.Call call
            && (call.Method?.Name == "IsReferenceOrContainsReferences"
                || call.DisplayName is "IsReferenceOrContainsReferences"
                    or "RuntimeHelpers.IsReferenceOrContainsReferences"
                    or "System.Runtime.CompilerServices.RuntimeHelpers.IsReferenceOrContainsReferences");
    }

    private static bool TryMatchListVersionBump(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long versionOffset,
        string coreLib,
        out SemanticExpression receiver,
        out TypeKey listType,
        out SemanticExpression.Local? versionTemp)
    {
        receiver = null!;
        listType = default;
        versionTemp = null;

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Key: var fKey, Receiver: { } fieldRecv },
                Value: var rhs
            }
            && fKey.Name == "_version"
            && (IsList(fKey.DeclaringType) || IsKnownListReceiver(fieldRecv, lists, definitions))
            && IsVersionIncrementOf(rhs, fieldRecv, definitions, versionOffset, out versionTemp))
        {
            receiver = fieldRecv;
            listType = IsList(fKey.DeclaringType)
                ? fKey.DeclaringType
                : TryClearDestination(fieldRecv, lists, coreLib, out _, out var dt)
                    ? dt
                    : new TypeKey(coreLib, "System.Collections.Generic", "List`1");
            return true;
        }

        if (statement is SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: [var val, var dest, var off]
            }
            && IsOffset(off, versionOffset)
            && IsKnownListReceiver(dest, lists, definitions)
            && TryClearDestination(dest, lists, coreLib, out receiver, out listType)
            && IsVersionIncrementOf(val, receiver, definitions, versionOffset, out versionTemp))
        {
            return true;
        }

        return false;
    }

    private static bool IsVersionIncrementOf(
        SemanticExpression expression,
        SemanticExpression expectedReceiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long versionOffset,
        out SemanticExpression.Local? versionTemp)
    {
        versionTemp = null;
        var current = UnwrapCast(expression);
        if (current is SemanticExpression.Local rhsLocal && definitions.TryGetValue(rhsLocal.Id, out var rhsDef))
        {
            current = UnwrapCast(rhsDef);
        }

        if (current is not SemanticExpression.Binary { Operator: "+" or "add" } add)
        {
            return false;
        }

        SemanticExpression? sourceSide = null;
        if (IsOne(UnwrapCast(add.Right)))
        {
            sourceSide = UnwrapCast(add.Left);
        }
        else if (IsOne(UnwrapCast(add.Left)))
        {
            sourceSide = UnwrapCast(add.Right);
        }

        if (sourceSide is null)
        {
            return false;
        }

        if (sourceSide is SemanticExpression.Local temp && definitions.TryGetValue(temp.Id, out var loaded))
        {
            versionTemp = temp;
            sourceSide = UnwrapCast(loaded);
        }

        return sourceSide switch
        {
            SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: { } r } =>
                SameListReceiver(r, expectedReceiver),
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: >= 2 } load =>
                IsOffset(load.Arguments[1], versionOffset) && SameListReceiver(load.Arguments[0], expectedReceiver),
            _ => false
        };
    }

    private static bool TryMatchListSizeZero(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long sizeOffset,
        string coreLib,
        out SemanticExpression receiver,
        out TypeKey listType)
    {
        receiver = null!;
        listType = default;

        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Key: var fKey, Receiver: { } fieldRecv },
                Value: var rhs
            }
            && fKey.Name == "_size"
            && (IsList(fKey.DeclaringType) || IsKnownListReceiver(fieldRecv, lists, definitions))
            && IsZero(UnwrapCast(rhs)))
        {
            receiver = fieldRecv;
            listType = IsList(fKey.DeclaringType)
                ? fKey.DeclaringType
                : TryClearDestination(fieldRecv, lists, coreLib, out _, out var dt)
                    ? dt
                    : new TypeKey(coreLib, "System.Collections.Generic", "List`1");
            return true;
        }

        if (statement is SemanticStatement.StoreIntrinsic
            {
                Name: "store.unknown",
                Arguments: [var val, var dest, var off]
            }
            && IsOffset(off, sizeOffset)
            && IsKnownListReceiver(dest, lists, definitions)
            && IsZero(UnwrapCast(val))
            && TryClearDestination(dest, lists, coreLib, out receiver, out listType))
        {
            return true;
        }

        return false;
    }

    private static bool ReadsListVersion(
        SemanticStatement statement,
        SemanticExpression owner,
        long versionOffset)
    {
        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            if (expr is SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: { } recv }
                && SameListReceiver(recv, owner))
            {
                return true;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments.Length: >= 2 } load
                && IsOffset(load.Arguments[1], versionOffset)
                && SameListReceiver(load.Arguments[0], owner))
            {
                return true;
            }
        }

        return false;
    }

    private static SemanticStatement.Expression MakeListClearCallStatement(
        TypeKey listType,
        SemanticExpression destination,
        string coreLib,
        EvidenceSet evidence) =>
        new(
            new SemanticExpression.Call(
                new MethodKey(listType, "Clear"),
                "Clear",
                destination,
                [],
                CallDispatch.Direct,
                new TypeConstraint.ManagedValue(
                    new TypeKey(coreLib, "System", "Void"),
                    evidence),
                evidence),
            evidence);

    private static SemanticExpression UnwrapCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc" or "int_convert" or "uint_convert",
                Operand: var inner
            })
        {
            current = inner;
        }

        return current;
    }

    private static Dictionary<int, ImmutableArray<int>> Predecessors(SemanticMethod method)
    {
        var predecessors = method.Blocks.ToDictionary(
            block => block.Id,
            _ => ImmutableArray.CreateBuilder<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(block.Id);
                }
            }
        }

        return predecessors.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutable());
    }

    /// <summary>
    /// 每条进入 <paramref name="blockId"/> 的路径上都已经对同一接收者调用过
    /// <c>Clear()</c>，且之后没有改写这个接收者。回边算未证明——循环里再
    /// <c>Array.Clear</c> 可能是用户代码。
    /// </summary>
    private static List<SemanticExpression> IncomingClearedReceivers(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        int blockId,
        IReadOnlyDictionary<int, TypeKey> lists)
    {
        var incoming = new List<SemanticExpression>();
        foreach (var candidate in ClearedReceivers(method, lists))
        {
            if (ClearedOnAllIncomingPaths(
                    blocks,
                    predecessors,
                    blockId,
                    candidate,
                    lists,
                    new Dictionary<int, bool>())
                && !incoming.Any(existing => SameListReceiver(existing, candidate)))
            {
                incoming.Add(candidate);
            }
        }

        return incoming;
    }

    private static bool ClearedOnAllIncomingPaths(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        int blockId,
        SemanticExpression owner,
        IReadOnlyDictionary<int, TypeKey> lists,
        Dictionary<int, bool> known)
    {
        if (!predecessors.TryGetValue(blockId, out var preds) || preds.Length == 0)
        {
            return false;
        }

        foreach (var pred in preds)
        {
            if (!blocks.TryGetValue(pred, out var block))
            {
                return false;
            }

            if (BlockEndsWithClearedReceiver(block, owner, lists))
            {
                continue;
            }

            if (BlockInvalidatesClearedReceiver(block, owner, lists))
            {
                return false;
            }

            if (known.TryGetValue(pred, out var proven))
            {
                if (!proven)
                {
                    return false;
                }

                continue;
            }

            known[pred] = false;
            if (!ClearedOnAllIncomingPaths(blocks, predecessors, pred, owner, lists, known))
            {
                return false;
            }

            known[pred] = true;
        }

        return true;
    }

    private static bool BlockEndsWithClearedReceiver(
        SemanticBlock block,
        SemanticExpression owner,
        IReadOnlyDictionary<int, TypeKey> lists)
    {
        var cleared = false;
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call call
                }
                && IsListClearCall(call, lists)
                && SameListReceiver(call.Receiver!, owner))
            {
                cleared = true;
                continue;
            }

            if (InvalidatesClearedReceiver(statement, owner, lists))
            {
                cleared = false;
            }
        }

        return cleared;
    }

    private static bool BlockInvalidatesClearedReceiver(
        SemanticBlock block,
        SemanticExpression owner,
        IReadOnlyDictionary<int, TypeKey> lists) =>
        block.Statements.Any(statement => InvalidatesClearedReceiver(statement, owner, lists));

    private static bool InvalidatesClearedReceiver(
        SemanticStatement statement,
        SemanticExpression owner,
        IReadOnlyDictionary<int, TypeKey> lists)
    {
        if (AssignsReceiver(statement, owner))
        {
            return true;
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: false, Key.Name: "_size" or "_items" or "_version", Receiver: { } fieldRecv } }
            && SameListReceiver(fieldRecv, owner))
        {
            return true;
        }

        if (statement is SemanticStatement.StoreIntrinsic store
            && store.Arguments.Any(arg => SameListReceiver(arg, owner)))
        {
            return true;
        }

        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            if (expr is SemanticExpression.Call call && !IsListClearCall(call, lists))
            {
                if (call.InlinedAccessor == InlinedAccessorKind.Getter)
                {
                    continue;
                }

                if ((call.Receiver is not null && SameListReceiver(call.Receiver, owner))
                    || call.Arguments.Any(arg => SameListReceiver(arg, owner)))
                {
                    return true;
                }
            }
        }

        return false;
    }

    internal static bool AssignsReceiver(SemanticStatement statement, SemanticExpression owner) =>
        statement is SemanticStatement.Assign assign
        && SameListReceiver(assign.Target, owner);

    /// <summary>
    /// 只并 <c>if (oldCount &lt; 1) skip else Array.Clear</c> 这种 Clear 残段。
    /// 两侧都是跳板时（<c>if (list.Count &lt; 1) 空臂 else 循环</c>）绝不能并，
    /// 否则 Encapsulate / get_Item 循环会被 KeepReachable 整段丢掉。
    /// </summary>
    private static bool SimplifyEmptyClearBranch(
        ImmutableArray<SemanticStatement>.Builder statements,
        SemanticMethod method,
        int blockId,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        (long Items, long Size, long Version) listOffsets,
        IReadOnlyList<SemanticExpression>? incomingCleared = null)
    {
        if (statements.Count == 0
            || statements[^1] is not SemanticStatement.ConditionalBranch branch
            || !IsSizeTestCondition(branch.Condition, lists, definitions, listOffsets.Size, out var local))
        {
            return false;
        }

        var trueClear = SideIsOnlyArrayClear(method, branch.TrueBlock, lists, definitions, predecessors, listOffsets.Items);
        var falseClear = SideIsOnlyArrayClear(method, branch.FalseBlock, lists, definitions, predecessors, listOffsets.Items);
        if (trueClear == falseClear)
        {
            return TryNormalizePostClearVersionReloadBranch(statements, method, blockId, branch, local, lists, definitions, predecessors, listOffsets, incomingCleared);
        }

        var keep = trueClear ? branch.FalseBlock : branch.TrueBlock;
        statements[^1] = new SemanticStatement.Branch(keep, branch.Evidence);
        RemoveDeadSizeLoad(method, blockId, statements, local, lists, definitions, listOffsets.Size);
        return true;
    }

    /// <summary>
    /// <c>list.Clear(); int version = K; if (oldCount &gt;= 1) version = list._version;</c>（含 <c>Clear()</c> 位于支配前驱块，或初值赋在 <c>Clear()</c> 之前）：
    /// Clear 刚执行完时，Clang 在空分支上将 <c>list._version</c> 常量折叠为 K、在非空分支上因经过 <c>Array.Clear</c> 外部调用而从内存重读 <c>list._version</c>，
    /// 汇合处 <c>version</c> 恒等于此刻内存中真实的 <c>list._version</c>。直接归一化为无条件 <c>version = list._version</c> 并消去死分支。
    /// </summary>
    private static bool TryNormalizePostClearVersionReloadBranch(
        ImmutableArray<SemanticStatement>.Builder statements,
        SemanticMethod method,
        int blockId,
        SemanticStatement.ConditionalBranch branch,
        SemanticExpression.Local? sizeLocal,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        (long Items, long Size, long Version) listOffsets,
        IReadOnlyList<SemanticExpression>? incomingCleared = null)
    {
        var effectiveCleared = ClearedReceivers(statements, lists);
        if (incomingCleared is not null)
        {
            foreach (var inc in incomingCleared)
            {
                if (!effectiveCleared.Any(c => SameListReceiver(c, inc)))
                {
                    effectiveCleared.Add(inc);
                }
            }
        }

        if (effectiveCleared.Count == 0)
        {
            return false;
        }

        static bool IsConstantOrDefaultInit(SemanticExpression expr) =>
            expr is SemanticExpression.Constant
                or SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" };

        bool MatchReloadArm(
            int reloadBlockId,
            int otherArmBlockId,
            out int verLocalId,
            out SemanticStatement.Assign reloadAssign,
            out SemanticExpression matchedReceiver,
            out int resolvedJoinId)
        {
            verLocalId = -1;
            reloadAssign = null!;
            matchedReceiver = null!;
            resolvedJoinId = -1;
            int ChaseSinglePredJumps(int startId, int stopId)
            {
                var cur = startId;
                for (var hops = 0; hops < 4 && cur != stopId; hops++)
                {
                    if (!predecessors.TryGetValue(cur, out var p) || p.Length != 1
                        || BlockOf(method, cur) is not { Statements: [SemanticStatement.Branch { TargetBlock: var hop }] }
                        || hop == cur)
                    {
                        break;
                    }

                    cur = hop;
                }

                return cur;
            }

            var effectiveReloadId = ChaseSinglePredJumps(reloadBlockId, otherArmBlockId);
            if (effectiveReloadId == otherArmBlockId
                || !predecessors.TryGetValue(effectiveReloadId, out var armPreds)
                || armPreds.Length != 1
                || BlockOf(method, effectiveReloadId) is not { Statements: [SemanticStatement.Assign { Target: SemanticExpression.Local vl, Value: var rhs } assign, SemanticStatement.Branch { TargetBlock: var next }] })
            {
                return false;
            }

            var effectiveOtherId = ChaseSinglePredJumps(otherArmBlockId, next);
            if (effectiveOtherId != next)
            {
                if (!predecessors.TryGetValue(effectiveOtherId, out var otherPreds)
                    || otherPreds.Length != 1)
                {
                    return false;
                }

                var otherBlock = BlockOf(method, effectiveOtherId);
                var validOtherArm = otherBlock switch
                {
                    { Statements: [SemanticStatement.Branch { TargetBlock: var otherNext }] } => otherNext == next,
                    { Statements: [SemanticStatement.Assign { Target: SemanticExpression.Local otherLoc, Value: var otherVal }, SemanticStatement.Branch { TargetBlock: var otherNext }] } =>
                        otherNext == next && otherLoc.Id == vl.Id && IsConstantOrDefaultInit(otherVal),
                    _ => false
                };
                if (!validOtherArm)
                {
                    return false;
                }
            }

            SemanticExpression? vr = null;
            if (rhs is SemanticExpression.Field { IsStatic: false, Key.Name: "_version", Receiver: { } fieldRecv })
            {
                vr = fieldRecv;
            }
            else if (UnwrapCast(rhs) is SemanticExpression.RuntimeIntrinsic
                     {
                         Name: "load.unknown",
                         Arguments: [var rawBase, var dispExpr]
                     }
                     && SemanticConstants.TryInt64(dispExpr, out var disp)
                     && disp == listOffsets.Version)
            {
                vr = rawBase;
            }

            if (vr is null || !effectiveCleared.Any(c => SameListReceiver(c, vr)))
            {
                return false;
            }

            verLocalId = vl.Id;
            reloadAssign = assign;
            matchedReceiver = vr;
            resolvedJoinId = next;
            return true;
        }

        int matchedVerLocal;
        SemanticStatement.Assign matchedAssign;
        SemanticExpression targetReceiver;
        int joinTarget;
        int deadOtherArmId = -1;
        if (MatchReloadArm(branch.TrueBlock, branch.FalseBlock, out matchedVerLocal, out matchedAssign, out targetReceiver, out joinTarget))
        {
            if (branch.FalseBlock != joinTarget)
            {
                deadOtherArmId = branch.FalseBlock;
            }
        }
        else if (MatchReloadArm(branch.FalseBlock, branch.TrueBlock, out matchedVerLocal, out matchedAssign, out targetReceiver, out joinTarget))
        {
            if (branch.TrueBlock != joinTarget)
            {
                deadOtherArmId = branch.TrueBlock;
            }
        }
        else
        {
            return false;
        }

        var clearIdx = -1;
        for (var i = statements.Count - 2; i >= 0; i--)
        {
            if (statements[i] is SemanticStatement.Expression { Value: SemanticExpression.Call call }
                && IsListClearCall(call, lists)
                && SameListReceiver(call.Receiver!, targetReceiver))
            {
                clearIdx = i;
                break;
            }
        }

        // 若本块未包含 Clear()，则必须来自支配前驱 incomingCleared，且本块在分支前不能有任何使该列表失效的操作。
        var checkStart = clearIdx >= 0 ? clearIdx + 1 : 0;
        if (clearIdx < 0 && (incomingCleared is null || !incomingCleared.Any(c => SameListReceiver(c, targetReceiver))))
        {
            return false;
        }

        for (var i = checkStart; i < statements.Count - 1; i++)
        {
            if (InvalidatesClearedReceiver(statements[i], targetReceiver, lists))
            {
                return false;
            }
        }

        var initIdx = -1;
        for (var i = 0; i < statements.Count - 1; i++)
        {
            if (statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local initLoc } assignStmt
                && initLoc.Id == matchedVerLocal)
            {
                initIdx = IsConstantOrDefaultInit(assignStmt.Value) ? i : -2;
            }
        }

        if (initIdx == -2)
        {
            return false;
        }

        _ = deadOtherArmId;

        if (initIdx >= 0 && initIdx > clearIdx)
        {
            statements[initIdx] = matchedAssign;
            statements[^1] = new SemanticStatement.Branch(joinTarget, branch.Evidence);
        }
        else
        {
            if (initIdx >= 0)
            {
                statements.RemoveAt(initIdx);
            }

            statements.Insert(statements.Count - 1, matchedAssign);
            statements[^1] = new SemanticStatement.Branch(joinTarget, branch.Evidence);
        }

        RemoveDeadSizeLoad(method, blockId, statements, sizeLocal, lists, definitions, listOffsets.Size);
        return true;
    }

    /// <summary>
    /// 沿只有一个前驱的跳板走到真正做事的块。必须看见
    /// <c>Array.Clear</c>，且除此之外只有 goto / <c>return;</c>。
    /// </summary>
    private static bool SideIsOnlyArrayClear(
        SemanticMethod method,
        int blockId,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        long itemsOffset)
    {
        var visited = new HashSet<int>();
        var current = blockId;
        var seenClear = false;
        var cleared = ClearedReceivers(method, lists);
        var itemsLocals = new List<int>();
        while (visited.Add(current))
        {
            if (BlockOf(method, current) is not { } block)
            {
                return false;
            }

            SemanticStatement.Branch? jump = null;
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    case SemanticStatement.Branch next:
                        jump = next;
                        continue;
                    case SemanticStatement.Return { Value: null }:
                        continue;
                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local itemsLocal,
                        Value: SemanticExpression.Field { Key.Name: "_items", Receiver: { } itemsReceiver }
                    } when cleared.Any(receiver => SameListReceiver(receiver, itemsReceiver)):
                        itemsLocals.Add(itemsLocal.Id);
                        continue;
                    case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local verLocal,
                        Value: SemanticExpression.Field { Key.Name: "_version", Receiver: { } verReceiver }
                    } when cleared.Any(receiver => SameListReceiver(receiver, verReceiver))
                        && PredecessorsAlreadyReloadedVersion(method, blockId, predecessors, verLocal.Id, verReceiver):
                        continue;
                    case var _ when IsArrayClearOf(statement, cleared, lists, out _, definitions, itemsOffset):
                        seenClear = true;
                        continue;
                    default:
                        return false;
                }
            }

            if (jump is null)
            {
                return seenClear && ItemsLocalsUnusedOutside(method, visited, itemsLocals);
            }

            if (!predecessors.TryGetValue(jump.TargetBlock, out var preds) || preds.Length != 1)
            {
                return seenClear && ItemsLocalsUnusedOutside(method, visited, itemsLocals);
            }

            current = jump.TargetBlock;
        }

        return false;
    }

    private static IReadOnlyDictionary<int, SemanticExpression> BuildPrefixDefinitions(
        IReadOnlyList<SemanticStatement> statements,
        int exclusiveEnd,
        IReadOnlyDictionary<int, SemanticExpression> globalDefs)
    {
        Dictionary<int, SemanticExpression>? merged = null;
        for (var k = 0; k < exclusiveEnd && k < statements.Count; k++)
        {
            if (statements[k] is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var rhs })
            {
                merged ??= new Dictionary<int, SemanticExpression>(globalDefs);
                merged[loc.Id] = rhs;
            }
        }

        return merged ?? globalDefs;
    }

    private static void RemoveBlockDeadIncrement(
        ImmutableArray<SemanticStatement>.Builder statements,
        int beforeIdx,
        int localId,
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> defs,
        long versionOffset)
    {
        for (var k = Math.Min(beforeIdx, statements.Count - 1); k >= 0; k--)
        {
            if (statements[k] is SemanticStatement.Assign { Target: SemanticExpression.Local loc, Value: var rhs }
                && loc.Id == localId
                && IsVersionIncrementOf(rhs, receiver, defs, versionOffset, out _))
            {
                statements.RemoveAt(k);
                return;
            }
        }
    }

    private static bool IsLocalReadAnywhere(
        SemanticMethod method,
        int currentBlockId,
        IReadOnlyList<SemanticStatement> currentStatements,
        int localId)
    {
        foreach (var s in currentStatements)
        {
            if (s is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rhs } && tl.Id == localId)
            {
                if (SemanticExpressionWalk.All(rhs).Any(e => e is SemanticExpression.Local l && l.Id == localId))
                {
                    return true;
                }

                continue;
            }

            if (SemanticExpressionWalk.All(s).Any(e => e is SemanticExpression.Local l && l.Id == localId))
            {
                return true;
            }
        }

        foreach (var blk in method.Blocks)
        {
            if (blk.Id == currentBlockId)
            {
                continue;
            }

            foreach (var s in blk.Statements)
            {
                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rhs } && tl.Id == localId)
                {
                    if (SemanticExpressionWalk.All(rhs).Any(e => e is SemanticExpression.Local l && l.Id == localId))
                    {
                        return true;
                    }

                    continue;
                }

                if (SemanticExpressionWalk.All(s).Any(e => e is SemanticExpression.Local l && l.Id == localId))
                {
                    return true;
                }
            }
        }

        return false;
    }

    private static bool PredecessorsAlreadyReloadedVersion(
        SemanticMethod method,
        int branchArmEntryId,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        int verLocalId,
        SemanticExpression verReceiver)
    {
        if (!predecessors.TryGetValue(branchArmEntryId, out var preds) || preds.Length != 1)
        {
            return false;
        }

        if (BlockOf(method, preds[0]) is not { } predBlock)
        {
            return false;
        }

        for (var idx = predBlock.Statements.Length - 1; idx >= 0; idx--)
        {
            if (predBlock.Statements[idx] is SemanticStatement.Assign { Target: SemanticExpression.Local tl, Value: var rhs } && tl.Id == verLocalId)
            {
                return rhs is SemanticExpression.Field { Key.Name: "_version", Receiver: { } r } && SameListReceiver(r, verReceiver);
            }
        }

        return false;
    }

    private static bool ItemsLocalsUnusedOutside(SemanticMethod method, HashSet<int> chainBlocks, List<int> itemsLocals)
    {
        if (itemsLocals.Count == 0)
        {
            return true;
        }

        var tracked = itemsLocals.ToHashSet();
        foreach (var block in method.Blocks)
        {
            if (chainBlocks.Contains(block.Id))
            {
                continue;
            }

            foreach (var expr in block.Statements.SelectMany(SemanticExpressionWalk.All))
            {
                if (expr is SemanticExpression.Local { Id: var id } && tracked.Contains(id))
                {
                    return false;
                }
            }
        }

        return true;
    }

    // 每块都要问一次的整方法表：按 SemanticMethod 弱引用缓存，既避免平方扫描，又不把方法钉留在线程静态字段上。
    private sealed class MethodCache
    {
        public int ClearedBlockCount = -1;
        public List<SemanticExpression>? Cleared;
        public int BlocksCount = -1;
        public Dictionary<int, SemanticBlock>? Blocks;
    }

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, MethodCache> Caches = new();

    private static List<SemanticExpression> ClearedReceivers(
        SemanticMethod method,
        IReadOnlyDictionary<int, TypeKey>? lists = null)
    {
        var cache = Caches.GetOrCreateValue(method);
        lock (cache)
        {
            if (cache.ClearedBlockCount != method.Blocks.Count || cache.Cleared is null)
            {
                var cleared = new List<SemanticExpression>();
                foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
                {
                    CollectClearedReceivers(statement, cleared, lists);
                }

                cache.Cleared = cleared;
                cache.ClearedBlockCount = method.Blocks.Count;
            }

            return [.. cache.Cleared];
        }
    }

    private static SemanticBlock? BlockOf(SemanticMethod method, int id)
    {
        var cache = Caches.GetOrCreateValue(method);
        lock (cache)
        {
            if (cache.BlocksCount != method.Blocks.Count || cache.Blocks is null)
            {
                cache.Blocks = method.Blocks.ToDictionary(block => block.Id);
                cache.BlocksCount = method.Blocks.Count;
            }

            return cache.Blocks.GetValueOrDefault(id);
        }
    }

    private static List<SemanticExpression> ClearedReceivers(
        ImmutableArray<SemanticStatement>.Builder statements,
        IReadOnlyDictionary<int, TypeKey>? lists = null)
    {
        var cleared = new List<SemanticExpression>();
        foreach (var statement in statements)
        {
            CollectClearedReceivers(statement, cleared, lists);
        }

        return cleared;
    }

    private static void CollectClearedReceivers(
        SemanticStatement statement,
        List<SemanticExpression> cleared,
        IReadOnlyDictionary<int, TypeKey>? lists = null)
    {
        switch (statement)
        {
            case SemanticStatement.Expression { Value: SemanticExpression.Call call }
                when IsListClearCall(call, lists):
                cleared.Add(call.Receiver!);
                break;
            case SemanticStatement.Expression { Value: SemanticExpression.Lambda lambda }:
                foreach (var nested in lambda.BodyStatements)
                {
                    CollectClearedReceivers(nested, cleared, lists);
                }

                break;
            case SemanticStatement.Assign { Value: SemanticExpression.Lambda lambda }:
                foreach (var nested in lambda.BodyStatements)
                {
                    CollectClearedReceivers(nested, cleared, lists);
                }

                break;
            case SemanticStatement.Assign { Value: SemanticExpression.NewObject created }:
                foreach (var argument in created.Arguments)
                {
                    if (argument is SemanticExpression.Lambda lambda)
                    {
                        foreach (var nested in lambda.BodyStatements)
                        {
                            CollectClearedReceivers(nested, cleared, lists);
                        }
                    }
                }

                break;
            case SemanticStatement.Expression { Value: SemanticExpression.NewObject created }:
                foreach (var argument in created.Arguments)
                {
                    if (argument is SemanticExpression.Lambda lambda)
                    {
                        foreach (var nested in lambda.BodyStatements)
                        {
                            CollectClearedReceivers(nested, cleared, lists);
                        }
                    }
                }

                break;
        }
    }

    internal static bool IsListClearCall(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, TypeKey>? lists = null) =>
        call.Receiver is not null
        && (call.Arguments.IsDefaultOrEmpty || call.Arguments.Length == 0)
        && (call.DisplayName == "Clear"
            || call.Method?.Name == "Clear")
        && ((call.Method is { DeclaringType: var declared } && IsList(declared))
            || (call.Receiver is SemanticExpression.Field field && FieldListType(field) is not null)
            || (call.Receiver is SemanticExpression.Local loc
                && ((lists is not null && lists.ContainsKey(loc.Id))
                    || (loc.Type is TypeConstraint.ManagedReference { Type: { } locType } && IsList(locType))))
            || (call.Receiver is SemanticExpression.Parameter param
                && param.Type is TypeConstraint.ManagedReference { Type: { } paramType }
                && IsList(paramType)));

    internal static bool IsArrayClearOf(
        SemanticStatement statement,
        List<SemanticExpression> cleared,
        IReadOnlyDictionary<int, TypeKey> lists,
        out SemanticExpression.Local? count,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        long itemsOffset = DefaultListItemsOffset) =>
        IsArrayClearOfWithItems(statement, cleared, lists, out count, out _, definitions, itemsOffset);

    private static bool IsArrayClearOfWithItems(
        SemanticStatement statement,
        List<SemanticExpression> cleared,
        IReadOnlyDictionary<int, TypeKey> lists,
        out SemanticExpression.Local? count,
        out SemanticExpression.Local? itemsLocal,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        long itemsOffset = DefaultListItemsOffset)
    {
        _ = lists;
        count = null;
        itemsLocal = null;
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    Receiver: null,
                    Arguments.Length: 3
                } call
            }
            || (call.DisplayName is not ("Clear" or "Array.Clear" or "System.Array.Clear")
                && call.Method?.Name != "Clear"))
        {
            return false;
        }

        if (call.Method is { } method
            && !string.IsNullOrEmpty(method.DeclaringType.Name)
            && method.DeclaringType.Name is not ("Array" or "System.Array"))
        {
            return false;
        }

        if (!IsZero(UnwrapCast(call.Arguments[1]))
            || !TryListItemsOwner(call.Arguments[0], definitions, out var owner, itemsOffset)
            || !cleared.Any(receiver => SameListReceiver(receiver, owner)))
        {
            return false;
        }

        itemsLocal = UnwrapCast(call.Arguments[0]) as SemanticExpression.Local;
        count = UnwrapCast(call.Arguments[2]) as SemanticExpression.Local;
        return true;
    }

    private static bool TryListItemsOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression owner,
        long itemsOffset = DefaultListItemsOffset)
    {
        owner = default!;
        if (expression is SemanticExpression.Local && definitions is not null)
        {
            // `items = list._items; Array.Clear(items, 0, n)`：数组先进了局部。
            expression = SemanticDefinitions.Deref(expression, definitions);
        }

        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load when IsOffset(load.Arguments[1], itemsOffset):
                owner = load.Arguments[0];
                return true;
            case SemanticExpression.Field { Key.Name: "_items", Receiver: { } receiver }:
                owner = receiver;
                return true;
            default:
                return false;
        }
    }

    private static void RemoveDeadSizeLoad(
        SemanticMethod? method,
        int blockId,
        ImmutableArray<SemanticStatement>.Builder statements,
        SemanticExpression.Local? local,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        long sizeOffset = ListSizeOffset)
    {
        if (local is null)
        {
            return;
        }

        // 若该 _size 局部在当前块之外的其他块仍被读取（如 `int oldCount = list.Count; list.Clear(); ... oldCount != list.Count`），
        // 绝不可删除其定义，否则后续块会产生未定义局部值。
        if (method is not null)
        {
            foreach (var other in method.Blocks)
            {
                if (other.Id == blockId)
                {
                    continue;
                }

                foreach (var stmt in other.Statements)
                {
                    if (MentionsLocal(stmt, local.Id))
                    {
                        return;
                    }
                }
            }
        }

        var uses = 0;
        var definition = -1;
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target
                } assign
                && target.Id == local.Id
                && IsSizeLoad(assign.Value, lists, definitions, sizeOffset))
            {
                definition = index;
                continue;
            }

            if (MentionsLocal(statements[index], local.Id))
            {
                uses++;
            }
        }

        if (definition >= 0 && uses == 0)
        {
            statements.RemoveAt(definition);
        }
    }

    private static bool IsSizeLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null,
        long sizeOffset = ListSizeOffset) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load => IsOffset(load.Arguments[1], sizeOffset)
                && IsKnownListReceiver(load.Arguments[0], lists, definitions),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
                when IsZero(part.Arguments[1])
                    && part.Arguments[0] is SemanticExpression.RuntimeIntrinsic inner =>
                IsSizeLoad(inner, lists, definitions, sizeOffset),
            SemanticExpression.Field { Key: var fKey, Receiver: { } fieldRecv }
                when fKey.Name == "_size"
                    && (IsList(fKey.DeclaringType) || IsKnownListReceiver(fieldRecv, lists, definitions)) => true,
            SemanticExpression.Call { DisplayName: "get_Count" or "Count", Receiver: { } callRecv } call
                when (call.Method is { DeclaringType: var dt } && IsList(dt))
                    || IsKnownListReceiver(callRecv, lists, definitions) => true,
            _ => false
        };

    private static bool IsKnownListReceiver(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression>? definitions)
    {
        var deref = definitions is not null ? SemanticDefinitions.Deref(receiver, definitions) : receiver;
        return SizeOffsetCollectionReceiver(receiver, lists) is not null
            || SizeOffsetCollectionReceiver(deref, lists) is not null
            || receiver is SemanticExpression.Parameter { Type: TypeConstraint.ManagedReference { Type: { } pt } } && IsList(pt)
            || receiver is SemanticExpression.Local { Type: TypeConstraint.ManagedReference { Type: { } lt } } && IsList(lt);
    }

    private static void RemoveDeadItemsLoad(
        SemanticMethod? method,
        int blockId,
        ImmutableArray<SemanticStatement>.Builder statements,
        SemanticExpression.Local? local,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        long itemsOffset)
    {
        if (local is null)
        {
            return;
        }

        if (method is not null)
        {
            foreach (var other in method.Blocks)
            {
                if (other.Id == blockId)
                {
                    continue;
                }

                if (other.Statements.Any(stmt => MentionsLocal(stmt, local.Id)))
                {
                    return;
                }
            }
        }

        var uses = 0;
        var definition = -1;
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val }
                && target.Id == local.Id
                && TryListItemsOwner(val, null, out var owner, itemsOffset)
                && IsKnownListReceiver(owner, lists, definitions))
            {
                definition = index;
                continue;
            }

            if (MentionsLocal(statements[index], local.Id))
            {
                uses++;
            }
        }

        if (definition >= 0 && uses == 0)
        {
            statements.RemoveAt(definition);
        }
    }

    private static void RemoveDeadVersionLoad(
        SemanticMethod? method,
        int blockId,
        ImmutableArray<SemanticStatement>.Builder statements,
        SemanticExpression.Local? local,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        long versionOffset)
    {
        if (local is null)
        {
            return;
        }

        if (method is not null)
        {
            foreach (var other in method.Blocks)
            {
                if (other.Id == blockId)
                {
                    continue;
                }

                if (other.Statements.Any(stmt => MentionsLocal(stmt, local.Id)))
                {
                    return;
                }
            }
        }

        var uses = 0;
        var definition = -1;
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var val }
                && target.Id == local.Id
                && IsVersionLoad(val, lists, definitions, versionOffset))
            {
                definition = index;
                continue;
            }

            if (MentionsLocal(statements[index], local.Id))
            {
                uses++;
            }
        }

        if (definition >= 0 && uses == 0)
        {
            statements.RemoveAt(definition);
        }
    }

    private static bool IsVersionLoad(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        long versionOffset) =>
        UnwrapCast(expression) switch
        {
            SemanticExpression.Field { IsStatic: false, Key: var fKey, Receiver: { } recv } =>
                fKey.Name == "_version" && (IsList(fKey.DeclaringType) || IsKnownListReceiver(recv, lists, definitions)),
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: >= 2 } load =>
                IsOffset(load.Arguments[1], versionOffset) && IsKnownListReceiver(load.Arguments[0], lists, definitions),
            _ => false
        };

    private static bool IsSizeTestCondition(
        SemanticExpression condition,
        IReadOnlyDictionary<int, TypeKey> lists,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        long sizeOffset,
        out SemanticExpression.Local? local)
    {
        local = null;
        var current = UnwrapCast(condition);
        while (current is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
        {
            current = UnwrapCast(inner);
        }

        if (current is not SemanticExpression.Binary binary)
        {
            return false;
        }

        var left = UnwrapCast(binary.Left);
        var right = UnwrapCast(binary.Right);
        if (SemanticConstants.TryInt64(right, out var rv)
            && IsEmptyOrPositiveSizeRelation(binary.Operator, rv, constOnRight: true)
            && (left is SemanticExpression.Local || IsSizeLoad(left, lists, definitions, sizeOffset)))
        {
            local = left as SemanticExpression.Local;
            return true;
        }

        if (SemanticConstants.TryInt64(left, out var lv)
            && IsEmptyOrPositiveSizeRelation(binary.Operator, lv, constOnRight: false)
            && (right is SemanticExpression.Local || IsSizeLoad(right, lists, definitions, sizeOffset)))
        {
            local = right as SemanticExpression.Local;
            return true;
        }

        return false;
    }

    private static bool IsEmptyOrPositiveSizeRelation(string op, long constValue, bool constOnRight) =>
        constOnRight
            ? ((op is "<" or "lt" or "cmp.lt" or "<u" or ">=" or "ge" or "cmp.ge" or ">=u") && constValue == 1)
                || ((op is "<=" or "le" or "cmp.le" or "<=u" or ">" or "gt" or "cmp.gt" or ">u"
                        or "==" or "eq" or "cmp.eq" or "!=" or "ne" or "cmp.ne") && constValue == 0)
            : ((op is ">" or "gt" or "cmp.gt" or ">u" or "<=" or "le" or "cmp.le" or "<=u") && constValue == 1)
                || ((op is ">=" or "ge" or "cmp.ge" or ">=u" or "<" or "lt" or "cmp.lt" or "<u"
                        or "==" or "eq" or "cmp.eq" or "!=" or "ne" or "cmp.ne") && constValue == 0);

    private static bool MentionsLocal(SemanticStatement statement, int id) =>
        statement switch
        {
            SemanticStatement.Assign assign =>
                MentionsLocal(assign.Target, id) || MentionsLocal(assign.Value, id),
            SemanticStatement.Expression expression => MentionsLocal(expression.Value, id),
            SemanticStatement.Return { Value: { } value } => MentionsLocal(value, id),
            SemanticStatement.ConditionalBranch branch => MentionsLocal(branch.Condition, id),
            SemanticStatement.StoreIntrinsic store =>
                store.Arguments.Any(argument => MentionsLocal(argument, id)),
            _ => false
        };

    /// <summary>
    /// 内联 <c>List.Clear</c> 的 size=0 写被丢掉之后，常只剩
    /// <c>x = 1 + compound_part(x, 1); if (x &lt; 1)</c>：那是 <c>_version++</c>
    /// 和 <c>if (oldCount &gt; 0) Array.Clear</c> 的残段。方法里已经有唯一的
    /// List 接收者（get_Count / get_Item / Add）时，整段就是 <c>list.Clear()</c>。
    /// 不能把 Add 的 <c>_size++</c> 收进来——那不是 compound_part 自增。
    /// </summary>
    private static bool TryRewriteBlockClearTail(
        SemanticMethod method,
        int blockId,
        ImmutableArray<SemanticStatement>.Builder statements,
        SemanticExpression? uniqueReceiver,
        TypeKey? uniqueType,
        string coreLib,
        ref int folded)
    {
        if (uniqueReceiver is null || uniqueType is not { } listType || statements.Count == 0)
        {
            return false;
        }

        SemanticExpression.Local? incremented = null;
        var incrementIndex = -1;
        SemanticStatement.ConditionalBranch? branch = null;
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign
                && IsCompoundPartSelfIncrement(assign.Value, local))
            {
                incremented = local;
                incrementIndex = index;
            }

            if (incremented is { } bumped
                && statements[index] is SemanticStatement.ConditionalBranch candidate
                && IsLessThanOne(candidate.Condition, bumped))
            {
                branch = candidate;
                break;
            }
        }

        if (incremented is null || incrementIndex < 0 || branch is null)
        {
            return false;
        }

        for (var index = 0; index < statements.Count; index++)
        {
            if (index == incrementIndex || ReferenceEquals(statements[index], branch))
            {
                continue;
            }

            if (!IsClearTailNoise(statements[index], incremented))
            {
                return false;
            }
        }

        // 若被清空的语句定义了块外仍在使用的局部（如先保存 `int oldCount = list.Count; list.Clear();` 再比较 `oldCount != list.Count`）：
        // 若是 `incremented` 自己（Clang 把 oldCount 与 Clear 的 `_size`/`_version` 合并进同一个双字加载），在 Clear() 前保留 `incremented = list.Count`；
        // 若是其他块外活局部，保留其赋值或放弃重写，绝不制造未定义局部。
        var readOutside = new HashSet<int>();
        foreach (var otherBlock in method.Blocks)
        {
            if (otherBlock.Id == blockId)
            {
                continue;
            }

            foreach (var stmt in otherBlock.Statements)
            {
                var walked = stmt is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var v }
                    ? SemanticExpressionWalk.All(v)
                    : SemanticExpressionWalk.All(stmt);
                foreach (var loc in walked.OfType<SemanticExpression.Local>())
                {
                    readOutside.Add(loc.Id);
                }
            }
        }

        var preservedBeforeClear = new List<SemanticStatement>();
        var keepIncrementedCount = false;
        for (var index = 0; index < statements.Count; index++)
        {
            if (statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local defined } assign
                || !readOutside.Contains(defined.Id))
            {
                continue;
            }

            if (defined.Id == incremented.Id)
            {
                keepIncrementedCount = true;
            }
            else if (index != incrementIndex)
            {
                preservedBeforeClear.Add(assign);
            }
        }

        folded++;
        var evidence = statements[incrementIndex].Evidence;
        statements.Clear();
        if (keepIncrementedCount)
        {
            statements.Add(new SemanticStatement.Assign(
                incremented,
                new SemanticExpression.Call(
                    new MethodKey(listType, "get_Count"),
                    "get_Count",
                    uniqueReceiver,
                    [],
                    CallDispatch.Direct,
                    new TypeConstraint.Integer(32, Signedness.Signed, evidence),
                    evidence),
                evidence));
        }

        foreach (var kept in preservedBeforeClear)
        {
            statements.Add(kept);
        }

        statements.Add(new SemanticStatement.Expression(
            new SemanticExpression.Call(
                new MethodKey(listType, "Clear"),
                "Clear",
                uniqueReceiver,
                [],
                CallDispatch.Direct,
                new TypeConstraint.ManagedValue(
                    new TypeKey(coreLib, "System", "Void"),
                    evidence),
                evidence),
            evidence));
        statements.Add(new SemanticStatement.Branch(branch.FalseBlock, branch.Evidence));
        return true;
    }

    /// <summary>
    /// 递增和 <c>if (x &lt; 1)</c> 中间常夹着身份拷贝、以及 <c>nzcv = compare(x, 1)</c>。
    /// 那些局部只服务这条尾巴，整段仍是 <c>Clear</c>。
    /// </summary>
    private static bool IsClearTailNoise(
        SemanticStatement statement,
        SemanticExpression.Local incremented)
    {
        if (statement is not SemanticStatement.Assign assign)
        {
            return false;
        }

        if (assign.Value is SemanticExpression.Local copied && copied.Id == incremented.Id)
        {
            return true;
        }

        if (assign.Target is SemanticExpression.Local target && target.Id == incremented.Id)
        {
            return false;
        }

        return assign.Value switch
        {
            SemanticExpression.RuntimeIntrinsic { Name: { } name } intrinsic
                when name.Contains("compare", StringComparison.OrdinalIgnoreCase)
                    || name.Contains("cmp", StringComparison.OrdinalIgnoreCase) =>
                MentionsLocal(intrinsic, incremented.Id),
            SemanticExpression.Binary binary =>
                MentionsLocal(binary, incremented.Id),
            _ => false
        };
    }

    private static bool MentionsLocal(SemanticExpression expression, int id) =>
        expression switch
        {
            SemanticExpression.Local local => local.Id == id,
            SemanticExpression.Binary binary =>
                MentionsLocal(binary.Left, id) || MentionsLocal(binary.Right, id),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic.Arguments.Any(argument => MentionsLocal(argument, id)),
            _ => false
        };

    private static (SemanticExpression? Receiver, TypeKey? Type) UniqueListUsage(
        SemanticMethod method,
        string coreLib)
    {
        var definitions = SemanticDefinitions.Collect(method);
        SemanticExpression? receiver = null;
        TypeKey? type = null;
        var ambiguous = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is not SemanticExpression.Call call
                    || call.Receiver is null)
                {
                    continue;
                }

                var name = call.Method?.Name ?? call.DisplayName;
                if (name is not ("get_Count" or "get_Item" or "Add" or "Clear"))
                {
                    continue;
                }

                var listType = call.Method is { DeclaringType: { } declared } && IsList(declared)
                    ? declared
                    : call.Receiver is SemanticExpression.Field field
                        && FieldListType(field) is { } fromField
                        ? fromField
                        : new TypeKey(coreLib, "System.Collections.Generic", "List`1");
                var canonical = CanonicalListReceiver(call.Receiver, definitions);
                if (receiver is null)
                {
                    receiver = canonical;
                    type = listType;
                    continue;
                }

                if (!SameListReceiver(receiver, canonical))
                {
                    ambiguous = true;
                }
                else if (canonical is SemanticExpression.Field
                    && receiver is not SemanticExpression.Field)
                {
                    receiver = canonical;
                }
            }
        }

        return ambiguous ? (null, null) : (receiver, type);
    }

    private static SemanticExpression CanonicalListReceiver(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var current = receiver;
        for (var depth = 0; depth < 8; depth++)
        {
            if (current is not SemanticExpression.Local local
                || !definitions.TryGetValue(local.Id, out var definition))
            {
                return current;
            }

            current = definition switch
            {
                SemanticExpression.Field or SemanticExpression.Parameter or SemanticExpression.Local =>
                    definition,
                _ => current
            };
            if (ReferenceEquals(current, local) || current is SemanticExpression.Field)
            {
                return current;
            }
        }

        return current;
    }

    internal static bool SameListReceiver(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local first, SemanticExpression.Local second) =>
                first.Id == second.Id,
            (SemanticExpression.Parameter first, SemanticExpression.Parameter second) =>
                first.Index == second.Index,
            (SemanticExpression.Field first, SemanticExpression.Field second) =>
                first.Key.Name == second.Key.Name
                && TypeKey.SameDefinition(first.Key.DeclaringType, second.Key.DeclaringType)
                && ((first.Receiver, second.Receiver) is (null, null)
                    || first.Receiver is { } leftReceiver
                        && second.Receiver is { } rightReceiver
                        && SameListReceiver(leftReceiver, rightReceiver)),
            _ => false
        };

    private static bool TryClearDestination(
        SemanticExpression dest,
        IReadOnlyDictionary<int, TypeKey> lists,
        string coreLib,
        out SemanticExpression destination,
        out TypeKey listType)
    {
        switch (dest)
        {
            case SemanticExpression.Local local:
                destination = local;
                listType = lists.TryGetValue(local.Id, out var known)
                    ? known
                    : new TypeKey(coreLib, "System.Collections.Generic", "List`1");
                return true;
            case SemanticExpression.Parameter parameter:
                destination = parameter;
                listType = parameter.Type is TypeConstraint.ManagedReference { Type: { } typed }
                    && IsList(typed)
                    ? typed
                    : new TypeKey(coreLib, "System.Collections.Generic", "List`1");
                return true;
            case SemanticExpression.Field field
                when field.Type is not TypeConstraint.ManagedValue:
                destination = field;
                listType = FieldListType(field)
                    ?? new TypeKey(coreLib, "System.Collections.Generic", "List`1");
                return true;
            default:
                destination = dest;
                listType = default!;
                return false;
        }
    }

    private static bool IsCompoundPartSelfIncrement(
        SemanticExpression value,
        SemanticExpression.Local local) =>
        value is SemanticExpression.Binary { Operator: "+" or "add" } binary
        && ((IsOne(binary.Left) && IsSelfCompoundPart(binary.Right, local))
            || (IsOne(binary.Right) && IsSelfCompoundPart(binary.Left, local)));

    private static bool IsSelfCompoundPart(
        SemanticExpression expression,
        SemanticExpression.Local local) =>
        expression is SemanticExpression.RuntimeIntrinsic
        {
            Name: "load.compound_part",
            Arguments.Length: >= 2
        } part
        && part.Arguments[0] is SemanticExpression.Local same
        && same.Id == local.Id
        && IsOne(part.Arguments[1]);

    private static bool IsLessThanOne(
        SemanticExpression condition,
        SemanticExpression.Local local)
    {
        if (condition is not SemanticExpression.Binary binary
            || binary.Left is not SemanticExpression.Local left
            || left.Id != local.Id)
        {
            return false;
        }

        return binary.Operator is "<" or "lt" or "cmp.lt" && IsOne(binary.Right)
            || binary.Operator is "<=" or "le" or "cmp.le"
                && (IsZero(binary.Right) || IsOne(binary.Right));
    }

    private static bool IsZero(SemanticExpression expression) =>
        IsInteger(expression, 0);

    private static bool IsOne(SemanticExpression expression) =>
        IsInteger(expression, 1);

    private static bool IsInteger(SemanticExpression expression, long expected) =>
        IsOffset(expression, expected);

    private static bool IsIncrement(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions) =>
        (expression is SemanticExpression.Local && definitions is not null
            ? SemanticDefinitions.Deref(expression, definitions)
            : expression) is SemanticExpression.Binary { Operator: "+" or "add" } binary
        && (IsOne(binary.Left) || IsOne(binary.Right));

    /// <summary>
    /// 已经折成 <c>collection._size</c> / <c>._count</c> 时，源码写的是
    /// <c>Count</c>。只认 BCL 集合的后备字段——用户类型上的 <c>_size</c>
    /// 保持字段访问。
    /// </summary>
    private static SemanticExpression? TryCountProperty(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        (long Items, long Size, long Version) listOffsets,
        string coreLib,
        ref int folded)
    {
        if (expression is not SemanticExpression.Field
            {
                IsStatic: false,
                Receiver: { } receiver,
                Key: { } key
            } field
            || WellKnownBclMembers.PropertyName(key) is not "Count")
        {
            return null;
        }

        folded++;
        return new SemanticExpression.Call(
            new MethodKey(key.DeclaringType, "get_Count"),
            "get_Count",
            Rewrite(receiver, lists, fieldLookup, definitions, listOffsets, coreLib, ref folded),
            [],
            CallDispatch.Direct,
            field.Type is TypeConstraint.Integer integer
                ? integer
                : new TypeConstraint.Integer(32, Signedness.Signed, field.Evidence),
            field.Evidence)
        {
            InlinedAccessor = InlinedAccessorKind.Getter,
            InlinedField = key
        };
    }

    private static (SemanticExpression Receiver, TypeKey Type)? SizeOffsetCollectionReceiver(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, TypeKey> lists) =>
        receiver switch
        {
            SemanticExpression.Local local when lists.TryGetValue(local.Id, out var listType) =>
                (local, listType),
            SemanticExpression.Field field when FieldSizeOffsetCollectionType(field) is { } type =>
                (field, type),
            _ => null
        };

    private static TypeKey? FieldListType(SemanticExpression.Field field) =>
        field.Type is TypeConstraint.ManagedReference { Type: { } type } && IsList(type)
            ? type
            : null;

    private static TypeKey? FieldSizeOffsetCollectionType(SemanticExpression.Field field) =>
        field.Type is TypeConstraint.ManagedReference { Type: { } type }
            && IsSizeOffsetCollection(type)
            ? type
            : null;

    /// <summary>
    /// <c>List&lt;T&gt;</c> / <c>Stack&lt;T&gt;</c> 的 <c>_size</c> 都在偏移 24。
    /// 不能把 Queue / Dictionary 收进来——它们的 count 不在这个槽。
    /// </summary>
    private static bool IsSizeOffsetCollection(TypeKey type) =>
        WellKnownBclMembers.HasInlinedCountAtListSizeOffset(type);

    private static bool IsList(TypeKey type)
    {
        var name = CompilerGeneratedNames.NestedSimpleName(type.Name);
        return (name.StartsWith("List`", StringComparison.Ordinal)
                || name.StartsWith("List<", StringComparison.Ordinal)
                || CompilerGeneratedNames.SameTypeName(name, "List`1"))
            && (string.IsNullOrEmpty(type.Namespace)
                || string.Equals(
                    type.Namespace,
                    "System.Collections.Generic",
                    StringComparison.Ordinal));
    }

    private static bool IsOffset(SemanticExpression expression, long expected)
    {
        if (expression is not SemanticExpression.Constant { Value: { } value })
        {
            return false;
        }

        try
        {
            return Convert.ToInt64(value, System.Globalization.CultureInfo.InvariantCulture) == expected;
        }
        catch (Exception exception) when (exception is FormatException or InvalidCastException or OverflowException)
        {
            return false;
        }
    }
}
