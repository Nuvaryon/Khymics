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
    internal static (long Items, long Size, long Version) ResolveListOffsets(IInstanceFieldLookup? lookup)
    {
        if (lookup is null)
        {
            return (DefaultListItemsOffset, ListSizeOffset, ListVersionOffset);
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
                    items ?? DefaultListItemsOffset,
                    size ?? ListSizeOffset,
                    version ?? ListVersionOffset);
            }
        }

        return (DefaultListItemsOffset, ListSizeOffset, ListVersionOffset);
    }

    /// <summary>
    /// 被调方法自己的体正好是这里认的形状（反内联提升模板时就会分析它）：折成对自身的调用
    /// 是无限递归，不收。
    /// </summary>
    public static CollectionCountFoldingResult Apply(
        SemanticMethod method,
        IInstanceFieldLookup? fieldLookup = null)
    {
        var result = ApplyCore(method, fieldLookup);
        return result.Folded > 0 && SelfCallGuard.Introduced(method, result.Method)
            ? new CollectionCountFoldingResult(method, 0)
            : result;
    }

    private static CollectionCountFoldingResult ApplyCore(
        SemanticMethod method,
        IInstanceFieldLookup? fieldLookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        return ApplyWithDefinitions(method, fieldLookup, definitions);
    }

    private static CollectionCountFoldingResult ApplyWithDefinitions(
        SemanticMethod method,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var lists = ListLocals(method);
        var (uniqueReceiver, uniqueType) = UniqueListUsage(method);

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
                    ref folded))
            {
                changed = true;
            }
            else
            {
                for (var index = 0; index < statements.Count; index++)
                {
                    if (Rewrite(statements[index], lists, fieldLookup, definitions, ref folded) is not { } replacement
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
        var stripped = StripInlinedArrayClear(current, lists, definitions, ref folded);
        return folded == 0
            ? new CollectionCountFoldingResult(method, 0)
            : new CollectionCountFoldingResult(stripped, folded);
    }

    private static SemanticStatement? Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        return statement switch
        {
            SemanticStatement.Assign assign => new SemanticStatement.Assign(
                assign.Target,
                Rewrite(assign.Value, lists, fieldLookup, definitions, ref folded),
                assign.Evidence),
            SemanticStatement.Expression expression =>
                TryListClearIntrinsic(expression.Value, lists, definitions, expression.Evidence, ref folded)
                ?? new SemanticStatement.Expression(
                    Rewrite(expression.Value, lists, fieldLookup, definitions, ref folded),
                    expression.Evidence),
            SemanticStatement.Return { Value: { } value } returnStatement =>
                new SemanticStatement.Return(
                    Rewrite(value, lists, fieldLookup, definitions, ref folded),
                    returnStatement.Evidence),
            SemanticStatement.Throw throwStatement => new SemanticStatement.Throw(
                Rewrite(throwStatement.Value, lists, fieldLookup, definitions, ref folded),
                throwStatement.Evidence),
            SemanticStatement.ConditionalBranch branch => new SemanticStatement.ConditionalBranch(
                Rewrite(branch.Condition, lists, fieldLookup, definitions, ref folded),
                branch.TrueBlock,
                branch.FalseBlock,
                branch.Evidence),
            SemanticStatement.IndirectBranch branch => new SemanticStatement.IndirectBranch(
                Rewrite(branch.Target, lists, fieldLookup, definitions, ref folded),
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
                    store.Evidence,
                    ref folded)
                // 用 with 保住 AccessWidth：后面按写宽拆成对 / 宽写（stp q, q 一次 32 字节）的趟要看它。
                ?? store with { Arguments = Rewrite(store.Arguments, lists, fieldLookup, definitions, ref folded) },
            _ => statement
        };
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], lists, fieldLookup, definitions, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (TryCountProperty(expression, lists, fieldLookup, definitions, ref folded) is { } counted)
        {
            return counted;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown",
                Arguments.Length: >= 2
            } load
            && IsOffset(load.Arguments[1], ResolveListOffsets(fieldLookup).Size)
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
                Left = Rewrite(binary.Left, lists, fieldLookup, definitions, ref folded),
                Right = Rewrite(binary.Right, lists, fieldLookup, definitions, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = Rewrite(unary.Operand, lists, fieldLookup, definitions, ref folded)
            },
            SemanticExpression.Call call => ItemCall(
                call with
                {
                    Receiver = call.Receiver is { } nested
                        ? Rewrite(nested, lists, fieldLookup, definitions, ref folded)
                        : null,
                    Arguments = Rewrite(call.Arguments, lists, fieldLookup, definitions, ref folded)
                },
                lists,
                fieldLookup,
                ref folded),
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? Rewrite(nested, lists, fieldLookup, definitions, ref folded)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, lists, fieldLookup, definitions, ref folded),
                Index = Rewrite(element.Index, lists, fieldLookup, definitions, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, lists, fieldLookup, definitions, ref folded) : null
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = Rewrite(created.Arguments, lists, fieldLookup, definitions, ref folded)
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteStatements(lambda.Body, lists, fieldLookup, definitions, ref folded)
            },
            SemanticExpression.NewArray array => array with
            {
                Length = Rewrite(array.Length, lists, fieldLookup, definitions, ref folded),
                ExtraLengths = Rewrite(array.ExtraLengths, lists, fieldLookup, definitions, ref folded),
                Elements = Rewrite(array.Elements, lists, fieldLookup, definitions, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = Rewrite(intrinsic.Arguments, lists, fieldLookup, definitions, ref folded)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticStatement> RewriteStatements(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, TypeKey> lists,
        IInstanceFieldLookup? fieldLookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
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
            if (Rewrite(builder[index], lists, fieldLookup, definitions, ref folded) is not { } replacement
                || ReferenceEquals(replacement, builder[index]))
            {
                continue;
            }

            builder[index] = replacement;
            changed = true;
        }

        if (StripRedundantArrayClear(builder, lists, definitions, ref folded))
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
            if (rhsHeterogeneous || rhsType.Equals(ICollectionType))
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
            heterogeneous = fromLocal.Equals(ICollectionType);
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
            || !IsOffset(store.Arguments[3], ListSizeOffset)
            || !TryClearDestination(store.Arguments[2], lists, out var destination, out var listType))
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
                    new TypeKey("mscorlib.dll", "System", "Void"),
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
                block.Id);
            var strippedArrayClear = StripRedundantArrayClear(method, block.Id, statements, lists, definitions, incoming, ref folded);
            if (strippedArrayClear && !block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                // 内联 List.Clear() 时异常边（如 lock 的 finally）挂在可能抛异常的 Array.Clear 块上，而 list.Clear() 被折进了前驱的 _size/_version 块。
                // 删掉 Array.Clear 并消掉该分支时，必须把原异常边继承给执行 list.Clear() 的块，否则 list.Clear() 会掉出 try/lock 区域。
                PropagateClearExceptionEdge(blocks, predecessors, block.Id, block.ExceptionSuccessors, inheritedExceptions);
            }

            var changed = strippedArrayClear;
            if (SimplifyEmptyClearBranch(statements, method, block.Id, lists, definitions, predecessors))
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
        Dictionary<int, ImmutableArray<int>> inherited)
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

            if (current.Statements.Any(s => s is SemanticStatement.Expression { Value: SemanticExpression.Call call } && IsListClearCall(call)))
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
        ref int folded) =>
        StripRedundantArrayClear(null, -1, statements, lists, definitions, [], ref folded);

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
        ref int folded)
    {
        var cleared = ClearedReceivers(statements);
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
            if (!IsArrayClearOf(statements[index], cleared, lists, out var countLocal, definitions))
            {
                index--;
                continue;
            }

            statements.RemoveAt(index);
            folded++;
            changed = true;
            RemoveDeadSizeLoad(method, blockId, statements, countLocal, lists);
            index = Math.Min(index, statements.Count) - 1;
        }

        return changed;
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
        int blockId)
    {
        var incoming = new List<SemanticExpression>();
        foreach (var candidate in ClearedReceivers(method))
        {
            if (ClearedOnAllIncomingPaths(
                    blocks,
                    predecessors,
                    blockId,
                    candidate,
                    new Dictionary<int, bool>())
                && !incoming.Any(existing => SameListReceiver(existing, candidate)))
            {
                incoming.Add(candidate);
            }
        }

        return incoming;
    }

    /// <param name="known">
    /// 往回走过的块：true 是已证明每条进来的路都清过，false 是还在走（再碰到就是一圈不经过 Clear 的环，判否）。
    /// 结论与从哪条路走来无关——一个块往回能碰到正在走的块，就有一圈不经过 Clear 的环穿过它，换条路走来也判否——
    /// 所以每个块只走一次；判否一路短路回去，不用记。以前按路径回溯（走完把块从 visiting 里摘掉），
    /// 一串 if 菱形的路径数是指数级的（Chooser.Update 一个方法卡住整个导出）。
    /// </param>
    private static bool ClearedOnAllIncomingPaths(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors,
        int blockId,
        SemanticExpression owner,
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

            if (BlockEndsWithClearedReceiver(block, owner))
            {
                continue;
            }

            if (BlockAssignsReceiver(block, owner))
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
            if (!ClearedOnAllIncomingPaths(blocks, predecessors, pred, owner, known))
            {
                return false;
            }

            known[pred] = true;
        }

        return true;
    }

    private static bool BlockEndsWithClearedReceiver(
        SemanticBlock block,
        SemanticExpression owner)
    {
        var cleared = false;
        foreach (var statement in block.Statements)
        {
            if (statement is SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call call
                }
                && IsListClearCall(call)
                && SameListReceiver(call.Receiver!, owner))
            {
                cleared = true;
                continue;
            }

            if (AssignsReceiver(statement, owner))
            {
                cleared = false;
            }
        }

        return cleared;
    }

    private static bool BlockAssignsReceiver(SemanticBlock block, SemanticExpression owner) =>
        block.Statements.Any(statement => AssignsReceiver(statement, owner));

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
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors)
    {
        if (statements.Count == 0
            || statements[^1] is not SemanticStatement.ConditionalBranch branch
            || !IsLessThanOneLocal(branch.Condition, out var local))
        {
            return false;
        }

        var trueClear = SideIsOnlyArrayClear(method, branch.TrueBlock, lists, definitions, predecessors);
        var falseClear = SideIsOnlyArrayClear(method, branch.FalseBlock, lists, definitions, predecessors);
        if (trueClear == falseClear)
        {
            return false;
        }

        var keep = trueClear ? branch.FalseBlock : branch.TrueBlock;
        statements[^1] = new SemanticStatement.Branch(keep, branch.Evidence);
        RemoveDeadSizeLoad(method, blockId, statements, local, lists);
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
        IReadOnlyDictionary<int, ImmutableArray<int>> predecessors)
    {
        var visited = new HashSet<int>();
        var current = blockId;
        var seenClear = false;
        var cleared = ClearedReceivers(method);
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
                    case var _ when IsArrayClearOf(statement, cleared, lists, out _, definitions):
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

    private static List<SemanticExpression> ClearedReceivers(SemanticMethod method)
    {
        var cache = Caches.GetOrCreateValue(method);
        lock (cache)
        {
            if (cache.ClearedBlockCount != method.Blocks.Count || cache.Cleared is null)
            {
                var cleared = new List<SemanticExpression>();
                foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
                {
                    CollectClearedReceivers(statement, cleared);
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
        ImmutableArray<SemanticStatement>.Builder statements)
    {
        var cleared = new List<SemanticExpression>();
        foreach (var statement in statements)
        {
            CollectClearedReceivers(statement, cleared);
        }

        return cleared;
    }

    private static void CollectClearedReceivers(
        SemanticStatement statement,
        List<SemanticExpression> cleared)
    {
        switch (statement)
        {
            case SemanticStatement.Expression { Value: SemanticExpression.Call call }
                when IsListClearCall(call):
                cleared.Add(call.Receiver!);
                break;
            case SemanticStatement.Expression { Value: SemanticExpression.Lambda lambda }:
                foreach (var nested in lambda.BodyStatements)
                {
                    CollectClearedReceivers(nested, cleared);
                }

                break;
            case SemanticStatement.Assign { Value: SemanticExpression.Lambda lambda }:
                foreach (var nested in lambda.BodyStatements)
                {
                    CollectClearedReceivers(nested, cleared);
                }

                break;
            case SemanticStatement.Assign { Value: SemanticExpression.NewObject created }:
                foreach (var argument in created.Arguments)
                {
                    if (argument is SemanticExpression.Lambda lambda)
                    {
                        foreach (var nested in lambda.BodyStatements)
                        {
                            CollectClearedReceivers(nested, cleared);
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
                            CollectClearedReceivers(nested, cleared);
                        }
                    }
                }

                break;
        }
    }

    internal static bool IsListClearCall(SemanticExpression.Call call) =>
        call.Receiver is not null
        && (call.Arguments.IsDefaultOrEmpty || call.Arguments.Length == 0)
        && (call.DisplayName == "Clear"
            || call.Method?.Name == "Clear")
        && (call.Method is null
            || IsList(call.Method.Value.DeclaringType)
            || call.Method.Value.DeclaringType.Name is not "Array");

    internal static bool IsArrayClearOf(
        SemanticStatement statement,
        List<SemanticExpression> cleared,
        IReadOnlyDictionary<int, TypeKey> lists,
        out SemanticExpression.Local? count,
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null)
    {
        _ = lists;
        count = null;
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    Receiver: null,
                    Arguments.Length: 3
                } call
            }
            || (call.DisplayName != "Clear" && call.Method?.Name != "Clear"))
        {
            return false;
        }

        if (call.Method is { } method
            && !string.IsNullOrEmpty(method.DeclaringType.Name)
            && method.DeclaringType.Name is not ("Array" or "System.Array"))
        {
            return false;
        }

        if (!IsZero(call.Arguments[1])
            || !TryListItemsOwner(call.Arguments[0], definitions, out var owner)
            || !cleared.Any(receiver => SameListReceiver(receiver, owner)))
        {
            return false;
        }

        count = call.Arguments[2] as SemanticExpression.Local;
        return true;
    }

    private static bool TryListItemsOwner(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression>? definitions,
        out SemanticExpression owner)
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
            } load when IsOffset(load.Arguments[1], 16):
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
        IReadOnlyDictionary<int, TypeKey> lists)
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
                && IsSizeLoad(assign.Value, lists))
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
        IReadOnlyDictionary<int, TypeKey> lists) =>
        expression switch
        {
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "load.compound",
                Arguments.Length: >= 2
            } load => IsOffset(load.Arguments[1], ListSizeOffset),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.compound_part",
                Arguments.Length: >= 2
            } part
                when IsZero(part.Arguments[1])
                    && part.Arguments[0] is SemanticExpression.RuntimeIntrinsic inner =>
                IsSizeLoad(inner, lists),
            SemanticExpression.Field { Key.Name: "_size" } => true,
            SemanticExpression.Call { DisplayName: "get_Count" } => true,
            _ => false
        };

    private static bool IsLessThanOneLocal(
        SemanticExpression condition,
        out SemanticExpression.Local local)
    {
        local = default!;
        if (condition is not SemanticExpression.Binary binary
            || binary.Left is not SemanticExpression.Local left)
        {
            return false;
        }

        local = left;
        return binary.Operator is "<" or "lt" or "cmp.lt" && IsOne(binary.Right)
            || binary.Operator is "<=" or "le" or "cmp.le"
                && (IsZero(binary.Right) || IsOne(binary.Right));
    }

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
                    new TypeKey("mscorlib.dll", "System", "Void"),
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
        SemanticMethod method)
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
                        : new TypeKey("mscorlib.dll", "System.Collections.Generic", "List`1");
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
        out SemanticExpression destination,
        out TypeKey listType)
    {
        switch (dest)
        {
            case SemanticExpression.Local local:
                destination = local;
                listType = lists.TryGetValue(local.Id, out var known)
                    ? known
                    : new TypeKey("mscorlib.dll", "System.Collections.Generic", "List`1");
                return true;
            case SemanticExpression.Parameter parameter:
                destination = parameter;
                listType = parameter.Type is TypeConstraint.ManagedReference { Type: { } typed }
                    && IsList(typed)
                    ? typed
                    : new TypeKey("mscorlib.dll", "System.Collections.Generic", "List`1");
                return true;
            case SemanticExpression.Field field
                when field.Type is not TypeConstraint.ManagedValue:
                destination = field;
                listType = FieldListType(field)
                    ?? new TypeKey("mscorlib.dll", "System.Collections.Generic", "List`1");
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
            Rewrite(receiver, lists, fieldLookup, definitions, ref folded),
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
