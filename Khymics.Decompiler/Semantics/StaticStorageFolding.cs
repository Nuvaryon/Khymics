using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 静态存储基址（<c>klass-&gt;static_fields</c>）与字串字面量槽解引用的折叠。
/// 将 <c>load.unknown(typeof(T), static_fields)</c> 在值位置收成 0 号静态字段、在 <c>this</c>/<c>ref</c>
/// 位置按常量偏移收成第 k 号静态字段，同时保护所有被用作读/写/地址运算基址的静态存储指针。
/// </summary>
internal static class StaticStorageFolding
{
    /// <summary>
    /// 字串字面量的 usage 槽经 GOT 取地址时，降级已把"槽地址"直接写成了字串常量；紧跟的
    /// <c>ldr x1, [x8]</c>（读槽内容）就成了 <c>load.unknown(x8)</c>。两条路各取一个字面量
    /// 再在汇合点统一读时，所有定义都是字串常量的局部，读它就是它自己。
    /// </summary>
    internal static SemanticMethod FoldStringSlotDerefs(SemanticMethod method, ref int folded)
    {
        var stringLocals = new Dictionary<int, bool>();
        var hasInlineStringLoad = false;
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    var isString = assign.Value is SemanticExpression.Constant
                    {
                        Value: string,
                        Type: TypeConstraint.ManagedReference { Type: { Name: "String", Namespace: "System" } }
                    };
                    stringLocals[target.Id] = stringLocals.TryGetValue(target.Id, out var known)
                        ? known && isString
                        : isString;
                }

                if (!hasInlineStringLoad)
                {
                    foreach (var expression in SemanticExpressionWalk.All(statement))
                    {
                        if (expression is SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "load.unknown",
                                Arguments: [SemanticExpression.Constant { Value: string, Type: TypeConstraint.ManagedReference { Type: { Name: "String", Namespace: "System" } } }, ..]
                            })
                        {
                            hasInlineStringLoad = true;
                            break;
                        }
                    }
                }
            }
        }

        if (!stringLocals.ContainsValue(true) && !hasInlineStringLoad)
        {
            return method;
        }

        var stringType = new TypeConstraint.ManagedReference(
            new TypeKey("System.Private.CoreLib", "System", "String"),
            EvidenceSet.Empty);
        var count = 0;
        SemanticExpression Rewrite(SemanticExpression expression)
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments: [SemanticExpression.Constant { Value: string, Type: TypeConstraint.ManagedReference { Type: { Name: "String", Namespace: "System" } } } literal, ..] literalArgs
                }
                && literalArgs.Length <= 2
                && (literalArgs.Length == 1 || SemanticConstants.TryInt64(literalArgs[1], out var litOff) && litOff == 0))
            {
                count++;
                return literal;
            }

            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown",
                    Arguments: [SemanticExpression.Local slot, ..] arguments
                }
                || arguments.Length > 2
                || !stringLocals.TryGetValue(slot.Id, out var allStrings)
                || !allStrings
                || (arguments.Length == 2
                    && !(SemanticConstants.TryInt64(arguments[1], out var offset) && offset == 0)))
            {
                return expression;
            }

            count++;
            return slot with { Type = stringType with { Evidence = expression.Evidence } };
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = SemanticExpressionRewrite.Statement(statements[index], Rewrite);
                if (ReferenceEquals(next, statements[index]))
                {
                    continue;
                }

                if (next is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local } assign)
                {
                    next = assign with { Target = target with { Type = stringType with { Evidence = target.Evidence } } };
                }

                statements[index] = next;
                changed = true;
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
    /// <c>load.unknown(typeof(T), static_fields)</c> 当值用：源码是 T 的 0 号
    /// 静态字段（<c>string.Empty</c>、<c>Vector3.zero</c>）。位移来自画像。
    /// 这个指针若还被 <c>load.*(p, N)</c> / <c>load.compound(p, N)</c> 当基址，不能收——N 是 static_fields 内偏移。
    /// </summary>
    internal static SemanticMethod FoldBareStaticStorageValues(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        ref int folded)
    {
        if (lookup is not IStaticFieldLookup statics
            || statics.StaticFieldsDisplacement is not { } staticFields)
        {
            return method;
        }

        var definitions = SemanticDefinitions.Collect(method);
        Dictionary<int, SemanticExpression>? addressDefinitions = null;
        var (bases, blockedOwners) = CollectStaticStorageGuards(method, definitions, staticFields);
        var context = method.Method.DeclaringType;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var added = 0;
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local local
                    }
                    && bases.Contains(local.Id))
                {
                    statements.Add(statement);
                    continue;
                }

                // 值类型方法的 this / 按 ref 交出的实参是 k 号静态字段的地址 `ptr + k`：先于裸值折叠处理。
                var receivers = SemanticExpressionRewrite.Statement(
                    statement,
                    expression =>
                    {
                        if (expression is not SemanticExpression.Call call)
                        {
                            return expression;
                        }

                        var receiver = call.Receiver is { } address
                            ? TryDisplacedStaticStorageValue(address, definitions, lookup, statics, staticFields, context)
                            : null;
                        var arguments = call.Arguments;
                        for (var index = 0; index < arguments.Length; index++)
                        {
                            if (!call.ParameterTypes.IsDefaultOrEmpty
                                && index < call.ParameterTypes.Length
                                && call.ParameterTypes[index] is TypeConstraint.ManagedByRef
                                && TryDisplacedStaticStorageValue(arguments[index], addressDefinitions ??= PointerSingleAssignments(method), lookup, statics, staticFields, context) is { } byRef)
                            {
                                arguments = arguments.SetItem(index, byRef);
                            }
                        }

                        if (receiver is null && arguments == call.Arguments)
                        {
                            return expression;
                        }

                        added++;
                        return call with { Receiver = receiver ?? call.Receiver, Arguments = arguments };
                    });
                var addressOperands = AddressOperands(receivers);
                var next = SemanticExpressionRewrite.Statement(
                    receivers,
                    expression =>
                    {
                        if (addressOperands.Contains(expression))
                        {
                            return expression;
                        }

                        if (TryBareStaticStorageValue(
                            expression,
                            definitions,
                            lookup,
                            statics,
                            staticFields,
                            blockedOwners,
                            context) is not { } field)
                        {
                            return expression;
                        }

                        added++;
                        return field;
                    });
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

        folded += added;
        return rewritten.Count == 0
            ? method
            : SemanticReachability.KeepReachable(method, rewritten);
    }

    private static Dictionary<int, SemanticExpression> PointerSingleAssignments(SemanticMethod method)
    {
        var assigned = method.Blocks
            .SelectMany(block => block.Statements)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => group.Count() == 1)
            .Select(group => (Id: group.Key, group.Single().Value))
            .Where(pair => pair.Value is SemanticExpression.Binary { Operator: "+" or "-" }
                    or SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback })
            .ToDictionary(pair => pair.Id, pair => pair.Value);
        foreach (var (id, value) in SemanticDefinitions.Collect(method))
        {
            assigned.TryAdd(id, value);
        }

        return assigned;
    }

    /// <summary>
    /// 这一句里当地址用的表达式节点，按引用认：读的基址、写的基址，以及地址运算里加上非零位移的那一个。
    /// </summary>
    private static HashSet<SemanticExpression> AddressOperands(SemanticStatement statement)
    {
        var operands = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Arguments: [var address, ..] } load
                && RuntimeStructureQueries.IsLoad(load.Name))
            {
                operands.Add(address);
            }

            var (left, right) = expression switch
            {
                SemanticExpression.Binary { Operator: "+" or "-" } sum => (sum.Left, sum.Right),
                SemanticExpression.RuntimeIntrinsic
                {
                    Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback or "ptr.add",
                    Arguments: [var first, var second]
                } => (first, second),
                _ => ((SemanticExpression?)null, (SemanticExpression?)null)
            };
            if (left is not null && right is not null)
            {
                if (RuntimeStructureQueries.TryConstant(right, out var rightOffset) && rightOffset != 0)
                {
                    operands.Add(left);
                }

                if (RuntimeStructureQueries.TryConstant(left, out var leftOffset) && leftOffset != 0)
                {
                    operands.Add(right);
                }
            }
        }

        if (statement is SemanticStatement.StoreIntrinsic store
            && (store.KnownAddressStart ?? (store.Arguments.Length >= 2 ? 1 : -1)) is var start and >= 0
            && start < store.Arguments.Length)
        {
            operands.Add(store.Arguments[start]);
        }

        return operands;
    }

    private static SemanticExpression? TryBareStaticStorageValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup statics,
        long staticFields,
        HashSet<TypeKey> blockedOwners,
        TypeKey? context,
        long fieldOffset = 0)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic intrinsic
            || intrinsic.Name != "load.unknown"
            || intrinsic.Arguments.Length < 2
            || !RuntimeStructureQueries.TryConstant(intrinsic.Arguments[1], out var offset)
            || offset != staticFields
            || !RuntimeStructureQueries.IsTypeInfoOperand(intrinsic.Arguments[0], definitions)
            || RuntimeStructureQueries.TypeInfoOwner(intrinsic.Arguments[0], definitions) is not { } owner
            || blockedOwners.Contains(owner)
            || InstanceOffsetFields.ResolveStatic(
                statics,
                lookup,
                owner,
                fieldOffset,
                context,
                intrinsic.Evidence) is not { } field)
        {
            return null;
        }

        return field;
    }

    private static SemanticExpression? TryDisplacedStaticStorageValue(
        SemanticExpression address,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IInstanceFieldLookup lookup,
        IStaticFieldLookup statics,
        long staticFields,
        TypeKey? context)
    {
        var (left, right) = SemanticDefinitions.Deref(address, definitions) switch
        {
            SemanticExpression.Binary { Operator: "+" } sum => (sum.Left, sum.Right),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback or "ptr.add",
                Arguments: [var first, var second]
            } => (first, second),
            _ => ((SemanticExpression?)null, (SemanticExpression?)null)
        };
        if (left is null || right is null)
        {
            return null;
        }

        foreach (var (pointer, displacement) in new[] { (left, right), (right, left) })
        {
            if (RuntimeStructureQueries.TryConstant(displacement, out var fieldOffset)
                && fieldOffset > 0
                && TryBareStaticStorageValue(
                    SemanticDefinitions.Deref(pointer, definitions),
                    definitions,
                    lookup,
                    statics,
                    staticFields,
                    [],
                    context,
                    fieldOffset) is { } field)
            {
                return field;
            }
        }

        return null;
    }

    /// <summary>
    /// 单趟扫描收集所有仍被当地址使用的静态存储基址局部，以及带有非零偏移读/写的静态宿主。
    /// </summary>
    private static (HashSet<int> Bases, HashSet<TypeKey> BlockedOwners) CollectStaticStorageGuards(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        long staticFields)
    {
        var bases = new HashSet<int>();
        var blocked = new HashSet<TypeKey>();
        var loadedSingleArgLocals = new HashSet<int>();
        var assignsByTarget = new Dictionary<int, List<SemanticExpression>>();

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local assignedTarget } assign)
            {
                if (!assignsByTarget.TryGetValue(assignedTarget.Id, out var values))
                {
                    assignsByTarget[assignedTarget.Id] = values = [];
                }

                values.Add(assign.Value);
            }
            else if (statement is SemanticStatement.StoreIntrinsic store
                && UnknownStoreFolding.TryParseStore(store, out _, out _, out var destination, out _)
                && RuntimeStructureQueries.IsStaticFieldsPointer(
                    SemanticDefinitions.Deref(destination, definitions),
                    staticFields,
                    definitions))
            {
                if (destination is SemanticExpression.Local storeLocal)
                {
                    bases.Add(storeLocal.Id);
                }

                var pointer = SemanticDefinitions.Deref(destination, definitions);
                if (RuntimeStructureQueries.TypeInfoOwner(
                        pointer is SemanticExpression.RuntimeIntrinsic { Arguments: [var klass, ..] }
                            ? klass
                            : pointer,
                        definitions) is { } owner)
                {
                    blocked.Add(owner);
                }
            }

            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.RuntimeIntrinsic load && RuntimeStructureQueries.IsLoad(load.Name))
                {
                    if (load.Arguments.Length == 1 && load.Arguments[0] is SemanticExpression.Local bareLocal)
                    {
                        loadedSingleArgLocals.Add(bareLocal.Id);
                    }

                    if (load.Arguments.Length >= 1
                        && SemanticDefinitions.Deref(load.Arguments[0], definitions) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" } chosen)
                    {
                        foreach (var local in SemanticExpressionWalk.All(chosen).OfType<SemanticExpression.Local>())
                        {
                            if (RuntimeStructureQueries.IsStaticFieldsPointer(SemanticDefinitions.Deref(local, definitions), staticFields, definitions))
                            {
                                bases.Add(local.Id);
                            }
                        }
                    }

                    if (load.Arguments.Length >= 2
                        && RuntimeStructureQueries.TryConstant(load.Arguments[1], out var displacement)
                        && displacement != 0)
                    {
                        var pointer = SemanticDefinitions.Deref(load.Arguments[0], definitions);
                        if (RuntimeStructureQueries.IsStaticFieldsPointer(pointer, staticFields, definitions))
                        {
                            if (load.Arguments[0] is SemanticExpression.Local loadLocal)
                            {
                                bases.Add(loadLocal.Id);
                            }

                            if (RuntimeStructureQueries.TypeInfoOwner(
                                    pointer is SemanticExpression.RuntimeIntrinsic { Arguments: [var klass, ..] }
                                        ? klass
                                        : pointer,
                                    definitions) is { } owner)
                            {
                                blocked.Add(owner);
                            }
                        }
                    }
                }

                var (left, right) = expression switch
                {
                    SemanticExpression.Binary { Operator: "+" or "-" } sum => (sum.Left, sum.Right),
                    SemanticExpression.RuntimeIntrinsic
                    {
                        Name: WritebackFolding.StoreWriteback or WritebackFolding.AddressWriteback or "ptr.add",
                        Arguments: [var first, var second]
                    } => (first, second),
                    _ => ((SemanticExpression?)null, (SemanticExpression?)null)
                };
                if (left is not null && right is not null)
                {
                    if (RuntimeStructureQueries.TryConstant(right, out var rightOffset)
                        && rightOffset != 0
                        && left is SemanticExpression.Local leftLocal
                        && RuntimeStructureQueries.IsStaticFieldsPointer(SemanticDefinitions.Deref(left, definitions), staticFields, definitions))
                    {
                        bases.Add(leftLocal.Id);
                    }

                    if (RuntimeStructureQueries.TryConstant(left, out var leftOffset)
                        && leftOffset != 0
                        && right is SemanticExpression.Local rightLocal
                        && RuntimeStructureQueries.IsStaticFieldsPointer(SemanticDefinitions.Deref(right, definitions), staticFields, definitions))
                    {
                        bases.Add(rightLocal.Id);
                    }
                }
            }
        }

        // φ 的一路是静态存储基址、汇合后读：这一路赋的是地址。
        foreach (var id in loadedSingleArgLocals)
        {
            if (assignsByTarget.TryGetValue(id, out var values)
                && values.Count > 1
                && values.Any(value => RuntimeStructureQueries.IsStaticFieldsPointer(value, staticFields, definitions))
                && !values.Any(value => value is SemanticExpression.Constant))
            {
                bases.Add(id);
            }
        }

        return (bases, blocked);
    }
}
