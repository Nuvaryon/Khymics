using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 同一个局部先后装过两种值类型时，使用点跟着到达定义走。
///
/// 编译器复用寄存器 / sret 缓冲：先 <c>get_bounds()</c> 得到 <c>Bounds</c>，
/// 后面又把 <c>MeshExportEntry</c> 写进同一个号。合并后的类型让
/// <c>Bounds</c> 的分量被收成 <c>MeshExportEntry.Name</c>，浮点运算就变成
/// <c>ToPointer</c>。这里只认「到达的是一次已知返回类型的调用，且和局部上的值类型不同」。
/// 两条定义都到达时 <see cref="SemanticDefinitions.Reaching"/> 给出不了唯一值，就不改。
/// </summary>
public static class ReachingCallReturnTyping
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is not IMethodReturnTypeLookup returns)
        {
            return method;
        }

        method = RetypeSharedForms(method, returns);
        var origins = CallOrigins(method, returns);
        if (origins.Count == 0)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var offsets = new Dictionary<(string Owner, string Name), long?>();
        var nextId = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(-1)
            .Max() + 1;
        var fresh = new Dictionary<SemanticExpression.Call, SemanticExpression.Local>();
        var changed = false;
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            for (var index = 0; index < statements.Count; index++)
            {
                var statement = statements[index];
                SemanticExpression Rewrite(SemanticExpression expression)
                {
                    if (expression is not SemanticExpression.Field field
                        || field.Receiver is not SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } owner } }
                        || AccessPathFacts.SameType(field.Key.DeclaringType, owner))
                    {
                        return expression;
                    }

                    var offset = FieldOffset(lookup, field.Key, context, offsets);
                    if (offset is not { } bytes
                        || lookup.FindInstanceField(owner, bytes, context) is not { } binding
                        || binding.Key.Name == field.Key.Name
                            && AccessPathFacts.SameType(binding.Key.DeclaringType, field.Key.DeclaringType))
                    {
                        return expression;
                    }

                    changed = true;
                    return field with { Key = binding.Key, Type = binding.Type };
                }

                SemanticExpression.Local? Fresh(SemanticExpression? origin)
                {
                    if (origin is not SemanticExpression.Call call || !origins.TryGetValue(call, out var type))
                    {
                        return null;
                    }

                    if (!fresh.TryGetValue(call, out var local))
                    {
                        local = new SemanticExpression.Local(nextId++, null, type, call.Evidence);
                        fresh[call] = local;
                    }

                    changed = true;
                    return local;
                }

                if (statement is SemanticStatement.Assign assign)
                {
                    var origin = Origin(assign.Value, method, block, index);
                    var value = SemanticExpressionMap.Map(assign.Value, expression =>
                        expression is SemanticExpression.Local local
                            ? Fresh(Origin(local, method, block, index)) ?? expression
                            : Rewrite(expression));
                    // 左值是这次赋值的定义，不能按它前面的到达定义改掉。
                    // 调用的返回值落进一个新局部 F，原局部保留一份拷贝：只有能唯一解析到达定义的使用才被
                    // 改写去读 F，其余使用（循环里、多条到达定义的汇合处）仍读原局部。直接把定义的目标换成
                    // F 的话，没被改写的使用就读到一个再没人赋值的局部——返回值整个丢失。
                    // 所有使用都改写了的话，这条拷贝没人读，死局部消除会把它删掉。
                    if (assign.Value is SemanticExpression.Call
                        && assign.Target is SemanticExpression.Local
                        && Fresh(origin) is { } replaced)
                    {
                        statements[index] = assign with { Target = replaced, Value = value };
                        statements.Insert(index + 1, new SemanticStatement.Assign(assign.Target, replaced, assign.Evidence));
                        index++;
                        continue;
                    }

                    statements[index] = assign with { Value = value };
                    continue;
                }

                statements[index] = SemanticExpressionMap.Map(statement, expression =>
                    expression is SemanticExpression.Local local
                        ? Fresh(Origin(local, method, block, index)) ?? expression
                        : Rewrite(expression));
            }

            blocks[block.Id] = block with { Statements = statements.ToImmutable() };
        }

        if (!changed)
        {
            return method;
        }

        var rewritten = method.Blocks.ToDictionary(block => block.Id, block => blocks[block.Id]);
        return SemanticReachability.KeepReachable(method, rewritten);
    }

    /// <summary>
    /// 只由一次调用定义的局部还是共享形（<c>KeyValuePair&lt;object, object&gt;</c>），调用已经证出实例：局部跟着换成实例，
    /// 以它为接收者的 <c>get_Value()</c>、<c>GetEnumerator()</c> 才看得见实参。
    /// </summary>
    private static SemanticMethod RetypeSharedForms(SemanticMethod method, IMethodReturnTypeLookup returns)
    {
        var definitions = new Dictionary<int, int>();
        var candidates = new Dictionary<int, TypeConstraint>();
        var partiallyWritten = new HashSet<int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            // 还有别的写（字段写、帧写）：这一格被栈着色借给了别的值（sret 槽拷走之后存异常对象），不能整颗换型，下面按到达定义拆。
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Field { Receiver: SemanticExpression.Local holder } }:
                    partiallyWritten.Add(holder.Id);
                    break;
                case SemanticStatement.StoreIntrinsic store when AsyncAwaitPlan.StoreDestination(store) is { } destination:
                    partiallyWritten.Add(destination);
                    break;
            }

            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                continue;
            }

            definitions[target.Id] = definitions.GetValueOrDefault(target.Id) + 1;
            if (target.Type is TypeConstraint.ManagedValue { Type: { } localType }
                && value is SemanticExpression.Call { Method: { } key } call
                && returns.MethodReturnType(key) is TypeConstraint.ManagedValue { Type: { } returned }
                && TypeKey.SameDefinition(returned, localType)
                && !AccessPathFacts.SameType(returned, localType)
                && !SharedGenericUseFolding.IsErasedResult(new TypeConstraint.ManagedValue(returned, call.Evidence)))
            {
                candidates[target.Id] = new TypeConstraint.ManagedValue(returned, call.Evidence);
            }
        }

        var chosen = candidates.Where(pair => definitions[pair.Key] == 1 && !partiallyWritten.Contains(pair.Key)).ToDictionary(pair => pair.Key, pair => pair.Value);
        return chosen.Count == 0
            ? method
            : SemanticExpressionMap.Map(method, expression =>
                expression is SemanticExpression.Local local && chosen.TryGetValue(local.Id, out var type)
                    ? local with { Type = type }
                    : expression);
    }

    private static Dictionary<SemanticExpression.Call, TypeConstraint> CallOrigins(
        SemanticMethod method,
        IMethodReturnTypeLookup returns)
    {
        var origins = new Dictionary<SemanticExpression.Call, TypeConstraint>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local { Type: TypeConstraint.ManagedValue { Type: { } localType } },
                    Value: SemanticExpression.Call { Method: { } methodKey } call
                })
            {
                continue;
            }

            if (returns.MethodReturnType(methodKey) is not TypeConstraint.ManagedValue { Type: { } returned }
                || AccessPathFacts.SameType(returned, localType))
            {
                continue;
            }

            origins[call] = new TypeConstraint.ManagedValue(returned, call.Evidence);
        }

        return origins;
    }

    private static SemanticExpression Origin(
        SemanticExpression expression,
        SemanticMethod method,
        SemanticBlock block,
        int statementIndex)
    {
        return expression is SemanticExpression.Local
            ? SemanticDefinitions.Reaching(expression, method, block, statementIndex)
            : expression;
    }

    private static long? FieldOffset(
        IInstanceFieldLookup lookup,
        FieldKey key,
        TypeKey? context,
        Dictionary<(string Owner, string Name), long?> cache)
    {
        var id = (key.DeclaringType.FullName, key.Name);
        if (cache.TryGetValue(id, out var cached))
        {
            return cached;
        }

        long? found = null;
        for (long offset = 0; offset <= 512; offset++)
        {
            if (lookup.FindInstanceField(key.DeclaringType, offset, context) is not { } binding
                || binding.Key.Name != key.Name)
            {
                continue;
            }

            if (found is not null)
            {
                found = null;
                break;
            }

            found = offset;
        }

        cache[id] = found;
        return found;
    }
}
