using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record InlinedSetterFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把被 il2cpp 内联掉的单实参 setter 折回方法调用。
///
/// 源码写 <c>SetWasSleeping(true)</c> / <c>scale = v</c>，二进制里只剩
/// <c>instance._wasSleeping = true</c>。与 <see cref="InlinedGetterFolding"/> 对称：
/// 按类型事实配对，对不上就不动，不能对着单个脚本写死字段名。
/// </summary>
public static class InlinedSetterFolding
{
    public static InlinedSetterFoldingResult Apply(
        SemanticMethod method,
        IInlinedGetterLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new InlinedSetterFoldingResult(method, 0);
        }

        var voidType = new TypeKey(
            SemanticLayoutHelper.CoreLibAssembly(method, lookup as IInstanceFieldLookup),
            "System",
            "Void");

        var definitions = SemanticDefinitions.Collect(method);
        var uses = new Dictionary<int, int>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            SemanticSubstitution.CountUses(statement, uses);
        }

        SemanticValueStability? stability = null;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(
                    statements[index],
                    method,
                    block.Id,
                    index,
                    method.Method,
                    lookup,
                    definitions,
                    uses,
                    voidType,
                    ref stability,
                    ref folded);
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

        return folded == 0
            ? new InlinedSetterFoldingResult(method, 0)
            : new InlinedSetterFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        SemanticMethod? method,
        int blockId,
        int statementIndex,
        MethodKey current,
        IInlinedGetterLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, int> uses,
        TypeKey voidType,
        ref SemanticValueStability? stability,
        ref int folded)
    {
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field
                {
                    Key: { } key,
                    Type: var fieldType
                } field
            } assign
            && (field.IsStatic ? field.Receiver is null : field.Receiver is not null)
            && !IsPartialAggregateStore(assign.Value, fieldType, lookup, current.DeclaringType)
            && Setter(field, current, lookup, out var paired) is var setter
            && (setter is not null || paired))
        {
            if (setter is null)
            {
                // 名字/签名配上了某个 setter（如 Ray.set_direction）但本体不是平凡原样写时，先尝试非平凡纯变换模板合一。
                if (TryFoldTransformingSetter(
                        assign,
                        field,
                        method,
                        blockId,
                        statementIndex,
                        current,
                        lookup,
                        definitions,
                        uses,
                        voidType,
                        ref stability,
                        ref folded) is { } transformed)
                {
                    return transformed;
                }

                // 留成字段写时，setter 那一路给 bool 字段补的 true/false 也得补上，
                // 否则发射出 `_flag = 1`（lambda 体里没有赋值转换）。
                if (IsBoolean(field.Type)
                    && assign.Value is SemanticExpression.Constant { Value: not bool }
                    && AsBooleanLiteral(assign.Value) is { } literal)
                {
                    folded++;
                    return assign with
                    {
                        Target = Rewrite(assign.Target, current, lookup, voidType, ref folded),
                        Value = literal
                    };
                }

                return assign with
                {
                    Target = Rewrite(assign.Target, current, lookup, voidType, ref folded),
                    Value = Rewrite(assign.Value, current, lookup, voidType, ref folded)
                };
            }

            folded++;
            var value = Rewrite(assign.Value, current, lookup, voidType, ref folded);
            if (IsBoolean(field.Type) && AsBooleanLiteral(value) is { } truth)
            {
                value = truth;
            }

            var declaringInstance = key.DeclaringType.IsConstructed
                && TypeKey.SameDefinition(key.DeclaringType, setter.Value.DeclaringType)
                    ? key.DeclaringType
                    : (TypeKey?)null;
            var instantiatedSetter = declaringInstance is { } inst && !setter.Value.DeclaringType.IsConstructed
                ? setter.Value with { DeclaringType = inst }
                : setter.Value;
            return new SemanticStatement.Expression(
                new SemanticExpression.Call(
                    instantiatedSetter,
                    instantiatedSetter.Name,
                    field.Receiver is { } receiver ? Rewrite(receiver, current, lookup, voidType, ref folded) : null,
                    [value],
                    CallDispatch.Direct,
                    new TypeConstraint.ManagedValue(voidType, assign.Evidence),
                    assign.Evidence,
                    [field.Type])
                {
                    UsageInstance = declaringInstance is not null ? instantiatedSetter : null,
                    InlinedAccessor = InlinedAccessorKind.Setter,
                    InlinedField = key
                },
                assign.Evidence);
        }

        // 未按名字配出 setter 的不可访问字段同样尝试本体核验的纯变换 setter 模板。
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field transField
            } transAssign
            && (transField.IsStatic ? transField.Receiver is null : transField.Receiver is not null)
            && !IsPartialAggregateStore(transAssign.Value, transField.Type, lookup, current.DeclaringType)
            && TryFoldTransformingSetter(
                transAssign,
                transField,
                method,
                blockId,
                statementIndex,
                current,
                lookup,
                definitions,
                uses,
                voidType,
                ref stability,
                ref folded) is { } foldedTransforming)
        {
            return foldedTransforming;
        }

        // 单字段结构体唯一的字段被写就是整颗被写：静态工厂（`implicit operator LayerMask(int)`，机器码里是恒等）收成 `x = M(v)`。
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: SemanticExpression.Local or SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Parameter
                } wrapped
            } wrapping
            && !IsPartialAggregateStore(wrapping.Value, wrapped.Type, lookup, current.DeclaringType)
            && InlinedAccessorGate.FindParameterAccessor(wrapped.Key, wrapped.Receiver, current, lookup, factory: true) is { } factory)
        {
            folded++;
            return wrapping with
            {
                Target = Rewrite(wrapped.Receiver!, current, lookup, voidType, ref folded),
                Value = new SemanticExpression.Call(
                    factory,
                    factory.Name,
                    null,
                    [Rewrite(wrapping.Value, current, lookup, voidType, ref folded)],
                    CallDispatch.Direct,
                    wrapped.Receiver!.Type,
                    wrapping.Evidence,
                    [wrapped.Type])
            };
        }

        // 配不上 setter 的 bool 字段照样：整数常量写进去就是 true / false。lambda 体里没有赋值转换，闭包体里
        // `this.touched = 1` 折进宿主后成了 `touched = 1`（GameManager.Start 的 `SubToInteract(d => touched = 1)`），
        // 捕获变量也因此被当成只赋过整数的 int。
        if (statement is SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { Type: var stored },
                Value: SemanticExpression.Constant constant
            } boolStore
            && IsBoolean(stored)
            && AsBooleanLiteral(constant) is { } boolean)
        {
            folded++;
            return boolStore with { Target = Rewrite(boolStore.Target, current, lookup, voidType, ref folded), Value = boolean };
        }

        return statement switch
        {
            SemanticStatement.Assign assignStatement => assignStatement with
            {
                Target = Rewrite(assignStatement.Target, current, lookup, voidType, ref folded),
                Value = Rewrite(assignStatement.Value, current, lookup, voidType, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, current, lookup, voidType, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = Rewrite(value, current, lookup, voidType, ref folded) },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, current, lookup, voidType, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, current, lookup, voidType, ref folded)
            },
            SemanticStatement.IndirectBranch indirect => indirect with
            {
                Target = Rewrite(indirect.Target, current, lookup, voidType, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, current, lookup, voidType, ref folded)
            },
            _ => statement
        };
    }

    private static SemanticStatement? TryFoldTransformingSetter(
        SemanticStatement.Assign assign,
        SemanticExpression.Field field,
        SemanticMethod? method,
        int blockId,
        int statementIndex,
        MethodKey current,
        IInlinedGetterLookup lookup,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, int> uses,
        TypeKey voidType,
        ref SemanticValueStability? stability,
        ref int folded)
    {
        int? resolvedLocalId = null;
        var rhsForMatch = assign.Value;
        if (assign.Value is SemanticExpression.Local { Id: var rhsLocalId }
            && definitions.TryGetValue(rhsLocalId, out var rhsDef))
        {
            resolvedLocalId = rhsLocalId;
            rhsForMatch = rhsDef;
        }

        foreach (var candidate in InlinedAccessorGate.FindTransformingSetters(field.Key, field.Receiver, current, lookup, field.IsStatic))
        {
            if (InlinedAccessorBodies.TryUnifyParameterTemplate(candidate.ValueTemplate, rhsForMatch, out var matchedArg))
            {
                // 经局部定义展开 rhs 时，必须验证：
                // 1) 若局部有多处使用，不得重复执行有副作用的表达式；
                // 2) 从定义点到本赋值点之间，matchedArg 读到的变量与内存状态没有被修改！
                if (resolvedLocalId is { } sourceId)
                {
                    if (method is null)
                    {
                        continue;
                    }

                    if (uses.GetValueOrDefault(sourceId) > 1 && SemanticSubstitution.Writes(matchedArg))
                    {
                        continue;
                    }

                    stability ??= new SemanticValueStability(method);
                    if (!stability.IsUnchangedSinceAssigned(sourceId, matchedArg, blockId, statementIndex))
                    {
                        continue;
                    }
                }

                folded++;
                var rewrittenArg = Rewrite(matchedArg, current, lookup, voidType, ref folded);
                if (IsBoolean(candidate.ParameterType) && AsBooleanLiteral(rewrittenArg) is { } truthArg)
                {
                    rewrittenArg = truthArg;
                }

                var declaringInstance = field.Key.DeclaringType.IsConstructed
                    && TypeKey.SameDefinition(field.Key.DeclaringType, candidate.Method.DeclaringType)
                        ? field.Key.DeclaringType
                        : (TypeKey?)null;
                var instantiatedMethod = declaringInstance is { } inst && !candidate.Method.DeclaringType.IsConstructed
                    ? candidate.Method with { DeclaringType = inst }
                    : candidate.Method;
                return new SemanticStatement.Expression(
                    new SemanticExpression.Call(
                        instantiatedMethod,
                        instantiatedMethod.Name,
                        field.Receiver is { } rec ? Rewrite(rec, current, lookup, voidType, ref folded) : null,
                        [rewrittenArg],
                        CallDispatch.Direct,
                        new TypeConstraint.ManagedValue(voidType, assign.Evidence),
                        assign.Evidence,
                        [candidate.ParameterType])
                    {
                        UsageInstance = declaringInstance is not null ? instantiatedMethod : null,
                        InlinedAccessor = InlinedAccessorKind.Setter,
                        InlinedField = field.Key
                    },
                    assign.Evidence);
            }
        }

        return null;
    }

    /// <summary>
    /// 与 <see cref="InlinedGetterFolding"/> 同一套：先按名字 / 唯一同型配对（实例字段），配不上、
    /// 或配上的不是单次写，而字段在这里又写不出来，就按本体找。<paramref name="paired"/>：
    /// 有配对、只是闸门没放行（照旧留成字段写）。
    /// </summary>
    private static MethodKey? Setter(
        SemanticExpression.Field field,
        MethodKey current,
        IInlinedGetterLookup lookup,
        out bool paired)
    {
        paired = false;
        if (!field.IsStatic
            && lookup.FindSetter(field.Key.DeclaringType, field.Key.Name) is { } candidate
            && !InlinedAccessorGate.CallsItself(candidate, current, field.Receiver))
        {
            paired = true;
            if (InlinedAccessorGate.ShouldResugar(field.Key, field.Receiver, candidate, current, lookup, setter: true, curated: false))
            {
                return candidate;
            }
        }

        return InlinedAccessorGate.FindVerified(field.Key, field.Receiver, current, lookup, field.IsStatic, setter: true);
    }

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        MethodKey current,
        IInlinedGetterLookup lookup,
        TypeKey voidType,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], current, lookup, voidType, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        MethodKey current,
        IInlinedGetterLookup lookup,
        TypeKey voidType,
        ref int folded) =>
        expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Rewrite(nested, current, lookup, voidType, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, current, lookup, voidType, ref folded),
                StructureReturn = call.StructureReturn is { } sret ? Rewrite(sret, current, lookup, voidType, ref folded) : null,
                HiddenMethodInfo = call.HiddenMethodInfo is { } hidden ? Rewrite(hidden, current, lookup, voidType, ref folded) : null
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? Rewrite(nested, current, lookup, voidType, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, current, lookup, voidType, ref folded),
                Right = Rewrite(binary.Right, current, lookup, voidType, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, current, lookup, voidType, ref folded) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Rewrite(created.Arguments, current, lookup, voidType, ref folded) },
            SemanticExpression.NewArray array => array with
            {
                Length = Rewrite(array.Length, current, lookup, voidType, ref folded),
                ExtraLengths = Rewrite(array.ExtraLengths, current, lookup, voidType, ref folded),
                Elements = Rewrite(array.Elements, current, lookup, voidType, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, current, lookup, voidType, ref folded) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, current, lookup, voidType, ref folded),
                Index = Rewrite(element.Index, current, lookup, voidType, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, current, lookup, voidType, ref folded) : null,
                ExtraIndices = Rewrite(element.ExtraIndices, current, lookup, voidType, ref folded)
            },
            SemanticExpression.Await awaited =>
                awaited with { Expression = Rewrite(awaited.Expression, current, lookup, voidType, ref folded) },
            SemanticExpression.StackAlloc stackAlloc =>
                stackAlloc with { Count = Rewrite(stackAlloc.Count, current, lookup, voidType, ref folded) },
            SemanticExpression.Dereference deref =>
                deref with { Pointer = Rewrite(deref.Pointer, current, lookup, voidType, ref folded) },
            SemanticExpression.AddressOf addrOf =>
                addrOf with { Target = Rewrite(addrOf.Target, current, lookup, voidType, ref folded) },
            SemanticExpression.Lambda lambda => RewriteLambdaNode(lambda, current, lookup, voidType, ref folded),
            _ => expression
        };

    private static SemanticExpression.Lambda RewriteLambdaNode(
        SemanticExpression.Lambda lambda,
        MethodKey current,
        IInlinedGetterLookup lookup,
        TypeKey voidType,
        ref int folded)
    {
        var body = RewriteLambda(lambda.Body, current, lookup, voidType, ref folded);
        SemanticMethod? graph = null;
        if (lambda.Graph is { } g)
        {
            var rebuilt = new SemanticMethod(g.Method, g.IsStatic, g.ReturnType, g.Parameters)
            {
                EntryBlockId = g.EntryBlockId
            };
            SemanticValueStability? noStability = null;
            foreach (var b in g.Blocks)
            {
                var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(b.Statements.Length);
                for (var i = 0; i < b.Statements.Length; i++)
                {
                    stmts.Add(Rewrite(
                        b.Statements[i],
                        g,
                        b.Id,
                        i,
                        current,
                        lookup,
                        ImmutableDictionary<int, SemanticExpression>.Empty,
                        ImmutableDictionary<int, int>.Empty,
                        voidType,
                        ref noStability,
                        ref folded));
                }

                rebuilt.AddBlock(new SemanticBlock(b.Id, stmts.ToImmutable(), b.ExceptionSuccessors));
            }

            foreach (var diag in g.Diagnostics.Items)
            {
                rebuilt.Diagnostics.Add(diag);
            }

            graph = rebuilt;
        }

        Structuring.StructuredStatement.Block? structured = null;
        if (lambda.StructuredBody is { } st)
        {
            var counter = new[] { folded };
            SemanticValueStability? noStability = null;
            structured = Structuring.StructuredExpressionMap.Map(
                st,
                expr =>
                {
                    var localFolded = counter[0];
                    var mapped = Rewrite(expr, current, lookup, voidType, ref localFolded);
                    counter[0] = localFolded;
                    return mapped;
                },
                stmt =>
                {
                    var localFolded = counter[0];
                    var mapped = Rewrite(
                        stmt,
                        null,
                        -1,
                        -1,
                        current,
                        lookup,
                        ImmutableDictionary<int, SemanticExpression>.Empty,
                        ImmutableDictionary<int, int>.Empty,
                        voidType,
                        ref noStability,
                        ref localFolded);
                    counter[0] = localFolded;
                    return mapped;
                });
            folded = counter[0];
        }

        return lambda with { Body = body, Graph = graph, StructuredBody = structured };
    }

    /// <summary>
    /// 8 字节（或更短的一个字）写进一颗至少 16 字节的结构体，只覆盖开头，
    /// 不是 <c>settings = value</c> 那种整颗赋值。体积对得上、或值的大小还不知道，才收成 setter。
    /// </summary>
    private static bool IsPartialAggregateStore(
        SemanticExpression value,
        TypeConstraint fieldType,
        IInlinedGetterLookup lookup,
        TypeKey context)
    {
        if (KnownPrefixBytes(value) is not int valueBytes
            || valueBytes is < 4 or > 8
            || FieldStorageBytes(fieldType, lookup, context) is not int fieldBytes)
        {
            return false;
        }

        return fieldBytes >= 16 && valueBytes < fieldBytes;
    }

    private static int? FieldStorageBytes(
        TypeConstraint type,
        IInlinedGetterLookup lookup,
        TypeKey context) =>
        type switch
        {
            TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } integer => integer.Width / 8,
            TypeConstraint.Float { Width: 32 or 64 or 128 } floating => floating.Width / 8,
            TypeConstraint.ManagedValue { Type: { } key } =>
                (lookup as IInstanceFieldLookup)?.UnboxedInstanceSize(key, context),
            _ => null
        };

    /// <summary>标量、两格 <c>insert</c>、<c>new Vector2</c> 这种能数清的前缀。整颗结构体局部返回 null。</summary>
    private static int? KnownPrefixBytes(SemanticExpression value)
    {
        switch (value)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "insert.compound_part" } inserted:
                return InsertPrefixBytes(inserted);
            case SemanticExpression.Constant constant:
                return WordBytes(constant.Type);
            case SemanticExpression.Local local:
                return WordBytes(local.Type);
            case SemanticExpression.NewObject { Arguments: { Length: > 0 and <= 2 } args }:
                var sum = 0;
                foreach (var argument in args)
                {
                    if (WordBytes(argument.Type) is not int bytes)
                    {
                        return null;
                    }

                    sum += bytes;
                }

                return sum is >= 4 and <= 8 ? sum : null;
            default:
                return null;
        }
    }

    private static int? InsertPrefixBytes(SemanticExpression.RuntimeIntrinsic inserted)
    {
        if (inserted.Arguments.Length < 3
            || !SemanticConstants.TryInt64(inserted.Arguments[1], out var index)
            || index is < 0 or > 4
            || WordBytes(inserted.Arguments[2].Type) is not int lane
            || lane < 4)
        {
            return null;
        }

        var covered = (int)(index + 1) * lane;
        var baseBytes = KnownPrefixBytes(inserted.Arguments[0]) ?? 0;
        var bytes = (int)Math.Max(covered, baseBytes);
        return bytes is >= 4 and <= 16 ? bytes : null;
    }

    private static int? WordBytes(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: 32 or 64 } integer => integer.Width / 8,
            TypeConstraint.Float { Width: 32 or 64 } floating => floating.Width / 8,
            _ => null
        };

    private static bool IsBoolean(TypeConstraint type) =>
        type is TypeConstraint.Integer { Width: 1 }
        || type is TypeConstraint.ManagedValue { Type.Name: "Boolean" };

    private static SemanticExpression.Constant? AsBooleanLiteral(SemanticExpression value) =>
        value is SemanticExpression.Constant constant
        && constant.Value is { } raw
        && Truth(raw) is { } truth
            ? constant with
            {
                Value = truth,
                Type = new TypeConstraint.Integer(1, Signedness.Unsigned, value.Evidence)
            }
            : null;

    private static bool? Truth(object value) => value switch
    {
        bool truth => truth,
        ulong number => number != 0,
        byte or sbyte or short or ushort or int or uint or long =>
            Convert.ToInt64(value) != 0,
        _ => null
    };

    private static ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        MethodKey current,
        IInlinedGetterLookup lookup,
        TypeKey voidType,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        SemanticValueStability? noStability = null;
        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                method: null,
                blockId: -1,
                statementIndex: -1,
                current,
                lookup,
                ImmutableDictionary<int, SemanticExpression>.Empty,
                ImmutableDictionary<int, int>.Empty,
                voidType,
                ref noStability,
                ref folded);
        }

        return builder.ToImmutable();
    }
}
