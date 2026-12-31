using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record InlinedGetterFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把被 il2cpp 内联掉的无参 getter 折回方法调用。
///
/// 源码写 <c>PlayerManager.Instance.GetPlayerObject().GetGrabHandler()</c>，
/// 二进制里只剩 <c>Instance._spawnedPlayerObject._grabHandler</c>。全量对照里
/// 这类 <c>GetXxx</c> 是缺失调用的最大头，必须按类型事实配对，不能对着单个脚本写死字段名。
/// </summary>
public static class InlinedGetterFolding
{
    public static InlinedGetterFoldingResult Apply(
        SemanticMethod method,
        IInlinedGetterLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);

        // 作为未切片宽写（`store.compound` / `store.unknown`）数据载荷的局部，或作为未折叠原始访存（`load.unknown` / `load.compound` /
        // `store.unknown` / `store.compound`）地址基址的局部：把它的定义字段读折成 getter 调用会丢失具体字段类型（例如把具体类字段
        // `JProperty._content: JPropertyList` 折成返回接口 `IList<JToken>` 的 `get_ChildrenTokens()`），阻断后续字段/切片折叠。
        var rawMemoryLocals = CollectRawMemoryLocals(method);
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], method.Method, method.ReturnType, lookup, rawMemoryLocals, ref folded);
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
            ? new InlinedGetterFoldingResult(method, 0)
            : new InlinedGetterFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static int RawStorePayloadCount(SemanticStatement.StoreIntrinsic store) =>
        store.ValueCount > 0
            ? Math.Min(store.ValueCount, store.Arguments.Length)
            : store.Name == "store.compound" && store.Arguments.Length >= 4
                ? 2
                : Math.Min(1, store.Arguments.Length);

    private static HashSet<int> CollectRawMemoryLocals(IEnumerable<SemanticStatement> statements)
    {
        var locals = new HashSet<int>();
        foreach (var statement in statements)
        {
            if (statement is SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" } store)
            {
                var count = RawStorePayloadCount(store);
                for (var index = 0; index < count; index++)
                {
                    if (store.Arguments[index] is SemanticExpression.Local { Id: var id })
                    {
                        locals.Add(id);
                    }
                }

                if (count < store.Arguments.Length && store.Arguments[count] is SemanticExpression.Local { Id: var baseId })
                {
                    locals.Add(baseId);
                }
            }

            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments.Length: >= 1 } load
                    && load.Arguments[0] is SemanticExpression.Local { Id: var loadBaseId })
                {
                    locals.Add(loadBaseId);
                }
            }
        }

        return locals;
    }

    private static HashSet<int> CollectRawMemoryLocals(SemanticMethod method) =>
        CollectRawMemoryLocals(method.Blocks.SelectMany(block => block.Statements));

    /// <param name="returnType">语句所在方法（或 lambda）的返回类型；说不清时为空。</param>
    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        MethodKey current,
        TypeConstraint? returnType,
        IInlinedGetterLookup? lookup,
        HashSet<int> rawStorePayloads,
        ref int folded)
    {
        return statement switch
        {
            SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var targetId } } assign
                when rawStorePayloads.Contains(targetId) => assign,
            SemanticStatement.Assign assign => assign with
            {
                Value = Wrapped(assign.Target.Type, Rewrite(assign.Value, current, lookup, ref folded), current, lookup, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, current, lookup, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = returnType is null
                        ? Rewrite(value, current, lookup, ref folded)
                        : Wrapped(returnType, Rewrite(value, current, lookup, ref folded), current, lookup, ref folded)
                },
            SemanticStatement.Throw thrown =>
                thrown with { Value = Rewrite(thrown.Value, current, lookup, ref folded) },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, current, lookup, ref folded)
            },
            SemanticStatement.IndirectBranch indirect => indirect with
            {
                Target = Rewrite(indirect.Target, current, lookup, ref folded)
            },
            SemanticStatement.StoreIntrinsic { Name: "store.compound" or "store.unknown" } rawStore =>
                RewriteRawStore(rawStore, current, lookup, ref folded),
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, current, lookup, ref folded)
            },
            _ => statement
        };
    }

    private static SemanticStatement.StoreIntrinsic RewriteRawStore(
        SemanticStatement.StoreIntrinsic store,
        MethodKey current,
        IInlinedGetterLookup? lookup,
        ref int folded)
    {
        var payloadCount = RawStorePayloadCount(store);
        if (payloadCount >= store.Arguments.Length)
        {
            return store;
        }

        var builder = store.Arguments.ToBuilder();
        var changed = false;
        for (var index = payloadCount; index < builder.Count; index++)
        {
            var next = Rewrite(builder[index], current, lookup, ref folded);
            if (!ReferenceEquals(next, builder[index]))
            {
                builder[index] = next;
                changed = true;
            }
        }

        return changed ? store with { Arguments = builder.ToImmutable() } : store;
    }

    /// <summary>
    /// 期望一颗只有一个引用字段的值类型、给的却是一个引用：那是内联掉的包装取值器
    /// （<c>prts_velocity[i] = prts[i].velocityOverLifetime</c>：<c>=&gt; new VelocityOverLifetimeModule(this)</c> 编出来一条指令都不剩），
    /// 由 <see cref="IInlinedGetterLookup.FindWrappingGetter"/> 在引用的类型上找唯一的那个取值器。找不到照原样留着。
    /// </summary>
    private static SemanticExpression Wrapped(
        TypeConstraint expected,
        SemanticExpression value,
        MethodKey current,
        IInlinedGetterLookup? lookup,
        ref int folded)
    {
        // 值类型数组的元素常被定成引用形（`ref VelocityOverLifetimeModule`）：元数据说它是值类型就照值类型看。
        var wrapper = expected switch
        {
            TypeConstraint.ManagedValue { Type: { } value_ } => value_,
            TypeConstraint.ManagedReference { Type: { } reference }
                when (lookup as IInstanceFieldLookup)?.IsValueType(reference, current.DeclaringType) == true => reference,
            _ => (TypeKey?)null
        };
        if (wrapper is not { } wrapped
            || value.Type is not TypeConstraint.ManagedReference { Type: { } owner }
            || lookup?.FindWrappingGetter(owner, wrapped) is not { } getter
            || InlinedAccessorGate.CallsItself(getter, current, value))
        {
            return value;
        }

        folded++;
        return new SemanticExpression.Call(
            getter,
            getter.Name,
            value,
            [],
            CallDispatch.Direct,
            new TypeConstraint.ManagedValue(wrapped, value.Evidence),
            value.Evidence)
        {
            InlinedAccessor = InlinedAccessorKind.Getter
        };
    }

    /// <summary>取值器声明的返回类型；说不出、或带着类型形参 / 共享占位（要按接收者代换的）时为空。</summary>
    private static TypeConstraint? DeclaredReturn(MethodKey getter, IInlinedGetterLookup? lookup) =>
        (lookup as IMethodReturnTypeLookup)?.MethodReturnType(getter) is { } declared
        && declared is not TypeConstraint.Unknown
        && !SharedGenericUseFolding.MayHoldSharedArgument(declared)
        && !SharedGenericUseFolding.IsOpenType(declared)
            ? declared
            : null;

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        MethodKey current,
        IInlinedGetterLookup? lookup,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], current, lookup, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        MethodKey current,
        IInlinedGetterLookup? lookup,
        ref int folded)
    {
        // 带有宽读证据（WideAccessEvidence）的字段读（如 `ldr d2, [bounds, #8]` 跨越 Bounds.m_Center.z 和 m_Extents.x）
        // 仍承载着跨字段的原始布局信息：将其自身或外层接收者字段改写成属性 getter 调用（如 `bounds.get_center().z`）会破坏
        // 嵌套值类型所有者的字节偏移链，使后续 lane 切分无法还原相邻字段。
        if (expression is SemanticExpression.Field wideField
            && WideAccessEvidence.Read(wideField.Evidence) is { Width: >= 8 })
        {
            return wideField;
        }

        if (expression is SemanticExpression.Field { Key: { } key } field
            && (field.IsStatic ? field.Receiver is null : field.Receiver is not null)
            && Getter(field, current, lookup) is { } getter)
        {
            folded++;
            // 机器码里仍是一次字段读：打上标记，DCE / CSE 按纯加载处理，不按名字猜。
            // 调用的类型是取值器声明的返回类型，不是字段的：`unit => (LengthUnit)m_Unit` 字段是私有嵌套枚举 Length.Unit、属性交回公开的 LengthUnit
            // （同宽枚举的转换在 IL 里不产生指令）；按字段定型，判等的另一边就写成 `Length.Unit.Pixel`（CS0019，UIElements 59 处）。
            // 保留字段声明类型上已实例化的泛型实参（如 `Singleton<AnimationInstancingMgr>.applicationIsQuitting`
            // 折回静态调用 `Singleton<AnimationInstancingMgr>.IsDestroy()`），避免丢失实参退化成 `Singleton<object>.IsDestroy()`！
            var declaringInstance = key.DeclaringType.IsConstructed
                && TypeKey.SameDefinition(key.DeclaringType, getter.DeclaringType)
                    ? key.DeclaringType
                    : (TypeKey?)null;
            var instantiatedGetter = declaringInstance is { } inst && !getter.DeclaringType.IsConstructed
                ? getter with { DeclaringType = inst }
                : getter;
            return new SemanticExpression.Call(
                instantiatedGetter,
                instantiatedGetter.Name,
                field.Receiver is { } receiver ? Rewrite(receiver, current, lookup, ref folded) : null,
                [],
                CallDispatch.Direct,
                DeclaredReturn(instantiatedGetter, lookup) ?? field.Type,
                field.Evidence)
            {
                UsageInstance = declaringInstance is not null ? instantiatedGetter : null,
                InlinedAccessor = InlinedAccessorKind.Getter,
                InlinedField = key
            };
        }

        // 实例访问器没有、只有静态的形参取值器（trench 剥掉了 LayerMask.get_value，只剩 `implicit operator int(LayerMask mask) => mask.m_Mask`）：
        // 读 x.f 就是 M(x)。不打内联访问器的标记：实参可能有副作用，按真调用对待。
        if (expression is SemanticExpression.Field { IsStatic: false, Receiver: { } owner } read
            && InlinedAccessorGate.FindParameterAccessor(read.Key, owner, current, lookup, factory: false) is { } parameterGetter)
        {
            folded++;
            return new SemanticExpression.Call(
                parameterGetter,
                parameterGetter.Name,
                null,
                [Rewrite(owner, current, lookup, ref folded)],
                CallDispatch.Direct,
                DeclaredReturn(parameterGetter, lookup) ?? read.Type,
                read.Evidence);
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Rewrite(nested, current, lookup, ref folded)
                    : null,
                Arguments = WrappedArguments(call, Rewrite(call.Arguments, current, lookup, ref folded), current, lookup, ref folded)
            },
            SemanticExpression.Field nestedField => nestedField with
            {
                Receiver = nestedField.Receiver is { } nested
                    ? Rewrite(nested, current, lookup, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, current, lookup, ref folded),
                Right = Rewrite(binary.Right, current, lookup, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with { Operand = Rewrite(unary.Operand, current, lookup, ref folded) },
            SemanticExpression.NewObject created =>
                created with { Arguments = Rewrite(created.Arguments, current, lookup, ref folded) },
            SemanticExpression.NewArray array => array with
            {
                Length = Rewrite(array.Length, current, lookup, ref folded),
                ExtraLengths = Rewrite(array.ExtraLengths, current, lookup, ref folded),
                Elements = Rewrite(array.Elements, current, lookup, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with { Arguments = Rewrite(intrinsic.Arguments, current, lookup, ref folded) },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, current, lookup, ref folded),
                Index = Rewrite(element.Index, current, lookup, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, current, lookup, ref folded) : null,
                ExtraIndices = Rewrite(element.ExtraIndices, current, lookup, ref folded)
            },
            SemanticExpression.Await awaited =>
                awaited with { Expression = Rewrite(awaited.Expression, current, lookup, ref folded) },
            SemanticExpression.StackAlloc stackAlloc =>
                stackAlloc with { Count = Rewrite(stackAlloc.Count, current, lookup, ref folded) },
            SemanticExpression.Dereference deref =>
                deref with { Pointer = Rewrite(deref.Pointer, current, lookup, ref folded) },
            SemanticExpression.AddressOf addrOf =>
                addrOf with { Target = Rewrite(addrOf.Target, current, lookup, ref folded) },
            SemanticExpression.Lambda lambda => RewriteLambdaNode(lambda, current, lookup, ref folded),
            _ => expression
        };
    }

    private static SemanticExpression.Lambda RewriteLambdaNode(
        SemanticExpression.Lambda lambda,
        MethodKey current,
        IInlinedGetterLookup? lookup,
        ref int folded)
    {
        var body = RewriteLambda(lambda.Body, current, lookup, ref folded);
        SemanticMethod? graph = null;
        if (lambda.Graph is { } g)
        {
            var rebuilt = new SemanticMethod(g.Method, g.IsStatic, g.ReturnType, g.Parameters)
            {
                EntryBlockId = g.EntryBlockId
            };
            var rawMemoryLocals = CollectRawMemoryLocals(g);
            foreach (var b in g.Blocks)
            {
                var stmts = ImmutableArray.CreateBuilder<SemanticStatement>(b.Statements.Length);
                foreach (var s in b.Statements)
                {
                    stmts.Add(Rewrite(s, current, g.ReturnType, lookup, rawMemoryLocals, ref folded));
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
            structured = Structuring.StructuredExpressionMap.Map(
                st,
                expr =>
                {
                    var localFolded = counter[0];
                    var mapped = Rewrite(expr, current, lookup, ref localFolded);
                    counter[0] = localFolded;
                    return mapped;
                },
                stmt =>
                {
                    var localFolded = counter[0];
                    var mapped = Rewrite(stmt, current, null, lookup, new HashSet<int>(), ref localFolded);
                    counter[0] = localFolded;
                    return mapped;
                });
            folded = counter[0];
        }

        return lambda with { Body = body, Graph = graph, StructuredBody = structured };
    }

    private static ImmutableArray<SemanticExpression> WrappedArguments(
        SemanticExpression.Call call,
        ImmutableArray<SemanticExpression> arguments,
        MethodKey current,
        IInlinedGetterLookup? lookup,
        ref int folded)
    {
        if (arguments.IsDefaultOrEmpty || call.ParameterTypes.IsDefaultOrEmpty)
        {
            return arguments;
        }

        var builder = arguments.ToBuilder();
        for (var index = 0; index < builder.Count && index < call.ParameterTypes.Length; index++)
        {
            builder[index] = Wrapped(call.ParameterTypes[index], builder[index], current, lookup, ref folded);
        }

        return builder.ToImmutable();
    }

    private static ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        MethodKey current,
        IInlinedGetterLookup? lookup,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var rawMemoryLocals = CollectRawMemoryLocals(body);
        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], current, null, lookup, rawMemoryLocals, ref folded);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 先按名字 / 唯一同型配对（实例字段）；配不上、或配上的不是单次读，而字段在这里又写不出来，
    /// 就按本体找（静态字段只走这一路：<c>TimeManager.time</c> 读的是 <c>GameTime</c>）。
    /// </summary>
    private static MethodKey? Getter(SemanticExpression.Field field, MethodKey current, IInlinedGetterLookup? lookup)
    {
        if (!field.IsStatic
            && MapGetter(field.Key, lookup, out var curated) is { } paired
            && !InlinedAccessorGate.CallsItself(paired, current, field.Receiver)
            && InlinedAccessorGate.ShouldResugar(field.Key, field.Receiver, paired, current, lookup, setter: false, curated))
        {
            return paired;
        }

        return InlinedAccessorGate.FindVerified(field.Key, field.Receiver, current, lookup, field.IsStatic, setter: false);
    }

    /// <param name="curated">
    /// 落在 <see cref="WellKnownBclMembers"/> 名单上（BCL 的 Length / Count / Current / Key / Value）：
    /// 名单本身就是核验，不再提升本体。共享泛型的本体常提升不出单句 <c>return this.f</c>。
    /// </param>
    private static MethodKey? MapGetter(FieldKey key, IInlinedGetterLookup? lookup, out bool curated)
    {
        var known = WellKnownBclMembers.PropertyGetter(key);
        if (lookup?.FindGetter(key.DeclaringType, key.Name) is { } found)
        {
            curated = known is { } listed && string.Equals(listed.Name, found.Name, StringComparison.Ordinal);
            return found;
        }

        curated = known is not null;
        return known;
    }
}
