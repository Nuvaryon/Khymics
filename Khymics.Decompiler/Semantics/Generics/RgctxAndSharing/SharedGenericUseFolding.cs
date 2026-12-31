using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record SharedGenericUseFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把共享泛型实例的 <c>Foo_object_</c> / <c>Foo&lt;object&gt;</c> 收成使用点上的
/// <c>Foo&lt;T&gt;</c>。
///
/// Il2CppDumper 与 script.json 把共享方法写成 <c>GetComponent_object_</c>。语义层
/// 往往已经是 <c>GetComponent&lt;object&gt;</c>。T 从使用点、LINQ 序列元素、或
/// 当前共享泛型方法的类型参数恢复。<c>HasComponent&lt;T&gt;(GameObject)</c> 的 T
/// 不是那个 GameObject 实参；<c>Where</c> 的 TSource 是 <c>List&lt;T&gt;</c> 的元素。
/// </summary>
public static class SharedGenericUseFolding
{
    public static SharedGenericUseFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var definitions = SemanticDefinitions.Collect(method);
        var witnesses = CollectWitnesses(method, definitions);
        var enclosing = method.Method;
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], definitions, witnesses, enclosing, ref folded);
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
            ? new SharedGenericUseFoldingResult(method, 0)
            : new SharedGenericUseFoldingResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private static Dictionary<int, TypeKey> CollectWitnesses(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var writes = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            if (!writes.TryGetValue(local.Id, out var values))
            {
                values = [];
                writes[local.Id] = values;
            }

            values.Add(assign.Value);
        }

        var fromLocals = new Dictionary<int, TypeKey?>();
        var fromFields = new Dictionary<int, TypeKey?>();
        var fromCalls = new Dictionary<int, TypeKey?>();
        var fromPredicates = new Dictionary<int, TypeKey?>();
        foreach (var (id, values) in writes)
        {
            // Delegate construction can have an incoming cached value as well as
            // the lambda assignment.  Keep the unique concrete parameter type;
            // it is the generic TSource witness for LINQ calls using this delegate.
            foreach (var lambda in values.SelectMany(SemanticExpressionWalk.All)
                         .OfType<SemanticExpression.Lambda>())
            {
                if (lambda.Parameters is not { Length: 1 })
                {
                    continue;
                }

                var predicateType = ConcreteWitness(ManagedType(lambda.Parameters[0].Type));
                if (predicateType is null)
                {
                    // Delegate signatures can be erased to Func`2<object,bool>.
                    // A field read through the parameter still carries the exact
                    // declaring type and is a stronger witness than the erased
                    // delegate slot.
                    predicateType = lambda.Body
                        .SelectMany(SemanticExpressionWalk.All)
                        .OfType<SemanticExpression.Field>()
                        .Where(field => field.Receiver is SemanticExpression.Parameter parameter
                            && parameter.Index == lambda.Parameters[0].Index)
                        .Select(field => ConcreteWitness(field.Key.DeclaringType))
                        .FirstOrDefault(type => type is not null);
                }

                if (predicateType is { } concrete)
                {
                    Record(fromPredicates, id, concrete);
                }
            }
        }
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Local typed
                    && writes.TryGetValue(typed.Id, out var typedValues)
                    && typedValues.Count > 0
                    && typedValues.All(IsSharedObjectInstantiation)
                    && ConcreteWitness(ManagedType(typed.Type)) is { } localType)
                {
                    Record(fromLocals, typed.Id, localType);
                }

                if (expression is SemanticExpression.Call
                    {
                        Receiver: SemanticExpression.Local local,
                        Method: { } callee
                    }
                    && writes.TryGetValue(local.Id, out var callValues)
                    && callValues.Count > 0
                    && callValues.All(IsSharedObjectInstantiation)
                    && ConcreteWitness(callee.DeclaringType) is { } callType)
                {
                    Record(fromCalls, local.Id, callType);
                }

                // 共享结果当作某次调用的实参：形参类型就是 T。
                // GetComponent() 交给 SetLeft(RectTransform, …) 就是这个形状。
                if (expression is SemanticExpression.Call
                    {
                        Arguments: { IsDefaultOrEmpty: false } arguments,
                        ParameterTypes: { IsDefaultOrEmpty: false } parameterTypes
                    }
                    && arguments.Length > 0
                    && parameterTypes.Length > 0)
                {
                    var count = Math.Min(arguments.Length, parameterTypes.Length);
                    for (var index = 0; index < count; index++)
                    {
                        if (arguments[index] is not SemanticExpression.Local argumentLocal
                            || !writes.TryGetValue(argumentLocal.Id, out var argumentValues)
                            || argumentValues.Count == 0
                            || !argumentValues.All(IsRefinableSharedQuery)
                            || argumentValues[0] is not SemanticExpression.Call shared
                            || RefineFromStorage(parameterTypes[index], shared) is not { } argumentType)
                        {
                            continue;
                        }

                        Record(fromCalls, argumentLocal.Id, argumentType);
                    }
                }

                // new List<T>(GetComponents())：T 在构造类型上，不在 MethodInfo 的
                // 共享实例里。一参泛型集合的实参就是那次查询的 T。
                if (expression is SemanticExpression.NewObject created
                    && created.ObjectType.Arguments.Length == 1
                    && ConcreteWitness(created.ObjectType.Arguments[0]) is { } constructed)
                {
                    foreach (var argument in created.Arguments)
                    {
                        if (argument is not SemanticExpression.Local constructedLocal
                            || !writes.TryGetValue(constructedLocal.Id, out var constructedValues)
                            || constructedValues.Count == 0
                            || !constructedValues.All(IsRefinableSharedQuery))
                        {
                            continue;
                        }

                        Record(fromCalls, constructedLocal.Id, constructed);
                    }
                }
            }

            // GetComponent<object>() 存进 CanvasGroup 字段：字段声明类型就是 T。
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field storedField,
                    Value: SemanticExpression.Local stored
                }
                && writes.TryGetValue(stored.Id, out var storedValues)
                && storedValues.Count > 0
                && storedValues.All(IsRefinableSharedQuery)
                && storedValues[0] is SemanticExpression.Call first
                && RefineFromStorage(storedField.Type, first) is { } storedType)
            {
                Record(fromFields, stored.Id, storedType);
            }

            // RVButton = GetComponentsInChildren()[i]：查询结果还在局部里，T 在字段上。
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field elementField,
                    Value: var storedValue
                })
            {
                foreach (var queryLocal in QueryLocals(storedValue, writes, definitions))
                {
                    if (writes.TryGetValue(queryLocal, out var queryValues)
                        && queryValues[0] is SemanticExpression.Call query
                        && RefineFromStorage(elementField.Type, query) is { } elementType)
                    {
                        Record(fromFields, queryLocal, elementType);
                    }
                }
            }
        }

        var merged = new Dictionary<int, TypeKey>();
        foreach (var id in fromLocals.Keys
            .Concat(fromFields.Keys)
            .Concat(fromCalls.Keys)
            .Concat(fromPredicates.Keys)
            .Distinct())
        {
            if (fromLocals.GetValueOrDefault(id) is { } localType)
            {
                merged[id] = localType;
            }
            else if (fromFields.GetValueOrDefault(id) is { } fieldType)
            {
                merged[id] = fieldType;
            }
            else if (fromCalls.GetValueOrDefault(id) is { } callType)
            {
                merged[id] = callType;
            }
            else if (fromPredicates.GetValueOrDefault(id) is { } predicateType)
            {
                merged[id] = predicateType;
            }
        }

        return merged;
    }

    internal static void ShareJoinedUses(
        IReadOnlyList<int> ids,
        Dictionary<int, TypeKey> uses,
        IReadOnlyDictionary<int, TypeKey>? shareFrom = null,
        IReadOnlySet<int>? leaveUntouched = null)
    {
        var source = shareFrom ?? uses;
        TypeKey? joined = null;
        foreach (var id in ids)
        {
            if (!source.TryGetValue(id, out var type))
            {
                continue;
            }

            if (joined is null)
            {
                joined = type;
            }
            else if (!TypeKey.SameDefinition(joined.Value, type))
            {
                return;
            }
        }

        if (joined is null)
        {
            return;
        }

        foreach (var id in ids)
        {
            if (leaveUntouched is not null
                && leaveUntouched.Contains(id)
                && (shareFrom is null || !shareFrom.ContainsKey(id)))
            {
                continue;
            }

            if (uses.TryGetValue(id, out var existing)
                && !TypeKey.SameDefinition(existing, joined.Value))
            {
                continue;
            }

            uses[id] = joined.Value;
        }
    }

    private static void Record(Dictionary<int, TypeKey?> found, int id, TypeKey type)
    {
        if (!found.TryGetValue(id, out var existing))
        {
            found[id] = type;
            return;
        }

        if (existing is { } key && !TypeKey.SameDefinition(key, type))
        {
            found[id] = null;
        }
    }

    /// <summary>
    /// 表达式里出现的、定义式是一次共享查询的局部。
    /// <c>load.unknown(arr + 32, i &lt;&lt; 3)</c> 的 arr 常还套一层地址局部。
    /// </summary>
    private static IEnumerable<int> QueryLocals(
        SemanticExpression expression,
        IReadOnlyDictionary<int, List<SemanticExpression>> writes,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var seen = new HashSet<int>();
        var pending = new Stack<SemanticExpression>();
        pending.Push(expression);
        while (pending.Count > 0)
        {
            foreach (var node in SemanticExpressionWalk.All(pending.Pop()))
            {
                if (node is SemanticExpression.Local local && seen.Add(local.Id))
                {
                    if (writes.TryGetValue(local.Id, out var values)
                        && values.Count > 0
                        && values.All(IsRefinableSharedQuery))
                    {
                        yield return local.Id;
                    }

                    if (definitions.TryGetValue(local.Id, out var defined))
                    {
                        pending.Push(defined);
                    }
                }
            }
        }
    }

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> witnesses,
        MethodKey enclosing,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = Rewrite(assign.Target, definitions, witnesses, enclosing, null, ref folded),
                Value = Rewrite(
                    assign.Value,
                    definitions,
                    witnesses,
                    enclosing,
                    null,
                    ref folded,
                    assign.Target is SemanticExpression.Local local ? local.Id : null,
                    ManagedType(assign.Target.Type))
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, definitions, witnesses, enclosing, null, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = Rewrite(value, definitions, witnesses, enclosing, null, ref folded)
                },
            SemanticStatement.Throw thrown =>
                thrown with
                {
                    Value = Rewrite(thrown.Value, definitions, witnesses, enclosing, null, ref folded)
                },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(
                    branch.Condition,
                    definitions,
                    witnesses,
                    enclosing,
                    null,
                    ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, definitions, witnesses, enclosing, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> witnesses,
        MethodKey enclosing,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                definitions,
                witnesses,
                enclosing,
                null,
                ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> witnesses,
        MethodKey enclosing,
        TypeKey? receiverUse,
        ref int folded,
        int? assignedLocal = null,
        TypeKey? assignedType = null)
    {
        var current = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Rewrite(
                        nested,
                        definitions,
                        witnesses,
                        enclosing,
                        call.Method?.DeclaringType,
                        ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, definitions, witnesses, enclosing, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? Rewrite(
                        nested,
                        definitions,
                        witnesses,
                        enclosing,
                        field.Key.DeclaringType,
                        ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, definitions, witnesses, enclosing, null, ref folded),
                Right = Rewrite(binary.Right, definitions, witnesses, enclosing, null, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with
                {
                    Operand = Rewrite(
                        unary.Operand,
                        definitions,
                        witnesses,
                        enclosing,
                        null,
                        ref folded)
                },
            SemanticExpression.NewObject created =>
                RefineCollectionConstruction(
                    created with
                    {
                        Arguments = RewriteCollectionArguments(
                            created,
                            definitions,
                            witnesses,
                            enclosing,
                            ref folded)
                    },
                    definitions,
                    ref folded),
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with
                {
                    Arguments = Rewrite(
                        intrinsic.Arguments,
                        definitions,
                        witnesses,
                        enclosing,
                        ref folded)
                },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, definitions, witnesses, enclosing, null, ref folded),
                Index = Rewrite(element.Index, definitions, witnesses, enclosing, null, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, definitions, witnesses, enclosing, null, ref folded) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambda(lambda.Body, definitions, witnesses, enclosing, ref folded)
            },
            _ => expression
        };

        // 调用点证实的实参（包括 object、数组）不再参与用途反推。子表达式仍然照常求解。
        if (current is SemanticExpression.Call known && HasStatedArguments(known))
        {
            return StripLeftoverSharedSuffix(known, ref folded);
        }

        var stripped = StripConfusedArrayQueryArgument(current);
        if (!ReferenceEquals(stripped, current))
        {
            current = stripped;
            folded++;
        }

        current = StripLeftoverSharedSuffix(current, ref folded);
        if (current is SemanticExpression.Call constructed
            && CloseConstructedContainer(constructed) is { } closedContainer)
        {
            current = closedContainer;
            folded++;
        }

        if (current is SemanticExpression.Call instance
            && CloseCollectionInstance(instance, definitions) is { } closedInstance)
        {
            current = closedInstance;
            folded++;
        }

        return current is SemanticExpression.Call shared
            && (IsSharedObjectInstantiation(shared)
                || IsInstantiate(shared)
                || IsOpenGenericQuery(shared)
                || IsLinqSourceQuery(shared)
                || IsArrayConfusedQuery(shared))
            && TryRefine(
                shared,
                assignedLocal,
                assignedType,
                receiverUse,
                witnesses,
                definitions,
                enclosing) is { } refined
                ? Count(refined, ref folded)
                : current;
    }

    private static ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> witnesses,
        MethodKey enclosing,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], definitions, witnesses, enclosing, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression.Call? TryRefine(
        SemanticExpression.Call call,
        int? assignedLocal,
        TypeKey? assignedType,
        TypeKey? receiverUse,
        IReadOnlyDictionary<int, TypeKey> witnesses,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        MethodKey enclosing)
    {
        // 隐藏 MethodInfo* 写明了这次调用的实例，实例化在调用方自己的类型形参上（共享方法体从 RGCTX 取的 MethodSpec：
        // `Activator.CreateInstance<T>()` 的 T 就是外层方法的那个形参，降层已经挂在 GenericArguments 上）。使用点只说得出结果被当成
        // 什么用——`where T : SerializableItem` 的结果调基类的属性，按使用点就写成 `CreateInstance<SerializableItem>()`，创建的是
        // 基类；按「外层方法的类型形参」兜底又一律是第一个 T，第二个形参上的实例也写成它。写明了的就用写明的。
        var recovered = StatedTypeParameter(call);
        // 使用点（存进的局部 / 字段、拿它当接收者）只在返回类型还可能装着 T 时才说得出 T：PostProcessingBehaviour 的
        // AddCommandBuffer<T> 返回的是 CommandBuffer，存进 CommandBuffer 局部与 T 无关（曾写成 AddCommandBuffer<CommandBuffer>，
        // 违反 where T : PostProcessingModel）。共享实现里装着 T 的返回擦成了 object / 类型形参 / 带它们的构造类型；
        // LINQ 源查询（Where / First …）的返回按 BCL 签名就由 TSource 构成，按接收者代换成封闭类型之后照样说得出 T
        // （ConversionEventsSettings 的 Where 曾因此写成 Where<IGrouping<T1, T>>）。
        var fromUse = recovered is null && (MayHoldSharedArgument(call.Type) || IsLinqSourceQuery(call));
        if (fromUse && assignedLocal is { } id && witnesses.TryGetValue(id, out var fromUses))
        {
            // A shared LINQ result local is itself IEnumerable<T>.  The
            // generic argument on Where/Select is TSource, not the sequence
            // container; normalize this witness before closing the call.
            recovered = IsLinqSourceQuery(call) ? LinqWitness(call, fromUses) : ReturnWitness(call, fromUses);
        }

        if (fromUse)
        {
            recovered ??= IsLinqSourceQuery(call)
                ? LinqWitness(call, assignedType)
                : RefineFromStorage(assignedType, call);
            recovered ??= IsLinqSourceQuery(call) ? LinqWitness(call, receiverUse) : ConcreteWitness(ReturnWitness(call, receiverUse));
        }

        recovered ??= InstantiateWitness(call, definitions);
        recovered ??= CollectionElementWitness(call, definitions, witnesses);
        recovered ??= EnclosingTypeParameter(enclosing, call);

        // 方法定义自己没有类型形参（按 metadata token 解析出来的键，泛型元数是 0、也不是构造过的实例）：没有 T 可补，名字像 Unity 的 Instantiate<T> 也一样——
        // game_9 CloudSave_ServerCoroutine 自己的 `Instantiate(CoroutineType type, …)` 以前补成 `Instantiate<CoroutineType>(…)`，
        // C# 就去选基类的 Object.Instantiate<T>(T, Vector3, Quaternion)（CS1503 bool → Quaternion 二十多处）。没有 token 的键（按名字 / 共享入口造的）元数说不准，照旧；
        // 按共享实例的方法指针造的键也说不准：`PostProcessingBehaviour::AddCommandBuffer<object>` 带 token、元数却是 0，名字里写着实例化（g1a 曾因此丢掉 `<T>`，CS0411）。
        // 单例属性那条改的是声明类型，不受影响。
        if (call.Method is { Token: not null, GenericArity: 0, IsConstructed: false } definition
            && !NamesGenericInstance(definition.Name))
        {
            recovered = null;
        }

        var name = StripSharedSuffix(call.Method?.Name ?? call.DisplayName);
        var original = call.Method?.Name ?? call.DisplayName;
        if (recovered is null && string.Equals(name, original, StringComparison.Ordinal))
        {
            return null;
        }

        // 多类型形参泛型方法（如 `Enumerable.Select<TSource, TResult>`、`OrderBy<TSource, TKey>`、`SelectMany<TSource, TCollection, TResult>`）
        // 绝不能只写入 1 个推断类型实参（会触发 CS0305）；保留已有完整实参列表或交由 C# 类型推断，仅细化返回序列类型。
        var multiArity = call.Method is { } existingMethod
            && (existingMethod.GenericArity > 1
                || existingMethod.Arguments.Length > 1
                || call.Receiver is null && IsMultiArityLinqQuery(name));

        var method = call.Method is { } key
            ? key with
            {
                Name = StripSharedSuffix(key.Name),
                GenericArguments = recovered is { } type && !multiArity
                    ? [type]
                    : key.GenericArguments
            }
            : call.Method;
        var result = recovered is { } recoveredType && !IsPreservedReturn(call.Type)
            ? ResultType(call, recoveredType)
            : call.Type;
        // 同一类型的使用点推断不能把签名携带的元数据证据替换为调用指令的证据。
        if (TypeConstraintShape.Same(call.Type, result))
        {
            if (method == call.Method && name == call.DisplayName)
            {
                return null;
            }

            result = call.Type;
        }

        return call with
        {
            Method = method,
            DisplayName = name,
            Type = result
        };
    }

    /// <summary>
    /// <c>new List&lt;object&gt;(GetComponents&lt;T&gt;())</c>：T 已经在查询上，
    /// 构造类型还停在共享的 object。按实参元素类型把集合收成 <c>List&lt;T&gt;</c>。
    /// </summary>
    private static SemanticExpression RefineCollectionConstruction(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        ref int folded)
    {
        if (!IsEnumerableLike(created.ObjectType)
            || created.ObjectType.Arguments.Length != 1
            || ConcreteWitness(created.ObjectType.Arguments[0]) is not null
            || created.Arguments.IsDefaultOrEmpty
            || CollectionElementFrom(created.Arguments[0], definitions) is not { } element)
        {
            return created;
        }

        folded++;
        var constructed = created.ObjectType with { GenericArguments = [element] };
        return created with
        {
            ObjectType = constructed,
            Type = created.Type is TypeConstraint.ManagedReference reference
                ? reference with { Type = constructed }
                : new TypeConstraint.ManagedReference(constructed, created.Evidence)
        };
    }

    private static TypeKey? CollectionElementFrom(
        SemanticExpression argument,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (argument is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined))
        {
            argument = defined;
        }

        if (argument is SemanticExpression.Call call && HasConcreteMethodArgument(call))
        {
            return ConcreteWitness(call.Method!.Value.Arguments[0]);
        }

        if (ManagedType(argument.Type) is { } key
            && key.Name.EndsWith("[]", StringComparison.Ordinal)
            && key.Name.Length > 2)
        {
            return ConcreteWitness(
                key with { Name = key.Name[..^2], GenericArguments = default });
        }

        return null;
    }

    private static ImmutableArray<SemanticExpression> RewriteCollectionArguments(
        SemanticExpression.NewObject created,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> witnesses,
        MethodKey enclosing,
        ref int folded)
    {
        if (created.Arguments.IsDefaultOrEmpty)
        {
            return created.Arguments;
        }

        var element = created.ObjectType.Arguments.Length == 1
            ? ConcreteWitness(created.ObjectType.Arguments[0])
            : null;
        var builder = created.Arguments.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(
                builder[index],
                definitions,
                witnesses,
                enclosing,
                null,
                ref folded,
                assignedType: element);
        }

        return builder.ToImmutable();
    }

    private static TypeConstraint ResultType(SemanticExpression.Call call, TypeKey recovered)
    {
        if (IsArrayReturningQuery(call)
            && ManagedArrayType.TryCreate(
                new TypeConstraint.ManagedReference(recovered, call.Evidence),
                out var array))
        {
            return new TypeConstraint.ManagedReference(array, call.Evidence);
        }

        if (IsSequenceReturningQuery(call.Method?.Name ?? call.DisplayName))
        {
            return new TypeConstraint.ManagedReference(EnumerableOf(recovered), call.Evidence);
        }

        // 返回是元素装着共享实参的数组（Array.Empty<T>() 共享成 Object[]）：结果是 T 的数组，不是 T 本身。
        if (call.Type is TypeConstraint.ManagedReference { Type: { } returned }
            && ManagedArrayType.RankOf(returned.Name) == 1
            && HoldsSharedArgument(returned with { Name = returned.Name[..^ManagedArrayType.RankSuffix(1).Length] }, 0)
            && ManagedArrayType.TryCreate(new TypeConstraint.ManagedReference(recovered, call.Evidence), out var elements))
        {
            return new TypeConstraint.ManagedReference(elements, call.Evidence);
        }

        if (TryCloseContainer(call.Type, recovered, call.Evidence) is { } closed)
        {
            return closed;
        }

        // 声明返回的是值类型（结构体）：它不是 T 本身——除非那颗「值类型」就是共享占位（裸类型形参、枚举占位）。
        // 以前凡不是引用容器的一律落到下面「结果就是 T」：`UniTask<T> FromResult<T>(T)` 的调用被定成 `ref T`，
        // 经内存返回的结果随后没人认（帧上那 24 字节成了孤儿读，调用留成丢结果的一句，静默错码）。
        // 带着一个开放实参的（`Nullable<!!0>`）照引用容器那样闭合；其余按声明的原样。
        if (call.Type is TypeConstraint.ManagedValue { Type: var structure } value
            && !FactDbSemanticAdapters.IsBareTypeParameter(structure)
            && SharedGenericPlaceholders.EnumUnderlying(structure) is null
            && structure.Name is not (FullySharedGenericAbi.AnyTypeName or FullySharedGenericAbi.StructTypeName))
        {
            return HasOpenGenericArgument(structure) && OpenArgumentCount(structure) == 1
                ? value with { Type = ReplaceOpenArgument(structure, recovered) }
                : value;
        }

        return CloseContainerOverParameter(call.Type, recovered, call.Evidence)
            ?? new TypeConstraint.ManagedReference(recovered, call.Evidence);
    }

    /// <summary>
    /// 实参是类型形参时 <see cref="TryCloseContainer"/> 不收（它只认具体类型），但声明返回 <c>List`1</c> 的调用还是返回容器，整次调用定成 T 就成了
    /// <c>(List&lt;T&gt;)((object)GetItems&lt;T&gt;())</c>。声明返回 object / T 本身时这里给不出，由调用方定成实参。
    /// </summary>
    internal static TypeConstraint? CloseContainerOverParameter(TypeConstraint type, TypeKey argument, EvidenceSet evidence)
    {
        if (type is not TypeConstraint.ManagedReference { Type: { } container } declared
            || IsSystemObject(container)
            || IsTypeParameter(container)
            // 声明返回 T，已经按实例代换过了（T GetTimerData<T>(T p, …) 的 T 是 TimerData<T>）：它就是实参本身。
            || container.Equals(argument))
        {
            return null;
        }

        return HasOpenGenericArgument(container) && OpenArgumentCount(container) == 1
            ? new TypeConstraint.ManagedReference(ReplaceOpenArgument(container, argument), evidence)
            : !container.IsConstructed && IsEnumerableLike(container)
                ? new TypeConstraint.ManagedReference(container with { GenericArguments = [argument] }, evidence)
                : declared;
    }

    /// <summary>
    /// 共享入口的声明返回常是裸 <c>List`1</c> 或 <c>List&lt;object&gt;</c>。
    /// 方法 inst 已经是 T 时，收成 <c>List&lt;T&gt;</c>，不要把整次调用收成 T。
    /// </summary>
    internal static TypeConstraint? TryCloseContainer(
        TypeConstraint type,
        TypeKey argument,
        EvidenceSet evidence)
    {
        if (ConcreteWitness(argument) is not { } closedArgument
            || type is not TypeConstraint.ManagedReference { Type: { } key })
        {
            return null;
        }

        // 声明返回 T，已经按实例代换过了（T GetTimerData<T>(T p, …) 的 T 是 TimerData<T>）：它就是实参本身，不要再把实参塞进它的形参位。
        if (key.Equals(closedArgument))
        {
            return null;
        }

        if (HasOpenGenericArgument(key) && OpenArgumentCount(key) == 1)
        {
            return new TypeConstraint.ManagedReference(
                ReplaceOpenArgument(key, closedArgument),
                evidence);
        }

        if (!key.IsConstructed && IsEnumerableLike(key))
        {
            return new TypeConstraint.ManagedReference(
                key with { GenericArguments = [closedArgument] },
                evidence);
        }

        return null;
    }

    private static int OpenArgumentCount(TypeKey type) =>
        type.Arguments.Count(argument => IsSystemObject(argument) || IsTypeParameter(argument));

    private static SemanticExpression.Call Count(SemanticExpression.Call call, ref int folded)
    {
        folded++;
        return call;
    }

    private static bool HasStatedArguments(SemanticExpression.Call call) =>
        call.Method is { } target && (call.GenericArgumentsProven && target.IsConstructed
            || call.UsageInstance is { IsConstructed: true } spec && MatchesMethodSpec(target, spec));

    // 同一份方法实例证据供签名闭合和使用点推断共同使用。token 只在同一程序集里标识定义，
    // 共享方法键的 GenericArity 可能为零，此时仍需核对已有实参的个数。
    internal static bool MatchesMethodSpec(MethodKey target, MethodKey spec)
    {
        if (target.Token is { } token && spec.Token is { } other && token != other
            || !TypeKey.SameDefinition(target.DeclaringType, spec.DeclaringType)
            || !string.IsNullOrEmpty(target.DeclaringType.Assembly) && !string.IsNullOrEmpty(spec.DeclaringType.Assembly)
                && !TypeKey.SameAssemblyOrCoreLib(target.DeclaringType.Assembly, spec.DeclaringType.Assembly)
            || MethodDefinitionName(target.Name) != MethodDefinitionName(spec.Name))
        {
            return false;
        }

        var arity = spec.IsConstructed ? spec.Arguments.Length : spec.GenericArity;
        return (spec.GenericArity == 0 || spec.GenericArity == arity)
            && (target.GenericArity == 0 || target.GenericArity == arity)
            && (!target.IsConstructed || target.Arguments.Length == arity);
    }

    internal static bool IsSharedObjectInstantiation(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Call call)
        {
            return false;
        }

        // MethodInfo 已经带上 T 时，名字里残留的 <object> 只是共享入口的印记，
        // 不能再当「T 未知」去用 Object[] 局部把 T 盖掉。
        if (HasConcreteMethodArgument(call) || HasStatedArguments(call))
        {
            return false;
        }

        if (HasSharedObjectSuffix(call.Method?.Name) || HasSharedObjectSuffix(call.DisplayName))
        {
            return true;
        }

        return call.Method is { } method
            && method.IsConstructed
            && method.Arguments.Length > 0
            && method.Arguments.All(IsSystemObject);
    }

    /// <summary>
    /// 调用要挂上的方法实例化：<see cref="HiddenInstantiationArgument"/> 之外，method_inst 恰好一个实参、那个实参是类型形参时也算。
    /// 完整泛型共享的 RGCTX 里，MethodSpec 实例化在调用方自己的类型形参上（<c>_transform.GetComponent&lt;T&gt;()</c> 的 T 就是外层方法的 T）：
    /// 这是 metadata 写明的实例，不是擦除出来的 object。只给调用定实例用，不当见证去合拢别的接口（<see cref="ConcreteWitness"/> 不收类型形参的原因）。
    /// </summary>
    internal static TypeKey? CallInstantiationArgument(MethodKey method) =>
        HiddenInstantiationArgument(method)
        ?? (method.Arguments.Length == 1 && IsTypeParameter(method.Arguments[0]) ? method.Arguments[0] : null);

    /// <summary>
    /// 方法 usage（<c>metadata.method:M</c>）说的那一个方法实参（见 <see cref="CallInstantiationArgument"/>）。usage 的值是 <c>MethodInfo*</c>，
    /// 实例记在 <see cref="SemanticExpression.RuntimeIntrinsic.UsageMethod"/> 上；以前把这个实参放进值的类型格（<c>ref T</c>），
    /// 字段解析就按 T 的布局去读 MethodInfo（<c>M-&gt;slot</c> 成了 T 的字段）。类型格里还写着引用类型的（测试里手搭的值）照旧认。
    /// </summary>
    internal static TypeKey? UsageInstantiationArgument(SemanticExpression.RuntimeIntrinsic usage) =>
        usage.UsageMethod is { } method
            ? CallInstantiationArgument(method)
            : usage.Type is TypeConstraint.ManagedReference { Type: { } legacy } ? legacy : null;

    /// <summary>
    /// 调用要挂上的全部方法类型实参（任意泛型元数）：每个位置必须是具体见证或类型形参。
    /// </summary>
    internal static ImmutableArray<TypeKey> CallInstantiationArguments(MethodKey method)
    {
        if (method.Arguments.IsDefaultOrEmpty)
        {
            return default;
        }

        var builder = ImmutableArray.CreateBuilder<TypeKey>(method.Arguments.Length);
        foreach (var arg in method.Arguments)
        {
            if (ConcreteWitness(arg) is { } concrete)
            {
                builder.Add(concrete);
            }
            else if (IsTypeParameter(arg))
            {
                builder.Add(arg);
            }
            else
            {
                return default;
            }
        }

        return builder.MoveToImmutable();
    }

    internal static ImmutableArray<TypeKey> UsageInstantiationArguments(SemanticExpression.RuntimeIntrinsic usage)
    {
        if (usage.UsageMethod is { } method)
        {
            return CallInstantiationArguments(method);
        }

        return usage.Type is TypeConstraint.ManagedReference { Type: { } legacy } ? [legacy] : default;
    }

    internal static ImmutableArray<TypeKey> HiddenInstantiationArguments(MethodKey method)
    {
        if (method.Arguments.IsDefaultOrEmpty)
        {
            return default;
        }

        var builder = ImmutableArray.CreateBuilder<TypeKey>(method.Arguments.Length);
        foreach (var arg in method.Arguments)
        {
            if (ConcreteWitness(arg) is not { } concrete)
            {
                return default;
            }

            builder.Add(concrete);
        }

        return builder.MoveToImmutable();
    }

    internal static TypeKey? HiddenInstantiationArgument(MethodKey method) =>
        method.Arguments.Length == 1 ? ConcreteWitness(method.Arguments[0]) : null;

    /// <summary>
    /// 共享实现说不出具体类型的返回：未知、object、类型形参、完全共享占位，或实参里还带着这些的构造类型。
    /// </summary>
    internal static bool IsOpenType(TypeConstraint type) =>
        type is TypeConstraint.Unknown or TypeConstraint.Conflict
        || type is TypeConstraint.ManagedReference { Type: null }
        || type is TypeConstraint.ManagedReference { Type: { } key }
            && (IsSystemObject(key) || IsTypeParameter(key) || FactDbSemanticAdapters.IsBareTypeParameter(key) || FullySharedGenericAbi.IsFullySharedGenericType(key) || HasOpenGenericArgument(key))
        || type is TypeConstraint.ManagedValue { Type: var valKey }
            && (IsTypeParameter(valKey) || FactDbSemanticAdapters.IsBareTypeParameter(valKey) || FullySharedGenericAbi.IsFullySharedGenericType(valKey) || HasOpenGenericArgument(valKey));

    /// <summary>
    /// 共享实现的签名把 T 代换成 object 的位置不只在顶层：<c>T[]</c> 成了 <c>object[]</c>，<c>List&lt;T[]&gt;</c>、
    /// <c>IEnumerable&lt;IGrouping&lt;TKey, T&gt;&gt;</c> 里 object 埋在数组元素 / 构造实参的更深处。
    /// 声明返回按结构（数组元素、构造类型实参，递归）任何一处是 object 或类型形参、或是没解出实参的泛型定义，就可能是 T 的位置。
    /// </summary>
    /// <summary>
    /// 按隐藏 MethodInfo 证出的实例代换之后还是擦除的形状（未知、object、完全共享占位、构造实参里还有它们）。类型形参不算：
    /// 完全共享的 RGCTX 里实例化在调用方自己的 T 上，<c>GetTimerData&lt;TimerData&lt;T&gt;&gt;</c> 返回的 <c>TimerData&lt;T&gt;</c> 就是源码里的类型。
    /// </summary>
    internal static bool IsErasedResult(TypeConstraint type) =>
        type is TypeConstraint.Unknown or TypeConstraint.Conflict or TypeConstraint.ManagedReference { Type: null }
        || type is TypeConstraint.ManagedReference { Type: { } reference } && HoldsObject(reference)
        || type is TypeConstraint.ManagedValue { Type: var value } && HoldsObject(value);

    private static bool HoldsObject(TypeKey key) =>
        IsSystemObject(key)
        || FullySharedGenericAbi.IsFullySharedGenericType(key)
        || SharedGenericPlaceholders.EnumUnderlying(key) is not null
        // `T[]` 共享成 `object[]` / `Int32Enum[]` / `__Il2CppFullySharedGenericType[]`：数组看元素。
        || ManagedArrayType.RankOf(key.Name) is var rank and >= 1
            && HoldsObject(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] })
        || key.Arguments.Any(HoldsObject);

    internal static bool MayHoldSharedArgument(TypeConstraint type) =>
        IsOpenType(type)
        || type is TypeConstraint.ManagedReference { Type: { } key } && HoldsSharedArgument(key, 0)
        || type is TypeConstraint.ManagedValue { Type: var value } && HoldsSharedArgument(value, 0)
        || type is TypeConstraint.Enum { Type: var enumeration } && HoldsSharedArgument(enumeration, 0);

    // 枚举按底层整数共享成 `Int32Enum` 一族，完全共享占位为 `__Il2CppFullySharedGenericType` 一族：均只说明这段代码是共用的。
    private static bool HoldsSharedArgument(TypeKey key, int depth) =>
        IsSystemObject(key)
        || FullySharedGenericAbi.IsFullySharedGenericType(key)
        || SharedGenericPlaceholders.EnumUnderlying(key) is not null
        || FactDbSemanticAdapters.IsBareTypeParameter(key)
        // 没解出实参的泛型定义（降层只认出 IEnumerable`1）：实参是什么不知道，可能就是 T。
        || !key.IsConstructed && key.Name.Contains('`', StringComparison.Ordinal)
        || depth < 8
            && (ManagedArrayType.RankOf(key.Name) is var rank and >= 1
                    && HoldsSharedArgument(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] }, depth + 1)
                || key.Arguments.Any(argument => HoldsSharedArgument(argument, depth + 1)));

    /// <summary>
    /// 键的名字写着一个泛型方法实例：共享后缀（<c>_object</c> / <c>&lt;object&gt;</c>），或以 <c>&lt;实参&gt;</c> 收尾（编译器生成的
    /// <c>&lt;Start&gt;d__5</c> 一类以 <c>&lt;</c> 开头、不以 <c>&gt;</c> 收尾，不算）。
    /// </summary>
    private static bool NamesGenericInstance(string name) =>
        !string.Equals(StripSharedSuffix(name), name, StringComparison.Ordinal)
        || name.EndsWith('>') && name.IndexOf('<', StringComparison.Ordinal) > 0;

    internal static string StripSharedSuffix(string name)
    {
        if (name.EndsWith("<object>", StringComparison.Ordinal) && name.Length > 8)
        {
            return name[..^8];
        }

        if (name.EndsWith("_object_", StringComparison.Ordinal) && name.Length > 8)
        {
            return name[..^8];
        }

        return name.EndsWith("_object", StringComparison.Ordinal) && name.Length > 7
            ? name[..^7]
            : name;
    }

    /// <summary>
    /// 方法的定义名：去掉末尾的实例化实参表（script.json 把共享实例写成 <c>OrderBy&lt;KeyValuePair&lt;object, object&gt;, object&gt;</c>）
    /// 与反引号 arity（<c>OrderBy`2</c>）。判断两处说的是不是同一个泛型方法定义时只比这个名字。
    /// </summary>
    internal static string MethodDefinitionName(string name)
    {
        var trimmed = StripSharedSuffix(name);
        if (trimmed.EndsWith('>'))
        {
            var depth = 0;
            for (var index = trimmed.Length - 1; index > 0; index--)
            {
                depth += trimmed[index] switch { '>' => 1, '<' => -1, _ => 0 };
                if (depth == 0)
                {
                    trimmed = trimmed[..index];
                    break;
                }
            }
        }

        var tick = trimmed.LastIndexOf('`');
        return tick > 0 && tick + 1 < trimmed.Length && trimmed.AsSpan(tick + 1).IndexOfAnyExceptInRange('0', '9') < 0
            ? trimmed[..tick]
            : trimmed;
    }

    private static bool HasSharedObjectSuffix(string? name) =>
        !string.IsNullOrEmpty(name)
        && (name.EndsWith("<object>", StringComparison.Ordinal)
            || name.EndsWith("_object_", StringComparison.Ordinal)
            || name.EndsWith("_object", StringComparison.Ordinal));

    private static bool IsInstantiate(SemanticExpression.Call call) =>
        string.Equals(
            StripSharedSuffix(call.Method?.Name ?? call.DisplayName),
            "Instantiate",
            StringComparison.Ordinal);

    /// <summary>
    /// Unity <c>T Instantiate&lt;T&gt;(T original, …)</c>。共享实例常常落成
    /// <c>Instantiate&lt;Component&gt;</c>，T 以第一个实参的类型为准。
    /// </summary>
    private static TypeKey? InstantiateWitness(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (!IsInstantiate(call) || call.Arguments.IsDefaultOrEmpty)
        {
            return null;
        }

        // 第一个形参的类型写死了（`ResTools.Instantiate<T>(Transform parent, string path)`）：它的实参说明不了 T。
        if (!call.ParameterTypes.IsDefaultOrEmpty
            && call.ParameterTypes[0] is TypeConstraint.ManagedReference { Type: { } declared }
            && !IsTypeParameter(declared)
            && !IsSystemObject(declared))
        {
            return null;
        }

        var argument = SemanticDefinitions.Deref(call.Arguments[0], definitions);
        return ConcreteWitness(ManagedType(argument.Type));
    }

    /// <summary>
    /// LINQ 的 TSource 是序列元素，不是 <c>List&lt;T&gt;</c> 本身。
    /// <c>HasComponent&lt;T&gt;(GameObject)</c> 的 T 也不是那个 GameObject 实参。
    /// </summary>
    private static TypeKey? CollectionElementWitness(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<int, TypeKey> witnesses)
    {
        if (!IsLinqSourceQuery(call))
        {
            return null;
        }

        var sequence = call.Receiver
            ?? (call.Arguments.Length > 0 ? call.Arguments[0] : null);
        if (sequence is not null && CollectionElement(ManagedType(sequence.Type)) is { } fromSequence)
        {
            return fromSequence;
        }

        // Static LINQ calls carry the element witness in the predicate even when
        // the source List/IEnumerable was emitted as an open shared-generic type.
        // The lambda is a fact from metadata, not a guessed target.
        foreach (var argument in call.Arguments.Skip(call.Receiver is null ? 1 : 0))
        {
            if (argument is SemanticExpression.Local local
                && witnesses.TryGetValue(local.Id, out var fromDelegate))
            {
                return fromDelegate;
            }

            var predicate = SemanticDefinitions.Deref(argument, definitions);
            if (predicate is not SemanticExpression.Lambda { Parameters: { Length: 1 } parameters })
            {
                continue;
            }

            if (ConcreteWitness(ManagedType(parameters[0].Type)) is { } fromPredicate)
            {
                return fromPredicate;
            }
        }

        return null;
    }

    /// <summary>
    /// <c>list.Find / list[i]</c> 的元素类型。接收者常是丢掉 T 的
    /// <c>List`1</c>，T 从 <c>GetRecords&lt;T&gt;</c> 的方法实参、谓词
    /// lambda 的参数类型，或调用自己的泛型实参恢复。不绑某个游戏 API。
    /// </summary>
    internal static TypeKey? RecoverCollectionElement(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var methodName = call.Method?.Name ?? call.DisplayName ?? "";
        if (call.Receiver is null
            || !IsCollectionElementMethod(methodName))
        {
            return null;
        }

        var receiver = SemanticDefinitions.Deref(call.Receiver, definitions);
        return InstanceCollectionElement(ManagedType(receiver.Type), methodName)
            ?? InstanceCollectionElement(ManagedType(call.Receiver.Type), methodName)
            ?? TypeArgumentOf(receiver)
            ?? TypeArgumentOf(call)
            ?? PredicateElement(call, definitions);
    }

    private static TypeKey? TypeArgumentOf(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Call call)
        {
            return null;
        }

        if (call.Method is { Arguments.Length: 1 } method
            && ConcreteWitness(method.Arguments[0]) is { } fromMethod)
        {
            return fromMethod;
        }

        return TryParseSingleTypeArgument(call.Method?.Name)
            ?? TryParseSingleTypeArgument(call.DisplayName)
            ?? CollectionElement(ManagedType(call.Type));
    }

    private static TypeKey? PredicateElement(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (call.Arguments.IsDefaultOrEmpty)
        {
            return null;
        }

        var argument = SemanticDefinitions.Deref(call.Arguments[0], definitions);
        if (argument is SemanticExpression.Lambda { Parameters: { Length: 1 } parameters }
            && ConcreteWitness(ManagedType(parameters[0].Type)) is { } fromLambda)
        {
            return fromLambda;
        }

        return CollectionElement(ManagedType(argument.Type))
            ?? (argument.Type is TypeConstraint.ManagedReference { Type: { } predicate }
                && predicate.Arguments.Length == 1
                    ? ConcreteWitness(predicate.Arguments[0])
                    : null);
    }

    /// <summary>
    /// <c>GetRecords&lt;Country_Record&gt;</c> / <c>Foo&lt;T&gt;</c> 名字里的单实参。
    /// object / T 不是证据。
    /// </summary>
    internal static TypeKey? TryParseSingleTypeArgument(string? name)
    {
        if (string.IsNullOrEmpty(name))
        {
            return null;
        }

        var open = name.LastIndexOf('<');
        var close = name.LastIndexOf('>');
        if (open < 0 || close <= open + 1)
        {
            return null;
        }

        var inner = name[(open + 1)..close];
        if (inner.Contains(',', StringComparison.Ordinal)
            || inner is "object" or "Object" or "T" or "T1" or "T2")
        {
            return null;
        }

        var dot = inner.LastIndexOf('.');
        var typeName = dot >= 0 ? inner[(dot + 1)..] : inner;
        var ns = dot >= 0 ? inner[..dot] : "";
        return typeName.Length == 0
            ? null
            : ConcreteWitness(new TypeKey("", ns, typeName));
    }

    /// <summary>
    /// 实例元素访问方法（如 <c>get_Item</c>、<c>Find</c>、<c>Pop</c>、<c>Dequeue</c>）在接收者容器上的返回值元素类型：
    /// 单参序列与数组上等于序列元素类型，双参字典（<c>Dictionary&lt;TKey, TValue&gt;</c> 等）的 <c>get_Item</c> 返回 <c>TValue</c>（绝非 <c>KeyValuePair</c>）。
    /// </summary>
    private static TypeKey? InstanceCollectionElement(TypeKey? type, string methodName)
    {
        if (type is not { } key)
        {
            return null;
        }

        if (key.Arguments.Length == 2 && IsDictionaryLike(key))
        {
            var bare = StripSharedSuffix(methodName);
            var dot = bare.LastIndexOf('.');
            if (dot >= 0)
            {
                bare = bare[(dot + 1)..];
            }

            return bare == "get_Item" ? ConcreteWitness(key.Arguments[1]) : null;
        }

        return CollectionElement(key);
    }

    internal static TypeKey? CollectionElement(TypeKey? type)
    {
        if (type is not { } key)
        {
            return null;
        }

        if (key.Name.EndsWith("[]", StringComparison.Ordinal) && key.Name.Length > 2)
        {
            return ConcreteWitness(key with { Name = key.Name[..^2], GenericArguments = default });
        }

        if (key.Arguments.Length == 2 && IsDictionaryLike(key))
        {
            var k = key.Arguments[0];
            var v = key.Arguments[1];
            if (ConcreteWitness(k) is not null || ConcreteWitness(v) is not null)
            {
                var coreLib = TypeKey.IsCoreLibAssembly(key.Assembly) ? key.Assembly : "mscorlib.dll";
                return new TypeKey(coreLib, "System.Collections.Generic", "KeyValuePair`2", [k, v]);
            }

            return null;
        }

        return key.Arguments.Length == 1 && IsEnumerableLike(key)
            ? ConcreteWitness(key.Arguments[0])
            : null;
    }

    private static bool IsDictionaryLike(TypeKey type)
    {
        var name = type.Name;
        var tick = name.IndexOf('`');
        var stem = tick >= 0 ? name[..tick] : name;
        return stem is "Dictionary"
            or "IDictionary"
            or "IReadOnlyDictionary"
            or "SortedDictionary"
            or "SortedList"
            or "ConcurrentDictionary";
    }

    private static SemanticExpression.Call? CloseConstructedContainer(
        SemanticExpression.Call call)
    {
        if (call.Method is not { Arguments.Length: 1 } method
            || ConcreteWitness(method.Arguments[0]) is not { } argument
            || TryCloseContainer(call.Type, argument, call.Evidence) is not { } closed)
        {
            return null;
        }

        return call with { Type = closed };
    }

    /// <summary>
    /// <c>List&lt;T&gt;.Find / get_Item</c> 在共享实例上声明返回 object。
    /// 接收者已经是 <c>List&lt;T&gt;</c> 时，元素类型就是 T。
    /// </summary>
    private static SemanticExpression.Call? CloseCollectionInstance(
        SemanticExpression.Call call,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        if (call.Receiver is null || IsPreservedReturn(call.Type))
        {
            return null;
        }

        var methodName = call.Method?.Name ?? call.DisplayName ?? "";
        if (!IsCollectionElementMethod(methodName))
        {
            return null;
        }

        var element = RecoverCollectionElement(call, definitions);
        if (element is not { } recovered)
        {
            return null;
        }

        var receiver = SemanticDefinitions.Deref(call.Receiver, definitions);

        if (TryCloseContainer(call.Type, recovered, call.Evidence) is { } closed)
        {
            return call with { Type = closed };
        }

        if (ManagedType(call.Type) is { } returned
            && !IsSystemObject(returned)
            && !IsTypeParameter(returned))
        {
            return null;
        }

        if (call.Method is { } callee
            && callee.DeclaringType is { Name.Length: > 0 } declaring
            && !IsEnumerableLike(declaring)
            && CollectionElement(declaring) is null)
        {
            return null;
        }

        var receiverType = ManagedType(receiver.Type) ?? ManagedType(call.Receiver.Type);
        return call with
        {
            Type = new TypeConstraint.ManagedReference(recovered, call.Evidence),
            Method = call.Method is { } key
                ? key with
                {
                    DeclaringType = ClosedCollectionHost(key.DeclaringType, receiverType, recovered)
                }
                : call.Method
        };
    }

    /// <summary>
    /// 共享泛型的 <c>Find / get_Item</c> 经常只剩方法名，声明类型是空的。
    /// 主机用接收者上已经收好的 <c>List&lt;T&gt;</c>，不能因为 DeclaringType
    /// 空白就把这次调用丢掉。
    /// </summary>
    private static TypeKey ClosedCollectionHost(
        TypeKey declaring,
        TypeKey? receiverType,
        TypeKey element)
    {
        if (IsEnumerableLike(declaring))
        {
            return declaring with { GenericArguments = [element] };
        }

        if (receiverType is { } host
            && (IsEnumerableLike(host) || CollectionElement(host) is not null))
        {
            return host;
        }

        return declaring;
    }

    internal static bool IsCollectionElementMethod(string name)
    {
        var last = name.LastIndexOf('.');
        var stem = last >= 0 ? name[(last + 1)..] : name;
        var tick = stem.IndexOf('`');
        if (tick >= 0)
        {
            stem = stem[..tick];
        }

        return stem is "Find"
            or "FindLast"
            or "First"
            or "FirstOrDefault"
            or "Last"
            or "LastOrDefault"
            or "Single"
            or "SingleOrDefault"
            or "ElementAt"
            or "get_Item";
    }

    internal static bool IsEnumerableLike(TypeKey type)
    {
        var name = type.Name;
        var tick = name.IndexOf('`');
        var stem = tick >= 0 ? name[..tick] : name;
        return stem is "List"
            or "IEnumerable"
            or "IList"
            or "ICollection"
            or "IReadOnlyList"
            or "IReadOnlyCollection"
            or "HashSet"
            or "IQueryable";
    }

    private static TypeKey? EnclosingTypeParameter(MethodKey enclosing, SemanticExpression.Call call)
    {
        if (!IsSharedGenericContext(enclosing)
            || IsLinqSourceQuery(call)
            || (!IsSharedObjectInstantiation(call)
                && !HasTypeParameterArgument(call)
                && !IsOpenGenericQuery(call)))
        {
            return null;
        }

        return new TypeKey(string.Empty, string.Empty, "T");
    }

    private static bool IsSharedGenericContext(MethodKey method) =>
        method.GenericArity > 0
        || HasSharedObjectSuffix(method.Name)
        || HasSharedObjectSuffix(method.DeclaringType.Name)
        || (method.IsConstructed && method.Arguments.All(IsSystemObject));

    private static bool HasTypeParameterArgument(SemanticExpression.Call call) =>
        call.Method is { } method
        && method.IsConstructed
        && method.Arguments.Any(IsTypeParameter);

    /// <summary>
    /// LINQ 运算是 <c>Enumerable</c> 上的静态扩展方法：有接收者的实例调用不是它，哪怕同名
    /// （<c>sb.Append('\n')</c> 对 <c>Enumerable.Append&lt;T&gt;</c>，否则会补出 <c>sb.Append&lt;StringBuilder&gt;</c>）。
    /// </summary>
    private static bool IsLinqSourceQuery(SemanticExpression.Call call) =>
        call.Receiver is null
        && IsLinqSourceName(StripSharedSuffix(call.Method?.Name ?? call.DisplayName));

    private static bool IsLinqSourceName(string name) =>
        IsSequenceReturningQuery(name) || IsElementReturningQuery(name);

    internal static bool IsSequenceReturningQuery(string? name)
    {
        name = StripSharedSuffix(name ?? "");
        return name is "Where"
            or "Select"
            or "SelectMany"
            or "Take"
            or "Skip"
            or "Distinct"
            or "Concat"
            or "Cast"
            or "OfType"
            or "Reverse"
            or "DefaultIfEmpty"
            or "AsEnumerable"
            or "Append"
            or "Prepend"
            or "Union"
            or "Intersect"
            or "Except"
            or "SkipWhile"
            or "TakeWhile"
            or "OrderBy"
            or "OrderByDescending"
            or "ThenBy"
            or "ThenByDescending";
    }

    private static bool IsMultiArityLinqQuery(string name) =>
        name is "Select"
            or "SelectMany"
            or "OrderBy"
            or "OrderByDescending"
            or "ThenBy"
            or "ThenByDescending"
            or "GroupBy"
            or "Join"
            or "GroupJoin"
            or "Zip"
            or "Aggregate"
            or "ToDictionary"
            or "ToLookup";

    private static bool IsElementReturningQuery(string name) =>
        name is "First"
            or "FirstOrDefault"
            or "Last"
            or "LastOrDefault"
            or "Single"
            or "SingleOrDefault"
            or "ElementAt"
            or "ElementAtOrDefault";

    internal static TypeKey EnumerableOf(TypeKey element) =>
        new("mscorlib.dll", "System.Collections.Generic", "IEnumerable`1", [element]);

    internal static bool IsTypeParameter(TypeKey type) =>
        string.IsNullOrEmpty(type.Namespace)
        && (type.Name == "T"
            || type.Name.Length > 1
                && type.Name[0] == 'T'
                && type.Name[1..].All(char.IsDigit));

    internal static bool HasOpenGenericArgument(TypeKey type) =>
        type.IsConstructed
        && type.Arguments.Any(argument => IsSystemObject(argument) || IsTypeParameter(argument));

    internal static TypeKey ReplaceOpenArgument(TypeKey type, TypeKey replacement) =>
        type with
        {
            GenericArguments = [.. type.Arguments.Select(argument =>
                IsSystemObject(argument) || IsTypeParameter(argument) ? replacement : argument)]
        };

    private static bool IsPreservedReturn(TypeConstraint type) =>
        type is TypeConstraint.Integer
            or TypeConstraint.Float
            or TypeConstraint.Enum
        || type is TypeConstraint.ManagedValue { Type.Namespace: "System", Type.Name: "Void" };

    /// <summary>
    /// 存进字段/局部的声明类型。Unity 的 <c>GetComponentsInChildren&lt;T&gt;</c>
    /// 返回 <c>T[]</c>，字段类型是数组时 T 是元素，不是数组本身。
    /// </summary>
    /// <summary>
    /// 使用点说的是 LINQ 查询的结果。序列查询（Where / Distinct …）的结果是 <c>IEnumerable&lt;TSource&gt;</c>，T 只能是它的元素；
    /// 取不出够格的元素（没解出实参、元素是 object / UnityEngine.Object）就什么也没说——把整个序列当 T 会写成
    /// <c>Distinct&lt;IEnumerable&lt;Object&gt;&gt;</c>（I2 Localize）。取元素的查询（First …）的结果就是 TSource。
    /// </summary>
    private static TypeKey? LinqWitness(SemanticExpression.Call call, TypeKey? use) =>
        IsSequenceReturningQuery(call.Method?.Name ?? call.DisplayName)
            ? CollectionElement(use)
            : RefineFromStorage(use, call);

    private static TypeKey? RefineFromStorage(TypeConstraint stored, SemanticExpression.Call call) =>
        RefineFromStorage(ManagedType(stored), call);

    private static TypeKey? RefineFromStorage(TypeKey? stored, SemanticExpression.Call call)
    {
        if (stored is not { } key)
        {
            return null;
        }

        if (IsArrayReturningQuery(call)
            && key.Name.EndsWith("[]", StringComparison.Ordinal)
            && key.Name.Length > 2)
        {
            return ConcreteWitness(key with { Name = key.Name[..^2] });
        }

        return ConcreteWitness(ReturnWitness(call, key));
    }

    /// <summary>
    /// 使用点见证的是整颗返回值。返回本身就是 T（擦成 object / 类型形参）时见证就是 T；返回是装着 T 的数组或泛型类型
    /// （<c>T[]</c>、<c>List`1</c>、<c>List&lt;object&gt;</c>）时，只有见证是同一形状才说得出 T，取对应位置上的那个类型——
    /// VoodooSauce.GetItemsOrDefaults 的结果存进 <c>List&lt;object&gt;</c> 曾写成 <c>GetItemsOrDefaults&lt;List&lt;object&gt;&gt;</c>。
    /// 形状对不上（不是同一个定义、装 T 的位置不止一处）就什么也没说。
    /// </summary>
    private static TypeKey? ReturnWitness(SemanticExpression.Call call, TypeKey? use) =>
        use is { } witness && ManagedType(call.Type) is { } returned ? Unify(returned, witness, 0) : use;

    private static TypeKey? Unify(TypeKey returned, TypeKey witness, int depth)
    {
        if (depth > 4 || IsSystemObject(returned) || IsTypeParameter(returned) || !IsGenericShape(returned))
        {
            // 顶层：返回本身就是 T，见证照旧整颗用。下降到元素 / 实参之后取出来的要够格：
            // 擦除的 Object[] 里取出的 Object 什么也没说，不能挡住后面按外层类型形参兜底（Singleton 的 FindObjectsByType<T>）。
            return depth == 0 ? witness : ConcreteWitness(witness);
        }

        if (returned.Name.EndsWith("[]", StringComparison.Ordinal))
        {
            return witness.Name.EndsWith("[]", StringComparison.Ordinal) && witness.Name.Length > 2
                ? Unify(returned with { Name = returned.Name[..^2] }, witness with { Name = witness.Name[..^2] }, depth + 1)
                : null;
        }

        if (!TypeKey.SameDefinition(returned, witness) || witness.Arguments.Length == 0)
        {
            return null;
        }

        // 没解出实参的定义（List`1）：每个位置都可能是 T；解出了的（List<object>）只有擦掉的位置是。
        int[] slots = returned.Arguments.Length == 0
            ? [.. Enumerable.Range(0, witness.Arguments.Length)]
            : [.. Enumerable.Range(0, Math.Min(returned.Arguments.Length, witness.Arguments.Length))
                .Where(index => HoldsSharedArgument(returned.Arguments[index], 0))];
        return slots is [var slot]
            ? returned.Arguments.Length == 0 ? ConcreteWitness(witness.Arguments[slot]) : Unify(returned.Arguments[slot], witness.Arguments[slot], depth + 1)
            : null;
    }

    private static bool IsGenericShape(TypeKey type) =>
        type.Name.EndsWith("[]", StringComparison.Ordinal) && type.Name.Length > 2
        || type.Name.Contains('`', StringComparison.Ordinal);

    /// <summary>
    /// Unity 把 <c>GetComponents&lt;T&gt;</c> 收成共享实例 <c>GetComponents&lt;object&gt;</c>
    /// 或干脆不带 method inst。名字仍是那次查询，T 只能从使用点恢复。
    /// </summary>
    internal static bool IsOpenGenericQuery(SemanticExpression expression) =>
        expression is SemanticExpression.Call call
        && IsGenericQueryName(StripSharedSuffix(call.Method?.Name ?? call.DisplayName))
        && !HasConcreteMethodArgument(call)
        && !HasStatedArguments(call)
        && IsQueryArity(call);

    private static bool IsRefinableSharedQuery(SemanticExpression expression) =>
        IsSharedObjectInstantiation(expression)
        || IsOpenGenericQuery(expression)
        || IsArrayConfusedQuery(expression);

    /// <summary>
    /// <c>GetComponents&lt;T&gt;</c> 返回 <c>T[]</c>。method inst 若已经是
    /// <c>U[]</c> 且结果类型也是 <c>U[]</c>，T 被收成了返回类型，应剥掉一层。
    /// </summary>
    private static bool IsArrayConfusedQuery(SemanticExpression expression) =>
        expression is SemanticExpression.Call call
        && !HasStatedArguments(call)
        && ConfusedArrayQueryElement(call) is not null;

    private static TypeKey? ConfusedArrayQueryElement(SemanticExpression.Call call)
    {
        if (!IsArrayReturningQuery(call)
            || call.Method is not { Arguments.Length: 1 } method)
        {
            return null;
        }

        var argument = method.Arguments[0];
        if (!argument.Name.EndsWith("[]", StringComparison.Ordinal)
            || argument.Name.Length <= 2)
        {
            return null;
        }

        return argument with { Name = argument.Name[..^2] };
    }

    private static SemanticExpression StripConfusedArrayQueryArgument(
        SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Call call
            || call.Method is not { } method
            || ConfusedArrayQueryElement(call) is not { } element)
        {
            return expression;
        }

        return call with { Method = method with { GenericArguments = [element] } };
    }

    /// <summary>
    /// MethodInfo 已经带上 T 时，名字里残留的 <c>&lt;object&gt;</c> / <c>_object_</c>
    /// 只是共享入口印记。不能走 <see cref="TryRefine"/>：赋值局部的 <c>Object[]</c>
    /// 会把已经落地的 T 盖掉。
    /// </summary>
    private static SemanticExpression StripLeftoverSharedSuffix(
        SemanticExpression expression,
        ref int folded)
    {
        if (expression is not SemanticExpression.Call call
            || !(HasConcreteMethodArgument(call) || HasStatedArguments(call))
            || (!HasSharedObjectSuffix(call.Method?.Name)
                && !HasSharedObjectSuffix(call.DisplayName)))
        {
            return expression;
        }

        folded++;
        var method = call.Method is { } key
            ? key with { Name = StripSharedSuffix(key.Name) }
            : call.Method;
        return call with
        {
            Method = method,
            DisplayName = StripSharedSuffix(call.DisplayName)
        };
    }

    /// <summary>方法实例恰好一个实参、而且是类型形参：隐藏 <c>MethodInfo*</c> 写明的、实例化在调用方类型形参上的那个 T。</summary>
    private static TypeKey? StatedTypeParameter(SemanticExpression.Call call) =>
        call.Method is { Arguments: [var only] } && IsTypeParameter(only) ? only : null;

    private static bool HasConcreteMethodArgument(SemanticExpression.Call call) =>
        call.Method is { } method
        && method.IsConstructed
        && method.Arguments.Any(argument => ConcreteWitness(argument) is not null);

    /// <summary>
    /// 泛型查询只有 this，或再加一个 <c>includeInactive</c>。带 <c>Type</c> 的非泛型
    /// 重载不能收成 <c>GetComponents&lt;T&gt;</c>。
    /// </summary>
    private static bool IsQueryArity(SemanticExpression.Call call) =>
        call.Arguments.IsDefaultOrEmpty
        || call.Arguments.Length == 1 && IsInactiveFlag(call.Arguments[0]);

    private static bool IsInactiveFlag(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: bool }
        || expression is SemanticExpression.Constant { Value: byte or sbyte or short or ushort or int or uint or long or ulong }
            && SemanticConstants.TryInt64(expression, out var flag)
            && flag is 0 or 1
        || expression.Type is TypeConstraint.Integer { Width: 1 };

    private static bool IsGenericQueryName(string name) =>
        name is "GetComponent"
            or "GetComponents"
            or "GetComponentInChildren"
            or "GetComponentsInChildren"
            or "GetComponentInParent"
            or "GetComponentsInParent"
            or "AddComponent"
            or "FindObjectOfType"
            or "FindObjectsOfType"
            or "FindObjectsByType"
            or "FindFirstObjectByType"
            or "FindAnyObjectByType";

    private static bool IsArrayReturningQuery(SemanticExpression.Call call) =>
        IsArrayReturningQuery(call.Method?.Name ?? call.DisplayName);

    internal static bool IsArrayReturningQuery(string? name)
    {
        name = StripSharedSuffix(name ?? "");
        return name is "GetComponents"
            or "GetComponentsInChildren"
            or "GetComponentsInParent"
            or "FindObjectsOfType"
            or "FindObjectsByType";
    }

    internal static TypeKey? ConcreteWitness(TypeKey? type)
    {
        if (type is not { } key
            || string.IsNullOrEmpty(key.Name)
            // Open generic parameters are not witnesses.  Treating `T` as a
            // concrete type lets a shared-generic fallback close an interface
            // as IEnumerable<T>, which then poisons get_Current/field typing
            // and leaves an Unknown local in otherwise recoverable code.
            || IsTypeParameter(key)
            // A backtick definition without arguments is equally open.  It is
            // common in stripped script metadata (List`1/IEnumerable`1) and
            // must not outrank a concrete predicate/field witness.
            || key.Name.Contains('`', StringComparison.Ordinal) && key.Arguments.Length == 0
            || IsSystemObject(key)
            || IsUnityObject(key))
        {
            return null;
        }

        return key;
    }

    private static TypeKey? ManagedType(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => key,
        TypeConstraint.ManagedValue managed => managed.Type,
        _ => null
    };

    internal static bool IsSystemObject(TypeKey type) =>
        string.Equals(type.Name, "Object", StringComparison.Ordinal)
        && string.Equals(type.Namespace, "System", StringComparison.Ordinal);

    internal static bool IsUnityObject(TypeKey type) =>
        string.Equals(type.Name, "Object", StringComparison.Ordinal)
        && string.Equals(type.Namespace, "UnityEngine", StringComparison.Ordinal);
}
