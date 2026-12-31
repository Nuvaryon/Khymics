using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.JointSolver;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 调用在泛型实例上时，按接收者的静态类型重新代换被调方法的签名。
///
/// il2cpp 让同形的实例化共享一份代码：<c>Dictionary&lt;MESSAGE_LANGUAGE, string&gt;</c> 走的是枚举键擦成 int、
/// 引用值擦成 object 的那份，调用点带来的形参类型也就是擦过的 <c>int</c> / <c>object</c>。发射层照它给实参补
/// <c>(int)lang</c>，而源码里那张表的 TKey 是枚举——编译不过（CS1503）。接收者（字段、局部）的静态类型带着
/// 真实实参，被调方法声明在这个泛型定义上时，把形参 / 返回类型里的 VAR 换成这些实参，就是源码看到的签名。
/// 判据只用 metadata 的签名与类型实参；被调方法不是声明在接收者类型定义上（继承来的）时不动。
/// 返回类型只在调用自己的类型是擦过的弱类型（未知 / object / 无键引用）时才换。
/// </summary>
public static class GenericReceiverSignatureTyping
{
    /// <summary>
    /// 帧分析之前那一次：只纠正记错了实例的返回类型（相同代码折叠，见 <see cref="IsOtherInstanceOf"/>）。帧引擎按它算字段，错了就全错。
    /// 擦过的、开放的不在这里定：调用过早定成结构体，帧拷贝会把 sret 临时量和循环里的枚举器拆成两个变量，落地点复用那段栈存异常对象也会被写成字段。
    /// </summary>
    public static SemanticMethod CorrectRecordedInstances(SemanticMethod method, IMethodReturnTypeLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        return Solve(method, lookup, recordedOnly: true);
    }

    private static SemanticMethod CorrectRecordedInstancesOnce(SemanticMethod method, IMethodReturnTypeLookup lookup)
    {
        var changed = false;
        var retyped = new Dictionary<SemanticExpression, TypeConstraint>(ReferenceEqualityComparer.Instance);
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is not SemanticExpression.Call { Method: { } callee, Receiver: { } receiver, Type: var had } call
                || ConstructedType(receiver.Type) is not { } receiverType
                || !TypeKey.SameDefinition(callee.DeclaringType, receiverType))
            {
                return expression;
            }

            if (lookup.MethodReturnType(callee with { DeclaringType = receiverType }) is { } returned
                && IsOtherInstanceOf(had, returned)
                // 两边只差共享占位：那是共享实现的擦除，不是记错了实例，留到后面定型。
                && !IsSharedInstanceOf(had, returned))
            {
                var rewritten = call with { Type = returned };
                retyped[rewritten] = had;
                changed = true;
                return rewritten;
            }

            return expression;
        });
        if (!changed)
        {
            return method;
        }

        return Holders(result, retyped);
    }

    public static SemanticMethod Apply(SemanticMethod method, IMethodReturnTypeLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        return Solve(method, lookup, recordedOnly: false);
    }

    private static SemanticMethod Solve(SemanticMethod method, IMethodReturnTypeLookup lookup, bool recordedOnly)
    {
        var result = UnifiedJointSolver.SolveRewrite(method, current => Step(current, lookup, recordedOnly),
            sharedWorklist: null, cancellationToken: DecompilerCancellation.Current);
        if (result.Termination != JointSolveTermination.FixedPoint)
        {
            result.Method.Diagnostics.Add(new DecompilerDiagnostic(result.DiagnosticCode, DiagnosticSeverity.Warning,
                $"泛型接收者签名求解未收敛，终止原因 {result.Termination}，轮次 {result.Rounds}。"));
        }
        return result.Method;
    }

    internal static SemanticMethod Step(SemanticMethod method, IMethodReturnTypeLookup? lookup, bool recordedOnly = false)
    {
        if (lookup is null) return method;
        return recordedOnly ? CorrectRecordedInstancesOnce(method, lookup)
            : PlaceholderMerges(ApplyOnce(method, lookup));
    }

    /// <summary>
    /// 接收者自己不是泛型，方法声明在别的类型上（<c>class BloomComponent : PostProcessingComponent&lt;BloomModel&gt;</c> 上调基类的 <c>Init(context, T model)</c>）：
    /// 实参要在它的超类型闭包里找。声明就在它自己身上的没有可代换的。
    /// </summary>
    private static TypeKey? OrdinarySubclass(TypeConstraint receiver, MethodKey callee) =>
        receiver switch
        {
            TypeConstraint.ManagedReference { Type: { IsConstructed: false } key }
                when !TypeKey.SameDefinition(callee.DeclaringType, key) => key,
            TypeConstraint.ManagedValue { Type: { IsConstructed: false } key }
                when !TypeKey.SameDefinition(callee.DeclaringType, key) => key,
            _ => null
        };

    /// <summary>
    /// 汇合处的局部：调用换成真实类型之后（<c>Next&lt;GuideId&gt;</c>），几处赋值都是 GuideId，局部自己还按共享签名定成 <c>Int32Enum</c>，
    /// 发射端就两头补转换（<c>Int32Enum x = (Int32Enum)guideId; … ((GuideId)x).ToString()</c>）。赋进来的值里真实类型只有一种时就是它。
    /// 局部定成共享实例也一样：几个 foreach 共用一段栈的枚举器按共享实现定成 <c>Enumerator&lt;Int32Enum, float&gt;</c>，
    /// 赋进来的都是 <c>Enumerator&lt;AttributeType, float&gt;</c>；换了它，以它为接收者的 <c>Current</c>、<c>Key</c> 下一轮才闭合得了。
    /// </summary>
    private static SemanticMethod PlaceholderMerges(SemanticMethod method)
    {
        var values = new Dictionary<int, List<TypeConstraint>>();
        var stillShared = new HashSet<int>();
        foreach (var statement in SemanticMethodWalk.AllStatements(method))
        {
            // 还有一路赋进来的就是这份共享实例：真实实参只是其中一路的，不能算成整个局部的。
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: { } shared } holder, Value: var same }
                && ConstructedType(shared) is not null
                && TypeConstraintShape.Same(shared, same.Type))
            {
                stillShared.Add(holder.Id);
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Type: var declared } local, Value: var value }
                && ((declared is TypeConstraint.ManagedValue or TypeConstraint.Enum) && IsPlaceholderType(declared) && value.Type is TypeConstraint.ManagedValue or TypeConstraint.Enum && !IsPlaceholderType(value.Type) && !IsErased(value.Type)
                    || IsSharedInstanceOf(declared, value.Type)))
            {
                if (!values.TryGetValue(local.Id, out var list))
                {
                    values[local.Id] = list = [];
                }

                list.Add(value.Type);
            }
        }

        var chosen = values
            .Where(pair => !stillShared.Contains(pair.Key) && pair.Value.All(type => TypeConstraintShape.Same(type, pair.Value[0])))
            .ToDictionary(pair => pair.Key, pair => pair.Value[0]);
        if (chosen.Count == 0)
        {
            return method;
        }

        return SemanticExpressionMap.Map(method, expression =>
            expression is SemanticExpression.Local local && chosen.TryGetValue(local.Id, out var type)
                ? local with { Type = type }
                : expression);
    }

    private static SemanticMethod ApplyOnce(SemanticMethod method, IMethodReturnTypeLookup lookup)
    {
        var changed = false;
        var retyped = new Dictionary<SemanticExpression, TypeConstraint>(ReferenceEqualityComparer.Instance);
        var exactResults = new HashSet<SemanticExpression>(ReferenceEqualityComparer.Instance);
        var outLocals = new Dictionary<int, TypeConstraint>();
        var fields = lookup as IInstanceFieldLookup;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            // 数组接收者被细化成具体元素类型后（如 GetComponentsInChildren<Graphic>() 从 __Il2CppFullySharedGenericType[]
            // 细化为 Graphic[]），元素访问 array[i] 仍保留旧的开放 T / FGS 占位时同步细化元素类型，
            // 让接值的局部与后续虚派发（Graphic.material 等）彻底恢复具体类型。
            if (expression is SemanticExpression.ArrayElement { Array: var arrExpr, Type: var elemType } arrayElement
                && arrExpr.Type is TypeConstraint.ManagedReference { Type: { } arrKey }
                && ManagedArrayType.RankOf(arrKey.Name) is var arrRank and >= 1
                && (IsErased(elemType) || IsPlaceholderType(elemType) || SharedGenericUseFolding.MayHoldSharedArgument(elemType)))
            {
                var elemKey = arrKey with { Name = arrKey.Name[..^ManagedArrayType.RankSuffix(arrRank).Length] };
                var closedElem = fields?.IsValueType(elemKey, method.Method.DeclaringType) == true
                    ? ManagedArrayType.ValueConstraintOf(elemKey, arrayElement.Evidence)
                    : (TypeConstraint)new TypeConstraint.ManagedReference(elemKey, arrayElement.Evidence);
                if (!SharedGenericUseFolding.MayHoldSharedArgument(closedElem)
                    && !TypeConstraintShape.Same(closedElem, elemType))
                {
                    changed = true;
                    var typedElem = arrayElement with { Type = closedElem };
                    retyped[typedElem] = elemType;
                    return typedElem;
                }
            }

            // 泛型实例上的字段，类型按接收者的闭合实例从声明重算：共享代码里字段是经 RGCTX 的类记号建的，记号不带实参，类型还是定义里的 T
            // （`ValueTuple`4.Item1: T`），发射端只好写 `(UniTask<T>)((object)tasks.Item1)`。从声明重算，再跑一轮也不会二次代换。
            if (expression is SemanticExpression.Field field
                && JointSolver.InstanceFieldFacts.Bind(field, fields, method.Method.DeclaringType) is { } typedField
                && !ReferenceEquals(typedField, field))
            {
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEARGS") == "1")
                {
                    Console.Error.WriteLine(
                        $"[receiver-field] {field.Key.Name} on {TypeName(field.Receiver!.Type)} {TypeName(field.Type)} → {TypeName(typedField.Type)}");
                }

                changed = true;
                retyped[typedField] = field.Type;
                return typedField;
            }

            if (expression is SemanticExpression.Call generic
                && (WithUsageInstance(generic, lookup)
                    ?? WithMethodArguments(generic, lookup)
                    ?? WithInferredMethodArguments(generic, lookup)
                    ?? WithInferredDeclaringTypeArguments(generic, lookup)) is { } closed)
            {
                changed = true;
                if (!TypeConstraintShape.Same(closed.Type, generic.Type))
                {
                    retyped[closed] = generic.Type;
                }

                return closed;
            }

            // 闭合实例的构造：被调的是共享实现的构造（`ValueTuple<object, Int32Enum>..ctor(object, Int32Enum)`），签名在 T 的位置还写着占位。
            // 形参按这个实例代换：实参里按占位定型的常量才写得出枚举成员（new KeyValuePair<SystemLanguage, string>(10, "English") 的 10 是 Int32Enum），
            // 枚举实参也不会被当成「接到另一种值类型上」再拼一遍（`new ValueTuple<AudioSource, SoundType>(source, soundType)`）。
            // 构造没带签名的（别的趟按字段拼出来的）只在实参里有按占位定型的常量时才补。
            if (expression is SemanticExpression.NewObject { ObjectType: { IsConstructed: true } constructedObject, Members.IsDefault: true } created
                && (!created.ParameterTypes.IsDefaultOrEmpty
                    || created.Arguments.Any(argument => argument is SemanticExpression.Constant && IsPlaceholderType(argument.Type)))
                && ParametersOn(new MethodKey(constructedObject, ".ctor"), constructedObject, lookup) is { } constructor
                && constructor.Length == created.Arguments.Length
                && !SameTypes(created.ParameterTypes, constructor))
            {
                changed = true;
                return created with { ParameterTypes = constructor };
            }
            if (expression is not SemanticExpression.Call
                {
                    Method: { } callee,
                    Receiver: { } receiver
                } call
                || (ConstructedType(receiver.Type) ?? OrdinarySubclass(receiver.Type, callee)) is not { } receiverType)
            {
                return expression;
            }

            // 方法声明在接收者的某个超类型上（IGrouping<K, E> 上调 IEnumerable<E>.GetEnumerator）：按超类型闭包里那个定义的
            // 闭合实例代换。
            var instance = TypeKey.SameDefinition(callee.DeclaringType, receiverType)
                ? receiverType
                : lookup.ClosedSupertype(receiverType, callee.DeclaringType) is { } inherited
                    && TypeKey.SameDefinition(callee.DeclaringType, inherited)
                    ? inherited
                    : (TypeKey?)null;
            if (instance is not { } closedInstance)
            {
                return expression;
            }

            var exact = callee with { DeclaringType = closedInstance };
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_TYPEARGS") == "1")
            {
                Console.Error.WriteLine(
                    $"[receiver-signature] {callee} on {closedInstance}<{string.Join(",", closedInstance.Arguments.Select(argument => argument.Name))}> type={TypeName(call.Type)} returned={(lookup.MethodReturnType(exact) is { } tracedReturn ? TypeName(tracedReturn) : "null")} params={(lookup.MethodParameterTypes(exact) is { } traced ? string.Join(",", traced.Select(TypeName)) : "null")}"
                    + $" had={(call.ParameterTypes.IsDefaultOrEmpty ? "-" : string.Join(",", call.ParameterTypes.Select(TypeName)))}");
            }

            var rewritten = call;
            // 接收者的实参里有本方法自己的类型形参（`self.core` 是 UniTaskCompletionSourceCore<ValueTuple<int, T1, T2>>）：量不出体积也照样代换。
            if (ParametersOn(exact, closedInstance, lookup) is { } parameters
                && parameters.Length == call.Arguments.Length
                && (call.ParameterTypes.IsDefaultOrEmpty || call.ParameterTypes.Length == parameters.Length)
                && !SameTypes(call.ParameterTypes, parameters))
            {
                rewritten = rewritten with { ParameterTypes = parameters };
            }

            // 接收者的闭合实例 + 声明的返回类型是元数据事实。调用自带的类型来自这段机器码在 script.json 里的记录：相同代码折叠（ICF）后
            // Dictionary<int, X>.GetEnumerator 的地址记在 Dictionary<int, int> 名下，同一定义的别的实参都不算数。
            var resolvedReturn = ReturnOn(exact, closedInstance, lookup);
            if (resolvedReturn is { } returned
                && (IsErased(call.Type) || IsPlaceholderType(call.Type) || IsSharedInstanceOf(call.Type, returned) || IsOpenDefinitionOf(call.Type, returned) || IsOtherInstanceOf(call.Type, returned)
                    || FromOtherInstance(call.Type, returned, closedInstance, exact, lookup))
                && !IsErased(returned)
                && returned is not TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } })
            {
                rewritten = rewritten with { Type = returned };
            }

            if (resolvedReturn is { } closedResult && TypeConstraintShape.Same(rewritten.Type, closedResult))
            {
                exactResults.Add(rewritten);
            }

            if (ReferenceEquals(rewritten, call))
            {
                return expression;
            }

            changed = true;
            if (!ReferenceEquals(rewritten.Type, call.Type))
            {
                retyped[rewritten] = call.Type;
            }

            // out / ref 形参代换出了真实类型（`out Int32Enum` 是 `out GuideId`）：只在这里被写的局部跟着换。
            if (!rewritten.ParameterTypes.IsDefaultOrEmpty)
            {
                for (var index = 0; index < rewritten.ParameterTypes.Length && index < rewritten.Arguments.Length; index++)
                {
                    if (rewritten.Arguments[index] is SemanticExpression.Local outLocal
                        && rewritten.ParameterTypes[index] is TypeConstraint.ManagedByRef { Type: { } referent } byRef
                        && (call.ParameterTypes.IsDefaultOrEmpty || call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Type: var shared } && shared is not { } || call.ParameterTypes[index] is TypeConstraint.ManagedByRef { Type: { } was } && IsPlaceholder(was)))
                    {
                        outLocals[outLocal.Id] = lookup is IInstanceFieldLookup fields && fields.IsValueType(referent, method.Method.DeclaringType) == true
                            ? new TypeConstraint.ManagedValue(referent, byRef.Evidence)
                            : new TypeConstraint.ManagedReference(referent, byRef.Evidence);
                    }
                }
            }

            return rewritten;
        });
        if (!changed)
        {
            return FollowExactResults(result, exactResults) is var followed && ReferenceEquals(followed, result) ? method : followed;
        }

        var held = Holders(FollowExactResults(result, exactResults), retyped);
        return outLocals.Count == 0
            ? held
            : SemanticExpressionMap.Map(held, expression =>
                expression is SemanticExpression.Local { Type: var type } local
                && outLocals.TryGetValue(local.Id, out var closed)
                && (IsPlaceholderType(type) || IsErased(type))
                    ? local with { Type = closed }
                    : expression);
    }

    /// <summary>
    /// 声明在闭合实例 <paramref name="closedInstance"/> 上的方法的形参。实例的实参里有本方法自己的类型形参时量不出体积，按在作用域里的形参代换。
    /// </summary>
    private static ImmutableArray<TypeConstraint>? ParametersOn(MethodKey exact, TypeKey closedInstance, IMethodReturnTypeLookup lookup) =>
        lookup.MethodParameterTypes(exact)
        ?? (closedInstance.Arguments.Any(MentionsTypeParameter) ? lookup.MethodParameterTypesInScope(exact) : null);

    private static TypeConstraint? ReturnOn(MethodKey exact, TypeKey closedInstance, IMethodReturnTypeLookup lookup) =>
        lookup.MethodReturnType(exact)
        ?? (closedInstance.Arguments.Any(MentionsTypeParameter) ? lookup.MethodReturnTypeInScope(exact) : null);

    /// <summary>
    /// 方法级类型实参已知的泛型方法（MethodInfo 证出的 <c>Array.IndexOf&lt;KeyCode&gt;</c>）：按它代换声明的形参。共享实现的
    /// C++ 签名在 T 的位置写着共享占位（枚举按底层整数擦成 <c>Int32Enum</c> / <c>int32_t</c>，引用擦成 object），发射端照它补
    /// <c>(Int32Enum[])((object)keyInput)</c>，实参常量也起不出成员名（colordots ColliderButton 的 <c>323</c> 是 <c>KeyCode.Mouse0</c>）。
    /// 只换擦过的那几位，声明的类型本身也是擦除时不动。返回值一样（<c>ToEnumT&lt;ActiveTaskEnum&gt;</c> 的共享实现返回 <c>Int32Enum</c>）。
    /// </summary>
    /// <summary>
    /// 共享泛型方法调用在 LLVM 死实参消除后丢失了隐藏 <c>MethodInfo*</c>（方法键仍停留在 <c>Mount&lt;object&gt;</c>），
    /// 形参表里留着被调方自己的未代换方法类型形参（如 <c>CollectibleProgress&lt;T&gt;</c>）：
    /// 按 ECMA-334 §12.6.3 泛型方法类型推断，将含开放形参的形参与对应实参（及其泛型约束/超类型闭包）统一，
    /// 推出闭合的方法类型实参并重代换形参与返回类型，避免被调方的 <c>T</c> 与调用方第 0 个类型形参撞名。
    /// </summary>
    private static SemanticExpression.Call? WithInferredMethodArguments(SemanticExpression.Call call, IMethodReturnTypeLookup lookup)
    {
        // 已持有元数据 UsageInstance（MethodSpec）的调用已由 WithUsageInstance 按精确实例闭合：
        // 若再对已闭合形参（如 WhenAllPromise<T, T1, ...>）做位置推断，会把外层泛型类的 T/T1/... 误当被调方自己的方法类型形参，
        // 导致 StateTuple.Create<T, T1, ...> 被覆盖回未实例化签名并产生运行时必抛 InvalidCastException 的 `(T1)((object)awaiter)`！
        if (call.UsageInstance is not null
            || call.GenericArgumentsProven
            || call.Method is not { } callee
            || call.ParameterTypes.IsDefaultOrEmpty
            || call.ParameterTypes.Length != call.Arguments.Length)
        {
            return null;
        }

        // 打印在名称中的共享实例可能在任意深度把类型实参擦成 object。
        // 从方法定义取回开放形参，复用下方的统一算法，最后再校验每个被替换的类型。
        var patterns = call.ParameterTypes;
        var printedInstance = false;
        if (!patterns.Any(MentionsTypeParameter))
        {
            // 实参可能只通过唯一的闭合基类或接口匹配形参。先按声明查找共享占位，
            // 待 UnifyKey 完成超类型投影，再对两份形参逐槽核实擦除关系。
            if (callee.IsConstructed || callee.DeclaringType.IsConstructed || callee.Token is null
                || !callee.Name.EndsWith('>') || callee.Name.IndexOf('<') <= 0
                || !patterns.Any(type => UnwrapKey(type) is { } key && !Concrete(key)))
            {
                return null;
            }

            var stem = Stem(callee.Name, out var arity);
            if (arity is not (> 0 and <= 16) || callee.GenericArity != 0 && callee.GenericArity != arity)
            {
                return null;
            }

            callee = callee with { Name = stem, GenericArity = arity.Value };
            var template = callee with
            {
                GenericArguments = [.. Enumerable.Range(0, arity.Value)
                    .Select(i => new TypeKey("", "", i == 0 ? "T" : $"T{i}"))]
            };
            if (lookup.MethodParameterTypesInScope(template) is not { } definition
                || definition.Length != patterns.Length || !definition.Any(MentionsTypeParameter))
            {
                return null;
            }
            patterns = definition;
            printedInstance = true;
        }

        // 只在方法实参缺失（被 LLVM DAE 擦掉隐藏 MethodInfo*）或仍停在共享占位时做泛型方法类型推断；
        // 且当方法实参为空且未带共享后缀时，仅在声明类型本身非泛型且该方法确为泛型定义时触发，避免把声明类型的 T 误当方法类型形参。
        var hasSharedSuffix = SharedGenericUseFolding.StripSharedSuffix(callee.Name) != callee.Name;
        var hasPlaceholderArgs = !callee.Arguments.IsDefaultOrEmpty && callee.Arguments.Any(IsPlaceholder);
        var uninstantiatedOnNonGenericOwner = callee.Arguments.IsDefaultOrEmpty
            && callee.DeclaringType.Arguments.IsDefaultOrEmpty
            && (callee.GenericArity > 0 || callee.Token is null);
        if (!hasSharedSuffix && !hasPlaceholderArgs && !uninstantiatedOnNonGenericOwner)
        {
            return null;
        }

        var inferred = new Dictionary<int, TypeKey>();
        for (var index = 0; index < patterns.Length; index++)
        {
            var paramType = patterns[index];
            if (!MentionsTypeParameter(paramType))
            {
                continue;
            }

            if (!UnifyTypeConstraint(paramType, call.Arguments[index].Type, lookup, inferred))
            {
                return null;
            }
        }

        if (inferred.Count == 0)
        {
            return null;
        }

        var count = inferred.Keys.Max() + 1;
        if (callee.GenericArity > 0 && count != callee.GenericArity)
        {
            return null;
        }

        var args = ImmutableArray.CreateBuilder<TypeKey>(count);
        for (var slot = 0; slot < count; slot++)
        {
            if (!inferred.TryGetValue(slot, out var bound) || IsPlaceholder(bound))
            {
                return null;
            }

            args.Add(bound);
        }

        var cleanName = SharedGenericUseFolding.StripSharedSuffix(callee.Name);
        var closedMethod = callee with { Name = cleanName, GenericArguments = args.MoveToImmutable() };
        var declaredParams = lookup.MethodParameterTypes(closedMethod) ?? lookup.MethodParameterTypesInScope(closedMethod);
        if (declaredParams is not { } parameters || parameters.Length != call.ParameterTypes.Length)
        {
            return null;
        }

        var declaredReturn = lookup.MethodReturnType(closedMethod) ?? lookup.MethodReturnTypeInScope(closedMethod);
        if (printedInstance)
        {
            if (declaredReturn is null
                || !TypeConstraintShape.Same(call.Type, declaredReturn) && !IsSharedInstanceOf(call.Type, declaredReturn))
            {
                return null;
            }

            var refined = false;
            for (var i = 0; i < parameters.Length; i++)
            {
                if (TypeConstraintShape.Same(parameters[i], call.ParameterTypes[i]))
                {
                    continue;
                }
                if (!IsSharedInstanceOf(call.ParameterTypes[i], parameters[i]))
                {
                    return null;
                }
                refined = true;
            }

            if (!refined)
            {
                return null;
            }
        }

        var returned = ResolveSlot(call.Type, declaredReturn);
        return call with
        {
            Method = closedMethod,
            DisplayName = printedInstance ? cleanName : SharedGenericUseFolding.StripSharedSuffix(call.DisplayName),
            ParameterTypes = parameters,
            Type = printedInstance ? declaredReturn! : returned
        };
    }

    /// <summary>
    /// 开放泛型类型上的静态工厂 / 隐式转换方法（如 <c>Span&lt;T&gt;.op_Implicit(T[])</c>、<c>ReadOnlySpan&lt;T&gt;.op_Implicit(T[])</c>、
    /// <c>ArraySegment&lt;T&gt;.op_Implicit(T[])</c>、<c>Nullable&lt;T&gt;.op_Implicit(T)</c>）：被调方法自身非泛型（<c>GenericArity == 0</c>），
    /// 但声明类型停留在未构造定义或共享占位上。将方法定义形参中的声明类型形参槽与实参静态类型统一，闭合声明类型并重算签名与返回类型。
    /// </summary>
    private static SemanticExpression.Call? WithInferredDeclaringTypeArguments(SemanticExpression.Call call, IMethodReturnTypeLookup lookup)
    {
        if (call.Receiver is not null
            || call.UsageInstance is not null
            || call.Arguments.IsDefaultOrEmpty
            || call.Method is not { } callee
            || !callee.Arguments.IsDefaultOrEmpty
            || callee.GenericArity > 0)
        {
            return null;
        }

        var decl = callee.DeclaringType;
        var tick = decl.Name.LastIndexOf('`');
        if (tick <= 0
            || !int.TryParse(decl.Name[(tick + 1)..], out var arity)
            || arity is <= 0 or > 16
            || (decl.IsConstructed && !decl.Arguments.Any(IsPlaceholder)))
        {
            return null;
        }

        var openDecl = new TypeKey(decl.Assembly, decl.Namespace, decl.Name);
        var cleanName = SharedGenericUseFolding.StripSharedSuffix(callee.Name);
        var openCallee = callee with { Name = cleanName, DeclaringType = openDecl };
        var patterns = lookup.MethodParameterTypesInScope(openCallee)
            ?? (!call.ParameterTypes.IsDefaultOrEmpty && call.ParameterTypes.Any(MentionsTypeParameter) ? call.ParameterTypes : default);
        if (patterns.IsDefaultOrEmpty
            || patterns.Length != call.Arguments.Length
            || !patterns.Any(MentionsTypeParameter))
        {
            return null;
        }

        var inferred = new Dictionary<int, TypeKey>();
        for (var index = 0; index < patterns.Length; index++)
        {
            if (!MentionsTypeParameter(patterns[index]))
            {
                continue;
            }

            if (!UnifyTypeConstraint(patterns[index], call.Arguments[index].Type, lookup, inferred))
            {
                return null;
            }
        }

        if (inferred.Count != arity)
        {
            return null;
        }

        var typeArgs = ImmutableArray.CreateBuilder<TypeKey>(arity);
        for (var slot = 0; slot < arity; slot++)
        {
            if (!inferred.TryGetValue(slot, out var bound) || IsPlaceholder(bound))
            {
                return null;
            }

            typeArgs.Add(bound);
        }

        var closedDecl = new TypeKey(decl.Assembly, decl.Namespace, decl.Name, typeArgs.MoveToImmutable());
        var closedMethod = callee with { Name = cleanName, DeclaringType = closedDecl };
        var declaredParams = lookup.MethodParameterTypes(closedMethod) ?? lookup.MethodParameterTypesInScope(closedMethod);
        if (declaredParams is not { } parameters || parameters.Length != call.Arguments.Length)
        {
            return null;
        }

        var declaredReturn = lookup.MethodReturnType(closedMethod) ?? lookup.MethodReturnTypeInScope(closedMethod);
        var returned = ResolveSlot(call.Type, declaredReturn, Concrete(closedDecl));
        return call with
        {
            Method = closedMethod,
            DisplayName = SharedGenericUseFolding.StripSharedSuffix(call.DisplayName),
            ParameterTypes = parameters,
            Type = returned
        };
    }

    private static bool UnifyTypeConstraint(
        TypeConstraint pattern,
        TypeConstraint actual,
        IMethodReturnTypeLookup lookup,
        Dictionary<int, TypeKey> bindings)
    {
        if (UnwrapKey(pattern) is not { } patKey || UnwrapKey(actual) is not { } actKey)
        {
            return false;
        }

        return UnifyKey(patKey, actKey, lookup, bindings);
    }

    private static TypeKey? UnwrapKey(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } r } => r,
        TypeConstraint.ManagedValue { Type: var v } => v,
        TypeConstraint.ManagedByRef { Type: { } b } => b,
        TypeConstraint.Enum { Type: var e } => e,
        TypeConstraint.Integer or TypeConstraint.Float => ManagedArrayType.KeyOf(type),
        _ => null
    };

    private static bool UnifyKey(
        TypeKey pattern,
        TypeKey actual,
        IMethodReturnTypeLookup lookup,
        Dictionary<int, TypeKey> bindings)
    {
        if (PositionalSlot(pattern) is { } slot)
        {
            if (bindings.TryGetValue(slot, out var existing))
            {
                return existing.Equals(actual);
            }

            bindings[slot] = actual;
            return true;
        }

        if (ManagedArrayType.RankOf(pattern.Name) is var rank and >= 1
            && ManagedArrayType.RankOf(actual.Name) == rank)
        {
            var suffixLen = ManagedArrayType.RankSuffix(rank).Length;
            return UnifyKey(
                pattern with { Name = pattern.Name[..^suffixLen] },
                actual with { Name = actual.Name[..^suffixLen] },
                lookup,
                bindings);
        }

        var normPat = PrintedGenericTypeKeys.Normalize(pattern);
        var normAct = PrintedGenericTypeKeys.Normalize(actual);
        if (!TypeKey.SameDefinition(normPat, normAct))
        {
            if (lookup.ClosedSupertype(normAct, normPat) is not { } super
                || !TypeKey.SameDefinition(normPat, super))
            {
                return false;
            }

            normAct = PrintedGenericTypeKeys.Normalize(super);
        }

        if (normPat.Arguments.Length != normAct.Arguments.Length)
        {
            return false;
        }

        for (var i = 0; i < normPat.Arguments.Length; i++)
        {
            if (!UnifyKey(normPat.Arguments[i], normAct.Arguments[i], lookup, bindings))
            {
                return false;
            }
        }

        return true;
    }

    private static int? PositionalSlot(TypeKey key)
    {
        if (!FactDbSemanticAdapters.IsBareTypeParameter(key))
        {
            return null;
        }

        if (FactDbSemanticAdapters.PositionalMethodTypeParameter(key) is { } mSlot)
        {
            return mSlot;
        }

        if (key.Name == "T")
        {
            return 0;
        }

        return key.Name.Length > 1
            && key.Name[0] == 'T'
            && int.TryParse(key.Name[1..], out var parsed)
            && parsed is >= 1 and < 16
                ? parsed
                : null;
    }

    private static SemanticExpression.Call? WithMethodArguments(SemanticExpression.Call call, IMethodReturnTypeLookup lookup)
    {
        if (call.Method is not { } callee
            || (callee.Arguments.IsDefaultOrEmpty && !(call.Receiver is null && callee.DeclaringType.IsConstructed)))
        {
            return null;
        }

        var isProven = call.GenericArgumentsProven
            || (call.Receiver is null && callee.DeclaringType.IsConstructed && callee.Arguments.IsDefaultOrEmpty && Concrete(callee.DeclaringType));
        var declaredReturn = lookup.MethodReturnType(callee) ?? lookup.MethodReturnTypeInScope(callee);
        var returned = ResolveSlot(call.Type, declaredReturn, isProven);
        var declared = lookup.MethodParameterTypes(callee) ?? lookup.MethodParameterTypesInScope(callee);
        var closed = !call.ParameterTypes.IsDefaultOrEmpty
            && declared is { } parameters
            && parameters.Length == call.ParameterTypes.Length
                ? call.ParameterTypes
                    .Select((current, index) => ResolveSlot(current, parameters[index], isProven))
                    .ToImmutableArray()
                : call.ParameterTypes;
        return ReferenceEquals(returned, call.Type) && (closed.IsDefaultOrEmpty || SameTypes(call.ParameterTypes, closed))
            ? null
            : call with { ParameterTypes = closed, Type = returned };

    }

    private static TypeConstraint ResolveSlot(TypeConstraint current, TypeConstraint? declared, bool proven = false)
    {
        // C++ 的 uint16_t 同时承载 char 与 ushort，只有已代入实参的托管签名能区分。
        if (current is TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned, IsCharacter: false }
            && declared is TypeConstraint.Integer { IsCharacter: true })
        {
            return declared;
        }

        return declared is not null && !ErasedSlot(declared)
            && (ErasedSlot(current) || MentionsTypeParameter(current) || IsOpenDefinitionOf(current, declared) || proven && IsSharedInstanceOf(current, declared))
            ? declared
            : current;
    }

    /// <summary>
    /// 调用带着 usage 说的方法实例（<see cref="SemanticExpression.Call.UsageInstance"/>：RGCTX 表项里的 MethodSpec）：形参和返回值按它代换。
    /// 折出调用时形参留的是定义的类型——被调方自己的 <c>T</c> / <c>T1</c>，和调用方（泛型类）自己的类型形参撞名：
    /// <c>StateTuple.Create(this, awaiter)</c> 的实参被转成 <c>(T1)((object)awaiter)</c>，编得过、运行时转换失败。
    /// 返回值只在还带着类型形参 / 擦除时换（别的趟已经定成具体类型的不动）。
    /// 泛型方法的类型实参能不能省：声明类型不是泛型、每个方法类型形参都在定义的某个形参里出现过时由 C# 推断，名字照旧不带实参；
    /// 否则把实参写到方法键上（<c>Convert&lt;TIn, TOut&gt;(TIn x)</c> 的 TOut 推断不出）。
    /// </summary>
    private static SemanticExpression.Call? WithUsageInstance(SemanticExpression.Call call, IMethodReturnTypeLookup lookup)
    {
        if (call.UsageInstance is not { } spec || call.Method is not { } callee
            || !SharedGenericUseFolding.MatchesMethodSpec(callee, spec)
            || call.GenericArgumentsProven && callee.IsConstructed && !callee.Arguments.SequenceEqual(spec.Arguments))
        {
            return null;
        }

        var parameters = lookup.MethodParameterTypesInScope(spec) is { } closed
            && closed.Length == call.Arguments.Length
                ? closed
                : call.ParameterTypes;
        var returned = lookup.MethodReturnTypeInScope(spec) is { } declared
            && (ErasedSlot(call.Type) || MentionsTypeParameter(call.Type) || IsSharedInstanceOf(call.Type, declared))
            ? declared
            : call.Type;
        // 静态方法写出来要带声明类型：泛型类的静态方法按 usage 说的那个实例写（闭包类里调 `WhenAllPromise<T1, T2>.TryInvokeContinuationT1(…)`，
        // 照共享实现的键写成 `WhenAllPromise<object, object>` 的话，实参是 `WhenAllPromise<T1, T2>`，对不上）。
        var named = call.Receiver is null && spec.DeclaringType.IsConstructed
            ? callee with { DeclaringType = spec.DeclaringType }
            : callee;
        // 能不能推断要对着定义的形参看：只在这一次真把签名换掉（或根本没有实参可供推断）时定，换过之后再来一轮就看不出了。
        // 形参里不提 T、只有返回类型提（`MethodCall<T, object> CreateMethodCall<T>(MethodBase)`）时，换掉的只有返回类型，这一次同样要定：
        // 推断不出，类型实参得写出来（否则 CS0411）。
        var replacing = call.Arguments.Length == 0
            || !SameTypes(call.ParameterTypes, parameters)
            || !TypeConstraintShape.Same(returned, call.Type);
        // 方法键已经带实参时，连同整份签名一起闭合。原键可能只记录了共享入口的 object。
        var explicitArguments = spec.IsConstructed && (callee.IsConstructed || replacing && !InferableTypeArguments(spec, call.ParameterTypes));
        if (explicitArguments)
        {
            named = named with { GenericArguments = spec.GenericArguments };
        }

        var proven = call.GenericArgumentsProven || explicitArguments;
        return proven == call.GenericArgumentsProven && TypeConstraintShape.Same(returned, call.Type)
            && (parameters.IsDefaultOrEmpty || SameTypes(call.ParameterTypes, parameters))
            && named.Equals(callee)
                ? null
                : call with { Method = named, ParameterTypes = parameters, Type = returned, GenericArgumentsProven = proven };
    }

    /// <summary>
    /// 方法类型实参都能从实参推断：声明类型不是泛型实例（否则类的 T 与方法的 T 在键上同名，分不清），
    /// 第 k 个方法类型形参（按位置叫 T / T1…）在定义的某个形参类型里出现过。
    /// </summary>
    private static bool InferableTypeArguments(MethodKey spec, ImmutableArray<TypeConstraint> defined)
    {
        if (defined.IsDefaultOrEmpty)
        {
            return false;
        }

        if (spec.DeclaringType.IsConstructed)
        {
            // 双泛型 C<T>.M<U> 的方法级形参使用独立命名空间 TM / TM1…，不与类级 T / T1… 碰撞。
            return Enumerable.Range(0, spec.Arguments.Length).All(position =>
                defined.Any(type => Mentions(type, position == 0 ? "TM" : $"TM{position}")));
        }

        if (Enumerable.Range(0, spec.Arguments.Length).All(position =>
                defined.Any(type => Mentions(type, position == 0 ? "T" : $"T{position}"))))
        {
            return true;
        }

        // 真实元数据名或 1-based T1/T2：收集形参中出现的全部不重复裸类型形参名（区分方法级 TM* 与类级占位）。
        var distinctBare = new HashSet<string>(StringComparer.Ordinal);
        foreach (var type in defined)
        {
            CollectBareTypeParameters(type, distinctBare);
        }

        if (spec.DeclaringType.IsConstructed)
        {
            distinctBare.RemoveWhere(name => !FactDbSemanticAdapters.PositionalMethodTypeParameterName(name).HasValue);
        }

        return distinctBare.Count == spec.Arguments.Length;
    }

    private static void CollectBareTypeParameters(TypeConstraint type, HashSet<string> names)
    {
        var key = type switch
        {
            TypeConstraint.ManagedReference { Type: { } r } => r,
            TypeConstraint.ManagedValue { Type: var v } => v,
            TypeConstraint.ManagedByRef { Type: { } b } => b,
            _ => (TypeKey?)null
        };
        if (key is { } k)
        {
            CollectBareTypeParameters(k, names);
        }
    }

    private static void CollectBareTypeParameters(TypeKey key, HashSet<string> names)
    {
        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            CollectBareTypeParameters(key with { Name = key.Name[..^suffix.Length] }, names);
            return;
        }

        if (FactDbSemanticAdapters.IsBareTypeParameter(key))
        {
            names.Add(key.Name);
        }

        foreach (var arg in key.Arguments)
        {
            CollectBareTypeParameters(arg, names);
        }
    }

    private static bool Mentions(TypeConstraint type, string parameter) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => Mentions(key, parameter),
            TypeConstraint.ManagedValue { Type: var key } => Mentions(key, parameter),
            TypeConstraint.ManagedByRef { Type: { } key } => Mentions(key, parameter),
            _ => false
        };

    private static bool Mentions(TypeKey key, string parameter)
    {
        if (ManagedArrayType.RankOf(key.Name) is var rank and >= 1)
        {
            var suffix = ManagedArrayType.RankSuffix(rank);
            return Mentions(key with { Name = key.Name[..^suffix.Length] }, parameter);
        }

        return FactDbSemanticAdapters.IsBareTypeParameter(key) && key.Name == parameter
            || key.Arguments.Any(argument => Mentions(argument, parameter));
    }

    private static bool MentionsTypeParameter(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => MentionsTypeParameter(key),
            TypeConstraint.ManagedValue { Type: var key } => MentionsTypeParameter(key),
            TypeConstraint.ManagedByRef { Type: { } key } => MentionsTypeParameter(key),
            _ => false
        };

    /// <summary>形参位上共享代码留下的擦除：未知、整数（枚举的底层）、没有类型键的引用、共享占位（object / Int32Enum 一族）或它们的数组。</summary>
    private static bool ErasedSlot(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Unknown or TypeConstraint.Integer or TypeConstraint.ManagedReference { Type: null } => true,
            TypeConstraint.ManagedReference { Type: { } key } => IsPlaceholder(
                ManagedArrayType.RankOf(key.Name) is var rank and >= 1
                    ? key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] }
                    : key),
            TypeConstraint.ManagedValue { Type: var key } => IsPlaceholder(key),
            // 枚举占位认出了底层整数时定成枚举约束（`Int32Enum` + i32）：照样是占位。
            TypeConstraint.Enum { Type: var key } => IsPlaceholder(key),
            _ => false
        };

    /// <summary>
    /// 只由按接收者代换出来的调用结果定义的局部，自己还是同一泛型定义的另一份实例（相同代码折叠：<c>Enumerator&lt;int, bool&gt;.get_Current</c> 记在
    /// <c>&lt;int, int&gt;</c> 名下，别的趟已经把调用改对了，接结果的寄存器还留着 <c>KeyValuePair&lt;int, int&gt;</c>）：局部跟调用走。
    /// 不跟的话它的 <c>Value</c> 是 int，<c>tst x1, #0xff00000000</c> 就读成 <c>(item.Value &amp; 255) != 0</c>。
    /// </summary>
    private static SemanticMethod FollowExactResults(SemanticMethod method, HashSet<SemanticExpression> exactResults)
    {
        if (exactResults.Count == 0)
        {
            return method;
        }

        var definitions = new Dictionary<int, int>();
        var exact = new Dictionary<int, List<TypeConstraint>>();
        foreach (var statement in SemanticMethodWalk.AllStatements(method))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                continue;
            }

            definitions[local.Id] = definitions.GetValueOrDefault(local.Id) + 1;
            if (exactResults.Contains(assign.Value) && IsOtherInstanceOf(local.Type, assign.Value.Type))
            {
                if (!exact.TryGetValue(local.Id, out var list))
                {
                    exact[local.Id] = list = [];
                }

                list.Add(assign.Value.Type);
            }
        }

        var chosen = exact
            .Where(pair => pair.Value.Count == definitions[pair.Key] && pair.Value.All(type => TypeConstraintShape.Same(type, pair.Value[0])))
            .ToDictionary(pair => pair.Key, pair => pair.Value[0]);
        return chosen.Count == 0
            ? method
            : SemanticExpressionMap.Map(method, expression =>
                expression is SemanticExpression.Local local && chosen.TryGetValue(local.Id, out var type)
                    ? local with { Type = type }
                    : expression);
    }

    /// <summary>
    /// 只由这一次调用定义、每次出现都还是调用原来那个擦过的类型的局部，跟着调用换成代换出来的类型：lowering 按共享签名给接结果的寄存器定了型，
    /// 不跟过去的话发射端就在调用外面补一层 <c>(ValueTuple&lt;object, Int32Enum&gt;)</c> 再存进同样擦过的局部。
    /// </summary>
    private static SemanticMethod Holders(SemanticMethod method, Dictionary<SemanticExpression, TypeConstraint> retyped)
    {
        if (retyped.Count == 0)
        {
            return method;
        }

        var definitions = new Dictionary<int, int>();
        var holders = new Dictionary<int, (TypeConstraint Old, TypeConstraint New)>();
        foreach (var statement in SemanticMethodWalk.AllStatements(method))
        {
            if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
            {
                continue;
            }

            definitions[local.Id] = definitions.GetValueOrDefault(local.Id) + 1;
            if (retyped.TryGetValue(assign.Value, out var old))
            {
                holders[local.Id] = (old, assign.Value.Type);
            }
        }

        var chosen = holders
            .Where(pair => definitions.GetValueOrDefault(pair.Key) == 1)
            .Where(pair => SemanticMethodWalk.AllStatements(method)
                .SelectMany(SemanticExpressionWalk.All)
                .OfType<SemanticExpression.Local>()
                .Where(local => local.Id == pair.Key)
                .All(local => TypeConstraintShape.Same(local.Type, pair.Value.Old) || IsErased(local.Type) || IsPlaceholderType(local.Type)))
            .ToDictionary(pair => pair.Key, pair => pair.Value.New);
        return chosen.Count == 0
            ? method
            : SemanticExpressionMap.Map(method, expression =>
                expression is SemanticExpression.Local local && chosen.TryGetValue(local.Id, out var type)
                    ? local with { Type = type }
                    : expression);
    }

    private static string TypeName(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: var key } => KeyName(key),
            TypeConstraint.ManagedReference { Type: { } key } => KeyName(key),
            TypeConstraint.Enum { Type: var key } => "enum " + key.Name,
            _ => type.GetType().Name
        };

    private static string KeyName(TypeKey key) =>
        key.IsConstructed ? $"{key.Name}<{string.Join(",", key.Arguments.Select(argument => argument.Name))}>" : key.Name;

    private static TypeKey? ConstructedType(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedReference { Type: { IsConstructed: true } key } => key,
            TypeConstraint.ManagedValue { Type: { IsConstructed: true } key } => key,
            _ => null
        };

    /// <summary>去掉 <c>`N</c> 或 <c>&lt;…&gt;</c> 写法的类型实参部分，顺便给出写在名字里的元数（没写时为空）。</summary>
    private static string Stem(string name, out int? arity)
    {
        arity = null;
        var angle = name.IndexOf('<', StringComparison.Ordinal);
        if (angle > 0 && name.EndsWith('>'))
        {
            var inner = name[(angle + 1)..^1];
            var depth = 0;
            var count = 1;
            foreach (var character in inner)
            {
                depth += character switch { '<' => 1, '>' => -1, _ => 0 };
                if (character == ',' && depth == 0)
                {
                    count++;
                }
            }

            arity = count;
            return name[..angle];
        }

        var tick = name.LastIndexOf('`');
        if (tick > 0 && int.TryParse(name[(tick + 1)..], out var written))
        {
            arity = written;
            return name[..tick];
        }

        return name;
    }

    /// <summary>
    /// 调用自己的返回类型是同一个泛型定义的共享实例化：类型实参里留着共享占位（引用类型擦成 object、枚举按底层整数擦成 il2cpp 的
    /// <c>System.Int32Enum</c> 一族，vm/Runtime.cpp 的 <c>*_shared_enum</c>），按接收者代换出来的那份是源码里的类型
    /// （AudioManager 的 <c>_currentlyPlayedSounds.Find(…)</c> 曾定成 <c>ValueTuple&lt;object, Int32Enum&gt;</c>，再给 Remove 的实参补一层强转）。
    /// 两边都写着类型实参时逐个比：不同的位置上共享一侧必须是占位；名字里写着实参（script.json 的 <c>ValueTuple&lt;object, Int32Enum&gt;</c>）时只看有没有占位。
    /// </summary>
    private static bool IsSharedInstanceOf(TypeConstraint have, TypeConstraint exact) =>
        have.GetType() == exact.GetType()
        && have switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => key,
            TypeConstraint.ManagedValue { Type: var key } => key,
            _ => (TypeKey?)null
        } is { } shared
        && ConstructedType(exact) is { } real
        && TypeKey.SameDefinition(shared, real)
        && ErasedFrom(shared, real);

    private static bool ErasedFrom(TypeKey shared, TypeKey real)
    {
        if (!shared.IsConstructed)
        {
            Stem(shared.Name, out var arity);
            return arity == real.Arguments.Length && WrittenArguments(shared.Name).Any(IsPlaceholderName);
        }

        if (shared.Arguments.Length != real.Arguments.Length || shared.Arguments.SequenceEqual(real.Arguments))
        {
            return false;
        }

        return shared.Arguments.Zip(real.Arguments).All(pair =>
            pair.First.Equals(pair.Second)
            || IsPlaceholder(pair.First) && !IsPlaceholder(pair.Second) && !IsPrimitive(pair.Second)
            || pair.First.IsConstructed && TypeKey.SameDefinition(pair.First, pair.Second) && ErasedFrom(pair.First, pair.Second));
    }

    /// <summary>
    /// 基元不会被擦成共享占位（占位只顶引用和枚举）。记着 <c>Dictionary&lt;Int32Enum, Int32Enum&gt;</c> 而接收者是 <c>Dictionary&lt;AttributeType, float&gt;</c>：
    /// 那是相同代码折叠把 float 的实例折到了枚举的实例上，记错了实例，不是共享。
    /// </summary>
    private static bool IsPrimitive(TypeKey key) =>
        key.Namespace == "System"
        && key.Name is "Boolean" or "Char" or "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "Single" or "Double";

    private static bool IsPlaceholderType(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.ManagedValue { Type: var value } => IsPlaceholder(value),
            TypeConstraint.ManagedReference { Type: { } reference } => IsPlaceholder(reference),
            TypeConstraint.Enum { Type: var enumeration } => IsPlaceholder(enumeration),
            _ => false
        };

    private static bool IsPlaceholder(TypeKey key) =>
        FullySharedGenericAbi.IsFullySharedGenericType(key)
        || ((string.IsNullOrEmpty(key.Namespace) || key.Namespace == "System") && IsPlaceholderName(key.Name))
        || (ManagedArrayType.RankOf(key.Name) is var rank and >= 1
            && IsPlaceholder(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] }));

    private static bool IsPlaceholderName(string name)
    {
        var simple = name.Trim();
        if (simple.StartsWith("System.", StringComparison.Ordinal))
        {
            simple = simple["System.".Length..];
        }

        return simple.Contains('<', StringComparison.Ordinal)
            ? WrittenArguments(simple).Any(IsPlaceholderName)
            : simple is "object" or "Object" or "SByteEnum" or "Int16Enum" or "Int32Enum" or "Int64Enum"
                or "ByteEnum" or "UInt16Enum" or "UInt32Enum" or "UInt64Enum"
                or FullySharedGenericAbi.AnyTypeName
                or FullySharedGenericAbi.StructTypeName
                or FullySharedGenericAbi.AnyTypedefName;
    }

    /// <summary>名字里 <c>&lt;…&gt;</c> 写着的顶层类型实参。</summary>
    private static IEnumerable<string> WrittenArguments(string name)
    {
        var angle = name.IndexOf('<', StringComparison.Ordinal);
        if (angle <= 0 || !name.EndsWith('>'))
        {
            yield break;
        }

        var depth = 0;
        var start = angle + 1;
        for (var index = start; index < name.Length - 1; index++)
        {
            depth += name[index] switch { '<' => 1, '>' => -1, _ => 0 };
            if (name[index] == ',' && depth == 0)
            {
                yield return name[start..index];
                start = index + 1;
            }
        }

        yield return name[start..^1];
    }

    /// <summary>
    /// 调用自己的返回类型是同一个泛型定义的另一份闭合实例：相同代码折叠后这段机器码记在别的实例名下
    /// （<c>Dictionary&lt;int, X&gt;.GetEnumerator</c> 记成 <c>Dictionary&lt;int, int&gt;</c> 的，结果定成 <c>Enumerator&lt;int, int&gt;</c>），
    /// 实参不算数，换成按接收者代换出来的那份。两边种类（引用 / 值）要一致。
    /// </summary>
    private static bool IsOtherInstanceOf(TypeConstraint have, TypeConstraint exact) =>
        have.GetType() == exact.GetType()
        && ConstructedType(have) is { } other
        && ConstructedType(exact) is { } real
        && TypeKey.SameDefinition(other, real)
        && !other.Arguments.SequenceEqual(real.Arguments);

    /// <summary>
    /// 返回类型随实例变（<c>TValue get_Current()</c>），接收者又是逐层没有共享占位的闭合实例：按它代换出来的就是答案，调用点记下的
    /// 别的类型只能来自同一定义的别的实例。完全共享的 <c>ValueCollection&lt;long, X&gt;.GetEnumerator</c> 记在代表实例
    /// <c>&lt;long, long&gt;</c> 名下，帧引擎照它把枚举器的 <c>_currentValue</c> 算成 long、再收成 <c>get_Current()</c>：
    /// 接收者后来纠成了 <c>Enumerator&lt;long, InstantiatedItem&gt;</c>，这个 long 光看形状认不出是别的实例的。
    /// 同一种基元的两种写法（<c>Int64</c> 与 64 位整数）不算不一样。
    /// </summary>
    private static bool FromOtherInstance(TypeConstraint had, TypeConstraint returned, TypeKey instance, MethodKey exact, IMethodReturnTypeLookup lookup) =>
        Concrete(instance)
        && returned switch
        {
            TypeConstraint.ManagedReference { Type: { } key } => Concrete(key),
            TypeConstraint.ManagedValue { Type: var key } => Concrete(key),
            TypeConstraint.Enum { Type: var key } => Concrete(key),
            TypeConstraint.Integer or TypeConstraint.Float => true,
            _ => false
        }
        && !TypeConstraintShape.Same(had, returned)
        && !SameTypeSpelledDifferently(had, returned)
        && !(PrimitiveClass(had) is { } left && left == PrimitiveClass(returned))
        && lookup.ReturnTypeVariesWithInstance(exact);

    /// <summary>
    /// 同一个类型的两种拼法：script.json 一侧的 <c>Dictionary.Enumerator&lt;String, Single&gt;</c> 与 metadata 一侧的 <c>Dictionary`2.Enumerator</c>，
    /// 程序集也可能一边是 mscorlib 一边是 System.Private.CoreLib。定义相同、实参逐个相同就是同一个，不是别的实例（换了拼法，承接它的局部
    /// 跟着换型，g2 AB.ValidateBucketProbabilities 的 foreach 就认不出了）。
    /// </summary>
    private static bool SameTypeSpelledDifferently(TypeConstraint left, TypeConstraint right) =>
        (left, right) switch
        {
            (TypeConstraint.ManagedReference { Type: { } leftKey }, TypeConstraint.ManagedReference { Type: { } rightKey }) => SameKeyLoosely(leftKey, rightKey),
            (TypeConstraint.ManagedValue { Type: var leftKey }, TypeConstraint.ManagedValue { Type: var rightKey }) => SameKeyLoosely(leftKey, rightKey),
            _ => false
        };

    private static bool SameKeyLoosely(TypeKey left, TypeKey right) =>
        TypeKey.SameDefinition(left, right)
        && left.Arguments.Length == right.Arguments.Length
        && left.Arguments.Zip(right.Arguments).All(pair => SameKeyLoosely(pair.First, pair.Second));

    /// <summary>逐层没有共享占位（object、Int32Enum 一族都可能是擦出来的），名字里写着的实参也算。</summary>
    private static bool Concrete(TypeKey key) =>
        !IsPlaceholder(key)
        && !WrittenArguments(key.Name).Any(IsPlaceholderName)
        && (key.Arguments.IsDefaultOrEmpty || key.Arguments.All(Concrete));

    private static string? PrimitiveClass(TypeConstraint type) =>
        type switch
        {
            TypeConstraint.Integer { Width: 1 } => "Boolean",
            TypeConstraint.Integer { IsCharacter: true } => "Char",
            TypeConstraint.Integer { Width: var width } => "Int" + width,
            TypeConstraint.Float { Width: var width } => "Float" + width,
            TypeConstraint.ManagedValue { Type: { Namespace: "System" } key } => key.Name switch
            {
                "Boolean" => "Boolean",
                "Char" => "Char",
                "SByte" or "Byte" => "Int8",
                "Int16" or "UInt16" => "Int16",
                "Int32" or "UInt32" => "Int32",
                "Int64" or "UInt64" => "Int64",
                "Single" => "Float32",
                "Double" => "Float64",
                _ => null
            },
            _ => null
        };

    /// <summary>
    /// 调用自己的返回类型是同一个泛型定义的开放形（<c>IEnumerator`1</c>，没有实参）：比按接收者代换出来的闭合实例少了实参，
    /// 换上闭合的那个（<c>IEnumerator&lt;KeyValuePair&lt;Vector3, int&gt;&gt;</c>）。两边种类（引用 / 值）要一致。
    /// </summary>
    private static bool IsOpenDefinitionOf(TypeConstraint have, TypeConstraint exact) =>
        have.GetType() == exact.GetType()
        && (have, exact) switch
        {
            (TypeConstraint.ManagedReference { Type: { IsConstructed: false } open }, TypeConstraint.ManagedReference { Type: { IsConstructed: true } closed }) =>
                IsGenericDefinitionName(open.Name) && TypeKey.SameDefinition(open, closed),
            (TypeConstraint.ManagedValue { Type: { IsConstructed: false } open }, TypeConstraint.ManagedValue { Type: { IsConstructed: true } closed }) =>
                IsGenericDefinitionName(open.Name) && TypeKey.SameDefinition(open, closed),
            _ => false
        };

    private static bool IsGenericDefinitionName(string name) =>
        Stem(name, out var arity) is var _ && arity is > 0 && name.IndexOf('<') < 0;

    /// <summary>共享代码擦出来的弱类型：未知、object、没有类型键的引用。</summary>
    private static bool IsErased(TypeConstraint type) =>
        type is TypeConstraint.Unknown
            or TypeConstraint.ManagedReference { Type: null }
            or TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } };

    private static bool SameTypes(ImmutableArray<TypeConstraint> left, ImmutableArray<TypeConstraint> right) =>
        !left.IsDefault
        && left.Length == right.Length
        && left.Zip(right).All(pair => TypeConstraintShape.Same(pair.First, pair.Second));

    private static bool MentionsTypeParameter(TypeKey key) =>
        (ManagedArrayType.RankOf(key.Name) is var rank and >= 1
            && MentionsTypeParameter(key with { Name = key.Name[..^ManagedArrayType.RankSuffix(rank).Length] }))
        || SharedGenericUseFolding.IsTypeParameter(key)
        || key.Arguments.Any(MentionsTypeParameter);

    /// <summary>
    /// 泛型方法声明返回类型本身就是 object（<c>object GetData&lt;T&gt;(string)</c>）时，结果按 T 使用处需要显式转换，
    /// 避免 CS0266/CS0019。metadata 代换类型实参后仍为 object 且实参非 object 即证明声明返回 object。
    /// </summary>
    public static SemanticMethod RestoreDeclaredObjectReturns(SemanticMethod method, IMethodReturnTypeLookup? returns)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (returns is null)
        {
            return method;
        }

        static bool IsSystemObject(TypeConstraint type) =>
            type is TypeConstraint.ManagedReference { Type: { } key } && SharedGenericUseFolding.IsSystemObject(key);

        var changed = false;
        SemanticExpression Rewrite(SemanticExpression expression)
        {
            if (expression is SemanticExpression.Call { Method: { Arguments.Length: > 0 } key, Type: not TypeConstraint.Unknown } call
                && !IsSystemObject(call.Type)
                && !key.Arguments.Any(SharedGenericUseFolding.IsSystemObject)
                && returns.MethodReturnType(key) is { } declared
                && IsSystemObject(declared))
            {
                changed = true;
                return new SemanticExpression.Unary("cast", call with { Type = declared }, call.Type, call.Evidence);
            }

            return expression;
        }

        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement => SemanticExpressionMap.Map(statement, Rewrite))]
        }).ToArray();
        return changed ? SemanticReachability.WithBlocks(method, blocks) : method;
    }
}
