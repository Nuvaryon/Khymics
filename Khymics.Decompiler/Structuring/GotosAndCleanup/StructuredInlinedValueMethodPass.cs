using System.Collections.Immutable;
using System.Runtime.CompilerServices;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 被内联的有返回值的小方法写回调用：式子里读了从当前类型访问不到的成员（私有字段、私有方法），源码不可能这么写，它一定来自被 clang 内联的方法
/// （<c>Instance.GetItem(2).Num</c> 是 <c>GetItemNum(2)</c>、<c>item._data &amp; 3</c> 是 <c>item.Stars</c>）。
/// 候选是成员声明类型（及接收者类型到它的继承链）上可访问的、有返回值的小方法；候选自己的函数体（单块，单赋值临时代入之后的 return 式子）当模板，
/// 和这个式子逐节点比：this、形参绑定到对应的子式（同一形参再次出现时要结构相同），字段、方法按元数据身份比。完全对上才换成一次调用。
/// 语句级的、没有返回值的内联由 <see cref="CalleeOutliningFolding"/> 处理。判据只来自访问性、元数据身份和被调方自己的代码。
/// </summary>
public sealed class StructuredInlinedValueMethodPass : IStructuredResugaringPass
{
    private const int MaximumDepth = 6;

    private static readonly bool s_traceNamedGetter = Environment.GetEnvironmentVariable("IL2CPP_TRACE_NAMEDGETTER") == "1";

    private const int MaximumStructuredTemplateBytes = 160;

    private static readonly ConditionalWeakTable<SemanticMethod, Box> Templates = new();
    private static readonly ConditionalWeakTable<StructuredStatement.Block, Box> StructuredTemplates = new();

    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.Callees is not { } facts)
        {
            return body;
        }

        var caller = context.Semantic.Method;
        var folded = false;
        var initialAliased = new HashSet<int>();
        var initialAliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, initialAliased, initialAliasedParams);
        var stable = StableCopies(body, initialAliased, initialAliasedParams);
        SemanticExpression Canonical(SemanticExpression expression)
        {
            for (var depth = 0; depth < 8 && expression is SemanticExpression.Local { Id: var id } && stable.TryGetValue(id, out var definition); depth++)
            {
                expression = definition;
            }

            return expression;
        }

        // 被内联的构造体里用了两次的临时量（Plane 构造的 `normalized`）在调用方是一个局部：紧挨着用它的那一句定义、只在那一句里读。
        // 比构造时展开成它的定义；比上了，那句定义就没人读了，后面的 StructuredUnusedAssignPass 删掉它。
        var absorbable = Absorbable(body, initialAliased);
        SemanticExpression Absorb(SemanticExpression expression, int depth = 0) =>
            depth > 8
                ? expression
                : SemanticExpressionMap.Map(expression, node => node is SemanticExpression.Local { Id: var id } && absorbable.TryGetValue(id, out var definition) ? Absorb(definition, depth + 1) : node);

        SemanticExpression Read(SemanticExpression expression)
        {
            if (expression is SemanticExpression.NewObject { Members.IsDefaultOrEmpty: false } copied
                && CopiedInitializer(copied, caller, facts) is { } whole)
            {
                folded = true;
                return whole;
            }

            if (expression is SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true } positional
                && context.FieldLookup is { } layout
                && PositionalCopy(positional, caller, facts, layout, Canonical) is { } same)
            {
                folded = true;
                return same;
            }

            if (expression is SemanticExpression.NewObject { Members.IsDefaultOrEmpty: false } initializer
                && InitializerConstructor(initializer, caller, facts) is { } constructed)
            {
                folded = true;
                return constructed;
            }

            // 只包一个引用的值类型（ParticleSystem.CollisionModule）的那个字段写不了、构造也访问不到：源码只能经引用类型上返回它的方法拿到这颗值。
            // 那个方法体只有 ret（AAPCS64：8 字节的这颗值整个在 x0 里，就是 this，见 IdentityGetter），所以 `new M { f = v }` 就是 `v.getter`。
            if (expression is SemanticExpression.NewObject
                {
                    Members.IsDefaultOrEmpty: false,
                    Arguments.IsDefaultOrEmpty: false,
                    CollectionItems.IsDefaultOrEmpty: true,
                    Type: TypeConstraint.ManagedValue
                } wrapper
                && wrapper.Members is [var member]
                && wrapper.Arguments is [{ Type: TypeConstraint.ManagedReference { Type: { } referenced } } reference]
                && context.FieldLookup?.ValueTypeInstanceFields(wrapper.ObjectType, caller.DeclaringType) is [{ Key: var only }]
                && only.Name == member.Name
                && Model.TypeKey.SameDefinition(only.DeclaringType, member.DeclaringType)
                && facts.ResolveField(member) is { } onlyField
                && facts.IsWritable(caller, onlyField) == false
                && facts.IdentityGetter(caller, referenced, wrapper.ObjectType) is { } identity)
            {
                folded = true;
                return new SemanticExpression.Call(identity.Method, identity.Method.Name, reference, [], CallDispatch.Direct, wrapper.Type, wrapper.Evidence, []);
            }

            if (IdentityGetterRead(expression, caller, facts) is { } getter)
            {
                folded = true;
                return getter;
            }

            if (FieldsOfCtorlessValue(expression, caller, facts, context.FieldLookup) is { } initializer2)
            {
                folded = true;
                // 构造函数没在方法表里（总被内联），按成员名对上构造的形参名写回去（`new KeyValuePair<K, V>(key, value)`）。
                return CopiedInitializer(initializer2, caller, facts)
                    ?? InitializerConstructor(initializer2, caller, facts)
                    ?? (absorbable.Count > 0 && Absorb(initializer2) is SemanticExpression.NewObject expanded && !ReferenceEquals(expanded, initializer2)
                        ? InitializerConstructor(expanded, caller, facts)
                        : null)
                    ?? (SemanticExpression)initializer2;
            }

            if (expression is SemanticExpression.Field { IsStatic: false, Receiver: { } owner, Key: var key, Type: var fieldType }
                && facts.ResolveField(key) is { } inaccessibleField
                && facts.IsAccessible(caller, inaccessibleField) == false
                && Folded(expression, caller, facts) is null
                && facts.NamedGetter(caller, inaccessibleField, key.DeclaringType) is { } namedGetter
                && NamedGetterBody(namedGetter, inaccessibleField, key, owner, caller, facts, out var getterType) == true)
            {
                folded = true;
                // 调用的类型是取值器交回的类型，不是私有字段的：`unit => (LengthUnit)m_Unit` 交回的是公开的 LengthUnit，字段是私有嵌套枚举 Length.Unit
                // （按字段的类型定型，判等的另一边就写成 `Length.Unit.Pixel`，CS0019）。转换在取值器体里，值相同。
                return new SemanticExpression.Call(namedGetter, namedGetter.Name, owner, [], CallDispatch.Direct, getterType ?? fieldType, expression.Evidence, [])
                {
                    InlinedAccessor = InlinedAccessorKind.Getter,
                    InlinedField = key
                };
            }

            // 只包一个引用的值类型（ParticleSystem.MainModule）的方法，this 就是那颗引用：`ps.main` 只有 ret，调用留在机器码里也看不出来（`duration` 不是 ParticleSystem 的成员）。
            if (expression is SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedReference { Type: { } held } } holder, Method: { DeclaringType: var module } } onModule
                && !Model.TypeKey.SameDefinition(held, module)
                && context.FieldLookup?.IsValueType(module, caller.DeclaringType) == true
                && facts.IdentityGetter(caller, held, module) is { } moduleGetter)
            {
                folded = true;
                return onModule with
                {
                    Receiver = new SemanticExpression.Call(
                        moduleGetter.Method,
                        moduleGetter.Method.Name,
                        holder,
                        [],
                        CallDispatch.Direct,
                        new TypeConstraint.ManagedValue(module, expression.Evidence),
                        expression.Evidence,
                        [])
                };
            }

            if (expression is SemanticExpression.Field or SemanticExpression.Call or SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" }
                && (Folded(expression, caller, facts) ?? FoldedNegation(expression, caller, facts)) is { } call)
            {
                folded = true;
                return call;
            }

            if (expression is SemanticExpression.Call site && PublicWrapper(site, caller, facts, Canonical) is { } wrapped)
            {
                folded = true;
                return wrapped;
            }

            return expression;
        }

        // 写的目标只认属性：`keys[1].m_WeightedMode = 0` 的取值器就是读这个字段时写成 `keys[1].weightedMode = 0`。别的方法不行：`Cpm.value = v` 成不了 `Cpm.GetValueOrDefault() = v`。
        SemanticExpression Written(SemanticExpression target)
        {
            // 只有取值器的属性（`List<T>.Count`、`ContactPoint.impulse`）写不了：那次写来自别的被内联的方法。
            if (target is SemanticExpression.Field { Receiver: var written, Key: var writtenKey }
                && Folded(target, caller, facts) is { InlinedAccessor: InlinedAccessorKind.Getter, Method: { Name: var getter } getterKey } property
                && getter.StartsWith("get_", StringComparison.Ordinal)
                && facts.ResolveMethod(new Model.MethodKey(getterKey.DeclaringType, "set_" + getter[4..])) is { } setter
                && facts.IsAccessible(caller, setter) == true
                && SetterWritesOnly(setter, writtenKey, written, caller, facts))
            {
                folded = true;
                return property;
            }

            return target;
        }

        // 只包一个字段的值类型被当作那个字段的类型返回（`return t.ConfigureAwait(false);` 而方法返回 ConfiguredTaskAwaiter）：
        // 被内联的是读那个字段的方法（GetAwaiter 只有 `return m_configuredTaskAwaiter;`）：按字段读比回那个方法，比不回就不动。
        if (context.FieldLookup is { } wrappers && context.Semantic.ReturnType is TypeConstraint.ManagedValue { Type: { } returned })
        {
            body = StructuredExpressionMap.Map(
                body,
                node => node,
                statement => statement is SemanticStatement.Return { Value: { Type: TypeConstraint.ManagedValue { Type: { } held } } value } wrapped
                    && !Model.TypeKey.SameDefinition(held, returned)
                    && wrappers.ValueTypeInstanceFields(held, caller.DeclaringType) is [{ Type: TypeConstraint.ManagedValue { Type: { } inner } } only]
                    && Model.TypeKey.SameDefinition(inner, returned)
                    && Folded(new SemanticExpression.Field(only.Key, value, false, only.Type, value.Evidence), caller, facts) is { } unwrapped
                        ? wrapped with { Value = unwrapped }
                        : statement);
        }

        // 数值存进只包着一个数值字段的值类型的位置（赋值的目标、返回值、调用/构造实参），以及反过来只包一个数值字段的值类型
        // 直接参与数值运算：寄存器 / 内存里是同一串位，值就是那个字段——造这颗值或读那个字段的成员（构造函数、转换运算符、属性取值器）被内联了。
        // 在语义/结构化层展开后再交给下面的 Read / InitializerConstructor 比回公开的构造函数 / 运算符 / 属性取值器（如 `TimeSpan.Ticks`、
        // `new TimeSpan(ticks)`、`new ProfilerMarker(...)`），而不是留到发射层被 CSharpCoercion 直接拼出私有字段名（CS0122 / CS0191）。
        if (context.FieldLookup is { } soleFields)
        {
            SemanticExpression Constructed(SemanticExpression value, TypeConstraint? expected)
            {
                if (expected is not TypeConstraint.ManagedValue { Type: var wrapperType } wrapper
                    || value.Type is not (TypeConstraint.Integer or TypeConstraint.Float)
                    || value is SemanticExpression.Constant
                    || soleFields.ValueTypeInstanceFields(wrapperType, caller.DeclaringType) is not [{ Offset: 0, Type: TypeConstraint.Integer or TypeConstraint.Float } sole])
                {
                    return value;
                }

                // 若 value 本身是从目标单字段值类型隐式/字段拆出的标量再套零扩展等宽度提升（如 `(LayerMask)(int)mask` 中的内层），
                // 直接还原为原值类型表达式，避免再包一层反向转换。
                var peeled = value;
                while (peeled is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "int_convert" or "uint_convert" or "cast", Operand: var inner }
                    && inner.Type is TypeConstraint.Integer or TypeConstraint.Float)
                {
                    peeled = inner;
                }

                if (peeled is SemanticExpression.Call { Method: { Name: "op_Implicit" or "op_Explicit" }, Arguments: [var orig] }
                    && orig.Type is TypeConstraint.ManagedValue { Type: var origType }
                    && Model.TypeKey.SameDefinition(origType, wrapperType))
                {
                    folded = true;
                    return orig;
                }

                if (peeled is SemanticExpression.Field { IsStatic: false, Key: var fKey, Receiver: { } fOrig }
                    && Model.FieldKey.SameDefinition(fKey, sole.Key)
                    && fOrig.Type is TypeConstraint.ManagedValue { Type: var fOrigType }
                    && Model.TypeKey.SameDefinition(fOrigType, wrapperType))
                {
                    folded = true;
                    return fOrig;
                }

                // 若 value 本身是双臂均已为目标值类型 wrapperType 的 ssa.select（仅外层节点类型仍停在寄存器整数宽），
                // 直接将 select 节点的类型修正为 wrapper，不能再套一层 `new T(select)`（否则发射层写出 `(long)ToPointer(select)`）。
                if (value is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "ssa.select",
                        Arguments: [_, var yesArm, var noArm]
                    } select
                    && yesArm.Type is TypeConstraint.ManagedValue { Type: var yesType }
                    && noArm.Type is TypeConstraint.ManagedValue { Type: var noType }
                    && Model.TypeKey.SameDefinition(yesType, wrapperType)
                    && Model.TypeKey.SameDefinition(noType, wrapperType))
                {
                    folded = true;
                    return select with { Type = wrapper };
                }

                var initializer = new SemanticExpression.NewObject(wrapperType, [value], wrapper, value.Evidence, [sole.Type]) { Members = [sole.Key] };
                if (InitializerConstructor(initializer, caller, facts) is not { } constructed)
                {
                    return value;
                }

                folded = true;
                return constructed;
            }

            SemanticExpression UnwrappedNumeric(SemanticExpression value)
            {
                if (value.Type is not TypeConstraint.ManagedValue { Type: var wrapperType }
                    || FactDbSemanticAdapters.IsPrimitiveValueType(wrapperType)
                    || soleFields.ValueTypeInstanceFields(wrapperType, caller.DeclaringType) is not [{ Offset: 0, Type: TypeConstraint.Integer or TypeConstraint.Float } sole]
                    || sole.Key.Name == "value__")
                {
                    return value;
                }

                var field = new SemanticExpression.Field(sole.Key, value, false, sole.Type, value.Evidence);
                if (Folded(field, caller, facts) is { } getter)
                {
                    folded = true;
                    return getter;
                }

                // 若该单字段私有且存在可访问的命名取值器，保留字段节点以便后续 Read / StructuredPrivateStructFieldPass 折叠或重解释，
                // 绝不让值类型直接落入数值运算后在 CSharpCoercion 中被硬写出私有字段名（CS0122）。
                if (facts.ResolveField(sole.Key) is { } resolved && facts.IsAccessible(caller, resolved) == false)
                {
                    folded = true;
                    return field;
                }

                return value;
            }

            static bool IsNumericBinaryOperator(string op) => op is
                "+" or "-" or "*" or "/" or "%" or "&" or "|" or "^" or "<<" or ">>" or ">>u"
                or "+f" or "-f" or "*f" or "/f"
                or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u";

            static bool IsNumericUnaryOperator(string op) => op is
                "-" or "~" or "neg" or "fneg" or "int_convert" or "uint_convert" or "float_convert"
                or "sign_extend" or "zero_extend" or "truncate";

            ImmutableArray<SemanticExpression> TransformArguments(
                ImmutableArray<SemanticExpression> arguments,
                ImmutableArray<TypeConstraint> parameterTypes)
            {
                if (arguments.IsDefaultOrEmpty || parameterTypes.IsDefaultOrEmpty)
                {
                    return arguments;
                }

                var count = Math.Min(arguments.Length, parameterTypes.Length);
                ImmutableArray<SemanticExpression>.Builder? builder = null;
                for (var index = 0; index < count; index++)
                {
                    var expected = parameterTypes[index];
                    var transformed = expected is TypeConstraint.Integer or TypeConstraint.Float
                        ? UnwrappedNumeric(arguments[index])
                        : Constructed(arguments[index], expected);
                    if (!ReferenceEquals(transformed, arguments[index]))
                    {
                        builder ??= arguments.ToBuilder();
                        builder[index] = transformed;
                    }
                }

                return builder is null ? arguments : builder.ToImmutable();
            }

            SemanticExpression MapSoleFieldExpr(SemanticExpression node) => node switch
            {
                SemanticExpression.Binary binary when IsNumericBinaryOperator(binary.Operator) =>
                    (UnwrappedNumeric(binary.Left), UnwrappedNumeric(binary.Right)) is var (left, right)
                    && (!ReferenceEquals(left, binary.Left) || !ReferenceEquals(right, binary.Right))
                        ? binary with { Left = left, Right = right }
                        : binary,
                SemanticExpression.Unary unary when IsNumericUnaryOperator(unary.Operator) =>
                    UnwrappedNumeric(unary.Operand) is var operand && !ReferenceEquals(operand, unary.Operand)
                        ? unary with { Operand = operand }
                        : unary,
                SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty =>
                    TransformArguments(call.Arguments, call.ParameterTypes) is var args && !args.Equals(call.Arguments)
                        ? call with { Arguments = args }
                        : call,
                SemanticExpression.NewObject created when !created.ParameterTypes.IsDefaultOrEmpty =>
                    TransformArguments(created.Arguments, created.ParameterTypes) is var args && !args.Equals(created.Arguments)
                        ? created with { Arguments = args }
                        : created,
                _ => node
            };

            body = StructuredExpressionMap.Map(
                body,
                MapSoleFieldExpr,
                statement =>
                {
                    var mapped = SemanticExpressionMap.Map(statement, MapSoleFieldExpr);
                    return mapped switch
                    {
                        SemanticStatement.Assign { Target: var target, Value: var value } assign =>
                            (target.Type is TypeConstraint.Integer or TypeConstraint.Float
                                ? UnwrappedNumeric(value)
                                : Constructed(value, target.Type)) is var nextVal && !ReferenceEquals(nextVal, value)
                                ? assign with { Value = nextVal }
                                : assign,
                        SemanticStatement.Return { Value: { } value } returned =>
                            (context.Semantic.ReturnType is TypeConstraint.Integer or TypeConstraint.Float
                                ? UnwrappedNumeric(value)
                                : Constructed(value, context.Semantic.ReturnType)) is var nextVal && !ReferenceEquals(nextVal, value)
                                ? returned with { Value = nextVal }
                                : returned,
                        _ => mapped
                    };
                });
        }

        var postSoleFieldAliased = new HashSet<int>();
        var postSoleFieldAliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, postSoleFieldAliased, postSoleFieldAliasedParams);

        // 被内联的有返回值方法里同一私有字段读了两次，clang 并成一次（中间没有能写它的东西）：调用方那次读成了紧挨着上一句定义的局部
        // （读回收回只把源码读得到的成员代回用处，私有字段不代），整个式子就和被调方的体比不上了——GameInit SoundManager.PlaySound 里内联的
        // `GetServerTime() => _serverTime == 0 ? 0 : _serverTime + TimeUtil.Now - _localTime + 28800000` 成了
        // `long serverTime = instance._serverTime; long num = (serverTime == 0) ? 0 : (serverTime + TimeUtil.Now - instance._localTime + 28800000);`。
        // 在用它的那一句里、按求值次序在它之前没有副作用的位置上，把这样的局部展开回定义再比模板（见 MergedReads、AbsorbedFold）。
        if (MergedReads(body, postSoleFieldAliased) is { Count: > 0 } merged)
        {
            var readCounts = LocalReadCounts(body);
            body = StructuredExpressionMap.Map(body, node => node, statement =>
            {
                if (AbsorbedFold(statement, merged, readCounts, caller, facts) is not { } refolded)
                {
                    return statement;
                }

                folded = true;
                return refolded;
            });
        }

        var reads = StructuredExpressionMap.Map(body, Read, statement => SemanticExpressionMap.MapReads(statement, Read));
        var rewritten = RewriteBlock(reads, caller, facts, reads);
        // 构造比完了，剩下的写才换成属性：构造按字段身份比。
        var written = StructuredExpressionMap.Map(rewritten, node => node, statement => SemanticExpressionMap.MapReads(statement, node => node, Written));
        if (SetterThroughJoin(written, caller, facts) is { } joined)
        {
            written = joined;
            folded = true;
        }

        if (ConstructorThroughJoin(written, caller, facts) is { } joinedCtor)
        {
            written = joinedCtor;
            folded = true;
        }

        // 写回成调用之后，只读一次的临时量才代得进去。没有写回的方法不多跑这一趟：循环已经成形，代进条件里不合适。
        return folded || !ReferenceEquals(rewritten, reads) ? new ExpressionInliningPass().Rewrite(written, context) : body;
    }

    /// <summary>
    /// 内联的 setter 算值那一步被抄进了前面分支的各臂：<c>if (c) L = A.normalized; else L = B.normalized; R.m_Direction = L;</c>，
    /// <c>Ray.direction</c> 的 setter 是 <c>m_Direction = value.normalized</c>（g3 ObjectBreak.PrepareRay；m_Direction 私有，CS0122）。
    /// L 只在这一句里读、它的每一次赋值都和 setter 体里的 <c>G(value)</c> 对得上（value 绑到各臂的 X），G 是纯计算、不读 this：
    /// 各臂改成 <c>L = X</c>、这一句改成 <c>R.direction = L</c>——G 推迟到汇合之后算，算的是同一个值，中间没有东西能改变它。
    /// setter 要能访问、不可覆写，字段从这里写不了（不然没有内联的证据）。
    /// </summary>
    private static StructuredStatement.Block? SetterThroughJoin(StructuredStatement.Block body, Model.MethodKey caller, ICalleeOutliningFacts facts)
    {
        var aliased = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, aliased, aliasedParams);
        var reads = new Dictionary<int, int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is SemanticExpression.Local { Id: var id })
            {
                reads[id] = reads.GetValueOrDefault(id) + 1;
            }
        }

        var assignments = StructuredExpressionWalk.Semantics(body)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.ToList());
        foreach (var store in StructuredExpressionWalk.Semantics(body).OfType<SemanticStatement.Assign>())
        {
            if (s_traceNamedGetter
                && store is { Target: SemanticExpression.Field { IsStatic: false, Key: var tracedKey } tracedTarget, Value: SemanticExpression.Local tracedLocal }
                && facts.ResolveField(tracedKey) is { } tracedField
                && facts.IsWritable(caller, tracedField) == false)
            {
                var tracedGetter = facts.NamedGetter(caller, tracedField, tracedKey.DeclaringType);
                var tracedSetter = tracedGetter is { Name: ['g', 'e', 't', '_', .. var tracedProperty] }
                    ? facts.ResolveMethod(new Model.MethodKey(tracedGetter.Value.DeclaringType, "set_" + tracedProperty))
                    : null;
                var tracedBodied = tracedSetter is null || tracedTarget.Receiver is null
                    ? null
                    : facts.Candidates(caller, tracedField, tracedTarget.Receiver).FirstOrDefault(candidate => candidate.Member.Identity == tracedSetter.Identity);
                var tracedTemplate = tracedBodied is null ? null : SetterValue(tracedBodied, facts, tracedField.Name);
                Console.Error.WriteLine(
                    $"[setter-join] {caller} {tracedKey.DeclaringType.Name}.{tracedKey.Name} getter={tracedGetter?.Name ?? "-"} setter={(tracedSetter is null ? "-" : "found")}"
                    + $" bodied={(tracedBodied is null ? "-" : $"{tracedBodied.IsStatic}/{tracedBodied.IsOverridable}/{tracedBodied.CodeBytes}")}"
                    + $" structured={(tracedBodied is null ? "-" : facts.StructuredBody(tracedBodied) is { } sb ? StructuredDump.Render(sb).Replace("\n", " | ") : "null")}"
                    + $" template={(tracedTemplate is null ? "-" : SemanticDump.Expression(tracedTemplate))}"
                    + $" reads={reads.GetValueOrDefault(tracedLocal.Id)} defs=[{(assignments.TryGetValue(tracedLocal.Id, out var tracedDefs) ? string.Join(" ; ", tracedDefs.Select(item => SemanticDump.Expression(item.Value))) : "")}]");
            }

            if (store is not { Target: SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var key }, Value: SemanticExpression.Local carried }
                || aliased.Contains(carried.Id)
                || !assignments.TryGetValue(carried.Id, out var definitions)
                // L 在方法里只被提到：每次赋值的目标、这一句的读。
                || reads.GetValueOrDefault(carried.Id) != definitions.Count + 1
                || HasNonAssignWriteSite(body, carried.Id)
                || facts.ResolveField(key) is not { } field
                || facts.IsWritable(caller, field) != false
                || facts.NamedGetter(caller, field, key.DeclaringType) is not { Name: ['g', 'e', 't', '_', .. var property] } getter
                || facts.ResolveMethod(new Model.MethodKey(getter.DeclaringType, "set_" + property)) is not { } setter
                || facts.IsAccessible(caller, setter) != true
                || facts.Candidates(caller, field, receiver).FirstOrDefault(candidate => candidate.Member.Identity == setter.Identity) is not { IsStatic: false, IsOverridable: false } bodied
                || SetterValue(bodied, facts, field.Name) is not { } template
                || SemanticExpressionWalk.All(template).Any(node => node is SemanticExpression.Parameter { Index: -1 })
                || !SemanticExpressionWalk.All(template).Any(node => node is SemanticExpression.Parameter { Index: 0 })
                || !PureTemplate(template))
            {
                continue;
            }

            var arguments = new Dictionary<SemanticStatement.Assign, SemanticExpression>(ReferenceEqualityComparer.Instance);
            var placeholders = 0;
            foreach (var definition in definitions)
            {
                // 声明外提留下的占位（`direction = Uninitialized()`）不带值，原样留着。
                if (definition.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" })
                {
                    placeholders++;
                    continue;
                }

                var bound = new Dictionary<int, SemanticExpression>();
                if (!Unify(template, definition.Value, bound, facts, 0) || !bound.TryGetValue(0, out var argument))
                {
                    arguments.Clear();
                    break;
                }

                arguments[definition] = argument;
            }

            if (arguments.Count == 0 || arguments.Count + placeholders != definitions.Count)
            {
                continue;
            }

            var setterKey = new Model.MethodKey(getter.DeclaringType, "set_" + property);
            var parameterType = arguments.Values.First().Type;
            var local = carried with { Type = parameterType };
            return StructuredExpressionMap.Map(
                body,
                node => node,
                statement => statement switch
                {
                    SemanticStatement.Assign definition when arguments.TryGetValue(definition, out var argument) =>
                        definition with { Target = local, Value = argument },
                    SemanticStatement.Assign written when ReferenceEquals(written, store) =>
                        new SemanticStatement.Expression(
                            new SemanticExpression.Call(setterKey, setterKey.Name, receiver, [local], CallDispatch.Direct, written.Value.Type, written.Evidence, [parameterType])
                            {
                                InlinedAccessor = InlinedAccessorKind.Setter,
                                InlinedField = key
                            },
                            written.Evidence),
                    _ => statement
                });
        }

        return null;
    }

    /// <summary>
    /// 与 <see cref="SetterThroughJoin"/> 对称的构造版本：构造体里对某一形参施加的纯变换 <c>G(p)</c> 被 clang 推进前面分支/选择臂
    /// （如 <c>if (...) dir = Vector3.right.normalized; else dir = c ? Vector3.up.normalized : Vector3.forward.normalized; return new Plane { m_Normal = dir, m_Distance = -Dot(center, dir) };</c>）。
    /// 当局部 <c>L</c> 仅在该对象初始化器里被读、且其所有到达叶定义（含嵌套 <c>ssa.select</c>/<c>cselect</c> 臂）都能与 <c>G(p_k)</c> 对齐、
    /// 同时将其余成员中的 <c>L</c> 视作 <c>G(p_k)</c> 后整个构造体全部匹配时，把 <c>G</c> 从各叶定义剥回构造函数，还原为 <c>new Plane(dir, center)</c>。
    /// </summary>
    private static StructuredStatement.Block? ConstructorThroughJoin(
        StructuredStatement.Block body,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts)
    {
        var aliased = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(body, AliasPinOptions.ForStructuringAliasPinning, aliased, aliasedParams);
        var allReads = new Dictionary<int, int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is SemanticExpression.Local { Id: var id })
            {
                allReads[id] = allReads.GetValueOrDefault(id) + 1;
            }
        }

        var assignments = StructuredExpressionWalk.Semantics(body)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .ToDictionary(group => group.Key, group => group.ToList());

        foreach (var initializer in StructuredExpressionWalk.All(body).OfType<SemanticExpression.NewObject>())
        {
            if (initializer.Members.IsDefaultOrEmpty || initializer.Members.Length != initializer.Arguments.Length)
            {
                continue;
            }

            var written = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
            var inaccessible = false;
            var validMembers = true;
            foreach (var (member, value) in initializer.Members.Zip(initializer.Arguments))
            {
                if (facts.ResolveField(member) is not { } field || !written.TryAdd(field.Identity, value))
                {
                    validMembers = false;
                    break;
                }

                inaccessible |= facts.IsWritable(caller, field) == false;
            }

            if (!validMembers || !inaccessible)
            {
                continue;
            }

            var initLocalUses = new Dictionary<int, int>();
            foreach (var node in SemanticExpressionWalk.All(initializer))
            {
                if (node is SemanticExpression.Local { Id: var id })
                {
                    initLocalUses[id] = initLocalUses.GetValueOrDefault(id) + 1;
                }
            }

            foreach (var candidate in facts.Constructors(caller, initializer.ObjectType))
            {
                if (facts.Body(candidate) is not { } ctorBody)
                {
                    continue;
                }

                var flattened = new List<(string Field, SemanticExpression Value)>();
                if (!Flatten(ctorBody, null, flattened, facts, 0)
                    && (StructuredLine(candidate, facts) is not { } structuredLine
                        || !Flatten(ctorBody, null, flattened, facts, 0, structuredLine)))
                {
                    continue;
                }

                if (flattened.Count < written.Count)
                {
                    continue;
                }

                var parameters = ctorBody.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
                foreach (var (fieldId, pattern) in flattened)
                {
                    if (!written.TryGetValue(fieldId, out var fieldVal)
                        || fieldVal is not SemanticExpression.Local carried
                        || aliased.Contains(carried.Id)
                        || !assignments.TryGetValue(carried.Id, out var definitions)
                        || allReads.GetValueOrDefault(carried.Id) != definitions.Count + initLocalUses.GetValueOrDefault(carried.Id)
                        || HasNonAssignWriteSite(body, carried.Id)
                        || pattern is SemanticExpression.Parameter
                        || SemanticExpressionWalk.All(pattern).Any(node => node is SemanticExpression.Parameter { Index: -1 })
                        || !PureTemplate(pattern))
                    {
                        continue;
                    }

                    var patternParams = SemanticExpressionWalk.All(pattern)
                        .OfType<SemanticExpression.Parameter>()
                        .Select(parameter => parameter.Index)
                        .Distinct()
                        .ToList();
                    if (patternParams.Count != 1)
                    {
                        continue;
                    }

                    var paramIndex = patternParams[0];
                    var rewrittenDefs = new Dictionary<SemanticStatement.Assign, SemanticExpression>(ReferenceEqualityComparer.Instance);
                    var placeholders = 0;
                    TypeConstraint? peeledType = null;
                    var leavesOk = true;
                    foreach (var definition in definitions)
                    {
                        if (definition.Value is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized" })
                        {
                            placeholders++;
                            continue;
                        }

                        if (!TryPeelJoinExpression(pattern, paramIndex, definition.Value, facts, out var peeled, ref peeledType))
                        {
                            leavesOk = false;
                            break;
                        }

                        rewrittenDefs[definition] = peeled;
                    }

                    if (!leavesOk || rewrittenDefs.Count == 0 || rewrittenDefs.Count + placeholders != definitions.Count || peeledType is null)
                    {
                        continue;
                    }

                    var local = carried with { Type = peeledType };
                    var paramNode = parameters.FirstOrDefault(parameter => parameter.Index == paramIndex);
                    if (paramNode is null)
                    {
                        continue;
                    }
                    // Unify 只匹配 Parameter 节点：先把其余字段模板里出现的 pattern 替换为 paramNode 并暂绑到 carried，
                    // 匹配通过后再把 paramIndex 重绑为带新类型的 local。
                    var bound = new Dictionary<int, SemanticExpression> { [paramIndex] = carried };
                    var covered = 0;
                    var matches = true;
                    foreach (var (otherField, otherPattern) in flattened)
                    {
                        if (written.TryGetValue(otherField, out var otherVal))
                        {
                            covered++;
                            if (otherField == fieldId)
                            {
                                continue;
                            }

                            var substitutedPattern = SemanticExpressionMap.Map(
                                otherPattern,
                                node => StructuralEquality.Equal(node, pattern) ? paramNode : node);
                            matches &= Unify(substitutedPattern, otherVal, bound, facts, 0);
                        }
                        else
                        {
                            matches &= otherPattern switch
                            {
                                SemanticExpression.Parameter { Index: >= 0 and var idx } =>
                                    bound.TryAdd(idx, new SemanticExpression.Constant(0, otherPattern.Type, initializer.Evidence)),
                                SemanticExpression.Constant => SemanticConstants.TryInt64(otherPattern, out var zero) && zero == 0,
                                _ => false
                            };
                        }
                    }

                    bound[paramIndex] = local;

                    if (!matches
                        || covered != written.Count
                        || parameters.Any(parameter => !bound.ContainsKey(parameter.Index))
                        || candidate.HasSameArityOverload
                            && !CalleeOutliningFolding.BindsByExactTypes([.. parameters.Select(parameter => bound[parameter.Index])], ctorBody))
                    {
                        continue;
                    }

                    var constructed = initializer with
                    {
                        Arguments = [.. parameters.Select(parameter => bound[parameter.Index])],
                        ParameterTypes = [.. parameters.Select(parameter => parameter.Type)],
                        Members = default
                    };
                    // SemanticExpressionMap 自底向上会用 `with` 分配新的 NewObject 实例，不能按 ReferenceEquals 认目标初始化器。
                    // 既然 carried 仅在这唯一一处初始化器里被读（上面的 allReads 守卫已核实），按结构体成员+结构相等匹配是唯一的。
                    static bool MatchesInitializer(SemanticExpression node, SemanticExpression.NewObject target) =>
                        node is SemanticExpression.NewObject candidate
                        && !candidate.Members.IsDefault
                        && !target.Members.IsDefault
                        && candidate.Members.Length == target.Members.Length
                        && candidate.Members.Zip(target.Members).All(pair => pair.First.Equals(pair.Second))
                        && StructuralEquality.Equal(candidate, target);

                    return StructuredExpressionMap.Map(
                        body,
                        node => MatchesInitializer(node, initializer) ? constructed : node,
                        statement =>
                        {
                            var updated = statement is SemanticStatement.Assign def && rewrittenDefs.TryGetValue(def, out var peeledVal)
                                ? def with { Target = local, Value = peeledVal }
                                : statement;
                            return SemanticExpressionMap.Map(
                                updated,
                                node => MatchesInitializer(node, initializer) ? constructed : node);
                        });
                }
            }
        }

        return null;
    }

    private static bool TryPeelJoinExpression(
        SemanticExpression pattern,
        int paramIndex,
        SemanticExpression value,
        ICalleeOutliningFacts facts,
        out SemanticExpression peeled,
        ref TypeConstraint? peeledType)
    {
        if (value is SemanticExpression.RuntimeIntrinsic { Arguments: [var cond, var whenTrue, var whenFalse] } select
            && SemanticSubstitution.IsSelect(select.Name))
        {
            if (TryPeelJoinExpression(pattern, paramIndex, whenTrue, facts, out var peeledTrue, ref peeledType)
                && TryPeelJoinExpression(pattern, paramIndex, whenFalse, facts, out var peeledFalse, ref peeledType))
            {
                peeled = select with
                {
                    Arguments = [cond, peeledTrue, peeledFalse],
                    Type = peeledType ?? select.Type
                };
                return true;
            }
        }

        var bound = new Dictionary<int, SemanticExpression>();
        if (!Unify(pattern, value, bound, facts, 0) || !bound.TryGetValue(paramIndex, out var argument))
        {
            peeled = value;
            return false;
        }

        peeledType ??= argument.Type;
        peeled = argument;
        return true;
    }
    private static SemanticExpression? SetterValue(OutliningCandidate candidate, ICalleeOutliningFacts facts, string fieldName)
    {
        // 按结构化体的大小限（机器码常因内联的取值器变长：Ray.set_direction 内联了 normalized，228 字节，结构化体只有一句）。
        if (facts.StructuredBody(candidate) is not { Statements.Length: <= 4 } body)
        {
            return null;
        }

        var definitions = new Dictionary<int, SemanticExpression>();
        SemanticExpression? stored = null;
        SemanticExpression Substitute(SemanticExpression expression) =>
            SemanticExpressionMap.Map(expression, node =>
                node is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var value) ? value
                : stored is not null && node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 }, Key.Name: var readName } && readName == fieldName ? stored
                : node);
        foreach (var statement in body.Statements)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } }
                    when !definitions.ContainsKey(local.Id):
                    definitions[local.Id] = Substitute(value);
                    continue;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 }, Key.Name: var name }, Value: var value } }
                    when name == fieldName:
                    stored = Substitute(value);
                    continue;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: null } }:
                    continue;
                default:
                    return null;
            }
        }

        return stored;
    }

    /// <summary>模板里只有读形参 / 常量、算术、已知纯的调用（推迟到汇合之后算不改变结果）。</summary>
    private static bool PureTemplate(SemanticExpression template) =>
        SemanticExpressionWalk.All(template).All(node => node switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Binary or SemanticExpression.Unary => true,
            SemanticExpression.Field { IsStatic: true, Type: TypeConstraint.ManagedValue } => true,
            // 仅形参上的值类型字段读不会被调用期间的局部修改影响；局部结构体字段在臂到汇合间可能被改写。
            SemanticExpression.Field { Receiver: SemanticExpression.Parameter { Type: TypeConstraint.ManagedValue } } => true,
            SemanticExpression.Call call => KnownPureCalls.IsPure(call) || KnownPureCalls.IsPureValueGetter(call) || InlinedAccessorPurity.IsPureLoad(call),
            SemanticExpression.NewObject created => KnownPureCalls.IsPure(created),
            SemanticExpression.RuntimeIntrinsic intrinsic => SemanticSubstitution.IsSelect(intrinsic.Name),
            _ => false
        });

    /// <summary>
    /// 用它的那一句里试着把「前面定义、只在这一句读」的局部（<see cref="MergedReads"/>）展开回定义，再和被调方的体比。
    /// 按求值次序走这一句（赋值目标的接收者 / 下标在前，再右边的值；子式先于自己，见 <see cref="SemanticExpressionWalk.Children"/>），
    /// 只在之前什么副作用都没有的位置上试：展开等于把那次读从定义处挪到这个位置，挪过的只有定义到这一句之间的纯赋值（MergedReads 保证它们
    /// 不改定义里读到的局部）和这一句里更早求值、没有副作用的部分，所以读到的还是同一个值。比上了还要这个局部在这一句里的每次读都在比上的式子里——
    /// 剩下一处读的话局部还活着，两处说的不是同一时刻的值。比不上不动。返回改写后的语句，没改为 null。
    /// </summary>
    private static SemanticStatement? AbsorbedFold(
        SemanticStatement statement,
        IReadOnlyDictionary<int, SemanticExpression> absorbable,
        IReadOnlyDictionary<int, int> readCounts,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts)
    {
        if (!SemanticExpressionWalk.All(statement).Any(node => node is SemanticExpression.Local { Id: var id } && absorbable.ContainsKey(id)))
        {
            return null;
        }

        var effect = false;
        SemanticExpression? found = null;
        SemanticExpression? replacement = null;

        bool Visit(SemanticExpression node, bool candidate)
        {
            if (node is not SemanticExpression.Lambda)
            {
                foreach (var child in SemanticExpressionWalk.Children(node))
                {
                    if (Visit(child, candidate: true))
                    {
                        return true;
                    }
                }
            }

            if (candidate
                && !effect
                && node is SemanticExpression.Field or SemanticExpression.Call or SemanticExpression.Binary or SemanticExpression.Unary
                    or SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" }
                && Expanded(node) is { } expanded
                && (Folded(expanded, caller, facts) ?? FoldedNegation(expanded, caller, facts)) is { } call
                && SemanticExpressionWalk.All(node).OfType<SemanticExpression.Local>()
                    .Where(local => absorbable.ContainsKey(local.Id))
                    .GroupBy(local => local.Id)
                    .All(group => group.Count() == readCounts.GetValueOrDefault(group.Key)))
            {
                found = node;
                replacement = call;
                return true;
            }

            effect |= !WithoutEffect(node);
            return false;
        }

        // 只展开一层：定义里再有这样的局部就照原样留着（它还活着，读它与读它的定义是同一个值）。
        SemanticExpression? Expanded(SemanticExpression node)
        {
            var changed = false;
            var expanded = SemanticExpressionMap.Map(node, inner =>
            {
                if (inner is SemanticExpression.Local { Id: var id } && absorbable.TryGetValue(id, out var definition))
                {
                    changed = true;
                    return definition;
                }

                return inner;
            });
            return changed ? expanded : null;
        }

        var hit = statement switch
        {
            // 赋值目标本身是写，不当读比（`Cpm.value = v` 不能成 `Cpm.GetValueOrDefault() = v`）；它的接收者 / 下标照常求值、照常可比。
            SemanticStatement.Assign assign => SemanticExpressionWalk.Children(assign.Target).Any(child => Visit(child, candidate: true))
                || Visit(assign.Value, candidate: true),
            _ => SemanticExpressionWalk.Roots(statement).Any(root => Visit(root, candidate: true))
        };
        if (!hit || found is null || replacement is null)
        {
            return null;
        }

        var target = found;
        var call2 = replacement;
        return SemanticExpressionMap.MapReads(statement, node => StructuralEquality.Equal(node, target) ? call2 : node);
    }

    /// <summary>求值这个节点本身（子式之外）没有副作用：读、算术、已知纯的调用与构造、条件选择。别的（调用、分配、写内存的内建）都算有。</summary>
    private static bool WithoutEffect(SemanticExpression node) =>
        node switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field
                or SemanticExpression.Binary or SemanticExpression.Unary or SemanticExpression.ArrayElement => true,
            SemanticExpression.Call call => KnownPureCalls.IsPure(call) || KnownPureCalls.IsPureValueGetter(call) || InlinedAccessorPurity.IsPureLoad(call),
            SemanticExpression.NewObject created => KnownPureCalls.IsPure(created),
            SemanticExpression.RuntimeIntrinsic intrinsic => SemanticSubstitution.IsSelect(intrinsic.Name),
            _ => false
        };

    /// <summary>每个局部在方法里被读的次数（赋值目标本身不算读）。</summary>
    private static Dictionary<int, int> LocalReadCounts(StructuredStatement.Block body)
    {
        var counts = new Dictionary<int, int>();
        foreach (var node in StructuredExpressionWalk.All(body))
        {
            if (node is SemanticExpression.Local { Id: var id })
            {
                counts[id] = counts.GetValueOrDefault(id) + 1;
            }
        }

        foreach (var assign in StructuredExpressionWalk.Semantics(body).OfType<SemanticStatement.Assign>())
        {
            if (assign.Target is SemanticExpression.Local { Id: var written })
            {
                counts[written] = counts.GetValueOrDefault(written) - 1;
            }
        }

        return counts;
    }

    /// <summary>
    /// 设值器的体就是一句 <c>this.字段 = value</c>（不可覆写、在二进制里有体）：写这个字段才等于给属性赋值。取值器只读这个字段说明不了设值器——
    /// <c>set { _x = value; OnChanged(); }</c> 的属性，别处内联进来的一次裸字段写换成属性赋值就多调了一次 OnChanged。
    /// </summary>
    private static bool SetterWritesOnly(OutliningMember setter, Model.FieldKey key, SemanticExpression? receiver, Model.MethodKey caller, ICalleeOutliningFacts facts)
    {
        var verdict = facts.ResolveField(key) is { } field
            && facts.Candidates(caller, field, receiver).FirstOrDefault(candidate => candidate.Member.Identity == setter.Identity) is { IsStatic: false, IsOverridable: false } bodied
            && facts.Body(bodied) is { } body
            && InlinedAccessorBodies.IsTrivialSetter(body, field.Name);
        if (s_traceNamedGetter)
        {
            Console.Error.WriteLine($"[named-setter] {caller} {key.DeclaringType.Name}.{key.Name} → {setter.Name} {(verdict ? "trivial" : "unverified")}");
        }

        return verdict;
    }

    /// <summary>
    /// 名字对上的取值器自己有没有说它读的就是这个字段：以它在二进制里的体为准——体就是 <c>return this.字段</c> 才是（true），
    /// 是别的就不是（false）；没有体可比、或它可以被覆写（写回去绑定到的可能是派生类的实现）时说不清（null）。只有 true 才换。
    /// 名字只用来找候选，不当证据：Json.NET 一份导出里按名字换的 16 处有 13 处是错的——<c>DateTimeOffset._dateTime</c> 对上的 <c>DateTime</c> 是
    /// <c>ClockDateTime</c>（算上了时差），<c>JsonSerializer._checkAdditionalContent</c>（bool?）对上的属性带默认值、是虚的，
    /// <c>JsonProperty._defaultValue</c> 对上的属性先看 <c>_hasExplicitDefaultValue</c>。对的那 3 处（<c>KeyValuePair.key</c>）体就是一句 return。
    /// </summary>
    private static bool? NamedGetterBody(
        Model.MethodKey getter,
        OutliningMember field,
        Model.FieldKey key,
        SemanticExpression owner,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts,
        out TypeConstraint? returned)
    {
        bool? verdict = null;
        SemanticExpression? template = null;
        returned = null;
        if (facts.ReturningMethods(caller, field, owner).FirstOrDefault(candidate => candidate.Method.Name == getter.Name && !candidate.IsStatic) is { } bodied
            && facts.Body(bodied) is { } body)
        {
            template = Template(body);
            verdict = template is not null
                && Unconverted(template) is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var read }
                && Unconverted(receiver) is SemanticExpression.Parameter { Index: -1 }
                && facts.ResolveField(read)?.Identity == field.Identity;
            // 取值器声明的返回类型（metadata 签名）：枚举到同宽枚举的转换在 IL 里不产生指令，体里那句 return 还是字段的类型。
            returned = verdict == true ? CalleeOutliningFolding.DeclaredReturn(bodied, body) : null;
        }

        if (s_traceNamedGetter)
        {
            Console.Error.WriteLine(
                $"[named-getter] {caller} {key.DeclaringType.Name}.{key.Name} → {getter.Name} "
                + (verdict is null ? "no-body" : (verdict == true ? "trivial" : "refuted") + " body=" + (template is null ? "(不是一句 return)" : SemanticDump.Expression(template))));
        }

        return verdict;
    }

    /// <summary>
    /// 值类型 <c>new T(a, b)</c>，T 没有这个元数的公开构造、实例字段正好这么多：实参是按布局摆的（寄存器或栈上按字段逐个放的，<c>new NetworkPongMessage(ReadDouble(r), ReadDouble(r))</c>），写成对象初始化器。
    /// 字段里有嵌套的值类型时按叶子数：HFA 按 lane 摆的（Plane 是 Vector3 + float，四个 float 在 s0–s3 里返回，<c>new Plane(n.x, n.y, n.z, d)</c>，g3 RFShard.GetSlicePlane），
    /// 见 <see cref="Grouped"/>。
    /// </summary>
    private static SemanticExpression.NewObject? FieldsOfCtorlessValue(SemanticExpression expression, Model.MethodKey caller, ICalleeOutliningFacts facts, IInstanceFieldLookup? lookup)
    {
        if (expression is not SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, Arguments: { IsDefaultOrEmpty: false } arguments, CollectionItems.IsDefaultOrEmpty: true, Type: TypeConstraint.ManagedValue, ObjectType: var type } created
            || lookup?.ValueTypeInstanceFields(type, caller.DeclaringType) is not { } layout
            // 枚举的 new E(值) 由发射写成成员。
            || layout.Any(field => field.Key.Name == "value__")
            || lookup.IsValueType(type, caller.DeclaringType) != true
            // 有这个元数的构造就是那次调用。元数按元数据里的声明数（候选的形参类型不填）；声明查不到、却有带代码的构造时不知道元数，不动。
            || facts.DeclaredConstructorParameters(caller, type) is var declared
            && (declared.Any(names => names.Length == arguments.Length) || declared.Count == 0 && facts.Constructors(caller, type).Count > 0))
        {
            return null;
        }

        var ordered = layout.OrderBy(field => field.Offset).ToArray();
        var values = arguments;
        if (ordered.Length != arguments.Length)
        {
            var next = 0;
            var grouped = ImmutableArray.CreateBuilder<SemanticExpression>(ordered.Length);
            foreach (var field in ordered)
            {
                if (Grouped(field.Type, arguments, ref next, caller, lookup, 0) is not { } value)
                {
                    return null;
                }

                grouped.Add(value);
            }

            if (next != arguments.Length)
            {
                return null;
            }

            values = grouped.MoveToImmutable();
        }

        return created with
        {
            Arguments = values,
            Members = [.. ordered.Select(field => field.Key)],
            ParameterTypes = [.. ordered.Select(field => field.Type)]
        };
    }

    /// <summary>
    /// 一个字段按叶子取走的实参：标量字段取一个；嵌套的值类型字段依次取它各叶子的，正好是同一颗值的各个成员（<c>n.x, n.y, n.z</c>）就是那颗值，
    /// 否则按成员拼一颗（<c>new Vector3 { x = a, y = b, z = c }</c>）。实参本身已是整颗值的不按叶子拆。
    /// </summary>
    private static SemanticExpression? Grouped(TypeConstraint type, ImmutableArray<SemanticExpression> arguments, ref int next, Model.MethodKey caller, IInstanceFieldLookup lookup, int depth)
    {
        if (type is not TypeConstraint.ManagedValue { Type: var nested }
            || lookup.ValueTypeInstanceFields(nested, caller.DeclaringType) is not { Length: > 0 } inner
            || inner.Any(field => field.Key.Name == "value__"))
        {
            return next < arguments.Length && arguments[next].Type is not TypeConstraint.ManagedValue ? arguments[next++] : null;
        }

        if (depth > 3)
        {
            return null;
        }

        var fields = inner.OrderBy(field => field.Offset).ToArray();
        var parts = new SemanticExpression[fields.Length];
        for (var index = 0; index < fields.Length; index++)
        {
            if (Grouped(fields[index].Type, arguments, ref next, caller, lookup, depth + 1) is not { } part)
            {
                return null;
            }

            parts[index] = part;
        }

        if (parts[0] is SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue { Type: var whole } } receiver }
            && Model.TypeKey.SameDefinition(whole, nested)
            && FlowEquivalence.IsPure(receiver)
            && parts.Select((part, index) => part is SemanticExpression.Field { IsStatic: false, Receiver: { } other, Key.Name: var name }
                    && name == fields[index].Key.Name
                    && StructuralEquality.Equal(other, receiver))
                .All(same => same))
        {
            return receiver;
        }

        return new SemanticExpression.NewObject(nested, [.. parts], type, parts[0].Evidence, [.. fields.Select(field => field.Type)])
        {
            Members = [.. fields.Select(field => field.Key)]
        };
    }

    /// <summary>
    /// 可以展开回定义的局部：只写一次（不在 lambda 里出现），定义没有副作用，定义那一句之后到读它的那一句之间只有别的这种定义，
    /// 读它的只有那一句（一句简单语句，不是循环）和后面的这种定义。展开之后在那一句里求值，读到的还是同一颗值。
    /// </summary>
    private static Dictionary<int, SemanticExpression> Absorbable(StructuredStatement.Block body, HashSet<int> aliased)
    {
        var result = new Dictionary<int, SemanticExpression>();
        var counts = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .ToDictionary(group => group.Key, group => group.Count());
        void Visit(StructuredStatement.Block block)
        {
            var statements = block.Statements;
            for (var start = 0; start < statements.Length; start++)
            {
                var end = start;
                while (end < statements.Length
                    && statements[end] is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value } }
                    && PureValue(value))
                {
                    end++;
                }

                if (end == start || end >= statements.Length || statements[end] is not StructuredStatement.Semantic user)
                {
                    continue;
                }

                var inUser = SemanticExpressionWalk.All(user.Statement).OfType<SemanticExpression.Local>()
                    .GroupBy(local => local.Id)
                    .ToDictionary(group => group.Key, group => group.Count());
                for (var index = start; index < end; index++)
                {
                    var assign = (SemanticStatement.Assign)((StructuredStatement.Semantic)statements[index]).Statement;
                    var id = ((SemanticExpression.Local)assign.Target).Id;
                    var later = statements.Skip(index + 1).Take(end - index - 1)
                        .Sum(item => SemanticExpressionWalk.All(((SemanticStatement.Assign)((StructuredStatement.Semantic)item).Statement).Value)
                            .Count(node => node is SemanticExpression.Local local && local.Id == id));
                    // 展开把定义挪到用它的那一句：中间的纯赋值改了定义里读到的局部（`t = a.f; a = b; Use(t)`）时挪过去读的就是另一个值。
                    var operands = SemanticExpressionWalk.All(assign.Value).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
                    var reassigned = operands.Count > 0
                        && statements.Skip(index + 1).Take(end - index - 1)
                            .Any(item => ((SemanticStatement.Assign)((StructuredStatement.Semantic)item).Statement).Target is SemanticExpression.Local { Id: var overwritten }
                                && operands.Contains(overwritten));
                    // 用它的那一句按写算的只是保守估计（形参类型不明的调用实参）：那一句里单独看有没有真的写。
                    // 便宜的计数先比，整体扫写的次数放最后（大方法里这种定义很多）。
                    if (inUser.GetValueOrDefault(id) > 0
                        && !reassigned
                        && counts.GetValueOrDefault(id) == 1 + inUser[id] + later
                        && !aliased.Contains(id)
                        && !operands.Any(aliased.Contains)
                        && !SemanticExpressionWalk.All(assign.Value).Any(node => node is SemanticExpression.Local local && local.Id == id)
                        && !WritesThrough(user.Statement, id)
                        && HasSingleWriteSite(body, id, aliased, excluded: user))
                    {
                        result[id] = assign.Value;
                    }
                }

                start = end;
            }
        }

        void Walk(StructuredStatement statement)
        {
            if (statement is StructuredStatement.Block block)
            {
                Visit(block);
            }

            foreach (var child in statement is StructuredStatement.Block own ? own.Statements.SelectMany(StructuredBlocks.Children) : StructuredBlocks.Children(statement))
            {
                Walk(child);
            }
        }

        Walk(body);
        return result;
    }

    /// <summary>整个式子没有副作用：读、算术、已知纯的调用与构造。</summary>
    private static bool PureValue(SemanticExpression value) =>
        SemanticExpressionWalk.All(value).All(node => node switch
        {
            SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Field or SemanticExpression.Binary or SemanticExpression.Unary => true,
            SemanticExpression.Call call => KnownPureCalls.IsPure(call) || KnownPureCalls.IsPureValueGetter(call) || InlinedAccessorPurity.IsPureLoad(call),
            SemanticExpression.NewObject created => KnownPureCalls.IsPure(created),
            _ => false
        });

    private static bool Is(SemanticExpression? expression, int id) => expression is SemanticExpression.Local local && local.Id == id;

    /// <summary>这一句可能经引用写这个局部：赋值目标以它为根、按值类型接收者调用、按引用（或形参类型不明）交给调用、交给写内存的内建。</summary>
    private static bool WritesThrough(SemanticStatement statement, int id) =>
        statement is SemanticStatement.Assign { Target: var target } && StructuredLocalWrites.IsRootedAt(target, id)
        || SemanticExpressionWalk.All(statement).Any(node => node switch
        {
            SemanticExpression.Call call when KnownPureCalls.IsPure(call) || KnownPureCalls.IsPureValueGetter(call) || InlinedAccessorPurity.IsPureLoad(call) => false,
            SemanticExpression.Call call =>
                Is(call.Receiver, id) && call.Receiver!.Type is TypeConstraint.ManagedValue
                || call.Arguments.Select((argument, index) => (argument, index)).Any(item => Is(item.argument, id)
                    && (call.ParameterTypes.IsDefault || item.index >= call.ParameterTypes.Length || call.ParameterTypes[item.index] is TypeConstraint.ManagedByRef or TypeConstraint.Unknown)),
            SemanticExpression.RuntimeIntrinsic intrinsic => !SemanticSubstitution.IsSelect(intrinsic.Name) && intrinsic.Arguments.Any(argument => Is(argument, id)),
            _ => false
        });

    /// <summary>
    /// 只写一次、定义是没有副作用的取值、全部的读都在后面同一句里的局部 → 它的定义（<see cref="AbsorbedFold"/> 用）。定义与那一句之间只隔着
    /// 纯的局部赋值，它们不改定义里读到的局部、也不读这个局部。用它的那一句本身也可以是一条纯赋值（<see cref="Absorbable"/> 把连着的纯赋值
    /// 都算成前面那一串，用处只认串后第一句——构造比对要的是那个口径）。被 lambda 捕获、可能经引用写的不算。
    /// </summary>
    private static Dictionary<int, SemanticExpression> MergedReads(StructuredStatement.Block body, HashSet<int> aliased)
    {
        var result = new Dictionary<int, SemanticExpression>();
        var reads = LocalReadCounts(body);

        void Visit(StructuredStatement.Block block)
        {
            var statements = block.Statements;
            for (var index = 0; index < statements.Length; index++)
            {
                if (statements[index] is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id }, Value: var value } }
                    || reads.GetValueOrDefault(id) <= 0
                    || aliased.Contains(id)
                    || !PureValue(value)
                    || SemanticExpressionWalk.All(value).Any(node => Is(node, id)))
                {
                    continue;
                }

                var operands = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
                if (operands.Any(aliased.Contains))
                {
                    continue;
                }
                for (var next = index + 1; next < statements.Length; next++)
                {
                    if (statements[next] is not StructuredStatement.Semantic user)
                    {
                        break;
                    }

                    var count = SemanticExpressionWalk.All(user.Statement).Count(node => Is(node, id));
                    if (count > 0)
                    {
                        if (count == reads[id]
                            && !WritesThrough(user.Statement, id)
                            && HasSingleWriteSite(body, id, aliased))
                        {
                            result[id] = value;
                        }

                        break;
                    }

                    if (user.Statement is not SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var written }, Value: var between }
                        || !PureValue(between)
                        || operands.Contains(written)
                        || written == id)
                    {
                        break;
                    }
                }
            }
        }

        void Walk(StructuredStatement statement)
        {
            if (statement is StructuredStatement.Block block)
            {
                Visit(block);
            }

            foreach (var child in statement is StructuredStatement.Block own ? own.Statements.SelectMany(StructuredBlocks.Children) : StructuredBlocks.Children(statement))
            {
                Walk(child);
            }
        }

        Walk(body);
        return result;
    }

    /// <summary>
    /// <c>new T(x)</c>，T 的构造从这里访问不到（internal），x 的类型上有一个只有 <c>ret</c> 的取值器返回 T：源码是 <c>x.M</c>。
    /// 单字段的值类型就是那颗引用，取值器什么都不用做，调用留在机器码里也看不出写了什么，构造是按紧跟的字段写认出来的（<c>hitEffect.main</c>）。
    /// </summary>
    private static SemanticExpression.Call? IdentityGetterRead(SemanticExpression expression, Model.MethodKey caller, ICalleeOutliningFacts facts) =>
        expression is SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, Arguments: [{ Type: TypeConstraint.ManagedReference { Type: { } owner } } argument], ObjectType: var created }
        && facts.Constructors(caller, created).Count == 0
        && facts.IdentityGetter(caller, owner, created) is { } getter
            ? new SemanticExpression.Call(getter.Method, getter.Method.Name, argument, [], CallDispatch.Direct, expression.Type, expression.Evidence, [])
            : null;

    /// <summary>
    /// <c>x = new T(); x.f = v;</c>，f 从这里访问不到：T 的构造被内联了（尾巴抄开之后才看得见：clang 把几种 T 的同一段构造尾巴合并过，语义层上 x 是汇合局部）。
    /// 候选取 T 的实例构造函数，它们的体（直线的 this 字段写）和紧跟的几句写按字段身份逐句比，形参绑定到写进去的值，都对上就是 <c>x = new T(args)</c>；
    /// 无参的（<c>InitStage() : base(StageType.InitStage)</c>，写的都是常量）一样，写掉那几句。
    /// </summary>
    private static StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, Model.MethodKey caller, ICalleeOutliningFacts facts, StructuredStatement.Block whole)
    {
        var changed = false;
        var statements = RewriteTransformingPublicWrappers(block.Statements, caller, facts, whole, ref changed);
        if (!ReferenceEquals(statements, block.Statements))
        {
            block = block with { Statements = statements };
        }

        var output = ImmutableArray.CreateBuilder<StructuredStatement>(block.Statements.Length);
        for (var index = 0; index < block.Statements.Length; index++)
        {
            var statement = Nested(block.Statements[index], caller, facts, whole);
            changed |= !ReferenceEquals(statement, block.Statements[index]);
            // 抽象类分配不出来：拿 klass 当实参、结果没人用的那次调用不是 new（线程静态字段取基址的 helper 留下的，字段读已经折好了）。
            if (statement is StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: true, ObjectType: var made } } }
                && facts.IsAbstractType(made))
            {
                changed = true;
                continue;
            }

            // 条件读了两遍同一个成员，clang 先读进寄存器（`length = x._length; if (length >= 1 && length == x._cursor)`）：代回去才是方法体里的式子。这一句后面没人用就是死的，后面的趟会删。
            if (statement is StructuredStatement.If { Condition: var condition } branch
                && index > 0
                && block.Statements[index - 1] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local temporary, Value: SemanticExpression.Field read }
                }
                && SemanticExpressionWalk.All(condition).Any(node => node is SemanticExpression.Local local && local.Id == temporary.Id))
            {
                var inlined = SemanticExpressionMap.Map(condition, node => node is SemanticExpression.Local local && local.Id == temporary.Id ? read : node);
                if ((Folded(inlined, caller, facts) ?? FoldedNegation(inlined, caller, facts)) is { } outlined)
                {
                    statement = branch with { Condition = outlined };
                    changed = true;
                    // 除了这个条件没人读这个临时局部：连同这次读一起去掉（读进局部的这一句不是源码里的）。
                    if (StructuredExpressionWalk.All(whole).Count(node => node is SemanticExpression.Local local && local.Id == temporary.Id)
                        == SemanticExpressionWalk.All(condition).Count(node => node is SemanticExpression.Local local && local.Id == temporary.Id) + 1)
                    {
                        output.RemoveAt(output.Count - 1);
                    }
                }
            }

            // 分配可能直接赋给字段链（`this.Options = (BsonString)GetUninitializedObject(…)`，随后经同一条链写字段）：拷贝合并、读回字段那两趟把
            // `x = 分配; this.Options = x; x._value = …` 收成了这个样子，构造照样按经它的写认。
            if (statement is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: var created, Value: var value } assign
                } semantic
                && (created is SemanticExpression.Local || IsFieldPath(created))
                && Allocated(value) is var (type, proven)
                && Construction(block, index + 1, created, type, proven, caller, facts) is var (arguments, parameterTypes, consumed, end))
            {
                var evidence = value.Evidence;
                output.Add(semantic with
                {
                    Statement = assign with
                    {
                        Value = value is SemanticExpression.NewObject allocation
                            ? allocation with { Arguments = arguments, ParameterTypes = parameterTypes }
                            : new SemanticExpression.NewObject(type, arguments, created.Type is TypeConstraint.ManagedReference ? created.Type : new TypeConstraint.ManagedReference(type, evidence), evidence, parameterTypes)
                    }
                });
                for (var kept = index + 1; kept < end; kept++)
                {
                    if (!consumed.Contains(kept))
                    {
                        output.Add(Nested(block.Statements[kept], caller, facts, whole));
                    }
                }

                index = end - 1;
                changed = true;
                continue;
            }

            if (StatementSequence(output, statement, caller, facts, whole) is var (replaced, sequence))
            {
                output.Count -= replaced;
                output.Add(sequence);
                changed = true;
                continue;
            }

            if (statement is StructuredStatement.Semantic { Statement: var first } plain
                && Written(first) is var (_, root, _)
                && root.Type is TypeConstraint.ManagedValue { Type: var owner }
                && StructuredRemainderPass.ReadsOnly(root)
                && ValueConstruction(block, index, root, owner, caller, facts, output, whole) is var (values, types, taken, last, droppedDefIndex, postReadbacks))
            {
                if (output.Count > 0 && IsWholeZero(output[^1], root))
                {
                    output.RemoveAt(output.Count - 1);
                }

                if (droppedDefIndex >= 0 && droppedDefIndex < output.Count)
                {
                    output.RemoveAt(droppedDefIndex);
                }

                output.Add(plain with
                {
                    Statement = new SemanticStatement.Assign(
                        root,
                        new SemanticExpression.NewObject(owner, values, root.Type, first.Evidence, types),
                        first.Evidence)
                });
                foreach (var readback in postReadbacks)
                {
                    output.Add(new StructuredStatement.Semantic(readback, readback.Evidence));
                }

                for (var kept = index + 1; kept < last; kept++)
                {
                    if (!taken.Contains(kept))
                    {
                        output.Add(Nested(block.Statements[kept], caller, facts, whole));
                    }
                }

                index = last - 1;
                changed = true;
                continue;
            }

            output.Add(statement);
        }

        return changed ? block with { Statements = output.ToImmutable() } : block;
    }

    private static StructuredStatement Nested(StructuredStatement statement, Model.MethodKey caller, ICalleeOutliningFacts facts, StructuredStatement.Block whole) =>
        statement switch
        {
            StructuredStatement.Block nested => RewriteBlock(nested, caller, facts, whole),
            StructuredStatement.If conditional => conditional with
            {
                Then = RewriteBlock(conditional.Then, caller, facts, whole),
                Else = conditional.Else is { } otherwise ? RewriteBlock(otherwise, caller, facts, whole) : null
            },
            StructuredStatement.While loop => loop with { Body = RewriteBlock(loop.Body, caller, facts, whole) },
            StructuredStatement.DoWhile loop => loop with { Body = RewriteBlock(loop.Body, caller, facts, whole) },
            StructuredStatement.For loop => loop with { Body = RewriteBlock(loop.Body, caller, facts, whole) },
            StructuredStatement.ForEach loop => loop with { Body = RewriteBlock(loop.Body, caller, facts, whole) },
            StructuredStatement.Using scope => scope with { Body = RewriteBlock(scope.Body, caller, facts, whole) },
            StructuredStatement.Switch selection => selection with
            {
                Cases = [.. selection.Cases.Select(item => item with { Body = RewriteBlock(item.Body, caller, facts, whole) })],
                Default = RewriteBlock(selection.Default, caller, facts, whole)
            },
            StructuredStatement.Try guarded => guarded with
            {
                Body = RewriteBlock(guarded.Body, caller, facts, whole),
                Handler = RewriteBlock(guarded.Handler, caller, facts, whole),
                Catches = guarded.Catches.IsDefaultOrEmpty
                    ? guarded.Catches
                    : [.. guarded.Catches.Select(clause => clause with { Body = RewriteBlock(clause.Body, caller, facts, whole) })],
                Finally = guarded.Finally is { } fin ? RewriteBlock(fin, caller, facts, whole) : null
            },
            _ => statement
        };

    /// <summary>
    /// 成员访问不到、构造函数又不在方法表里（总被内联，没有体可比）：形参名和成员名一一对上的公开构造函数就是它（<c>new KeyValuePair&lt;K, V&gt; { key = a, value = b }</c>，
    /// 那个构造是 <c>KeyValuePair(K key, V value)</c>）。名字比时忽略大小写和 <c>_</c>、<c>m_</c> 前缀。
    /// </summary>
    private static SemanticExpression? NamedConstructor(SemanticExpression.NewObject initializer, Model.MethodKey caller, ICalleeOutliningFacts facts)
    {
        static string Plain(string name) =>
            (name.StartsWith("m_", StringComparison.Ordinal) ? name[2..] : name.TrimStart('_')).ToLowerInvariant();

        // 共享代码里的类型键可能只剩简单名（`KeyValuePair`，同名的静态类顶上来）：成员的声明类型才是那个泛型定义。
        // 仅当只有一个构造函数与成员名唯一匹配时才改写（多重载同名歧义时不猜），且限定于值类型或不可变 BCL 包装类型。
        if (initializer.Type is not TypeConstraint.ManagedValue
            && !(initializer.ObjectType.Namespace == "System" && initializer.ObjectType.Name.StartsWith("Tuple`", StringComparison.Ordinal)))
        {
            return null;
        }

        SemanticExpression? matched = null;
        foreach (var names in facts.DeclaredConstructorParameters(caller, initializer.Members[0].DeclaringType))
        {
            if (names.Length != initializer.Members.Length)
            {
                continue;
            }

            var ordered = names.Select(name => initializer.Members.ToList().FindIndex(member => Plain(member.Name) == Plain(name))).ToArray();
            if (ordered.All(at => at >= 0) && ordered.Distinct().Count() == ordered.Length)
            {
                if (matched is not null)
                {
                    return null;
                }

                matched = initializer with
                {
                    Arguments = [.. ordered.Select(at => initializer.Arguments[at])],
                    ParameterTypes = default,
                    Members = default
                };
            }
        }

        return matched;
    }

    /// <summary>IL2CPP_TRACE_INITCTOR=1：访问不到成员的对象初始化器按构造函数的体认回去时，每个候选为什么没对上。</summary>
    private static readonly bool s_traceInitializer = Environment.GetEnvironmentVariable("IL2CPP_TRACE_INITCTOR") == "1";

    private static void TraceInitializer(SemanticExpression.NewObject initializer, string why)
    {
        if (s_traceInitializer)
        {
            Console.Error.WriteLine($"[init-ctor] new {initializer.ObjectType.FullName} {{ {string.Join(", ", initializer.Members.Select(member => member.Name))} }}：{why}");
        }
    }

    /// <summary>
    /// 对象初始化器的成员访问不到（<c>new Vector2Int { m_X = 1 }</c>）：T 的构造被内联，零实参的写被折掉了。
    /// 构造体写的字段要盖住所有成员，初始化器里没有的字段是零（只能绑到形参上）。
    /// </summary>
    private static SemanticExpression? InitializerConstructor(SemanticExpression.NewObject initializer, Model.MethodKey caller, ICalleeOutliningFacts facts)
    {
        var written = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        var inaccessible = false;
        foreach (var (member, value) in initializer.Members.Zip(initializer.Arguments))
        {
            if (facts.ResolveField(member) is not { } field)
            {
                return NamedConstructor(initializer, caller, facts);
            }

            if (!written.TryAdd(field.Identity, value))
            {
                return null;
            }

            inaccessible |= facts.IsWritable(caller, field) == false;
        }

        if (!inaccessible)
        {
            return null;
        }

        foreach (var candidate in facts.Constructors(caller, initializer.ObjectType))
        {
            if (facts.Body(candidate) is not { } body)
            {
                TraceInitializer(initializer, $"{candidate.Method} 没有体");
                continue;
            }

            var flattened = new List<(string Field, SemanticExpression Value)>();
            if (!Flatten(body, null, flattened, facts, 0) || flattened.Count < written.Count)
            {
                TraceInitializer(initializer, $"{candidate.Method} 的体摊不成字段写（{flattened.Count} / {written.Count}）");
                continue;
            }


            var parameters = body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
            var bound = new Dictionary<int, SemanticExpression>();
            var covered = 0;
            var matches = true;
            foreach (var (field, pattern) in flattened)
            {
                if (written.TryGetValue(field, out var value))
                {
                    covered++;
                    matches &= Unify(pattern, value, bound, facts, 0);
                }
                else
                {
                    // 初始化器里没有的字段是零：形参取零，常量零不用绑。
                    matches &= pattern switch
                    {
                        SemanticExpression.Parameter { Index: >= 0 and var index } => bound.TryAdd(index, new SemanticExpression.Constant(0, pattern.Type, initializer.Evidence)),
                        SemanticExpression.Constant => SemanticConstants.TryInt64(pattern, out var zero) && zero == 0,
                        _ => false
                    };
                }
            }

            if (!matches
                || covered != written.Count
                || parameters.Any(parameter => !bound.ContainsKey(parameter.Index))
                || candidate.HasSameArityOverload && !CalleeOutliningFolding.BindsByExactTypes([.. parameters.Select(parameter => bound[parameter.Index])], body))
            {
                TraceInitializer(initializer, $"{candidate.Method} 对不上（matches={matches} covered={covered}/{written.Count} 形参 {parameters.Length} 绑了 {bound.Count}）");
                continue;
            }

            return initializer with
            {
                Arguments = [.. parameters.Select(parameter => bound[parameter.Index])],
                ParameterTypes = [.. parameters.Select(parameter => parameter.Type)],
                Members = default
            };
        }

        TraceInitializer(initializer, $"没有体对得上的构造（候选 {facts.Constructors(caller, initializer.ObjectType).Count} 个）");

        // 没有这样的构造，有返回这个值的静态方法（转换运算符）体就是这个初始化器：LayerMask 只能经 implicit 转换写 m_Mask（`new LayerMask { m_Mask = -1 }` 是 `(LayerMask)(-1)`）。
        foreach (var candidate in facts.StaticFunctions(caller, initializer.ObjectType))
        {
            if (!facts.MatchesMetadataReturnType(candidate, initializer.ObjectType)
                || facts.Body(candidate) is not { } body
                || body.ReturnType is not TypeConstraint.ManagedValue { Type: var returned }
                || !Model.TypeKey.SameDefinition(returned, initializer.ObjectType))
            {
                continue;
            }

            var parameters = body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
            var bound = new Dictionary<int, SemanticExpression>();
            var matched = Template(body) switch
            {
                SemanticExpression.NewObject { Members.IsDefaultOrEmpty: false } template =>
                    template.Members.SequenceEqual(initializer.Members)
                    && template.Arguments.Zip(initializer.Arguments).All(pair => Unify(pair.First, pair.Second, bound, facts, 0)),
                // 单字段的值就在那个寄存器里，体里只有 `return 形参`。
                SemanticExpression.Parameter { Index: >= 0 } single when initializer.Arguments is [_] =>
                    Unify(single, initializer.Arguments[0], bound, facts, 0),
                _ => false
            };
            if (matched && parameters.All(parameter => bound.ContainsKey(parameter.Index)))
            {
                return new SemanticExpression.Call(
                    candidate.Method,
                    candidate.Method.Name,
                    null,
                    [.. parameters.Select(parameter => bound[parameter.Index])],
                    CallDispatch.Direct,
                    initializer.Type,
                    initializer.Evidence,
                    [.. parameters.Select(parameter => parameter.Type)]);
            }
        }

        return NamedConstructor(initializer, caller, facts);
    }

    /// <summary>
    /// 值类型没有分配：<c>R.f = a; R.g = b;</c>（局部、数组元素、字段都可以），f 访问不到，构造体写的字段这几句都写了：<c>R = new T(a, b)</c>
    /// （<c>ray.m_Origin = o; ray.m_Direction = d.normalized;</c> 是 <c>new Ray(o, d)</c>）。构造体没写到的这几句留在后面。
    /// </summary>
    private static (
        ImmutableArray<SemanticExpression> Arguments,
        ImmutableArray<TypeConstraint> ParameterTypes,
        HashSet<int> Consumed,
        int End,
        int DroppedDefIndex,
        ImmutableArray<SemanticStatement> PostReadbacks)? ValueConstruction(
        StructuredStatement.Block block,
        int start,
        SemanticExpression root,
        Model.TypeKey type,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts,
        ImmutableArray<StructuredStatement>.Builder preceding,
        StructuredStatement.Block whole)
    {
        var writes = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        var written = new Dictionary<string, int>(StringComparer.Ordinal);
        var fieldKeys = new Dictionary<string, Model.FieldKey>(StringComparer.Ordinal);
        var inaccessible = new HashSet<string>(StringComparer.Ordinal);
        var end = start;
        for (; end < block.Statements.Length; end++)
        {
            if (block.Statements[end] is not StructuredStatement.Semantic { Statement: var statement }
                || (Written(statement) ?? TrivialSetterWrite(statement, root, caller, facts)) is not var (key, receiver, written0)
                || !StructuralEquality.Equal(receiver, root)
                // 读的是这几句里已经写过的字段（`ray.m_Direction` 写完再按 `plane.normal` 读回 m_Normal）：就是写进去的那个值，与构造体里读 this.f 一样代回去比。
                || ReadsOfWritten(written0, root, writes, facts) is not { } value
                || SemanticExpressionWalk.All(value).Any(node => StructuralEquality.Equal(node, root))
                || facts.ResolveField(key) is not { } member
                || !writes.TryAdd(member.Identity, value))
            {
                break;
            }

            written[member.Identity] = end;
            fieldKeys[member.Identity] = key;
            if (facts.IsWritable(caller, member) == false)
            {
                inaccessible.Add(member.Identity);
            }
        }

        if (inaccessible.Count == 0)
        {
            return null;
        }

        var zeroed = start > 0 && IsWholeZero(block.Statements[start - 1], root);
        foreach (var candidate in facts.Constructors(caller, type))
        {
            if (facts.Body(candidate) is not { } body
                || body.Parameters.All(parameter => parameter.Index < 0)
                || (BindConstructor(body, writes, facts, zeroed) ?? BindConstructor(body, writes, facts, zeroed, StructuredLine(candidate, facts))) is not { } bound
                || !inaccessible.All(bound.Fields.Contains))
            {
                continue;
            }

            var parameters = body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
            if (parameters.Any(parameter => !bound.Values.ContainsKey(parameter.Index))
                || candidate.HasSameArityOverload && !CalleeOutliningFolding.BindsByExactTypes([.. parameters.Select(parameter => bound.Values[parameter.Index])], body))
            {
                continue;
            }

            return (
                [.. parameters.Select(parameter => bound.Values[parameter.Index])],
                [.. parameters.Select(parameter => parameter.Type)],
                [.. bound.Fields.Select(field => written[field])],
                end,
                -1,
                ImmutableArray<SemanticStatement>.Empty);
        }

        // clang 常把构造体里计算并写入私有字段的纯表达式（例如 `direction = Vector3.forward.normalized; ray.m_Direction = direction;`）
        // 复用给后续读 `ray.direction` 的位置（CSE）。若该单赋值纯局部 `L` 在其定义与构造之间没有被读过，
        // 且对应字段有经体核实的公开属性取值器（`Ray.get_direction`），展开 `L` 的定义去匹配构造函数，
        // 匹配成功后改为 `ray = new Ray(...); direction = ray.direction;`（完全等价、无多余计算、无 CS0122）。
        var localWriteCounts = new Dictionary<int, int>();
        foreach (var assign in StructuredExpressionWalk.Semantics(whole).OfType<SemanticStatement.Assign>())
        {
            if (assign.Target is SemanticExpression.Local writtenLocal)
            {
                localWriteCounts[writtenLocal.Id] = localWriteCounts.GetValueOrDefault(writtenLocal.Id) + 1;
            }
        }

        var aliasedCseLocals = new HashSet<int>();
        var aliasedCseParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(whole, AliasPinOptions.ForStructuringAliasPinning, aliasedCseLocals, aliasedCseParams);

        foreach (var memberId in inaccessible)
        {
            if (writes[memberId] is not SemanticExpression.Local cseLocal
                || aliasedCseLocals.Contains(cseLocal.Id)
                || localWriteCounts.GetValueOrDefault(cseLocal.Id) != 1
                || !HasSingleWriteSite(whole, cseLocal.Id, aliasedCseLocals)
                || !fieldKeys.TryGetValue(memberId, out var fieldKey)
                || facts.ResolveField(fieldKey) is not { } resolvedField
                || facts.NamedGetter(caller, resolvedField, fieldKey.DeclaringType) is not { } getterKey
                || NamedGetterBody(getterKey, resolvedField, fieldKey, root, caller, facts, out var getterType) != true)
            {
                continue;
            }

            var defIndex = -1;
            SemanticExpression? defValue = null;
            for (var p = preceding.Count - 1; p >= 0; p--)
            {
                if (preceding[p] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal, Value: var rhs }
                    }
                    && targetLocal.Id == cseLocal.Id)
                {
                    defIndex = p;
                    defValue = rhs;
                    break;
                }

                if (StructuredExpressionWalk.All(preceding[p]).Any(node => node is SemanticExpression.Local used && used.Id == cseLocal.Id))
                {
                    break;
                }
            }

            if (defIndex < 0 || defValue is null || !PureTemplate(defValue))
            {
                continue;
            }

            var expandedWrites = new Dictionary<string, SemanticExpression>(writes, StringComparer.Ordinal)
            {
                [memberId] = defValue
            };
            foreach (var candidate in facts.Constructors(caller, type))
            {
                if (facts.Body(candidate) is not { } body
                    || body.Parameters.All(parameter => parameter.Index < 0)
                    || (BindConstructor(body, expandedWrites, facts, zeroed)
                        ?? BindConstructor(body, expandedWrites, facts, zeroed, StructuredLine(candidate, facts))) is not { } bound
                    || !inaccessible.All(bound.Fields.Contains))
                {
                    continue;
                }

                var parameters = body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
                if (parameters.Any(parameter => !bound.Values.ContainsKey(parameter.Index))
                    || candidate.HasSameArityOverload && !CalleeOutliningFolding.BindsByExactTypes([.. parameters.Select(parameter => bound.Values[parameter.Index])], body))
                {
                    continue;
                }

                var readbackCall = new SemanticExpression.Call(
                    getterKey,
                    getterKey.Name,
                    root,
                    [],
                    CallDispatch.Direct,
                    getterType ?? cseLocal.Type,
                    cseLocal.Evidence,
                    [])
                {
                    InlinedAccessor = InlinedAccessorKind.Getter,
                    InlinedField = fieldKey
                };
                var readback = new SemanticStatement.Assign(cseLocal, readbackCall, cseLocal.Evidence);
                return (
                    [.. parameters.Select(parameter => bound.Values[parameter.Index])],
                    [.. parameters.Select(parameter => parameter.Type)],
                    [.. bound.Fields.Select(field => written[field])],
                    end,
                    defIndex,
                    [readback]);
            }
        }

        return null;
    }

    /// <summary>
    /// 值里对 <paramref name="root"/> 已写过的字段的读（字段本身，或后备字段是它的内联取值器）换成写进去的值；没有这种读时原样。
    /// </summary>
    private static SemanticExpression? ReadsOfWritten(
        SemanticExpression value,
        SemanticExpression root,
        IReadOnlyDictionary<string, SemanticExpression> writes,
        ICalleeOutliningFacts facts) =>
        writes.Count == 0
            ? value
            : SemanticExpressionMap.Map(value, node =>
                (node switch
                {
                    SemanticExpression.Field { IsStatic: false, Receiver: { } owner, Key: var key } when StructuralEquality.Equal(owner, root) => key,
                    SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } backing, Receiver: { } owner, Arguments.Length: 0 }
                        when StructuralEquality.Equal(owner, root) => backing,
                    _ => (Model.FieldKey?)null
                }) is { } read
                && facts.ResolveField(read) is { Identity: var identity }
                && writes.TryGetValue(identity, out var stored)
                    ? stored
                    : node);

    /// <summary>
    /// 还没带实参的分配：<c>new T()</c>，或 <c>(T)GetUninitializedObject(typeof(T))</c>（T 没有无参构造，<see cref="AllocationCtorFolding.ApplyLeftoverAllocations"/> 留下的）——后者本身就证明构造被内联了。
    /// </summary>
    internal static (Model.TypeKey Type, bool Proven)? Allocated(SemanticExpression value)
    {
        if (value is SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: true, Members.IsDefaultOrEmpty: true, Type: TypeConstraint.ManagedReference, ObjectType: var created })
        {
            return (created, false);
        }

        return Semantics.JointSolver.ConstructionFacts.UninitializedType(value) is { } type
            ? (type, true) : null;
    }

    /// <summary>紧跟分配的几句写和 T 的某个带参构造对得上时：实参、形参类型、吃掉的语句（其余的写是构造之后用户自己写的）、这段写的尾。</summary>
    private static (ImmutableArray<SemanticExpression> Arguments, ImmutableArray<TypeConstraint> ParameterTypes, HashSet<int> Consumed, int End)? Construction(
        StructuredStatement.Block block,
        int start,
        SemanticExpression created,
        Model.TypeKey type,
        bool proven,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts)
    {
        // 新对象在局部里，或者已经直接存进了字段链：经字段链写的话链每次都重读，中间不许有调用（被调方可能改了那个字段）。
        var path = created is not SemanticExpression.Local;
        bool IsCreated(SemanticExpression expression) =>
            created is SemanticExpression.Local { Id: var id } ? IsLocal(expression, id) : StructuralEquality.Equal(Uncast(expression), created);
        bool Mentions(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(node => created is SemanticExpression.Local { Id: var id }
                ? node is SemanticExpression.Local { Id: var read } && read == id
                : StructuralEquality.Equal(node, created));
        bool Calls(SemanticExpression expression) =>
            SemanticExpressionWalk.All(expression).Any(node => node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.RuntimeIntrinsic);
        var writes = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        var written = new Dictionary<string, int>(StringComparer.Ordinal);
        var inaccessible = new HashSet<string>(StringComparer.Ordinal);
        var constructorCalls = new HashSet<int>();
        // 对新对象的方法调用（构造体里的 `Configure(sgm)` 内联进来就是 `x.Configure(sgm)`）也收着；每次写记下它前面有几次这样的调用（段号），
        // 候选构造体里的调用要按先后对上，段号两边一致。没有调用的构造只看第一次调用之前的那一段（以前扫描就停在那里）。
        var callSites = new List<(int Index, SemanticExpression.Call Call)>();
        var segment = new Dictionary<string, int>(StringComparer.Ordinal);
        // 新对象已经存了出去（`this._writer = obj`），构造体剩下的写排在后面：LLVM 把构造里的写挪过了这次存（BsonWriter 的
        // `new BsonBinaryWriter(binaryWriter)`）。中间没有调用、写的值不读那个位置，这次存留在原处就排在构造之后——构造里的写本来在它前面。
        var escapes = new List<SemanticExpression>();
        bool ReadsEscape(SemanticExpression value) =>
            SemanticExpressionWalk.All(value).Any(node =>
                node is SemanticExpression.Call or SemanticExpression.NewObject or SemanticExpression.RuntimeIntrinsic
                || escapes.Any(target => StructuralEquality.Equal(node, target)));
        var end = start;
        for (; end < block.Statements.Length; end++)
        {
            if (block.Statements[end] is not StructuredStatement.Semantic { Statement: var statement })
            {
                break;
            }

            if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: ".ctor", Arguments.IsDefaultOrEmpty: true, Receiver: { } constructed } }
                && IsCreated(constructed)
                && !path
                && escapes.Count == 0)
            {
                constructorCalls.Add(end);
                continue;
            }

            // 带实参的构造调用：派生构造只转调基类构造、整段内联进来，剩下的就是对新对象的这一次基类构造调用（JRaw.Create 的
            // `obj.JValue::.ctor(text, JTokenType.Raw)`）。按有序调用记，候选构造体里的 `base(…)` 也按调用记（keepBaseCalls）去对。
            if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: ".ctor", Arguments.IsDefaultOrEmpty: false, Receiver: { } based } baseInvoked }
                && IsCreated(based)
                && !path
                && escapes.Count == 0)
            {
                callSites.Add((end, baseInvoked));
                continue;
            }

            // 折回属性的内联 setter（`x.set_P(v)`）在机器码里就是一次字段写，和别的字段写之间没有先后：按写认（下面的 Written），不算调用。
            if (statement is SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: not ".ctor", InlinedAccessor: not InlinedAccessorKind.Setter, Receiver: { } callee } invoked }
                && IsCreated(callee)
                && !path
                && escapes.Count == 0)
            {
                callSites.Add((end, invoked));
                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Local, Target: var escapeTarget, Value: var escaped }
                && IsCreated(escaped)
                && !Calls(escapeTarget)
                && !Mentions(escapeTarget))
            {
                escapes.Add(escapeTarget);
                continue;
            }

            if (Written(statement) is not var (key, receiver, value)
                || !IsCreated(receiver)
                || escapes.Count > 0 && ReadsEscape(value)
                || path && Calls(value)
                || Mentions(value)
                || facts.ResolveField(key) is not { } member
                || !writes.TryAdd(member.Identity, value))
            {
                break;
            }

            written[member.Identity] = end;
            segment[member.Identity] = callSites.Count;
            if (facts.IsWritable(caller, member) == false)
            {
                inaccessible.Add(member.Identity);
            }
        }

        if (inaccessible.Count == 0 && !proven)
        {
            return null;
        }

        (ImmutableArray<SemanticExpression> Arguments, ImmutableArray<TypeConstraint> ParameterTypes, HashSet<int> Consumed, int End)? best = null;
        var bestStores = 0;
        var baseCallSites = callSites.Count(site => site.Call.Method is { Name: ".ctor" });
        var tracing = Environment.GetEnvironmentVariable("IL2CPP_TRACE_INLINED_CTOR") == "1";
        if (tracing)
        {
            Console.Error.WriteLine($"[inlined-ctor] {type.FullName} 写 [{string.Join(",", writes.Keys)}] 调用 {callSites.Count}（基类构造 {baseCallSites}） 候选 {facts.Constructors(caller, type).Count()}");
        }

        foreach (var candidate in facts.Constructors(caller, type))
        {
            var templateCalls = new List<(int Writes, SemanticExpression.Call Call)>();
            if (tracing)
            {
                var traceCalls = new List<(int Writes, SemanticExpression.Call Call)>();
                var traceBody = facts.Body(candidate);
                var traceBound = traceBody is null ? null : BindConstructor(traceBody, writes, facts, calls: traceCalls, keepBaseCalls: baseCallSites > 0);
                Console.Error.WriteLine(
                    $"[inlined-ctor]   {candidate.Method} 体 {(traceBody is null ? "无" : "有")} 绑定 {(traceBound is null ? "失败" : $"字段 {traceBound.Value.Fields.Count} 调用 {traceCalls.Count} 对上 {CallsLineUp(traceCalls, callSites, traceBound.Value, segment, facts)}")}"
                    + $" 模板调用 [{string.Join(" | ", traceCalls.Select(item => Semantics.SemanticDump.Expression(item.Call)))}] 调用方 [{string.Join(" | ", callSites.Select(item => Semantics.SemanticDump.Expression(item.Call)))}]");
            }

            if (facts.Body(candidate) is not { } body
                || BindConstructor(body, writes, facts, calls: templateCalls, keepBaseCalls: baseCallSites > 0) is not { } bound
                || !CallsLineUp(templateCalls, callSites, bound, segment, facts)
                // 调用方的基类构造调用必须由模板吃掉：留在 `new T(…)` 之后就是对造好的对象再构造一次。
                || callSites.Take(templateCalls.Count).Count(site => site.Call.Method is { Name: ".ctor" }) != baseCallSites
                // 访问不到的字段只能是构造写的；能访问的可以是用户在构造之后写的（在构造体最后一次调用之后）。写得最多的那个构造最贴近。
                || !inaccessible.Where(field => segment[field] <= templateCalls.Count).All(bound.Fields.Contains)
                // 对上的写和调用都算：只转调基类构造的派生构造（`: base(rawJson, JTokenType.Raw)`）一个字段都不写，只对上那次调用。
                || bound.Fields.Count + templateCalls.Count <= bestStores)
            {
                continue;
            }

            var parameters = body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
            if (parameters.Any(parameter => !bound.Values.ContainsKey(parameter.Index)))
            {
                continue;
            }

            // 有同元数的重载、实参的静态类型又不正好是形参类型（`new JRaw(text)`，text 是 string，还有一个 JRaw(JRaw)）：转成形参类型，
            // 恒等转换让 C# 一定挑中这一个；实参本来就是传给这个形参的，转换不改值。
            var exact = !candidate.HasSameArityOverload
                || CalleeOutliningFolding.BindsByExactTypes([.. parameters.Select(parameter => bound.Values[parameter.Index])], body);
            ImmutableArray<TypeConstraint> declared = [.. parameters.Select(parameter => parameter.Type)];
            if (tracing)
            {
                Console.Error.WriteLine($"[inlined-ctor]   选 {candidate.Method} exact={exact} 形参=[{string.Join(",", declared.Select(TypeName))}]");
            }

            bestStores = bound.Fields.Count + templateCalls.Count;
            best = (
                [.. parameters.Select((parameter, position) => exact ? bound.Values[parameter.Index] : AsParameter(bound.Values[parameter.Index], declared[position]))],
                declared,
                [.. constructorCalls, .. bound.Fields.Select(field => written[field]), .. callSites.Take(templateCalls.Count).Select(site => site.Index)],
                end);
        }

        return best;
    }

    /// <summary>
    /// 构造体里对 this 的调用按先后对上调用方对新对象的头几次调用（方法与实参照模板合一，形参绑定并进 <paramref name="bound"/>）；
    /// 绑上的每个字段，两边都落在同样几次调用之后（调用可能读这个字段，先后不能换）；构造那几段里调用方多出来的写（模板里没有）不认——
    /// 源码里用户代码插不进构造中间。没有调用的构造只认第一次调用之前那一段，和以前扫描停在第一次调用一样。
    /// </summary>
    private static bool CallsLineUp(
        List<(int Writes, SemanticExpression.Call Call)> template,
        List<(int Index, SemanticExpression.Call Call)> sites,
        (Dictionary<int, SemanticExpression> Values, HashSet<string> Fields, Dictionary<string, int> Positions) bound,
        Dictionary<string, int> segment,
        ICalleeOutliningFacts facts)
    {
        if (template.Count > sites.Count)
        {
            return false;
        }

        for (var index = 0; index < template.Count; index++)
        {
            if (!Unify(template[index].Call, sites[index].Call, bound.Values, facts, 0))
            {
                return false;
            }
        }

        return bound.Fields.All(field => segment[field] == template.Count(call => call.Writes <= bound.Positions[field]))
            && segment.All(item => bound.Fields.Contains(item.Key) || item.Value >= template.Count);
    }

    /// <summary>这句写的是哪个实例字段、写的什么：字段赋值，或折回去的内联 setter（<c>x.set_P(v)</c>，二进制里就是一次字段写）。</summary>
    /// <summary>未被内联的普通 setter 调用（如 <c>ray.set_origin(position)</c>），核实其体就是 <c>this.f = value</c> 时按写 <c>f</c> 参与构造匹配。</summary>
    private static (Model.FieldKey Key, SemanticExpression Receiver, SemanticExpression Value)? TrivialSetterWrite(
        SemanticStatement statement,
        SemanticExpression root,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts)
    {
        if (statement is not SemanticStatement.Expression
            {
                Value: SemanticExpression.Call
                {
                    Method: { Name: ['s', 'e', 't', '_', .. var property], DeclaringType: var declaring } setterMethod,
                    Receiver: { } receiver,
                    Arguments: [var value]
                }
            }
            || !StructuralEquality.Equal(receiver, root)
            || facts.ResolveMethod(new Model.MethodKey(declaring, "get_" + property)) is null
            || facts.ResolveMethod(setterMethod) is not { } setterMember)
        {
            return null;
        }

        var candidate = facts.ReturningMethods(caller, setterMember, receiver)
            .Concat(facts.Candidates(caller, setterMember, receiver))
            .FirstOrDefault(item => !item.IsStatic && !item.IsOverridable && item.Member.Identity == setterMember.Identity);
        if (candidate is null || facts.Body(candidate) is not { } body)
        {
            return null;
        }

        var flattened = new List<(string Field, SemanticExpression Value)>();
        if (!Flatten(body, null, flattened, facts, 0)
            && (StructuredLine(candidate, facts) is not { } structuredLine
                || !Flatten(body, null, flattened, facts, 0, structuredLine)))
        {
            return null;
        }

        if (flattened is not [(var fieldIdentity, SemanticExpression.Parameter { Index: 0 })])
        {
            return null;
        }

        // 从 body 里直接取回被写字段的精确 FieldKey。
        foreach (var stmt in (StraightLine(body) ?? StructuredLine(candidate, facts) ?? []))
        {
            if (Written(stmt) is (var key, SemanticExpression.Parameter { Index: < 0 }, _)
                && facts.ResolveField(key)?.Identity == fieldIdentity)
            {
                return (key, receiver, value);
            }
        }

        return null;
    }

    private static (Model.FieldKey Key, SemanticExpression Receiver, SemanticExpression Value)? Written(SemanticStatement statement) =>
        statement switch
        {
            SemanticStatement.Assign { Target: var target, Value: var value } when WrittenField(target) is var (key, receiver) => (key, receiver, value),
            SemanticStatement.Expression { Value: SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Setter, InlinedField: { } field, Receiver: { } instance, Arguments: [var written] } } => (field, instance, written),
            _ => null
        };

    /// <summary>写的是哪个实例字段。自动属性的后备字段已写成 getter 形（<c>x.get_P() = v</c>）。</summary>
    private static (Model.FieldKey Key, SemanticExpression Receiver)? WrittenField(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Field { IsStatic: false, Key: var key, Receiver: { } receiver } => (key, receiver),
            SemanticExpression.Call { Method: { Name: var getter, DeclaringType: var owner }, Receiver: { } receiver, Arguments.IsDefaultOrEmpty: true }
                when getter.StartsWith("get_", StringComparison.Ordinal) => (new Model.FieldKey(owner, $"<{getter[4..]}>k__BackingField"), receiver),
            _ => null
        };

    private static string TypeName(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: { } key } => "ref " + key.FullName,
        TypeConstraint.ManagedValue { Type: { } key } => "val " + key.FullName,
        _ => type.GetType().Name
    };

    /// <summary>实参转成形参的类型（静态类型已经是它时原样）。</summary>
    private static SemanticExpression AsParameter(SemanticExpression argument, TypeConstraint parameter) =>
        (argument.Type, parameter) switch
        {
            (TypeConstraint.ManagedReference { Type: { } actual }, TypeConstraint.ManagedReference { Type: { } declared }) when actual.Equals(declared) => argument,
            (TypeConstraint.ManagedValue { Type: { } actual }, TypeConstraint.ManagedValue { Type: { } declared }) when actual.Equals(declared) => argument,
            (_, TypeConstraint.ManagedReference or TypeConstraint.ManagedValue) => new SemanticExpression.Unary("cast", argument, parameter, argument.Evidence),
            _ => argument
        };

    /// <summary>字段链：根是局部 / 形参 / 静态字段，中间没有调用、下标、运算。</summary>
    private static bool IsFieldPath(SemanticExpression expression) =>
        expression is SemanticExpression.Field { Receiver: null or SemanticExpression.Local or SemanticExpression.Parameter or SemanticExpression.Field } field
        && (field.Receiver is not SemanticExpression.Field inner || IsFieldPath(inner));

    private static SemanticExpression Uncast(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast", Operand: var operand })
        {
            expression = operand;
        }

        return expression;
    }

    private static bool IsLocal(SemanticExpression expression, int id)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast", Operand: var operand })
        {
            expression = operand;
        }

        return expression is SemanticExpression.Local { Id: var local } && local == id;
    }

    /// <summary>
    /// 构造体是直线的 this 字段写：逐句在 <paramref name="writes"/> 里找同一字段，形参绑定到写的值。无参的基类构造调用不算；
    /// 带参的基类构造调用（<c>: base(data)</c>，被调方自己的体里已经折回来了）按基类构造的体展开，实参代进它的形参。
    /// </summary>
    /// <param name="zeroed">这些写之前整颗刚清过零（<c>r = default(T); r.f = a;</c>）：构造写零的字段，这里不用再写（clang 把这次写和清零并掉了）。</param>
    /// <param name="calls">不为 null 时构造体里可以有对 this 的方法调用：按先后记进来（连同它前面已经展开了几个字段写）；为 null 时有调用就对不上。</param>
    private static (Dictionary<int, SemanticExpression> Values, HashSet<string> Fields, Dictionary<string, int> Positions)? BindConstructor(
        SemanticMethod body,
        Dictionary<string, SemanticExpression> writes,
        ICalleeOutliningFacts facts,
        bool zeroed = false,
        List<SemanticStatement>? statements = null,
        List<(int Writes, SemanticExpression.Call Call)>? calls = null,
        bool keepBaseCalls = false)
    {
        var flattened = new List<(string Field, SemanticExpression Value)>();
        if (!Flatten(body, null, flattened, facts, 0, statements, calls, keepBaseCalls))
        {
            return null;
        }

        var bound = new Dictionary<int, SemanticExpression>();
        foreach (var (field, value) in flattened)
        {
            if (!writes.TryGetValue(field, out var written) ? !(zeroed && IsZero(value)) : !Unify(value, written, bound, facts, 0))
            {
                return null;
            }
        }

        var positions = new Dictionary<string, int>(StringComparer.Ordinal);
        for (var position = 0; position < flattened.Count; position++)
        {
            positions.TryAdd(flattened[position].Field, position);
        }

        // 一个字段都不写、只有调用（只转调基类构造的派生构造）的模板也算：由调用去对。
        return flattened.Count == 0 && calls is not { Count: > 0 } ? null : (bound, [.. flattened.Select(item => item.Field).Where(writes.ContainsKey)], positions);
    }

    private static bool IsWholeZero(StructuredStatement statement, SemanticExpression root) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: var target, Value: var value } }
        && IsZero(value)
        && StructuralEquality.Equal(target, root);

    private static bool IsZero(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "Default" }
            or SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: true, Members.IsDefaultOrEmpty: true, Type: TypeConstraint.ManagedValue }
        || value is SemanticExpression.Constant constant && (constant.Value is null || SemanticConstants.TryInt64(constant, out var bits) && bits == 0);

    private static bool Flatten(
        SemanticMethod body,
        IReadOnlyDictionary<int, SemanticExpression>? substitution,
        List<(string Field, SemanticExpression Value)> flattened,
        ICalleeOutliningFacts facts,
        int depth,
        List<SemanticStatement>? line = null,
        List<(int Writes, SemanticExpression.Call Call)>? calls = null,
        bool keepBaseCalls = false)
    {
        if (depth > 4 || (line ?? StraightLine(body)) is not { } statements)
        {
            return false;
        }

        // 体里的临时量（`v = direction.normalized; this.m_Direction = v;`）与同字段前序写（Unity 6000 `this.m_Direction = direction; this.m_Direction = direction.normalized;`）代回去比。
        var temporaries = new Dictionary<int, SemanticExpression>();
        var writtenFields = new Dictionary<string, SemanticExpression>(StringComparer.Ordinal);
        var fieldPositions = new Dictionary<string, int>(StringComparer.Ordinal);
        SemanticExpression Substitute(SemanticExpression value) =>
            SemanticExpressionMap.Map(value, node =>
                node is SemanticExpression.Parameter { Index: >= 0 and var index } && substitution is not null && substitution.TryGetValue(index, out var argument) ? argument
                : node is SemanticExpression.Local { Id: var id } && temporaries.TryGetValue(id, out var temporary) ? temporary
                : node is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: < 0 }, Key: var readKey }
                    && facts.ResolveField(readKey) is { Identity: var readId }
                    && writtenFields.TryGetValue(readId, out var fieldVal) ? fieldVal
                : node);

        foreach (var statement in statements)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var temporaryId }, Value: var computed }:
                    temporaries[temporaryId] = Substitute(computed);
                    continue;
                case SemanticStatement.Return { Value: null }:
                case SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: ".ctor", Arguments.IsDefaultOrEmpty: true, Receiver: SemanticExpression.Parameter { Index: < 0 } } }:
                    continue;
                case SemanticStatement.Expression { Value: SemanticExpression.Call { Method: { Name: ".ctor", DeclaringType: var baseType }, Arguments: var arguments, Receiver: SemanticExpression.Parameter { Index: < 0 } } baseCall }:
                {
                    // 调用方那边基类构造没内联、是一次调用（派生构造只转调 `: base(rawJson, JTokenType.Raw)`，整段内联进来就剩这次调用）：
                    // 模板里也按调用记，和调用方的那次按先后对上。
                    if (keepBaseCalls && calls is not null && depth == 0)
                    {
                        calls.Add((flattened.Count, (SemanticExpression.Call)Substitute(baseCall)));
                        continue;
                    }

                    var next = facts.Constructors(body.Method, baseType)
                        .Select(facts.Body)
                        .FirstOrDefault(candidate => candidate is not null && candidate.Parameters.Count(parameter => parameter.Index >= 0) == arguments.Length);
                    if (next is null)
                    {
                        return false;
                    }

                    var parameters = next.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
                    var inner = new Dictionary<int, SemanticExpression>();
                    for (var index = 0; index < parameters.Length; index++)
                    {
                        inner[parameters[index].Index] = Substitute(arguments[index]);
                    }

                    if (!Flatten(next, inner, flattened, facts, depth + 1, calls: calls))
                    {
                        return false;
                    }

                    continue;
                }

                // 构造体里对 this 的方法调用（`Configure(systemGameManager)`）：记下它，和它之前已经展开了几个字段写。
                case SemanticStatement.Expression { Value: SemanticExpression.Call { Method.Name: not ".ctor", InlinedAccessor: not InlinedAccessorKind.Setter, Receiver: SemanticExpression.Parameter { Index: < 0 } } invoked }
                    when calls is not null:
                    calls.Add((flattened.Count, (SemanticExpression.Call)Substitute(invoked)));
                    continue;

                case var write
                    when Written(write) is (var key, SemanticExpression.Parameter { Index: < 0 }, var value)
                         && facts.ResolveField(key) is { Identity: var identity }:
                {
                    var substituted = Substitute(value);
                    writtenFields[identity] = substituted;
                    if (fieldPositions.TryGetValue(identity, out var existingIndex))
                    {
                        flattened[existingIndex] = (identity, substituted);
                    }
                    else
                    {
                        fieldPositions[identity] = flattened.Count;
                        flattened.Add((identity, substituted));
                    }

                    continue;
                }
                default:
                    return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 结构化之后的顺序体：逐字段搬运（<c>ldr q</c> / <c>str q</c> 拆开的）要到结构化才收成整颗赋值，语义层的体比不上（<c>this.m_Array._list = a._list; …</c> 是 <c>m_Array = a</c>）。
    /// </summary>
    private static List<SemanticStatement>? StructuredLine(OutliningCandidate candidate, ICalleeOutliningFacts facts) =>
        facts.StructuredBody(candidate) is { } block && block.Statements.All(statement => statement is StructuredStatement.Semantic)
            ? [.. block.Statements.Cast<StructuredStatement.Semantic>().Select(statement => statement.Statement)]
            : null;

    /// <summary>入口起一路无条件跳到底、走遍所有块的体（调用是块终结符）：这几块的语句，不含跳转。</summary>
    private static List<SemanticStatement>? StraightLine(SemanticMethod body)
    {
        var blocks = body.Blocks.ToDictionary(block => block.Id);
        var statements = new List<SemanticStatement>();
        var visited = new HashSet<int>();
        for (var current = body.EntryBlockId; blocks.TryGetValue(current, out var block) && visited.Add(current);)
        {
            if (block.Statements.LastOrDefault() is SemanticStatement.Branch { TargetBlock: var next })
            {
                statements.AddRange(block.Statements[..^1]);
                current = next;
                continue;
            }

            statements.AddRange(block.Statements);
            break;
        }

        return visited.Count == blocks.Count ? statements : null;
    }

    /// <summary>
    /// 条件是方法返回值的反面（<c>IsDone => !_load.keepWaiting</c>，调用方 <c>while (!x.IsDone)</c> 按分支极性折成了 <c>while (x._load.keepWaiting)</c>）。
    /// 只对布尔的式子试：取反之后对上，这里就是 <c>!x.M()</c>。
    /// </summary>
    private static SemanticExpression? FoldedNegation(SemanticExpression expression, Model.MethodKey caller, ICalleeOutliningFacts facts) =>
        expression.Type is TypeConstraint.Integer { Width: 1 }
        && Inaccessible(expression, caller, facts, 0).Any()
        && Folded(StructuredStatementFactory.Negate(expression), caller, facts) is { } call
            ? new SemanticExpression.Unary("!", call, expression.Type, expression.Evidence)
            : null;

    private static SemanticExpression.Call? Folded(SemanticExpression expression, Model.MethodKey caller, ICalleeOutliningFacts facts)
    {
        if (SameCodeAsPublic(expression, caller, facts) is { } same)
        {
            return same;
        }

        foreach (var (member, receiver) in Inaccessible(expression, caller, facts, 0))
        {
            foreach (var candidate in facts.ReturningMethods(caller, member, receiver))
            {
                if (IsCaller(candidate, caller)
                    || !facts.IsMetadataReturnCompatible(candidate, expression.Type)
                    || facts.Body(candidate) is not { } body)
                {
                    continue;
                }

                // 取值器把字段转成了基类 / 接口（`IEnumerable<Player> AllPlayersEnumerable => s_allPlayers`）：写回去静态类型就窄了，后面按字段类型用的成员（Count）调不了。私有字段的访问由导出放宽。
                // 字段自己的类型调用方就用不了时（System 里 internal 的 SystemNetworkCredential），源码只能经取值器拿到这个值，后面用的也只是取值器的类型。
                if (expression is SemanticExpression.Field { Type: TypeConstraint.ManagedReference { Type: { } fieldType } }
                    && body.ReturnType is TypeConstraint.ManagedReference { Type: { } returned }
                    && !Model.TypeKey.SameDefinition(fieldType, returned)
                    && facts.IsTypeAccessible(caller, fieldType) != false)
                {
                    continue;
                }

                // 语义层的式子还是寄存器形（条件选择、未折的比较）时比不上，再按结构化之后的比。
                // 恒等返回自身的方法（`return this;`，如 `UniTask<T>.GetAwaiter()`、`string.Clone()`）模板退化成裸 Parameter，
                // 统一时会空洞匹配任意表达式并无限套娃；拒绝裸 Parameter 模板。
                var bound = new Dictionary<int, SemanticExpression>();
                var pattern = Template(body);
                if (pattern is null or SemanticExpression.Parameter || !Unify(pattern, expression, bound, facts, 0))
                {
                    bound.Clear();
                    pattern = StructuredTemplate(candidate, facts);
                    if (pattern is null or SemanticExpression.Parameter || !Unify(pattern, expression, bound, facts, 0))
                    {
                        continue;
                    }
                }

                var parameters = body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
                if (parameters.Any(parameter => !bound.ContainsKey(parameter.Index))
                    || !candidate.IsStatic && !bound.ContainsKey(-1)
                    || candidate.HasSameArityOverload && !CalleeOutliningFolding.BindsByExactTypes([.. parameters.Select(parameter => bound[parameter.Index])], body))
                {
                    continue;
                }

                // 静态字段的键上是这次读到的类型（`PlayerManager.<Instance>k__BackingField`，字段声明在基类 InitializableSingleton<T> 上）；候选的键是共享实例（`InitializableSingleton<object>`）。
                // 取值器声明在别的类型上（外层、同程序集的另一个类型）时键就是它自己。
                var method = candidate.IsStatic
                    && candidate.Member.DeclaringType == member.DeclaringType
                    && expression is SemanticExpression.Field { IsStatic: true, Key.DeclaringType: var readOn }
                    ? candidate.Method with { DeclaringType = readOn }
                    : candidate.Method;
                return new SemanticExpression.Call(
                    method,
                    candidate.Method.Name,
                    candidate.IsStatic ? null : bound[-1],
                    [.. parameters.Select(parameter => bound[parameter.Index])],
                    CallDispatch.Direct,
                    ResultType(expression, candidate, body),
                    expression.Evidence,
                    [.. parameters.Select(parameter => parameter.Type)])
                {
                    // 只是读一个字段（private 的 getter）：后面的趟照字段读算，读几遍都一样，能代进条件。
                    InlinedAccessor = parameters.Length == 0 && pattern is SemanticExpression.Field ? InlinedAccessorKind.Getter : InlinedAccessorKind.None,
                    InlinedField = parameters.Length == 0 && pattern is SemanticExpression.Field read ? read.Key : null
                };
            }
        }

        return null;
    }

    /// <summary>
    /// 几句连着用了访问不到的成员，一个可访问的方法的体就是这几句，最后返回其中赋出来的局部（<c>byte[] a = new byte[w.Position]; Array.ConstrainedCopy(w.buffer, 0, a, 0, w.Position);</c> 是 <c>w.ToArray()</c>）：
    /// 模板里赋值的局部和这边的局部一一对应，别的按形参比。返回替掉前面几句（<paramref name="output"/> 末尾）和这一句的那一句。
    /// </summary>
    private static (int Taken, StructuredStatement Statement)? StatementSequence(
        ImmutableArray<StructuredStatement>.Builder output,
        StructuredStatement statement,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts,
        StructuredStatement.Block whole)
    {
        if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: var value } } last || output.Count == 0)
        {
            return null;
        }

        var aliasedLocals = new HashSet<int>();
        var aliasedParams = new HashSet<int>();
        SemanticAliasing.CollectAliased(whole, AliasPinOptions.ForStructuringAliasPinning, aliasedLocals, aliasedParams);
        var capturedLocals = StructuredExpressionWalk.All(whole)
            .OfType<SemanticExpression.Lambda>()
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .ToHashSet();
        var totalReads = LocalReadCounts(whole);

        foreach (var (member, receiver) in Inaccessible(value, caller, facts, 0))
        {
            foreach (var candidate in facts.ReturningMethods(caller, member, receiver))
            {
                if (IsCaller(candidate, caller)
                    || facts.Body(candidate) is not { } body
                    || StraightLine(body) is not { Count: >= 3 } line
                    || line[^1] is not SemanticStatement.Return { Value: SemanticExpression.Local { Id: var returned } })
                {
                    continue;
                }

                var steps = line.GetRange(0, line.Count - 1);
                if (steps.Count - 1 > output.Count)
                {
                    continue;
                }

                // 模板里赋值的局部当成额外的形参，和这边的局部绑在一起。
                static int Slot(int id) => -1000 - id;
                SemanticExpression Bindable(SemanticExpression expression) =>
                    SemanticExpressionMap.Map(expression, node => node is SemanticExpression.Local { Id: var id, PreferredName: var name, Type: var type, Evidence: var evidence }
                        ? new SemanticExpression.Parameter(Slot(id), name ?? "local", type, evidence)
                        : node);
                var bound = new Dictionary<int, SemanticExpression>();
                var site = output.Skip(output.Count - (steps.Count - 1)).Append(statement).ToList();
                var matched = true;
                var intermediateSlots = new List<int>();
                for (var index = 0; index < steps.Count && matched; index++)
                {
                    matched = (steps[index], site[index]) switch
                    {
                        (SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var made } pattern, Value: var computed }, StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local actual, Value: var written } }) =>
                            Unify(Bindable(computed), written, bound, facts, 0)
                            && !bound.ContainsKey(Slot(made))
                            && (bound[Slot(made)] = actual) is not null
                            && AddIntermediate(intermediateSlots, made, returned),
                        (SemanticStatement.Expression { Value: var pattern }, StructuredStatement.Semantic { Statement: SemanticStatement.Expression { Value: var written } }) =>
                            Unify(Bindable(pattern), written, bound, facts, 0),
                        _ => false
                    };
                }

                static bool AddIntermediate(List<int> list, int id, int retId)
                {
                    if (id != retId)
                    {
                        list.Add(id);
                    }

                    return true;
                }

                var parameters = body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
                if (!matched
                    || !bound.TryGetValue(Slot(returned), out var result)
                    || result is not SemanticExpression.Local resultLocal
                    || parameters.Any(parameter => !bound.ContainsKey(parameter.Index))
                    || !candidate.IsStatic && !bound.ContainsKey(-1)
                    || !facts.IsMetadataReturnCompatible(candidate, result.Type)
                    || (candidate.HasSameArityOverload
                        && !CalleeOutliningFolding.BindsByExactTypes([.. parameters.Select(parameter => bound[parameter.Index])], body)))
                {
                    continue;
                }

                // 中间局部定义在整棵方法体里必须除当前匹配序列外再无读取（否则删掉其赋值会丢失定义）。
                var siteBlock = new StructuredStatement.Block([.. site], value.Evidence);
                var siteReads = LocalReadCounts(siteBlock);
                var deadIntermediates = true;
                foreach (var mid in intermediateSlots)
                {
                    if (bound[Slot(mid)] is not SemanticExpression.Local midLocal
                        || midLocal.Id == resultLocal.Id
                        || aliasedLocals.Contains(midLocal.Id)
                        || capturedLocals.Contains(midLocal.Id)
                        || totalReads.GetValueOrDefault(midLocal.Id) != siteReads.GetValueOrDefault(midLocal.Id))
                    {
                        deadIntermediates = false;
                        break;
                    }
                }

                if (!deadIntermediates)
                {
                    continue;
                }

                // 检查绑定的实参（及 this）在合并求值时没有别名/自增/重排写入风险。
                var siteHasHeapCall = site.Take(site.Count - 1).Any(s =>
                    s is StructuredStatement.Semantic { Statement: var sem }
                    && (StructuredLocalWrites.TouchesMemory(sem)
                        || SemanticExpressionWalk.All(sem).Any(n => n is SemanticExpression.Call c && !KnownPureCalls.IsPure(c) && !InlinedAccessorPurity.IsPureLoad(c))));
                var argsSafe = true;
                var boundArgs = (candidate.IsStatic ? Enumerable.Empty<SemanticExpression>() : [bound[-1]])
                    .Concat(parameters.Select(p => bound[p.Index]));
                foreach (var arg in boundArgs)
                {
                    if (!IsSafeSequenceArg(arg, aliasedLocals, aliasedParams, capturedLocals, site, siteHasHeapCall))
                    {
                        argsSafe = false;
                        break;
                    }
                }

                if (!argsSafe)
                {
                    continue;
                }

                var call = new SemanticExpression.Call(
                    candidate.Method,
                    candidate.Method.Name,
                    candidate.IsStatic ? null : bound[-1],
                    [.. parameters.Select(parameter => bound[parameter.Index])],
                    CallDispatch.Direct,
                    ResultType(result, candidate, body),
                    value.Evidence,
                    [.. parameters.Select(parameter => parameter.Type)]);
                return (steps.Count - 1, last with { Statement = new SemanticStatement.Assign(result, call, value.Evidence) });
            }
        }

        return null;

        static bool IsSafeSequenceArg(
            SemanticExpression arg,
            HashSet<int> aliasedLocals,
            HashSet<int> aliasedParams,
            HashSet<int> capturedLocals,
            List<StructuredStatement> site,
            bool siteHasHeapCall)
        {
            foreach (var node in SemanticExpressionWalk.All(arg))
            {
                switch (node)
                {
                    case SemanticExpression.Local l:
                        if (aliasedLocals.Contains(l.Id)
                            || capturedLocals.Contains(l.Id)
                            || site.Take(site.Count - 1).Any(s => StructuredLocalWrites.Writes(s, l.Id)))
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.Parameter p:
                        if (aliasedParams.Contains(p.Index)
                            || site.Take(site.Count - 1).Any(s => s is StructuredStatement.Semantic { Statement: var sem }
                                && StructuredLocalWrites.Writes(sem, expr => expr is SemanticExpression.Parameter other && other.Index == p.Index)))
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.Constant:
                        break;
                    case SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local or SemanticExpression.Parameter }:
                        if (siteHasHeapCall)
                        {
                            return false;
                        }

                        break;
                    case SemanticExpression.Field:
                    case SemanticExpression.ArrayElement:
                    case SemanticExpression.Dereference:
                    case SemanticExpression.AddressOf:
                    case SemanticExpression.Lambda:
                    case SemanticExpression.NewObject:
                    case SemanticExpression.NewArray:
                    case SemanticExpression.Await:
                    case SemanticExpression.StackAlloc:
                    case SemanticExpression.Unknown:
                        return false;
                    case SemanticExpression.Call c when !KnownPureCalls.IsPure(c) && !InlinedAccessorPurity.IsPureLoad(c):
                        return false;
                    case SemanticExpression.Unary u when SemanticAliasing.IsMutatingUnary(u) || SemanticAliasing.IsAddressTakenUnary(u)
                        || u.Operator is "cast" or "unbox" or "unbox_any" or "checked_cast" or "*" or "deref":
                        return false;
                    case SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" or "sdiv" or "srem" or "div.un" or "rem.un" }:
                        return false;
                }
            }

            return true;
        }
    }

    /// <summary>
    /// 值类型按值传进去时逐寄存器搬运，初始化器里每一格都读同一颗值：<c>new ObscuredInt { hash = r.hash, hiddenValue = r.hiddenValue, … }</c> 写不出来（字段是私有的）也不是源码，源码传的是 <c>r</c>。
    /// LTO 去掉了被调方不读的那一格时剩下的寄存器还移了位（<c>new P { a = D.b, b = null }</c>，sa WeaponAttackParams.Default）：同样是那颗值。
    /// 字段都可访问、名字也对得上的是真正逐字段写的，不动。
    /// </summary>
    private static SemanticExpression? CopiedInitializer(SemanticExpression.NewObject created, Model.MethodKey caller, ICalleeOutliningFacts facts)
    {
        SemanticExpression? source = null;
        var required = false;
        for (var index = 0; index < created.Members.Length && index < created.Arguments.Length; index++)
        {
            var value = created.Arguments[index];
            // 没绑上的寄存器：被调方不读那一格。
            if (IsZero(value) || value is SemanticExpression.Unknown)
            {
                continue;
            }

            var (key, receiver) = value switch
            {
                SemanticExpression.Field { IsStatic: false, Key: var field, Receiver: { } owner } => (field, owner),
                SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } field, Receiver: { } owner } => (field, owner),
                _ => (default(Model.FieldKey), (SemanticExpression?)null)
            };
            if (receiver is null
                || !Model.TypeKey.SameDefinition(key.DeclaringType, created.ObjectType)
                || source is not null && !StructuralEquality.Equal(source, receiver))
            {
                return null;
            }

            source = receiver;
            required |= key.Name != created.Members[index].Name
                || facts.ResolveField(created.Members[index]) is { } member && facts.IsAccessible(caller, member) == false;
        }

        return required ? source : null;
    }

    /// <summary>
    /// 只定义一次、定义是对稳定值的纯取值（根是方法里不被写的值类型形参，或同样稳定的局部）的局部 → 它的定义：任何位置读它都等于读那个定义
    /// （NativeAds.Hide 的 <c>valueOrDefault2 = id.GetValueOrDefault()</c>，拼 Guid 的前三个字段从它读、后八个从 <c>id.GetValueOrDefault()</c> 读，是同一颗值）。
    /// 被 lambda 捕获、按引用交出的不算。
    /// </summary>
    private static Dictionary<int, SemanticExpression> StableCopies(StructuredStatement.Block body, HashSet<int> aliasedLocals, HashSet<int> aliasedParams)
    {
        var assigns = StructuredExpressionWalk.Semantics(body)
            .OfType<SemanticStatement.Assign>()
            .Where(assign => assign.Target is SemanticExpression.Local)
            .GroupBy(assign => ((SemanticExpression.Local)assign.Target).Id)
            .Where(group => group.Count() == 1)
            .ToDictionary(group => group.Key, group => group.Single().Value);
        var writtenParameters = StructuredExpressionWalk.Semantics(body)
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Parameter>()
            .Select(parameter => parameter.Index)
            .ToHashSet();
        writtenParameters.UnionWith(aliasedParams);
        var result = new Dictionary<int, SemanticExpression>();
        bool Stable(SemanticExpression expression, int depth) =>
            depth < 8
            && expression switch
            {
                SemanticExpression.Parameter { Index: >= 0, Type: TypeConstraint.ManagedValue } parameter => !writtenParameters.Contains(parameter.Index),
                SemanticExpression.Local local => assigns.ContainsKey(local.Id) && !aliasedLocals.Contains(local.Id) && Stable(assigns[local.Id], depth + 1),
                SemanticExpression.Field { IsStatic: false, Receiver: { Type: TypeConstraint.ManagedValue } receiver } => Stable(receiver, depth + 1),
                SemanticExpression.Call { Receiver: { Type: TypeConstraint.ManagedValue } receiver, Arguments.IsDefaultOrEmpty: true } call
                    when InlinedAccessorPurity.IsPureLoad(call) => Stable(receiver, depth + 1),
                _ => false
            };
        foreach (var (id, value) in assigns)
        {
            if (value is not SemanticExpression.Local
                && HasSingleWriteSite(body, id, aliasedLocals)
                && Stable(value, 0))
            {
                result[id] = value;
            }
        }

        return result;
    }

    private static bool HasNonAssignWriteSite(StructuredStatement root, int localId)
    {
        bool Visit(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Block block:
                    foreach (var inner in block.Statements)
                    {
                        if (Visit(inner))
                        {
                            return true;
                        }
                    }

                    return false;
                case StructuredStatement.ForEach forEach when forEach.Item?.Id == localId:
                case StructuredStatement.Using scope when scope.Resource.Id == localId:
                    return true;
                case StructuredStatement.Try guarded when guarded.Exception?.Id == localId
                    || (!guarded.Catches.IsDefaultOrEmpty && guarded.Catches.Any(c => c.Exception?.Id == localId)):
                    return true;
            }

            foreach (var child in StructuredBlocks.Children(statement))
            {
                if (Visit(child))
                {
                    return true;
                }
            }

            return false;
        }

        return Visit(root);
    }

    private static bool HasSingleWriteSite(StructuredStatement root, int localId, HashSet<int> aliasedLocals, StructuredStatement? excluded = null)
    {
        if (aliasedLocals.Contains(localId))
        {
            return false;
        }

        var writes = 0;
        bool Visit(StructuredStatement statement)
        {
            if (ReferenceEquals(statement, excluded))
            {
                return true;
            }

            switch (statement)
            {
                case StructuredStatement.Block block:
                    foreach (var inner in block.Statements)
                    {
                        if (!Visit(inner))
                        {
                            return false;
                        }
                    }

                    return true;
                case StructuredStatement.Semantic semantic:
                    if (StructuredLocalWrites.Writes(semantic, localId))
                    {
                        writes++;
                    }

                    return writes <= 1;
                case StructuredStatement.ForEach forEach:
                    if (forEach.Item?.Id == localId
                        || StructuredLocalWrites.Writes(new StructuredStatement.Semantic(new SemanticStatement.Expression(forEach.Collection, forEach.Evidence), forEach.Evidence), localId))
                    {
                        return false;
                    }

                    break;
                case StructuredStatement.Using scope:
                    if (scope.Resource.Id == localId
                        || StructuredLocalWrites.Writes(new StructuredStatement.Semantic(new SemanticStatement.Expression(scope.Initializer, scope.Evidence), scope.Evidence), localId))
                    {
                        return false;
                    }

                    break;
                case StructuredStatement.For loop:
                    if (StructuredLocalWrites.Writes(loop with { Body = new StructuredStatement.Block([], loop.Evidence) }, localId))
                    {
                        return false;
                    }

                    break;
                case StructuredStatement.If branch:
                    if (StructuredLocalWrites.Writes(new StructuredStatement.Semantic(new SemanticStatement.Expression(branch.Condition, branch.Evidence), branch.Evidence), localId))
                    {
                        return false;
                    }

                    break;
                case StructuredStatement.While loop:
                    if (StructuredLocalWrites.Writes(new StructuredStatement.Semantic(new SemanticStatement.Expression(loop.Condition, loop.Evidence), loop.Evidence), localId))
                    {
                        return false;
                    }

                    break;
                case StructuredStatement.DoWhile loop:
                    if (StructuredLocalWrites.Writes(new StructuredStatement.Semantic(new SemanticStatement.Expression(loop.Condition, loop.Evidence), loop.Evidence), localId))
                    {
                        return false;
                    }

                    break;
                case StructuredStatement.Switch selection:
                    if (StructuredLocalWrites.Writes(new StructuredStatement.Semantic(new SemanticStatement.Expression(selection.Selector, selection.Evidence), selection.Evidence), localId))
                    {
                        return false;
                    }

                    break;
                case StructuredStatement.Try guarded:
                    if (guarded.Exception?.Id == localId
                        || (!guarded.Catches.IsDefaultOrEmpty
                            && guarded.Catches.Any(c => c.Exception?.Id == localId
                                || (c.Filter is { } filter
                                    && StructuredLocalWrites.Writes(new StructuredStatement.Semantic(new SemanticStatement.Expression(filter, c.Evidence), c.Evidence), localId)))))
                    {
                        return false;
                    }

                    break;
            }

            foreach (var child in StructuredBlocks.Children(statement))
            {
                if (!Visit(child))
                {
                    return false;
                }
            }

            return true;
        }

        return Visit(root) && writes == 1;
    }

    /// <summary>
    /// 候选就是调用方自己：一个方法的体不会是它自己的内联副本。比回去就成了无限递归
    /// （Quaternion.eulerAngles 的体按自己的模板折成 <c>this.eulerAngles</c>）。
    /// </summary>
    private static bool IsCaller(OutliningCandidate candidate, Model.MethodKey caller) =>
        candidate.Method.Token is { } token
        && token == caller.Token
        && Model.TypeKey.SameDefinition(candidate.Method.DeclaringType, caller.DeclaringType);

    /// <summary>
    /// 按位置的构造实参正好是同一颗值按布局顺序的全部字段，其中有调用方访问不到的（<c>new Guid(id._a, id._b, …, id._k)</c>：
    /// 按 x 寄存器传的 Guid 被拆成字段再拼回去）：源码写不出这些字段，这颗值就是那颗值本身。
    /// </summary>
    private static SemanticExpression? PositionalCopy(
        SemanticExpression.NewObject created,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts,
        IInstanceFieldLookup lookup,
        Func<SemanticExpression, SemanticExpression> canonical)
    {
        if (created.Arguments.IsDefaultOrEmpty
            || lookup.ValueTypeInstanceFields(created.ObjectType, caller.DeclaringType) is not { IsDefaultOrEmpty: false } fields
            || fields.Length != created.Arguments.Length)
        {
            return null;
        }

        var ordered = fields.OrderBy(field => field.Offset).ToArray();
        SemanticExpression? source = null;
        var hidden = false;
        for (var index = 0; index < ordered.Length; index++)
        {
            var (key, receiver) = Unwidened(created.Arguments[index]) switch
            {
                SemanticExpression.Field { IsStatic: false, Key: var field, Receiver: { } owner } => (field, owner),
                SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } field, Receiver: { } owner } => (field, owner),
                _ => (default(Model.FieldKey), (SemanticExpression?)null)
            };
            if (receiver is null
                || !Model.FieldKey.SameDefinition(key, ordered[index].Key)
                || ValueHeld(receiver) is not { } held
                || !Model.TypeKey.SameDefinition(held, created.ObjectType)
                || source is not null && !StructuralEquality.Equal(canonical(source), canonical(receiver)))
            {
                return null;
            }

            source = receiver;
            hidden |= facts.ResolveField(key) is { } member && facts.IsAccessible(caller, member) == false;
        }

        // 或者构造的形参就按字段命名、按布局排（<c>Range(short lower, short higher)</c>）：那是逐字段赋值的构造，抄的还是那颗值。
        static string Plain(string name) =>
            (name.StartsWith("m_", StringComparison.Ordinal) ? name[2..] : name.TrimStart('_')).ToLowerInvariant();
        var named = facts.DeclaredConstructorParameters(caller, created.ObjectType)
            .Any(names => names.Length == ordered.Length && names.Select(Plain).SequenceEqual(ordered.Select(field => Plain(field.Key.Name))));
        return hidden || named ? source : null;

        // 值类型的值；或值类型的按引用形参（结构体方法的 this、ref / in 形参）：当值用就是读出整颗
        // （Quaternion.eulerAngles 的 `Internal_ToEulerRad(this)`，HFA 实参按字段读出 x、y、z、w 再拼回）。
        static Model.TypeKey? ValueHeld(SemanticExpression receiver) => receiver switch
        {
            { Type: TypeConstraint.ManagedValue { Type: { } held } } => held,
            SemanticExpression.Parameter { Type: TypeConstraint.ManagedReference { Type: { } referenced } } => referenced,
            SemanticExpression.Parameter { Type: TypeConstraint.ManagedByRef { Type: { } pointee } } => pointee,
            _ => null
        };

        // 窄字段的实参外面常套着截位（<c>(short)id._b</c>）：读的还是那个字段。
        static SemanticExpression Unwidened(SemanticExpression value) =>
            value is SemanticExpression.Unary { Operator: "truncate" or "cast" or "int_convert" or "sign_extend" or "zero_extend", Operand: var inner } ? Unwidened(inner) : value;
    }

    /// <summary>
    /// 调了别的程序集里访问不到的方法（<c>internal void WriteBlittable&lt;T&gt;(T)</c>），有一个可访问的方法的体恰是一句转调它，实参按位置传过去（<c>WriteUInt(this NetworkWriter w, uint v) =&gt; w.WriteBlittable(v)</c>）：
    /// 调用方写的只能是那个包装（LTO 把包装内联了）。包装自己把私有方法内联了就比不上体，这时看名字：<c>Internal_Contains</c> 的公开面是同类型上同元数的 <c>Contains</c>。
    /// </summary>
    private static SemanticExpression.Call? PublicWrapper(
        SemanticExpression.Call site,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts,
        Func<SemanticExpression, SemanticExpression> canonical)
    {
        if (site.Method is not { } invoked
            || facts.ResolveMethod(invoked) is not { } trigger
            || facts.IsAccessible(caller, trigger) != false)
        {
            return null;
        }

        ImmutableArray<SemanticExpression> values = site.Receiver is { } receiver ? [receiver, .. site.Arguments] : site.Arguments;
        var candidates = facts.PublicWrappers(caller, trigger);
        var forwarding = candidates
            .Select(candidate => (Candidate: candidate, Body: facts.Body(candidate)))
            .Select(item => (item.Candidate, item.Body, Map: item.Body is { } body && StraightLine(body) is { } line ? ForwardingPermutation(line, item.Candidate, invoked, values.Length) : null))
            .Where(item => item.Map is not null && (IsIdentityPermutation(item.Map, item.Candidate.IsStatic) || values.All(WithoutEffect)))
            .ToList();
        // WriteUShort 和 WriteChar 都转调 WriteBlittable<ushort>；BinaryPrefs.SetInt / SetBool / SetDouble / SetString 都转调 AddKey(string, object)：
        // 先找与调用点实参类型精确一致的公开包装；若无精确匹配，仅在类型大类不冲突时才允许退回，绝不把 AddKey(key, 5) 误写成 SetString(key, 5)。
        if (forwarding.Count > 0)
        {
            var chosen = forwarding.FirstOrDefault(item => SameValueTypes(item.Body!, item.Candidate, Permuted(values, item.Map!, item.Candidate.IsStatic), canonical));
            if (chosen.Body is { } exact)
            {
                return Written(chosen.Candidate, exact, chosen.Map!);
            }

            var compatible = forwarding.FirstOrDefault(item => CompatibleWrapperTypes(item.Body!, item.Candidate, Permuted(values, item.Map!, item.Candidate.IsStatic), canonical));
            return compatible.Body is { } fallback
                ? Written(compatible.Candidate, fallback, compatible.Map!)
                : null;
        }

        var plain = trigger.Name.StartsWith("Internal_", StringComparison.Ordinal) ? trigger.Name["Internal_".Length..] : null;
        foreach (var candidate in candidates)
        {
            if (candidate.Method.Name == plain && candidate.Member.DeclaringType == trigger.DeclaringType && facts.Body(candidate) is { } body)
            {
                return Written(candidate, body, IdentityMap(candidate.IsStatic, values.Length));
            }
        }

        return null;

        SemanticExpression.Call Written(OutliningCandidate candidate, SemanticMethod body, Dictionary<int, int> map)
        {
            var reordered = Permuted(values, map, candidate.IsStatic);
            return new(
                candidate.Method,
                candidate.Method.Name,
                candidate.IsStatic ? null : reordered[0],
                candidate.IsStatic ? reordered : reordered.RemoveAt(0),
                CallDispatch.Direct,
                site.Type,
                site.Evidence,
                [.. body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).Select(parameter => parameter.Type)]);
        }
    }

    private static Dictionary<int, int> IdentityMap(bool isStatic, int count)
    {
        var first = isStatic ? 0 : -1;
        var map = new Dictionary<int, int>(count);
        for (var i = 0; i < count; i++)
        {
            map[first + i] = i;
        }

        return map;
    }

    private static bool IsIdentityPermutation(Dictionary<int, int> map, bool isStatic)
    {
        var first = isStatic ? 0 : -1;
        for (var i = 0; i < map.Count; i++)
        {
            if (!map.TryGetValue(first + i, out var src) || src != i)
            {
                return false;
            }
        }

        return true;
    }

    private static ImmutableArray<SemanticExpression> Permuted(ImmutableArray<SemanticExpression> values, Dictionary<int, int> map, bool isStatic)
    {
        var first = isStatic ? 0 : -1;
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(values.Length);
        for (var i = 0; i < values.Length; i++)
        {
            builder.Add(values[map[first + i]]);
        }

        return builder.MoveToImmutable();
    }

    private static bool SameValueTypes(
        SemanticMethod body,
        OutliningCandidate candidate,
        ImmutableArray<SemanticExpression> values,
        Func<SemanticExpression, SemanticExpression> canonical)
    {
        var parameters = body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
        var offset = candidate.IsStatic ? 0 : 1;
        return parameters.Length + offset == values.Length
            && parameters.Select((parameter, index) =>
                Emit.CSharpTypeRenderer.RenderName(parameter.Type) == EffectiveArgumentTypeName(values[index + offset], canonical)).All(same => same);
    }

    private static bool CompatibleWrapperTypes(
        SemanticMethod body,
        OutliningCandidate candidate,
        ImmutableArray<SemanticExpression> values,
        Func<SemanticExpression, SemanticExpression> canonical)
    {
        var parameters = body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).ToArray();
        var offset = candidate.IsStatic ? 0 : 1;
        if (parameters.Length + offset != values.Length)
        {
            return false;
        }

        for (var index = 0; index < parameters.Length; index++)
        {
            var declaredName = Emit.CSharpTypeRenderer.RenderName(parameters[index].Type);
            var actualExpr = canonical(values[index + offset]);
            var actualName = EffectiveArgumentTypeName(actualExpr, canonical);
            if (declaredName == actualName || actualName is "object" or "nint")
            {
                continue;
            }

            if (declaredName == "string" && actualName is "bool" or "float" or "double" or "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "char" or "decimal")
            {
                return false;
            }

            if (declaredName is "bool" or "float" or "double" or "sbyte" or "byte" or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "char" or "decimal"
                && actualName == "string")
            {
                return false;
            }

            if (declaredName == "bool" && actualName is "float" or "double" or "decimal")
            {
                return false;
            }

            if (declaredName == "float" && actualName == "double")
            {
                return false;
            }

            if (declaredName is "float" or "double" && actualName == "bool")
            {
                return false;
            }
        }

        return true;
    }

    private static string EffectiveArgumentTypeName(
        SemanticExpression value,
        Func<SemanticExpression, SemanticExpression> canonical)
    {
        var resolved = canonical(value);
        if (resolved is SemanticExpression.Constant constant)
        {
            return constant.Value switch
            {
                string => "string",
                bool => "bool",
                float => "float",
                double => "double",
                char => "char",
                _ => Emit.CSharpTypeRenderer.RenderName(constant.Type)
            };
        }

        var resolvedName = Emit.CSharpTypeRenderer.RenderName(resolved.Type);
        return resolvedName != "object" ? resolvedName : Emit.CSharpTypeRenderer.RenderName(value.Type);
    }

    /// <summary>体恰是一句转调 <paramref name="invoked"/>（允许前面夹带把形参/装箱结果暂存到单次局部的赋值语句），形参按双射（允许重排）传过去；返回「包装形参下标 → 被调实参下标」映射。</summary>
    private static Dictionary<int, int>? ForwardingPermutation(List<SemanticStatement> line, OutliningCandidate candidate, Model.MethodKey invoked, int count)
    {
        var statements = line.Where(statement => statement is not SemanticStatement.Return { Value: null }).ToList();
        if (statements.Count == 0)
        {
            return null;
        }

        var localForwarding = new Dictionary<int, SemanticExpression>();
        for (var i = 0; i < statements.Count - 1; i++)
        {
            if (statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var rhs }
                && !localForwarding.ContainsKey(local.Id))
            {
                localForwarding[local.Id] = rhs;
                continue;
            }

            return null;
        }

        var tail = statements[^1];
        if ((tail switch
            {
                SemanticStatement.Expression { Value: SemanticExpression.Call inner } => inner,
                SemanticStatement.Return { Value: SemanticExpression.Call inner } => inner,
                _ => null
            }) is not { Method: { } forwarded } target
            || forwarded.Name != invoked.Name
            || forwarded.Token != invoked.Token
            || !forwarded.Arguments.SequenceEqual(invoked.Arguments))
        {
            return null;
        }

        ImmutableArray<SemanticExpression> passed = target.Receiver is { } receiver ? [receiver, .. target.Arguments] : target.Arguments;
        if (passed.Length != count)
        {
            return null;
        }

        var first = candidate.IsStatic ? 0 : -1;
        var map = new Dictionary<int, int>(count);
        for (var index = 0; index < passed.Length; index++)
        {
            var arg = passed[index];
            for (var depth = 0; depth < 6 && arg is SemanticExpression.Local { Id: var id } && localForwarding.TryGetValue(id, out var bound); depth++)
            {
                arg = bound;
            }

            if (UnwrapWrapperParameter(arg) is not SemanticExpression.Parameter { Index: var position }
                || position < first
                || position >= first + count
                || !map.TryAdd(position, index))
            {
                return null;
            }
        }

        return map.Count == count ? map : null;
    }

    private static SemanticExpression UnwrapWrapperParameter(SemanticExpression expression)
    {
        var current = expression;
        while (true)
        {
            switch (current)
            {
                case SemanticExpression.Unary { Operator: "deref" or "ref" or "out" or "&" or "cast" or "copy", Operand: var inner }:
                    current = inner;
                    continue;
                case SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] }:
                    current = inner;
                    continue;
                case SemanticExpression.NewObject { Members.IsDefaultOrEmpty: true, CollectionItems.IsDefaultOrEmpty: true, Arguments.Length: > 0 } created
                    when TryUnwrapIdentityParameterReconstruction(created) is { } reconstructedParam:
                    current = reconstructedParam;
                    continue;
                default:
                    return current;
            }
        }
    }

    private static SemanticExpression.Parameter? TryUnwrapIdentityParameterReconstruction(SemanticExpression.NewObject created)
    {
        SemanticExpression.Parameter? common = null;
        var seenFields = new HashSet<string>(StringComparer.Ordinal);
        foreach (var arg in created.Arguments)
        {
            if (arg is not SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter p } field
                || !Model.TypeKey.SameDefinition(field.Key.DeclaringType, created.ObjectType)
                || !seenFields.Add(field.Key.Name))
            {
                return null;
            }

            if (common is null)
            {
                if (!MatchesValueType(p.Type, created.ObjectType))
                {
                    return null;
                }

                common = p;
            }
            else if (common.Index != p.Index)
            {
                return null;
            }
        }

        return common;

        static bool MatchesValueType(TypeConstraint paramType, Model.TypeKey expected) =>
            paramType switch
            {
                TypeConstraint.ManagedValue { Type: var vt } => Model.TypeKey.SameDefinition(vt, expected),
                TypeConstraint.ManagedByRef { Type: { } vt } => Model.TypeKey.SameDefinition(vt, expected),
                _ => false
            };
    }

    /// <summary>
    /// 语句级公开包装还原（含参数重排与 out 形参纯线性后变换）：例如 <c>Quaternion.ToAngleAxis(out float angle, out Vector3 axis)</c>
    /// 的体为 <c>Internal_ToAxisAngleRad(this, out axis, out angle); angle *= 57.29578f;</c>。
    /// 调用方内联后留成不可访问调用 + 后续 <c>angle * 57.29578f</c>：经体核验还原为 <c>rInput.ToAngleAxis(out angle, out axis)</c>
    /// 并吸收匹配的后变换，彻底消除不可访问方法引起的 CS0122。
    /// </summary>
    private static ImmutableArray<StructuredStatement> RewriteTransformingPublicWrappers(
        ImmutableArray<StructuredStatement> statements,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts,
        StructuredStatement.Block whole,
        ref bool changed)
    {
        List<StructuredStatement>? mutable = null;
        for (var index = 0; index < statements.Length; index++)
        {
            var current = mutable is null ? statements[index] : mutable[index];
            if (current is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Expression { Value: SemanticExpression.Call { Method: { } invoked } site }
                } semantic
                || facts.ResolveMethod(invoked) is not { } trigger
                || facts.IsAccessible(caller, trigger) != false)
            {
                continue;
            }

            ImmutableArray<SemanticExpression> values = site.Receiver is { } rec ? [rec, .. site.Arguments] : site.Arguments;
            foreach (var candidate in facts.PublicWrappers(caller, trigger))
            {
                if (facts.Body(candidate) is not { } body)
                {
                    continue;
                }

                var matched = StraightLine(body) is { } rawLine
                    ? MatchTransformingWrapper(rawLine, body, candidate, invoked, values.Length)
                    : null;
                matched ??= StructuredLine(candidate, facts) is { } structuredLine
                    ? MatchTransformingWrapper(structuredLine, body, candidate, invoked, values.Length)
                    : null;
                if (matched is not var (map, transforms))
                {
                    continue;
                }

                if (!IsIdentityPermutation(map, candidate.IsStatic) && !values.All(WithoutEffect))
                {
                    continue;
                }

                if (transforms.Count == 0)
                {
                    var reorderedNoTransform = Permuted(values, map, candidate.IsStatic);
                    var directCall = new SemanticExpression.Call(
                        candidate.Method,
                        candidate.Method.Name,
                        candidate.IsStatic ? null : reorderedNoTransform[0],
                        candidate.IsStatic ? reorderedNoTransform : reorderedNoTransform.RemoveAt(0),
                        CallDispatch.Direct,
                        site.Type,
                        site.Evidence,
                        [.. body.Parameters.Where(p => p.Index >= 0).OrderBy(p => p.Index).Select(p => p.Type)]);
                    mutable ??= [.. statements];
                    mutable[index] = semantic with { Statement = new SemanticStatement.Expression(directCall, site.Evidence) };
                    changed = true;
                    break;
                }

                // 为每个被后变换的 out 形参绑定调用方局部，并核验后续读点均可等价吸收/反演。
                var totalLocalReads = LocalReadCounts(whole);
                var capturedInLambda = StructuredExpressionWalk.All(whole)
                    .OfType<SemanticExpression.Lambda>()
                    .SelectMany(lambda => SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    .Select(local => local.Id)
                    .ToHashSet();
                var boundTransforms = new List<(int LocalId, string Op, double Factor)>(transforms.Count);
                var valid = true;
                var usedLocals = new HashSet<int>();
                foreach (var (paramIndex, op, factor) in transforms)
                {
                    var callerArgIndex = map[paramIndex];
                    if (UnwrapWrapperParameter(values[callerArgIndex]) is not SemanticExpression.Local outLocal
                        || capturedInLambda.Contains(outLocal.Id)
                        || !usedLocals.Add(outLocal.Id))
                    {
                        valid = false;
                        break;
                    }

                    // 同一调用的其余实参不得引用该 out 局部。
                    for (var other = 0; other < values.Length; other++)
                    {
                        if (other != callerArgIndex
                            && SemanticExpressionWalk.All(values[other]).OfType<SemanticExpression.Local>().Any(l => l.Id == outLocal.Id))
                        {
                            valid = false;
                            break;
                        }
                    }

                    if (!valid)
                    {
                        break;
                    }

                    boundTransforms.Add((outLocal.Id, op, factor));
                }

                if (!valid)
                {
                    continue;
                }

                // 在当前块 index 之后的语句中吸收匹配的 `L op factor`（要求覆盖该局部在方法中的全部后继读，或在块尾前完全被覆写）。
                var working = mutable ?? [.. statements];
                var updatedSpan = new Dictionary<int, StructuredStatement>();
                var allReadsAccounted = true;
                foreach (var (localId, op, factor) in boundTransforms)
                {
                    var callSelfRefs = CountLocalReadsInStatement(working[index], localId);
                    var expectedRemainingReads = totalLocalReads.GetValueOrDefault(localId) - callSelfRefs;
                    var seenReads = 0;
                    var overwritten = false;
                    for (var later = index + 1; later < working.Count; later++)
                    {
                        var stmt = updatedSpan.TryGetValue(later, out var prev) ? prev : working[later];
                        if (stmt is StructuredStatement.While
                            or StructuredStatement.DoWhile
                            or StructuredStatement.For
                            or StructuredStatement.ForEach
                            or StructuredStatement.Try
                            || StructuredLabels.ContainsJumpOrLabel(stmt))
                        {
                            break;
                        }

                        var isDirectOverwrite = stmt is StructuredStatement.Semantic
                            {
                                Statement: SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var writtenId }, Value: var overwriteRhs }
                            }
                            && writtenId == localId
                            && !StructuredLocalWrites.Writes(
                                new StructuredStatement.Semantic(new SemanticStatement.Expression(overwriteRhs, stmt.Evidence), stmt.Evidence),
                                localId);
                        if (!isDirectOverwrite && StructuredLocalWrites.Writes(stmt, localId))
                        {
                            allReadsAccounted = false;
                            break;
                        }

                        var stmtReads = CountLocalReadsInStatement(stmt, localId);
                        if (stmtReads > 0)
                        {
                            var absorbed = 0;
                            var rewrittenStmt = AbsorbOutTransform(stmt, localId, op, factor, ref absorbed);
                            if (absorbed != stmtReads)
                            {
                                allReadsAccounted = false;
                                break;
                            }

                            seenReads += stmtReads;
                            updatedSpan[later] = rewrittenStmt;
                        }

                        if (isDirectOverwrite)
                        {
                            overwritten = true;
                            break;
                        }
                    }

                    if (!allReadsAccounted || (!overwritten && seenReads != expectedRemainingReads))
                    {
                        allReadsAccounted = false;
                        break;
                    }
                }

                if (!allReadsAccounted)
                {
                    continue;
                }

                var reordered = Permuted(values, map, candidate.IsStatic);
                var wrappedCall = new SemanticExpression.Call(
                    candidate.Method,
                    candidate.Method.Name,
                    candidate.IsStatic ? null : reordered[0],
                    candidate.IsStatic ? reordered : reordered.RemoveAt(0),
                    CallDispatch.Direct,
                    site.Type,
                    site.Evidence,
                    [.. body.Parameters.Where(p => p.Index >= 0).OrderBy(p => p.Index).Select(p => p.Type)]);
                mutable = working;
                mutable[index] = semantic with { Statement = new SemanticStatement.Expression(wrappedCall, site.Evidence) };
                foreach (var (laterIdx, rewrittenStmt) in updatedSpan)
                {
                    mutable[laterIdx] = rewrittenStmt;
                }

                changed = true;
                break;
            }
        }

        return mutable is null ? statements : [.. mutable];
    }

    private static (Dictionary<int, int> Map, List<(int ParamIndex, string Op, double Factor)> Transforms)? MatchTransformingWrapper(
        List<SemanticStatement> line,
        SemanticMethod body,
        OutliningCandidate candidate,
        Model.MethodKey invoked,
        int count)
    {
        var nonEmpty = line.Where(statement => statement is not SemanticStatement.Return { Value: null }).ToList();
        if (nonEmpty.Count == 0)
        {
            return null;
        }

        // 先对单赋值临时局部做简单代换（如 `t = angle * 57.29578f; angle = t;`）。
        var tempDefs = new Dictionary<int, SemanticExpression>();
        var simplified = new List<SemanticStatement>(nonEmpty.Count);
        foreach (var stmt in nonEmpty)
        {
            var mapped = tempDefs.Count == 0
                ? stmt
                : SemanticExpressionMap.MapReads(stmt, node => node is SemanticExpression.Local loc && tempDefs.TryGetValue(loc.Id, out var def) ? def : node);
            if (mapped is SemanticStatement.Assign { Target: SemanticExpression.Local tmp, Value: var val }
                && !tempDefs.ContainsKey(tmp.Id))
            {
                tempDefs[tmp.Id] = val;
                continue;
            }

            simplified.Add(mapped);
        }

        if (simplified.Count == 0
            || simplified[0] is not SemanticStatement.Expression { Value: SemanticExpression.Call { Method: { } forwarded } target }
            || forwarded.Name != invoked.Name
            || forwarded.Token != invoked.Token
            || !forwarded.Arguments.SequenceEqual(invoked.Arguments))
        {
            return null;
        }

        ImmutableArray<SemanticExpression> passed = target.Receiver is { } receiver ? [receiver, .. target.Arguments] : target.Arguments;
        if (passed.Length != count)
        {
            return null;
        }

        var first = candidate.IsStatic ? 0 : -1;
        var map = new Dictionary<int, int>(count);
        for (var index = 0; index < passed.Length; index++)
        {
            if (UnwrapWrapperParameter(passed[index]) is not SemanticExpression.Parameter { Index: var position }
                || position < first
                || position >= first + count
                || !map.TryAdd(position, index))
            {
                return null;
            }
        }

        if (map.Count != count)
        {
            return null;
        }

        var byRefParams = body.Parameters
            .Where(p => p.Index >= 0 && p.Type is TypeConstraint.ManagedByRef)
            .Select(p => p.Index)
            .ToHashSet();
        var transforms = new List<(int ParamIndex, string Op, double Factor)>();
        var seenParams = new HashSet<int>();
        for (var i = 1; i < simplified.Count; i++)
        {
            if (simplified[i] is not SemanticStatement.Assign { Target: var t, Value: var v }
                || UnwrapWrapperParameter(t) is not SemanticExpression.Parameter { Index: var pIdx }
                || !byRefParams.Contains(pIdx)
                || !seenParams.Add(pIdx)
                || !TryMatchScaleTransform(v, pIdx, out var op, out var factor))
            {
                return null;
            }

            transforms.Add((pIdx, op, factor));
        }

        return (map, transforms);
    }

    private static bool TryMatchScaleTransform(SemanticExpression value, int paramIndex, out string op, out double factor)
    {
        if (value is SemanticExpression.Binary { Operator: ("*" or "*f" or "/" or "/f") and var binOp, Left: var left, Right: var right })
        {
            if (UnwrapWrapperParameter(left) is SemanticExpression.Parameter { Index: var lp } && lp == paramIndex
                && TryFiniteNonZeroDouble(right, out factor))
            {
                op = binOp is "*" or "*f" ? "*" : "/";
                return true;
            }

            if (binOp is "*" or "*f"
                && UnwrapWrapperParameter(right) is SemanticExpression.Parameter { Index: var rp } && rp == paramIndex
                && TryFiniteNonZeroDouble(left, out factor))
            {
                op = "*";
                return true;
            }
        }

        op = string.Empty;
        factor = 0;
        return false;
    }

    private static bool TryFiniteNonZeroDouble(SemanticExpression expr, out double value)
    {
        if (expr is SemanticExpression.Constant c)
        {
            switch (c.Value)
            {
                case float f when float.IsFinite(f) && f != 0f:
                    value = f;
                    return true;
                case double d when double.IsFinite(d) && d != 0.0:
                    value = d;
                    return true;
            }
        }

        value = 0;
        return false;
    }

    private static int CountLocalReadsInStatement(StructuredStatement statement, int localId)
    {
        var count = 0;
        foreach (var node in StructuredExpressionWalk.All(statement))
        {
            if (node is SemanticExpression.Local { Id: var id } && id == localId)
            {
                count++;
            }
        }

        foreach (var sem in StructuredExpressionWalk.Semantics(statement))
        {
            if (sem is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var id } } && id == localId)
            {
                count--;
            }
        }

        return count;
    }

    private static StructuredStatement AbsorbOutTransform(StructuredStatement statement, int localId, string op, double factor, ref int absorbed)
    {
        var count = 0;
        SemanticExpression Rewrite(SemanticExpression node)
        {
            if (node is SemanticExpression.Binary { Operator: var binOp, Left: var left, Right: var right })
            {
                var normalized = binOp is "*" or "*f" ? "*" : binOp is "/" or "/f" ? "/" : null;
                if (normalized == op)
                {
                    if (left is SemanticExpression.Local { Id: var lid } lLocal && lid == localId
                        && TryFiniteNonZeroDouble(right, out var rVal) && CloseFactor(rVal, factor))
                    {
                        count++;
                        return lLocal;
                    }

                    if (op == "*"
                        && right is SemanticExpression.Local { Id: var rid } rLocal && rid == localId
                        && TryFiniteNonZeroDouble(left, out var lVal) && CloseFactor(lVal, factor))
                    {
                        count++;
                        return rLocal;
                    }
                }
            }

            return node;
        }

        var wrapped = StructuredExpressionMap.Map(
            new StructuredStatement.Block([statement], statement.Evidence),
            Rewrite,
            sem => SemanticExpressionMap.MapReads(sem, Rewrite));
        absorbed += count;
        return wrapped.Statements[0];
    }

    private static bool CloseFactor(double left, double right) =>
        Math.Abs(left - right) <= Math.Max(Math.Abs(left), Math.Abs(right)) * 1e-5;

    /// <summary>
    /// 调了访问不到的方法，同一个类型上有一个可访问的方法，体和它一模一样（LLVM 把私有方法内联进了公开方法，调用方这边没内联：<c>Matrix4x4.Internal_Transpose(m)</c> 和 <c>m.transpose</c>）：
    /// 调用方写的只能是公开的那个。形参按位置比（实例方法的 this 排第一）。
    /// </summary>
    private static SemanticExpression.Call? SameCodeAsPublic(SemanticExpression expression, Model.MethodKey caller, ICalleeOutliningFacts facts)
    {
        if (expression is not SemanticExpression.Call { Method: { } invoked } site
            || facts.ResolveMethod(invoked) is not { } trigger
            || facts.IsAccessible(caller, trigger) != false
            || facts.MemberBody(trigger) is not { } own
            || StraightLine(own) is null)
        {
            return null;
        }

        ImmutableArray<SemanticExpression> values = site.Receiver is { } receiver ? [receiver, .. site.Arguments] : site.Arguments;
        foreach (var candidate in facts.ReturningMethods(caller, trigger, site.Receiver))
        {
            if (IsCaller(candidate, caller)
                || (!candidate.ParameterTypes.IsDefault
                    && candidate.ParameterTypes.Length + (candidate.IsStatic ? 0 : 1) != values.Length)
                || !facts.IsMetadataReturnCompatible(candidate, expression.Type)
                || facts.Body(candidate) is not { } body
                || !SameBody(own, body))
            {
                continue;
            }

            var count = body.Parameters.Count(parameter => parameter.Index >= 0) + (candidate.IsStatic ? 0 : 1);
            if (count != values.Length)
            {
                continue;
            }

            return new SemanticExpression.Call(
                candidate.Method,
                candidate.Method.Name,
                candidate.IsStatic ? null : values[0],
                candidate.IsStatic ? values : values.RemoveAt(0),
                CallDispatch.Direct,
                ResultType(expression, candidate, body),
                expression.Evidence,
                [.. body.Parameters.Where(parameter => parameter.Index >= 0).OrderBy(parameter => parameter.Index).Select(parameter => parameter.Type)]);
        }

        return null;
    }

    private static bool SameBody(SemanticMethod left, SemanticMethod right) =>
        Normalized(left) is { } first
        && Normalized(right) is { } second
        && first.Count == second.Count
        && first.Zip(second).All(pair => StructuralEquality.Equal(pair.First, pair.Second));

    /// <summary>形参按位置、局部按首次出现重新编号，类型都抹掉（<c>in T</c> 与 <c>this</c> 只差类型）：两个体只差这些就是同一份代码。</summary>
    private static List<SemanticStatement>? Normalized(SemanticMethod body)
    {
        if (StraightLine(body) is not { } statements)
        {
            return null;
        }

        var positions = new Dictionary<int, int>();
        foreach (var parameter in body.Parameters.OrderBy(parameter => parameter.Index))
        {
            positions[parameter.Index] = positions.Count;
        }

        if (!body.IsStatic && !positions.ContainsKey(-1))
        {
            foreach (var key in positions.Keys.ToList())
            {
                positions[key]++;
            }

            positions[-1] = 0;
        }

        var locals = new Dictionary<int, int>();
        var erased = new TypeConstraint.Unknown(Evidence.EvidenceSet.Empty);
        SemanticExpression Mapped(SemanticExpression node) =>
            node switch
            {
                SemanticExpression.Parameter parameter when positions.TryGetValue(parameter.Index, out var position) =>
                    new SemanticExpression.Local(position, null, erased, Evidence.EvidenceSet.Empty),
                SemanticExpression.Local local =>
                    new SemanticExpression.Local(
                        1000 + (locals.TryGetValue(local.Id, out var number) ? number : locals[local.Id] = locals.Count),
                        null,
                        erased,
                        Evidence.EvidenceSet.Empty),
                _ => node
            };
        return [.. statements.Select(statement => SemanticExpressionRewrite.Statement(statement, Mapped))];
    }

    /// <summary>
    /// 调用的值是声明的返回类型：式子上的类型可能是后来按用法定的（<c>object Deserialize()</c> 的结果转成 <c>IList&lt;object&gt;</c>，转换被 clang 沉进了一臂），转换由接收的那一处补。
    /// 值类型同样，见 <see cref="CalleeOutliningFolding.CallType"/>。
    /// </summary>
    private static TypeConstraint ResultType(SemanticExpression expression, OutliningCandidate candidate, SemanticMethod body) =>
        CalleeOutliningFolding.CallType(expression.Type, candidate, body);

    /// <summary>式子（几层以内）读到的、从调用方访问不到的成员。</summary>
    private static IEnumerable<(OutliningMember Member, SemanticExpression? Receiver)> Inaccessible(
        SemanticExpression expression,
        Model.MethodKey caller,
        ICalleeOutliningFacts facts,
        int depth)
    {
        if (depth > MaximumDepth)
        {
            yield break;
        }

        var (member, receiver) = expression switch
        {
            SemanticExpression.Field field => (facts.ResolveField(field.Key), field.Receiver),
            SemanticExpression.Call { Method: { } method } call => (facts.ResolveMethod(method), call.Receiver),
            _ => (null, null)
        };
        if (member is not null && facts.IsAccessible(caller, member) == false)
        {
            yield return (member, receiver);
        }

        foreach (var child in SemanticExpressionWalk.Children(expression))
        {
            foreach (var nested in Inaccessible(child, caller, facts, depth + 1))
            {
                yield return nested;
            }
        }
    }

    /// <summary>候选的体（单块）：单赋值局部代入之后的 return 式子；还有别的语句就不是这种形状。</summary>
    private static SemanticExpression? Template(SemanticMethod body) =>
        Templates.GetValue(body, static method => new Box(Extract(method))).Value;

    /// <summary>带分支的小方法：结构化之后整个体就是一个 return（<c>return a &amp;&amp; b;</c>、<c>if (c) return a; return b;</c>），单赋值临时代入。</summary>
    private static SemanticExpression? StructuredTemplate(OutliningCandidate candidate, ICalleeOutliningFacts facts)
    {
        if (candidate.CodeBytes > MaximumStructuredTemplateBytes || facts.StructuredBody(candidate) is not { } body)
        {
            return null;
        }

        return StructuredTemplates.GetValue(body, static block => new Box(ExtractStructured(block.Statements.AsSpan()))).Value;
    }

    private static SemanticExpression? ExtractStructured(ReadOnlySpan<StructuredStatement> statements)
    {
        var definitions = new Dictionary<int, SemanticExpression>();
        SemanticExpression Substitute(SemanticExpression expression) =>
            SemanticExpressionMap.Map(expression, node =>
                node is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var value) ? value : node);

        for (var index = 0; index < statements.Length; index++)
        {
            switch (statements[index])
            {
                case StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } } when !definitions.ContainsKey(local.Id):
                    definitions[local.Id] = Substitute(value);
                    continue;
                case StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } returned } }:
                    var result = Substitute(returned);
                    return result is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } ? inner : result;
                case StructuredStatement.If { Condition: var condition, Then.Statements: [StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } whenTrue } }], Else: null } guard
                    when index + 1 < statements.Length && ExtractStructured(statements[(index + 1)..]) is { } whenFalse:
                    return new SemanticExpression.RuntimeIntrinsic(
                        "ssa.select",
                        [Substitute(condition), Substitute(whenTrue), Substitute(whenFalse)],
                        whenTrue.Type,
                        guard.Evidence);
                default:
                    return null;
            }
        }

        return null;
    }

    private static SemanticExpression? Extract(SemanticMethod body)
    {
        // 调用是块终结符：`GetItem(id).Num` 也是两块。
        if (StraightLine(body) is not { } statements)
        {
            return null;
        }

        var definitions = new Dictionary<int, SemanticExpression>();
        SemanticExpression Substitute(SemanticExpression expression) =>
            SemanticExpressionMap.Map(expression, node =>
                node is SemanticExpression.Local local && definitions.TryGetValue(local.Id, out var value) ? value : node);

        foreach (var statement in statements)
        {
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value } when !definitions.ContainsKey(local.Id):
                    definitions[local.Id] = Substitute(value);
                    continue;
                case SemanticStatement.Return { Value: { } returned }:
                    var result = Substitute(returned);
                    return result is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } ? inner : result;
                default:
                    return null;
            }
        }

        return null;
    }

    private static bool Unify(
        SemanticExpression pattern,
        SemanticExpression value,
        Dictionary<int, SemanticExpression> bound,
        ICalleeOutliningFacts facts,
        int depth)
    {
        if (depth > MaximumDepth * 2)
        {
            return false;
        }

        pattern = Unconverted(pattern);
        value = Unconverted(value);
        switch (pattern)
        {
            case SemanticExpression.Parameter { Index: var index }:
                if (bound.TryGetValue(index, out var earlier))
                {
                    return StructuralEquality.Equal(earlier, value);
                }

                bound[index] = value;
                return true;
            case SemanticExpression.Constant constant:
                return value is SemanticExpression.Constant other
                    && (Equals(constant.Value, other.Value)
                        || IsZero(constant) && IsZero(other)
                        || SemanticConstants.TryInt64(constant, out var left) && SemanticConstants.TryInt64(other, out var right) && left == right);
            case SemanticExpression.Field field:
                // 调用方那一处字段读已经换回了它的取值器（`plane.normal` 的后备字段就是 m_Normal），被调方体里还是字段：同一次读。
                if (value is SemanticExpression.Call { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } backing, Receiver: { } owner, Arguments.Length: 0 }
                    && !field.IsStatic
                    && field.Receiver is not null
                    && facts.ResolveField(field.Key) is { Identity: var getterIdentity }
                    && facts.ResolveField(backing)?.Identity == getterIdentity)
                {
                    return Unify(field.Receiver, owner, bound, facts, depth + 1);
                }

                return value is SemanticExpression.Field read
                    && field.IsStatic == read.IsStatic
                    && facts.ResolveField(field.Key) is { Identity: var fieldIdentity }
                    && facts.ResolveField(read.Key)?.Identity == fieldIdentity
                    && (field.Receiver is null || read.Receiver is not null && Unify(field.Receiver, read.Receiver, bound, facts, depth + 1));
            case SemanticExpression.Call { Method: { } method } call:
                // 转成引用类型的转换被 clang 沉进了一臂（`(T)F(x)` 的 F 内联之后，`x == null ? null : (T)Parse(x)`）。
                if (value is SemanticExpression.Unary { Operator: "cast" or "as", Type: TypeConstraint.ManagedReference, Operand: SemanticExpression.Call sunk })
                {
                    value = sunk;
                }

                if (value is not SemanticExpression.Call { Method: { } invoked } actual
                    || facts.ResolveMethod(method) is not { Identity: var methodIdentity }
                    || facts.ResolveMethod(invoked)?.Identity != methodIdentity
                    || call.Arguments.Length != actual.Arguments.Length
                    || (call.Receiver is null) != (actual.Receiver is null))
                {
                    return false;
                }

                var before = new Dictionary<int, SemanticExpression>(bound);
                if ((call.Receiver is null || Unify(call.Receiver, actual.Receiver!, bound, facts, depth + 1))
                    && call.Arguments.Zip(actual.Arguments).All(pair => Unify(pair.First, pair.Second, bound, facts, depth + 1)))
                {
                    return true;
                }

                // 两个向量的点积逐分量相乘再加，交换两边逐位相同；两边的点积是各自按分量积的先后认出来的，实参顺序不必一致
                // （Plane.GetSide 体里是 `Vector3.Dot(point, m_Normal)`，g3 RFDemolitionCluster.DivideShards 内联后认成 `Dot(normal, pos)`）。
                bound.Clear();
                foreach (var (key, kept) in before)
                {
                    bound[key] = kept;
                }

                return call is { Receiver: null, Arguments: [var first, var second], Method: { Name: "Dot", DeclaringType: { Namespace: "UnityEngine", Name: "Vector2" or "Vector3" or "Vector4" } } }
                    && Unify(first, actual.Arguments[1], bound, facts, depth + 1)
                    && Unify(second, actual.Arguments[0], bound, facts, depth + 1);
            case SemanticExpression.Binary binary:
            {
                if (value is not SemanticExpression.Binary { Operator: var op } operation || op != binary.Operator)
                {
                    return false;
                }

                var kept = new Dictionary<int, SemanticExpression>(bound);
                if (Unify(binary.Left, operation.Left, bound, facts, depth + 1)
                    && Unify(binary.Right, operation.Right, bound, facts, depth + 1))
                {
                    return true;
                }

                // 可交换的运算两边的代码各自排了操作数的顺序（`k + x` 和 `x + k`）。
                bound.Clear();
                foreach (var (key, earlierBinding) in kept)
                {
                    bound[key] = earlierBinding;
                }

                return op is "+" or "*" or "&" or "|" or "^" or "==" or "!=" or "+f" or "*f"
                    && Unify(binary.Left, operation.Right, bound, facts, depth + 1)
                    && Unify(binary.Right, operation.Left, bound, facts, depth + 1);
            }

            case SemanticExpression.Unary unary:
                return value is SemanticExpression.Unary { Operator: var unaryOperator } single
                    && unaryOperator == unary.Operator
                    && Unify(unary.Operand, single.Operand, bound, facts, depth + 1);
            case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var chosen, var whenTrue, var whenFalse] }:
            {
                if (value is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Arguments: [var selector, var yes, var no] })
                {
                    return false;
                }

                // 判出相等的那一臂写成被判的值还是写成常量是一回事（`cbz x0, ret`：`x == null ? x : F(x)`，调用方内联之后常量已经代进去了）。
                whenTrue = ArmOfTest(chosen, whenTrue, "==");
                whenFalse = ArmOfTest(chosen, whenFalse, "!=");
                var saved = new Dictionary<int, SemanticExpression>(bound);
                if (Unify(chosen, selector, bound, facts, depth + 1) && Unify(whenTrue, yes, bound, facts, depth + 1) && Unify(whenFalse, no, bound, facts, depth + 1))
                {
                    return true;
                }

                // 两臂换了位、条件取了反（`if (c) return a; return b` 和 `c' ? b : a`）。
                bound.Clear();
                foreach (var (key, kept) in saved)
                {
                    bound[key] = kept;
                }

                return Unify(StructuredStatementFactory.Negate(chosen), selector, bound, facts, depth + 1)
                    && Unify(whenTrue, no, bound, facts, depth + 1)
                    && Unify(whenFalse, yes, bound, facts, depth + 1);
            }

            case SemanticExpression.ArrayElement element:
                return value is SemanticExpression.ArrayElement item
                    && Unify(element.Array, item.Array, bound, facts, depth + 1)
                    && Unify(element.Index, item.Index, bound, facts, depth + 1)
                    && (element.Second is null ? item.Second is null : item.Second is not null && Unify(element.Second, item.Second, bound, facts, depth + 1))
                    && (element.ExtraIndices.IsDefaultOrEmpty
                        ? item.ExtraIndices.IsDefaultOrEmpty
                        : !item.ExtraIndices.IsDefaultOrEmpty
                            && element.ExtraIndices.Length == item.ExtraIndices.Length
                            && element.ExtraIndices.Zip(item.ExtraIndices).All(pair => Unify(pair.First, pair.Second, bound, facts, depth + 1)));
            // 只对得上一维、没有初始化器的分配：别的维长和初始化器的元素这里不比。
            case SemanticExpression.NewArray { Rank: 1, HasInitializer: false } allocated:
                return value is SemanticExpression.NewArray { ElementType: var elementType, Length: var length, Rank: 1, HasInitializer: false }
                    && Model.TypeKey.SameDefinition(allocated.ElementType, elementType)
                    && Unify(allocated.Length, length, bound, facts, depth + 1);
            // 实参包一层再转交（`TestPlanesAABB(planes, b) => Internal_TestPlanesAABB(new Span<Plane>(planes), b)`）。
            // 枚举值有两种写法：`new E(c)`（枚举没有带参构造，这只能是值 c）和带枚举类型的常量。
            case SemanticExpression.NewObject { Arguments: [SemanticExpression.Constant enumerated], Members.IsDefaultOrEmpty: true, CollectionItems.IsDefaultOrEmpty: true }
                when value is SemanticExpression.Constant { Type: TypeConstraint.Enum }:
                return Unify(enumerated, value, bound, facts, depth + 1);
            case SemanticExpression.NewObject created:
                return value is SemanticExpression.NewObject { ObjectType: var made, Arguments: var given } otherObj
                    && Model.TypeKey.SameDefinition(created.ObjectType, made)
                    && created.SameInitializerForm(otherObj)
                    && created.Arguments.Length == given.Length
                    && created.Arguments.Zip(given).All(pair => Unify(pair.First, pair.Second, bound, facts, depth + 1));
            default:
                return false;
        }
    }

    private static SemanticExpression ArmOfTest(SemanticExpression condition, SemanticExpression arm, string holds) =>
        condition is SemanticExpression.Binary { Operator: var op, Left: var tested, Right: SemanticExpression.Constant constant }
        && op == holds
        && StructuralEquality.Equal(tested, Unconverted(arm))
            ? constant
            : arm;

    /// <summary>整数之间不比 32 位窄的转换：同一个读在两边常差一层寄存器宽度的转换。</summary>
    private static SemanticExpression Unconverted(SemanticExpression expression)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returned] })
        {
            expression = returned;
        }

        while (expression is SemanticExpression.Unary { Operator: "cast" or "truncate" or "int_convert" or "sign_extend" or "zero_extend", Operand: var operand, Type: TypeConstraint.Integer { Width: >= 32 } }
            && operand.Type is TypeConstraint.Integer { Width: >= 32 })
        {
            expression = operand;
        }

        return expression;
    }

    private sealed record Box(SemanticExpression? Value);
}
