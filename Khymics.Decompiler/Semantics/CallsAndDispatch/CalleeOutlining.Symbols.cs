using System.Collections.Immutable;
using System.Globalization;
using System.Numerics;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 反内联比对用的符号值。两侧（被调模板 / 调用方区域）各自按语句求值成这些值：
/// 读内存记下发生时刻（之前已有几条有序副作用），比较时按“最后一次可能别名的写”归一，
/// 这样 clang 调度造成的读前移 / 后移不影响等价，而真被写改过的读不会被认成同一个值。
/// </summary>
internal abstract record OutlineSym;

/// <summary>区域外定义的值：调用方形参、区域前定义的局部。</summary>
internal sealed record OutlineAtom(string Key, SemanticExpression Origin) : OutlineSym;

internal sealed record OutlineConst(object? Value, SemanticExpression Origin) : OutlineSym;

/// <summary>模板侧的模式变量：-1 是 this，其余是形参下标。</summary>
internal sealed record OutlineParam(int Index) : OutlineSym;

/// <summary>纯运算。<paramref name="Key"/> 含运算符与按需的操作数类型（比较 / 除法 / 移位要分有无符号）。</summary>
internal sealed record OutlineOp(
    string Key,
    ImmutableArray<OutlineSym> Args,
    SemanticExpression Origin) : OutlineSym;

internal sealed record OutlineLoad(
    OutlineLoc Loc,
    int Time,
    SemanticExpression Origin) : OutlineSym;

/// <summary>第 <paramref name="Effect"/> 条副作用（调用 / 分配）的结果。</summary>
internal sealed record OutlineResult(int Effect, SemanticExpression Origin) : OutlineSym;

/// <summary>纯读取器调用：按“读 footprint 里的字段”对待。</summary>
internal sealed record OutlinePure(
    string Method,
    OutlineSym? Receiver,
    ImmutableArray<OutlineSym> Args,
    ImmutableArray<string> Footprint,
    int Time,
    SemanticExpression.Call Origin) : OutlineSym;

/// <summary>值类型值（局部 / 按值形参）上的字段：不是内存读。<paramref name="Origin"/> 是字段读，或折叠成取值器调用的那次读。</summary>
internal sealed record OutlineProject(
    OutlineSym Value,
    string Field,
    SemanticExpression Origin) : OutlineSym;

/// <summary>数组长度：<c>Il2CppArray.max_length</c> 创建后不变，不随写改变。</summary>
internal sealed record OutlineLength(OutlineSym Array, SemanticExpression Origin) : OutlineSym;

internal abstract record OutlineLoc;

internal sealed record OutlineFieldLoc(string Field, OutlineSym Root) : OutlineLoc;

internal sealed record OutlineStaticLoc(string Field) : OutlineLoc;

internal sealed record OutlineElementLoc(OutlineSym Array, ImmutableArray<OutlineSym> Indices) : OutlineLoc;

internal enum OutlineEffectKind
{
    Store,
    Call,
    Allocate,
    Throw
}

/// <summary>
/// 有序副作用。<paramref name="Origin"/> 是产生它的 IR 节点（调用 / 分配），物化实参时要用。
/// <paramref name="FreshRoot"/>：只写刚分配出来的那个对象（前缀里对新对象的初始化写），别的位置不受影响。
/// </summary>
internal sealed record OutlineEffect(
    OutlineEffectKind Kind,
    OutlineLoc? Loc,
    OutlineSym? Value,
    string? Method,
    CallDispatch Dispatch,
    OutlineSym? Receiver,
    ImmutableArray<OutlineSym> Args,
    SemanticExpression? Origin,
    bool Synthetic = false,
    OutlineSym? FreshRoot = null);

/// <summary>区域里出现不支持的形状：整次比对放弃（不猜）。</summary>
internal sealed class OutlineUnsupportedException(string reason) : Exception(reason);

/// <summary>
/// 成员身份：优先用元数据定义下标；查不到时退成“定义名 + 成员名”，两侧查不到的方式一致才相等。
/// </summary>
internal sealed class OutlineIdentities(ICalleeOutliningFacts? facts)
{
    private readonly Dictionary<FieldKey, string> _fields = [];
    private readonly Dictionary<MethodKey, string> _methods = [];
    private readonly Dictionary<MethodKey, string?> _virtuals = [];
    private readonly Dictionary<SemanticExpression.Call, ImmutableArray<string>?> _pure =
        new(ReferenceEqualityComparer.Instance);

    public ICalleeOutliningFacts? Facts { get; } = facts;

    public string Field(FieldKey key)
    {
        if (_fields.TryGetValue(key, out var cached))
        {
            return cached;
        }

        var resolved = Facts?.ResolveField(key);
        var identity = resolved?.Identity
            ?? "f?:" + DefinitionName(key.DeclaringType) + "::" + key.Name;
        _fields[key] = identity;
        return identity;
    }

    /// <summary>同一条机器指令按所在的折叠趟写成 <c>Mathf.Max</c> 或 <c>MathF.Max</c>：是一个运算，不能因为名字不同就对不上模板。</summary>
    internal static bool IsMathLibrary(TypeKey type) =>
        type.FullName is "System.Math" or "System.MathF" or "UnityEngine.Mathf";

    /// <param name="arity">实参个数；查不到元数据时拿来区分同名重载（-1 表示不知道）。</param>
    public string Method(MethodKey? key, string displayName, int arity = -1)
    {
        var suffix = arity < 0 ? string.Empty : "/" + arity.ToString(CultureInfo.InvariantCulture);
        if (key is not { } method)
        {
            return "m?:" + displayName + suffix;
        }

        if (!_methods.TryGetValue(method, out var identity))
        {
            identity = (IsMathLibrary(method.DeclaringType) ? "m?:math::" + method.Name + "`0" : null)
                ?? Facts?.ResolveMethod(method)?.Identity
                ?? "m?:" + DefinitionName(method.DeclaringType) + "::" + method.Name
                    + "`" + method.GenericArity.ToString(CultureInfo.InvariantCulture);
            _methods[method] = identity;
        }

        return identity.StartsWith("m?:", StringComparison.Ordinal) ? identity + suffix : identity;
    }

    /// <summary>虚 / 接口分发的身份：同槽同名（见 <see cref="OutliningMember.VirtualIdentity"/>）；没有槽信息时退回方法身份。</summary>
    public string VirtualMethod(MethodKey? key, string displayName, int arity)
    {
        if (key is { } method)
        {
            if (!_virtuals.TryGetValue(method, out var identity))
            {
                identity = Facts?.ResolveMethod(method)?.VirtualIdentity;
                _virtuals[method] = identity;
            }

            if (identity is not null)
            {
                return identity;
            }
        }

        return Method(key, displayName, arity);
    }

    public ImmutableArray<string>? PureFootprint(SemanticExpression.Call call)
    {
        if (_pure.TryGetValue(call, out var cached))
        {
            return cached;
        }

        ImmutableArray<string>? result = null;
        if (call.StructureReturn is null
            && call.Dispatch is CallDispatch.Direct
            && Facts?.PureReads(call) is { } reads)
        {
            result = reads.Select(member => member.Identity).ToImmutableArray();
        }

        _pure[call] = result;
        return result;
    }

    private static string DefinitionName(TypeKey type) =>
        type.Definition.FullName;
}

/// <summary>
/// 一侧（模板或调用方）沿一条路径的符号执行状态。分叉时整体复制。
/// </summary>
internal sealed class OutlineState
{
    public Dictionary<int, OutlineSym> Locals { get; private init; } = [];

    public List<OutlineEffect> Effects { get; private init; } = [];

    /// <summary>每次解引用：根值 + 当时已有的副作用条数（NRE 发生在哪条副作用之前）。</summary>
    public List<(OutlineSym Root, int EffectCount)> Derefs { get; private init; } = [];

    public OutlineState Clone() => new()
    {
        Locals = new Dictionary<int, OutlineSym>(Locals),
        Effects = [.. Effects],
        Derefs = [.. Derefs]
    };
}

/// <summary>
/// 语句级符号求值。模板侧形参是模式变量，调用方侧形参与区域外局部是原子。
/// 求值顺序与 C# 一致：接收者、实参自左向右，再发生调用 / 写。
/// </summary>
internal sealed class OutlineEvaluator(OutlineIdentities identities, bool template)
{
    /// <summary>条件选择 <c>c ? a : b</c>（<c>ssa.select</c>）的运算键：两臂都是已经算好的值，按纯运算比。</summary>
    internal const string SelectKey = "select";

    private readonly Dictionary<SemanticExpression.Lambda, int> _lambdas = new(ReferenceEqualityComparer.Instance);
    private bool _conditional;

    public OutlineIdentities Identities { get; } = identities;

    public bool IsTemplate { get; } = template;

    public OutlineEvaluator Fork()
    {
        var copy = new OutlineEvaluator(Identities, IsTemplate);
        foreach (var (lambda, number) in _lambdas)
        {
            copy._lambdas.Add(lambda, number);
        }

        return copy;
    }

    public OutlineSym Eval(SemanticExpression expression, OutlineState state)
    {
        switch (expression)
        {
            case SemanticExpression.Constant constant:
                return new OutlineConst(constant.Value, constant);
            case SemanticExpression.Parameter parameter:
                return IsTemplate
                    ? new OutlineParam(parameter.Index)
                    : new OutlineAtom("p" + parameter.Index.ToString(CultureInfo.InvariantCulture), parameter);
            case SemanticExpression.Local local:
                if (state.Locals.TryGetValue(local.Id, out var bound))
                {
                    return bound;
                }

                if (IsTemplate)
                {
                    throw new OutlineUnsupportedException($"模板局部 {local.Id} 在本路径上没有定义");
                }

                return new OutlineAtom("l" + local.Id.ToString(CultureInfo.InvariantCulture), local);
            case SemanticExpression.Binary binary:
                return EvalBinary(binary, state);
            case SemanticExpression.Unary unary:
                return new OutlineOp(
                    "u" + unary.Operator + "|" + Kind(unary.Operand.Type, true) + "|" + Kind(unary.Type, true),
                    [Eval(unary.Operand, state)],
                    unary);
            case SemanticExpression.Field field:
                return EvalField(field, state);
            case SemanticExpression.ArrayElement element:
            {
                var array = Eval(element.Array, state);
                var indices = element.Indices.Select(idx => Eval(idx, state)).ToImmutableArray();
                Deref(array, state);
                return new OutlineLoad(new OutlineElementLoc(array, indices), state.Effects.Count, element);
            }
            case SemanticExpression.Call call:
                return EvalCall(call, state);
            // ssa.select 与 cselect 都是在算好的值里挑一个（csel 折出来的 `c ? a : b`），按纯运算比。
            case SemanticExpression.RuntimeIntrinsic { Arguments: [var condition, var whenTrue, var whenFalse] } select
                when SemanticSubstitution.IsSelect(select.Name):
                return new OutlineOp(SelectKey, [Eval(condition, state), Eval(whenTrue, state), Eval(whenFalse, state)], select);
            case SemanticExpression.Lambda lambda when !IsTemplate:
            {
                // 调用方区域里新建的委托：一个不透明的值（写回时就是那次调用的实参，如 ToggleAltMode(true, x => …)）。
                if (!_lambdas.TryGetValue(lambda, out var number))
                {
                    _lambdas[lambda] = number = _lambdas.Count;
                }

                return new OutlineAtom("λ" + number.ToString(CultureInfo.InvariantCulture), lambda);
            }

            case SemanticExpression.NewObject { Type: TypeConstraint.ManagedValue } created:
            {
                // 值类型的 new 是一个值（字段逐个拼起来），不是堆分配，按纯运算比。
                var arguments = created.Arguments.Select(argument => Eval(argument, state)).ToImmutableArray();
                return new OutlineOp("new:" + created.ObjectType.Definition.FullName, arguments, created);
            }

            case SemanticExpression.NewObject created:
            {
                var arguments = created.Arguments.Select(argument => Eval(argument, state)).ToImmutableArray();
                return Effect(
                    state,
                    new OutlineEffect(
                        OutlineEffectKind.Allocate,
                        null,
                        null,
                        "new:" + created.ObjectType.Definition.FullName,
                        CallDispatch.Direct,
                        null,
                        arguments,
                        created),
                    created);
            }

            case SemanticExpression.NewArray created when created.ExtraLengths.IsDefaultOrEmpty
                && created.Elements.IsDefaultOrEmpty:
            {
                var length = Eval(created.Length, state);
                return Effect(
                    state,
                    new OutlineEffect(
                        OutlineEffectKind.Allocate,
                        null,
                        null,
                        "newarr:" + created.ElementType.Definition.FullName,
                        CallDispatch.Direct,
                        null,
                        [length],
                        created),
                    created);
            }

            default:
                throw new OutlineUnsupportedException("表达式 " + expression.GetType().Name);
        }
    }

    /// <summary>执行一条非终结语句；终结语句由比对器处理。</summary>
    public void Execute(SemanticStatement statement, OutlineState state, ISet<int>? assigned)
    {
        switch (statement)
        {
            case SemanticStatement.Assign { Target: SemanticExpression.Local local } assign:
                state.Locals[local.Id] = Eval(assign.Value, state);
                assigned?.Add(local.Id);
                break;
            case SemanticStatement.Assign { Target: SemanticExpression.Field field } assign:
                ExecuteFieldStore(field, assign.Value, state);
                break;
            case SemanticStatement.Assign { Target: SemanticExpression.ArrayElement element } assign:
            {
                var array = Eval(element.Array, state);
                var indices = element.Indices.Select(idx => Eval(idx, state)).ToImmutableArray();
                var value = Eval(assign.Value, state);
                Deref(array, state);
                state.Effects.Add(new OutlineEffect(
                    OutlineEffectKind.Store,
                    new OutlineElementLoc(array, indices),
                    value,
                    null,
                    CallDispatch.Direct,
                    null,
                    [],
                    null));
                break;
            }

            case SemanticStatement.Expression expression:
                _ = Eval(expression.Value, state);
                break;
            default:
                throw new OutlineUnsupportedException("语句 " + statement.GetType().Name);
        }
    }

    private void ExecuteFieldStore(
        SemanticExpression.Field field,
        SemanticExpression value,
        OutlineState state)
    {
        var identity = Identities.Field(field.Key);
        if (field.IsStatic)
        {
            var stored = Eval(value, state);
            state.Effects.Add(new OutlineEffect(
                OutlineEffectKind.Store,
                new OutlineStaticLoc(identity),
                stored,
                null,
                CallDispatch.Direct,
                null,
                [],
                null));
            return;
        }

        if (field.Receiver is not { } receiver)
        {
            throw new OutlineUnsupportedException("值类型字段写");
        }

        // 对象上值类型字段的分量写（sa Vehicle.set_Input 的 <c>this.m_input.isHandBrakeOn = …</c>）写的是堆上那个位置：
        // 按「对象 + 字段路径」记。根是值类型局部 / 按值形参时是局部值更新（或经 byref 写调用方的存储），v1 不比。
        var owner = receiver;
        while (IsValueReceiver(owner) && owner is SemanticExpression.Field { IsStatic: false, Receiver: { } inner } container)
        {
            identity = Identities.Field(container.Key) + "→" + identity;
            owner = inner;
        }

        if (IsValueReceiver(owner))
        {
            throw new OutlineUnsupportedException("值类型字段写");
        }

        var root = Eval(owner, state);
        var written = Eval(value, state);
        Deref(root, state);
        state.Effects.Add(new OutlineEffect(
            OutlineEffectKind.Store,
            new OutlineFieldLoc(identity, root),
            written,
            null,
            CallDispatch.Direct,
            null,
            [],
            null));
    }

    private OutlineOp EvalBinary(SemanticExpression.Binary binary, OutlineState state)
    {
        var left = Eval(binary.Left, state);
        OutlineSym right;
        if (binary.Operator is "&&" or "||" or "??")
        {
            // 短路右侧不一定求值：其中不得有副作用，解引用也不能算作必然发生。
            var effects = state.Effects.Count;
            var derefs = state.Derefs.Count;
            var saved = _conditional;
            _conditional = true;
            try
            {
                right = Eval(binary.Right, state);
            }
            finally
            {
                _conditional = saved;
            }

            if (state.Effects.Count != effects)
            {
                throw new OutlineUnsupportedException("短路右侧有副作用");
            }

            state.Derefs.RemoveRange(derefs, state.Derefs.Count - derefs);
        }
        else
        {
            right = Eval(binary.Right, state);
        }

        return new OutlineOp(OperatorKey(binary), [left, right], binary);
    }

    private OutlineSym EvalField(SemanticExpression.Field field, OutlineState state)
    {
        var identity = Identities.Field(field.Key);
        if (field.IsStatic)
        {
            return new OutlineLoad(new OutlineStaticLoc(identity), state.Effects.Count, field);
        }

        if (field.Receiver is not { } receiver)
        {
            throw new OutlineUnsupportedException("实例字段没有接收者");
        }

        var root = Eval(receiver, state);
        if (IsArrayLength(field))
        {
            Deref(root, state);
            return new OutlineLength(root, field);
        }

        if (IsValueReceiver(receiver))
        {
            return new OutlineProject(root, identity, field);
        }

        Deref(root, state);
        return new OutlineLoad(new OutlineFieldLoc(identity, root), state.Effects.Count, field);
    }

    /// <summary>
    /// 泛型方法的实例：<c>Write&lt;byte&gt;</c> 和 <c>Write&lt;int&gt;</c> 的元数据身份相同，却是两次不同的调用
    /// （<c>WriteByte(byte)</c> 的体对上 <c>Write&lt;int&gt;(x)</c>，写出来是 <c>WriteByte((byte)x)</c>，值被截断）。引用类型实参共用一份代码，<c>object</c> / 形参不带信息。
    /// </summary>
    private static string Instantiation(MethodKey? method)
    {
        if (method is not { Arguments.Length: > 0 } generic)
        {
            return string.Empty;
        }

        return "<" + string.Join(",", generic.Arguments.Select(argument =>
            argument is { Namespace: "System", Name: "Object" } || RuntimeStructureQueries.IsUnboundTypeParameter(argument) ? "*" : argument.FullName)) + ">";
    }

    private OutlineSym EvalCall(SemanticExpression.Call call, OutlineState state)
    {
        // getter 折叠在反内联之前跑过：调用方那份内联体里对字段的读可能已写成取值器调用，机器码里仍是那一次字段读。
        // 按字段读求值，模板里同一次读（`if (value != m_Interactable)`）才对得上；来源仍记这次调用，
        // 物化成写回调用的实参时还是取值器（trench SaveGameBtnClicked：`SaveLevelName = levelNameInputField.text`，不是 `.m_Text`）。
        if (call is { InlinedAccessor: InlinedAccessorKind.Getter, InlinedField: { } read, Receiver: { } owner })
        {
            return EvalField(new SemanticExpression.Field(read, owner, false, call.Type, call.Evidence), state) switch
            {
                OutlineLoad load => load with { Origin = call },
                OutlineProject project => project with { Origin = call },
                var value => value
            };
        }

        if (call.StructureReturn is not null)
        {
            throw new OutlineUnsupportedException("sret 调用");
        }

        if (call.Dispatch is not (CallDispatch.Direct or CallDispatch.Virtual
            or CallDispatch.Interface or CallDispatch.Base or CallDispatch.Delegate))
        {
            throw new OutlineUnsupportedException("调用分发 " + call.Dispatch);
        }

        var receiver = call.Receiver is { } target ? Eval(target, state) : null;
        var arguments = call.Arguments.Select(argument => Eval(argument, state)).ToImmutableArray();
        var method = (call.Dispatch is CallDispatch.Virtual or CallDispatch.Interface
            ? Identities.VirtualMethod(call.Method, call.DisplayName, call.Arguments.Length)
            : Identities.Method(call.Method, call.DisplayName, call.Arguments.Length))
            + Instantiation(call.Method);
        if (receiver is not null && !IsValueReceiver(call.Receiver!))
        {
            Deref(receiver, state);
        }

        // 数学库的运算是算值，不是副作用：实参是常量时 clang 还会整个折掉。
        if (call.Method is { } math && OutlineIdentities.IsMathLibrary(math.DeclaringType))
        {
            return new OutlineOp(method, arguments, call);
        }

        if (Identities.PureFootprint(call) is { } footprint)
        {
            return new OutlinePure(method, receiver, arguments, footprint, state.Effects.Count, call);
        }

        return Effect(
            state,
            new OutlineEffect(
                OutlineEffectKind.Call,
                null,
                null,
                method,
                call.Dispatch,
                receiver,
                arguments,
                call),
            call);
    }

    private OutlineResult Effect(OutlineState state, OutlineEffect effect, SemanticExpression origin)
    {
        if (_conditional)
        {
            throw new OutlineUnsupportedException("条件求值里的副作用");
        }

        state.Effects.Add(effect);
        return new OutlineResult(state.Effects.Count - 1, origin);
    }

    private void Deref(OutlineSym root, OutlineState state)
    {
        if (!_conditional)
        {
            state.Derefs.Add((root, state.Effects.Count));
        }
    }

    /// <summary>
    /// 接收者是值（值类型局部、按值形参、值类型字段）：字段读是取分量，不是读堆。
    /// 模板里值类型方法的 this 是 byref，v1 不处理（字段写在上面已拒绝）。
    /// </summary>
    internal static bool IsValueReceiver(SemanticExpression receiver) =>
        receiver.Type is TypeConstraint.ManagedValue or TypeConstraint.Enum
        && receiver is not SemanticExpression.Parameter { Index: -1 };

    /// <summary>语义层合成的数组长度：数组类型上的 <c>Length</c>（<c>Il2CppArray.max_length</c>）。</summary>
    internal static bool IsArrayLength(SemanticExpression.Field field) =>
        field.Key.Name == "Length"
        && ManagedArrayType.RankOf(field.Key.DeclaringType.Name) >= 1;

    internal static string OperatorKey(SemanticExpression.Binary binary)
    {
        if (binary.Operator is "==" or "!=")
        {
            // 判等只看位：一侧还没定型（`effect = x._effect; if (effect != null)`，局部是 Unknown）时按另一侧算。
            var (left, right) = (EqualityKind(binary.Left.Type), EqualityKind(binary.Right.Type));
            return "b" + binary.Operator + "|" + (left == "?" ? right : left) + "|" + (right == "?" ? left : right);
        }

        var signed = binary.Operator is "<" or "<=" or ">" or ">=" or "/" or "%" or ">>";
        return "b" + binary.Operator
            + "|" + Kind(binary.Left.Type, signed)
            + "|" + Kind(binary.Right.Type, signed);
    }

    /// <summary>
    /// 判等只看位，与有无符号无关；不到 64 位的整数都在 w 寄存器里扩展后再比，bool（i1）就是寄存器里的 0 / 1。
    /// 语义层还没把 <c>x = !flag</c> 这样的局部定成 bool（setter 模板 <c>if (value != m_Interactable)</c> 的形参是 bool，
    /// 调用方那份是 i32），所以按「≤ 32 位整数」一类比；64 位的另算。
    /// </summary>
    private static string EqualityKind(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: <= 32 } or TypeConstraint.Enum { Underlying.Width: <= 32 } => "i32",
        _ => Kind(type, true)
    };

    /// <summary>
    /// 运算需要区分的操作数种类。加减乘与位运算在补码下与符号无关，只分整数 / 浮点；
    /// 比较、除法、移位要带上宽度与有无符号。
    /// </summary>
    internal static string Kind(TypeConstraint type, bool precise) => type switch
    {
        TypeConstraint.Integer integer => precise
            ? "i" + integer.Width.ToString(CultureInfo.InvariantCulture) + integer.Signedness
            : "i",
        TypeConstraint.Enum @enum => precise
            ? "i" + @enum.Underlying.Width.ToString(CultureInfo.InvariantCulture) + @enum.Underlying.Signedness
            : "i",
        TypeConstraint.Float floating => "f" + floating.Width.ToString(CultureInfo.InvariantCulture),
        TypeConstraint.ManagedReference or TypeConstraint.NativePointer => "r",
        TypeConstraint.ManagedByRef => "br",
        TypeConstraint.ManagedValue => "v",
        _ => "?"
    };
}

/// <summary>常量比较：整数按数值、浮点按位、null 与整数 0 同值。</summary>
internal static class OutlineConstants
{
    public static string Key(object? value) => value switch
    {
        null => "i:0",
        bool flag => flag ? "i:1" : "i:0",
        char character => "i:" + ((int)character).ToString(CultureInfo.InvariantCulture),
        sbyte or byte or short or ushort or int or uint or long =>
            "i:" + Convert.ToInt64(value, CultureInfo.InvariantCulture).ToString(CultureInfo.InvariantCulture),
        ulong unsigned => "i:" + new BigInteger(unsigned).ToString(CultureInfo.InvariantCulture),
        float single => "d:" + BitConverter.DoubleToInt64Bits(single).ToString(CultureInfo.InvariantCulture),
        double number => "d:" + BitConverter.DoubleToInt64Bits(number).ToString(CultureInfo.InvariantCulture),
        string text => "s:" + text,
        _ => "o:" + value.GetType().FullName + ":" + Convert.ToString(value, CultureInfo.InvariantCulture)
    };
}
