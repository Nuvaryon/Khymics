using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// ECMA-335 内建基元值类型（<c>System.Int32</c> / <c>Single</c> / <c>Boolean</c> …）的唯一实例字段就是值本身。
///
/// <c>out int x</c> / <c>ref float y</c> 在方法体里按 C# 视图是一个该基元类型的变量；经它的指针做 0 偏移整宽读写，
/// 会被按「值类型的字段」解析成 <c>x.m_value</c>——C# 里写不出来（CS1061），之后的反内联还会把这次读
/// 认成 <c>x.GetHashCode()</c>（Int32.GetHashCode 的体正好就是读 m_value）。接收者就是该基元的变量
/// （类型是那个基元的值 / 按引用视图）时，字段访问换成接收者本身，读和写都是。
/// 接收者是裸整数（可能是地址）时不动：那时字段访问代表经指针读，不是变量本身。
/// </summary>
public static class PrimitiveValueFieldFolding
{
    public static SemanticMethod Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var changed = false;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.Field
                {
                    IsStatic: false,
                    Receiver: { } receiver,
                    Key.DeclaringType: var owner,
                    Type: TypeConstraint.Integer or TypeConstraint.Float
                }
                && FactDbSemanticAdapters.IsPrimitiveValueType(owner)
                && IsVariableOf(receiver, owner))
            {
                changed = true;
                return receiver;
            }

            return expression;
        });
        return changed ? result : method;
    }

    /// <summary>
    /// 单字段值类型包装器（如 <c>struct Ticket { public long id; }</c>）在按寄存器透传后常落成
    /// <c>dst:val S = src:val S.soleField</c>（C# 中将字段标量赋给结构体目标非法，会触发 <c>FromPointer&lt;S&gt;</c>）。
    /// 当 S 仅有偏移 0 的这一个实例字段且左右值同型时，按 ECMA-335 布局该赋值等价于整颗拷贝 <c>dst = src</c>。
    /// </summary>
    public static SemanticMethod ApplySingleFieldStructCopies(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var changed = false;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var blockChanged = false;
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: { Type: TypeConstraint.ManagedValue { Type: var targetType } },
                        Value: SemanticExpression.Field
                        {
                            IsStatic: false,
                            Receiver: { Type: TypeConstraint.ManagedValue { Type: var sourceType } } receiver
                        } field
                    } assign
                    && TypeKey.SameDefinition(targetType, sourceType)
                    && !FactDbSemanticAdapters.IsPrimitiveValueType(targetType)
                    && lookup.ValueTypeInstanceFields(targetType, context) is { Length: 1 } soleFields
                    && soleFields[0].Offset == 0
                    && FieldKey.SameDefinition(soleFields[0].Key, field.Key))
                {
                    statements[index] = assign with { Value = receiver };
                    blockChanged = true;
                    changed = true;
                }
            }

            blocks.Add(blockChanged ? block with { Statements = statements.ToImmutable() } : block);
        }

        return changed ? AccessPathFolding.WithBlocks(method, blocks) : method;
    }

    /// <summary>
    /// ≤8 字节单字段包装值类型（例如 <c>struct EntityId { public int Value; }</c>、<c>struct BitMask { public ulong Bits; }</c>）：
    /// 在 AAPCS64 下直接放进通用或浮点寄存器参与位运算、移位、算术、一元取反/转换等机器指令。
    /// 若包装结构体没有自声明对应运算符，且直接出现在原始标量二元/一元运算中，将其投影为唯一偏移 0 字段（<c>x.Value</c>），
    /// 避免在 C# 端发射非法的 <c>entityId &amp; 0xFFFF</c>（CS0019）。
    /// </summary>
    public static SemanticMethod ApplySingleFieldWrapperOps(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var operators = lookup as IOperatorDeclarationLookup;
        var cache = new Dictionary<TypeKey, InstanceFieldBinding?>();
        var changed = false;

        InstanceFieldBinding? TrySolePrimitiveField(TypeKey type)
        {
            if (cache.TryGetValue(type, out var cached))
            {
                return cached;
            }

            InstanceFieldBinding? found = null;
            if (!FactDbSemanticAdapters.IsPrimitiveValueType(type)
                && !ManagedArrayType.IsArray(type)
                && lookup.IsValueType(type, context) is true
                && lookup.UnboxedInstanceSize(type, context) is > 0 and <= 8
                && lookup.ValueTypeInstanceFields(type, context) is [{ Offset: 0, Key.Name: not "value__" } sole]
                && sole.Type is TypeConstraint.Integer or TypeConstraint.Float)
            {
                found = new InstanceFieldBinding(sole.Key, sole.Type);
            }

            cache[type] = found;
            return found;
        }

        SemanticExpression Project(SemanticExpression operand)
        {
            if (operand.Type is TypeConstraint.ManagedValue { Type: var key }
                && TrySolePrimitiveField(key) is { } sole)
            {
                changed = true;
                if (operand is SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }
                    || (operand is SemanticExpression.Constant zeroConst && SemanticConstants.TryInt64(zeroConst, out var zeroBits) && zeroBits == 0))
                {
                    object zeroValue = sole.Type switch
                    {
                        TypeConstraint.Integer { Width: 1 } => false,
                        TypeConstraint.Float { Width: 32 } => 0f,
                        TypeConstraint.Float => 0d,
                        _ => 0L
                    };
                    return new SemanticExpression.Constant(zeroValue, sole.Type, operand.Evidence);
                }

                return new SemanticExpression.Field(sole.Key, operand, false, sole.Type, operand.Evidence);
            }

            return operand;
        }

        static bool IsPrimitiveBinaryOperator(string op) => op is
            "+" or "-" or "*" or "/" or "%" or "&" or "|" or "^" or "<<" or ">>" or ">>u"
            or "+f" or "-f" or "*f" or "/f"
            or "==" or "!=" or "<" or "<=" or ">" or ">=";

        static bool IsPrimitiveUnaryOperator(string op) => op is
            "~" or "-" or "-f" or "truncate" or "sign_extend" or "zero_extend"
            or "int_convert" or "uint_convert" or "float_convert";

        var result = SemanticExpressionMap.Map(method, expr => expr switch
        {
            SemanticExpression.Binary binary when IsPrimitiveBinaryOperator(binary.Operator) =>
                RewriteBinary(binary),
            SemanticExpression.Unary unary when IsPrimitiveUnaryOperator(unary.Operator)
                && unary.Operand.Type is TypeConstraint.ManagedValue { Type: var unaryKey }
                && TrySolePrimitiveField(unaryKey) is not null =>
                unary with { Operand = Project(unary.Operand) },
            _ => expr
        });

        return changed ? result : method;

        SemanticExpression RewriteBinary(SemanticExpression.Binary binary)
        {
            var leftKey = binary.Left.Type is TypeConstraint.ManagedValue { Type: var lk } ? lk : (TypeKey?)null;
            var rightKey = binary.Right.Type is TypeConstraint.ManagedValue { Type: var rk } ? rk : (TypeKey?)null;
            if (leftKey is null && rightKey is null)
            {
                return binary;
            }

            // 若左右同型且该结构体自声明了对应 C# 运算符（如 op_Equality / op_BitwiseAnd），保留结构体运算。
            if (leftKey is { } sameLeft && rightKey is { } sameRight && TypeKey.SameDefinition(sameLeft, sameRight))
            {
                var opMethod = binary.Operator switch
                {
                    "==" => "op_Equality",
                    "!=" => "op_Inequality",
                    "+" => "op_Addition",
                    "-" => "op_Subtraction",
                    "*" => "op_Multiply",
                    "/" => "op_Division",
                    "&" => "op_BitwiseAnd",
                    "|" => "op_BitwiseOr",
                    "^" => "op_ExclusiveOr",
                    "<" => "op_LessThan",
                    "<=" => "op_LessThanOrEqual",
                    ">" => "op_GreaterThan",
                    ">=" => "op_GreaterThanOrEqual",
                    _ => null
                };
                if (opMethod is not null && operators?.DeclaresOperator(sameLeft, opMethod, [null, null]) is true)
                {
                    return binary;
                }
            }

            var newLeft = leftKey is not null ? Project(binary.Left) : binary.Left;
            var newRight = rightKey is not null ? Project(binary.Right) : binary.Right;
            return ReferenceEquals(newLeft, binary.Left) && ReferenceEquals(newRight, binary.Right)
                ? binary
                : binary with { Left = newLeft, Right = newRight };
        }
    }

    /// <summary>
    /// 复用栈槽拆出的枚举局部（例如 clang 复用装过枚举装箱临时格的 4 字节栈槽来装箱一个 <c>int</c>）：
    /// 若该局部的所有非 <c>Default()</c> 写都落在其唯一字段 <c>.value__</c>（底层整数）上，且所有读都只是把底层整数交出去
    /// （读 <c>.value__</c>、经整型 <c>truncate/cast/sign_extend/zero_extend</c>、或传给无类型/<c>object</c> 形参），
    /// 则该局部在源码里就是一个底层整数而非该枚举——将其降格为底层整数并把 <c>Default()</c> 改写为 <c>0</c>（避免发射出
    /// <c>default(SomeEnum)</c> 与 <c>int</c> 混在同一条件式里触发 CS0173）。
    /// </summary>
    public static SemanticMethod DemoteValueOnlyEnumLocals(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var enumLocals = new Dictionary<int, TypeConstraint.Integer>();
        var sawValueFieldWrite = new HashSet<int>();
        var disqualified = new HashSet<int>();

        bool TryEnumUnderlying(TypeConstraint type, out TypeConstraint.Integer underlying)
        {
            underlying = null!;
            if (type is TypeConstraint.ManagedValue { Type: var key }
                && !FactDbSemanticAdapters.IsPrimitiveValueType(key)
                && lookup.ValueTypeInstanceFields(key, context) is [{ Key.Name: "value__", Type: TypeConstraint.Integer integer }])
            {
                underlying = integer;
                return true;
            }

            return false;
        }

        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Key.Name: "value__", Receiver: SemanticExpression.Local targetLocal },
                        Value: var value
                    }
                    && TryEnumUnderlying(targetLocal.Type, out var underlying))
                {
                    enumLocals.TryAdd(targetLocal.Id, underlying);
                    if (value.Type is TypeConstraint.Integer or TypeConstraint.Unknown)
                    {
                        sawValueFieldWrite.Add(targetLocal.Id);
                    }
                    else
                    {
                        disqualified.Add(targetLocal.Id);
                    }

                    continue;
                }

                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local directTarget, Value: var directValue }
                    && TryEnumUnderlying(directTarget.Type, out var directUnderlying))
                {
                    enumLocals.TryAdd(directTarget.Id, directUnderlying);
                    if (directValue is not SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 })
                    {
                        disqualified.Add(directTarget.Id);
                    }

                    continue;
                }

                if (statement is SemanticStatement.Assign { Target: var otherTarget })
                {
                    foreach (var local in SemanticExpressionWalk.All(otherTarget).OfType<SemanticExpression.Local>())
                    {
                        disqualified.Add(local.Id);
                    }
                }
            }
        }

        var candidates = new Dictionary<int, TypeConstraint.Integer>();
        foreach (var (id, underlying) in enumLocals)
        {
            if (sawValueFieldWrite.Contains(id) && !disqualified.Contains(id))
            {
                candidates[id] = underlying;
            }
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        // 校验每处读：不能把局部当该枚举本身交出去（如作为枚举形参、字段接收者非 value__、直接作为枚举返回/比较等）。
        void InspectRead(SemanticExpression expression, bool allowedIntegerContext)
        {
            switch (expression)
            {
                case SemanticExpression.Field { IsStatic: false, Key.Name: "value__", Receiver: SemanticExpression.Local readLocal }
                    when candidates.ContainsKey(readLocal.Id):
                    return;
                case SemanticExpression.Unary
                    {
                        Operator: "truncate" or "cast" or "sign_extend" or "zero_extend",
                        Operand: SemanticExpression.Local readLocal
                    }
                    when candidates.ContainsKey(readLocal.Id):
                    return;
                case SemanticExpression.Local readLocal when candidates.ContainsKey(readLocal.Id):
                    if (!allowedIntegerContext)
                    {
                        candidates.Remove(readLocal.Id);
                    }

                    return;
                case SemanticExpression.Call call:
                    if (call.Receiver is { } rec)
                    {
                        InspectRead(rec, allowedIntegerContext: false);
                    }

                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        var paramOk = call.ParameterTypes.IsDefaultOrEmpty
                            || i >= call.ParameterTypes.Length
                            || call.ParameterTypes[i] is TypeConstraint.Integer or TypeConstraint.Unknown
                            || call.ParameterTypes[i] is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } };
                        InspectRead(call.Arguments[i], paramOk);
                    }

                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        InspectRead(child, allowedIntegerContext: false);
                    }

                    return;
            }
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Field { IsStatic: false, Key.Name: "value__", Receiver: SemanticExpression.Local targetLocal },
                        Value: var value
                    } when candidates.ContainsKey(targetLocal.Id):
                    InspectRead(value, allowedIntegerContext: false);
                    break;
                case SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local directTarget,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
                    } when candidates.ContainsKey(directTarget.Id):
                    break;
                case SemanticStatement.Assign { Target: var target, Value: var value }:
                    InspectRead(target, allowedIntegerContext: false);
                    InspectRead(value, target.Type is TypeConstraint.Integer or TypeConstraint.Unknown);
                    break;
                case SemanticStatement.Return { Value: { } returned }:
                    InspectRead(returned, method.ReturnType is TypeConstraint.Integer);
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        InspectRead(root, allowedIntegerContext: false);
                    }

                    break;
            }
        }

        if (candidates.Count == 0)
        {
            return method;
        }

        SemanticExpression RewriteExpr(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Field { IsStatic: false, Key.Name: "value__", Receiver: SemanticExpression.Local local }
                when candidates.TryGetValue(local.Id, out var integer) =>
                local with { Type = integer },
            SemanticExpression.Local local when candidates.TryGetValue(local.Id, out var integer) =>
                local with { Type = integer },
            _ => expression
        };

        var rewrittenBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local targetLocal,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } def
                    } assign
                    && candidates.TryGetValue(targetLocal.Id, out var integer))
                {
                    statements[index] = assign with
                    {
                        Target = targetLocal with { Type = integer },
                        Value = new SemanticExpression.Constant(0, integer, def.Evidence)
                    };
                    continue;
                }

                statements[index] = SemanticExpressionMap.Map(statements[index], RewriteExpr);
            }

            rewrittenBlocks.Add(block with { Statements = statements.ToImmutable() });
        }

        return AccessPathFolding.WithBlocks(method, rewrittenBlocks);
    }

    /// <summary>
    /// 把「基元的值类型」写法统一成基元约束：<c>ManagedValue(System.Double)</c> 就是 <c>double</c>（C# 里两者是同一个类型）。
    /// out / ref 基元形参的 C# 视图、按 out 实参类型定型的帧变量都会带着前一种写法走到发射，
    /// 和浮点 / 整数常量比较时被当成结构体去强转（<c>(int)lerp &lt;= 0</c>）。只在字段解析都完成之后做：
    /// 字段解析要靠值类型键找 0 偏移的那个字段。
    /// </summary>
    public static SemanticMethod NormalizeTypes(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var changed = false;
        var result = SemanticExpressionMap.Map(method, expression =>
        {
            if (PrimitiveConstraint(expression.Type) is { } primitive)
            {
                changed = true;
                return expression with { Type = primitive };
            }

            return expression;
        });
        return changed ? result : method;
    }

    /// <summary>ECMA-335 内建基元（元素类型 0x02–0x0D、0x18、0x19）的值类型写法对应的基元约束。</summary>
    internal static TypeConstraint? PrimitiveConstraint(TypeConstraint type)
    {
        if (type is not TypeConstraint.ManagedValue { Type: { Namespace: "System" } key } value)
        {
            return null;
        }

        var evidence = value.Evidence;
        return key.Name switch
        {
            "Boolean" => new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            "Char" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence, IsCharacter: true),
            "SByte" => new TypeConstraint.Integer(8, Signedness.Signed, evidence),
            "Byte" => new TypeConstraint.Integer(8, Signedness.Unsigned, evidence),
            "Int16" => new TypeConstraint.Integer(16, Signedness.Signed, evidence),
            "UInt16" => new TypeConstraint.Integer(16, Signedness.Unsigned, evidence),
            "Int32" => new TypeConstraint.Integer(32, Signedness.Signed, evidence),
            "UInt32" => new TypeConstraint.Integer(32, Signedness.Unsigned, evidence),
            "Int64" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "UInt64" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            "IntPtr" => new TypeConstraint.Integer(64, Signedness.Signed, evidence),
            "UIntPtr" => new TypeConstraint.Integer(64, Signedness.Unsigned, evidence),
            "Single" => new TypeConstraint.Float(32, evidence),
            "Double" => new TypeConstraint.Float(64, evidence),
            _ => null
        };
    }

    /// <remarks>
    /// 接收者已经定成同一个基元的标量约束（拆箱出来的 <c>(double)value</c> 是 f64：iTween.CleanArgs 的 <c>(float)(double)item.Value</c>
    /// 读成了 <c>((double)value).m_value</c>）也是那个变量本身。浮点不会是地址；整数只认比 64 位窄、宽度正好的（64 位整数可能是指向它的地址）。
    /// </remarks>
    private static bool IsVariableOf(SemanticExpression receiver, TypeKey primitive) =>
        receiver.Type switch
        {
            TypeConstraint.ManagedValue { Type: var type } => SameType(type, primitive),
            TypeConstraint.ManagedByRef { Type: { } type } => SameType(type, primitive),
            TypeConstraint.Float { Width: var bits } => primitive is { Namespace: "System" } && (primitive.Name, bits) is ("Single", 32) or ("Double", 64),
            TypeConstraint.Integer { Width: var bits and < 64 } => primitive is { Namespace: "System" } && PrimitiveConstraint(new TypeConstraint.ManagedValue(primitive, receiver.Evidence)) is TypeConstraint.Integer { Width: var held } && held == bits,
            _ => false
        };

    /// <summary>基元在不同 image 里落在 mscorlib / System.Private.CoreLib，按命名空间与名字比。</summary>
    private static bool SameType(TypeKey left, TypeKey right) =>
        string.Equals(left.Namespace, right.Namespace, StringComparison.Ordinal)
        && string.Equals(left.Name, right.Name, StringComparison.Ordinal);
}
