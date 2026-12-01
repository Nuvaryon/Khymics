using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// AAPCS64 与 ECMA-335 对非托管值类型（如 <c>decimal</c>、<c>Guid</c>、显式布局联合体、含私有字段的外部值类型）
/// 进行按位重解释时的通用语义还原（基于 <c>System.Runtime.CompilerServices.Unsafe</c>）：
/// <ol>
///   <li>外部值类型的私有字段读（<c>FieldAttributes.Private</c> 且非本声明类型，如 <c>decimal.flags</c>/<c>hi</c>/<c>lo</c>/<c>mid</c>/<c>Low64</c>）：
///       直接写成 <c>Unsafe.As&lt;T, F&gt;(ref v)</c> / <c>Unsafe.Add(ref Unsafe.As&lt;T, F&gt;(ref v), idx)</c>，彻底消除 CS0122；</li>
///   <li>多字非托管值类型（体积 &gt; 8 字节）直接作为 64 位整数参与按位运算 / 移位 / 整数截断（ARM64 约定首寄存器 <c>x0</c> 既代表整颗值又代表前 8 字节）：
///       还原为 <c>Unsafe.As&lt;T, long/ulong&gt;(ref v)</c>，消除 <c>Il2CppIntrinsics.ToPointer(v)</c>、<c>Binary("&gt;&gt;u", v, …)</c> 与语义错误的数值强转；</li>
///   <li>两寄存器 16 字节非托管值类型的原始拼装（<c>insert.register_lane(insert.register_lane(default(T), 0, w0), 1, w1)</c>）：
///       物化为临时局部 <c>T tmp = default; Unsafe.As&lt;T, long&gt;(ref tmp) = w0; Unsafe.Add(ref Unsafe.As&lt;T, long&gt;(ref tmp), 1) = w1;</c>，
///       保证 100% 逐位精确且绝不触发构造函数参数校验异常（如加密 <c>decimal</c> 的 <c>scale &gt; 28</c>）。</li>
/// </ol>
/// </summary>
public static class RawValueReinterpretationFolding
{
    private const int FieldAttributePrivate = 1;

    private static readonly TypeKey UnsafeTypeKey = new("mscorlib.dll", "System.Runtime.CompilerServices", "Unsafe");
    private static readonly TypeKey Int8Key = new("mscorlib.dll", "System", "SByte");
    private static readonly TypeKey UInt8Key = new("mscorlib.dll", "System", "Byte");
    private static readonly TypeKey Int16Key = new("mscorlib.dll", "System", "Int16");
    private static readonly TypeKey UInt16Key = new("mscorlib.dll", "System", "UInt16");
    private static readonly TypeKey Int32Key = new("mscorlib.dll", "System", "Int32");
    private static readonly TypeKey UInt32Key = new("mscorlib.dll", "System", "UInt32");
    private static readonly TypeKey Int64Key = new("mscorlib.dll", "System", "Int64");
    private static readonly TypeKey UInt64Key = new("mscorlib.dll", "System", "UInt64");
    private static readonly TypeKey Float32Key = new("mscorlib.dll", "System", "Single");
    private static readonly TypeKey Float64Key = new("mscorlib.dll", "System", "Double");

    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        method = RetypeSoleFieldWrapperPhis(method, lookup, context);
        var nextLocal = NextLocalId(method);
        var changed = false;
        var blocks = new List<SemanticBlock>(method.Blocks.Count);

        foreach (var block in method.Blocks)
        {
            var outStmts = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;

            foreach (var statement in block.Statements)
            {
                var prefix = new List<SemanticStatement>();

                // 单字段外部值类型（如 DateTime._dateData / TimeSpan._ticks）的同字段赋值 `dst._dateData = src._dateData`
                // 等价于整颗值赋值 `dst = src`：绝不能把左侧改成 `Unsafe.As<DateTime, ulong>(ref dst)`，
                // 否则未先初始化的 dst 被按 ref 传入会变成 CS0165 / `未定义局部值`。
                if (TryCollapseSoleFieldCopy(statement, lookup, context) is { } collapsedCopy)
                {
                    blockChanged = true;
                    outStmts.Add(collapsedCopy);
                    continue;
                }

                // 语义阶段只做寄存器级重解释（多字按位运算 / 16 字节 insert.register_lane 物化）与单字段整颗拷贝折叠；
                // 外部私有字段的 Unsafe.As 重写推迟到结构化末尾（StructuredWholeValueCopyPass 之后），
                // 否则会把 RaycastHit / RaycastHit2D / Guid 等整颗结构体逐字段拷贝打散，导致大量 CS0122 / CS0199。
                var rewritten = SemanticExpressionRewrite.Statement(statement, expr =>
                    RewriteSemanticExpr(expr, lookup, context, prefix, ref nextLocal));

                if (prefix.Count > 0 || !ReferenceEquals(rewritten, statement))
                {
                    blockChanged = true;
                    foreach (var p in prefix)
                    {
                        outStmts.Add(p);
                    }

                    outStmts.Add(rewritten);
                }
                else
                {
                    outStmts.Add(statement);
                }
            }

            if (blockChanged)
            {
                changed = true;
                blocks.Add(block with { Statements = outStmts.ToImmutable() });
            }
            else
            {
                blocks.Add(block);
            }
        }

        return changed ? AccessPathFolding.WithBlocks(method, blocks) : method;
    }

    /// <summary>
    /// 跨分支汇合的单字段值类型局部（如 <c>DateTime</c> 仅含 <c>_dateData</c>：一臂写 <c>x = nullable.GetValueOrDefault()._dateData</c>，
    /// 另一臂写 <c>x = DateTime.MaxValue</c>，返回处 <c>return abi.return_cast(x)</c>）：若全部使用点都期望该值类型 <c>S</c>、
    /// 且全部定义右值要么已是 <c>val S</c> 要么可剥开唯一字段还原为 <c>val S</c>，则把该局部整体提升回 <c>val S</c>。
    /// </summary>
    private static SemanticMethod RetypeSoleFieldWrapperPhis(SemanticMethod method, IInstanceFieldLookup lookup, TypeKey context)
    {
        var defs = new Dictionary<int, List<SemanticExpression>>();
        var consumerTypes = new Dictionary<int, TypeConstraint.ManagedValue?>();
        var disqualified = new HashSet<int>();

        foreach (var statement in method.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                (defs.TryGetValue(target.Id, out var list) ? list : defs[target.Id] = []).Add(value);
                RecordReads(value, target.Type as TypeConstraint.ManagedValue);
                continue;
            }

            if (statement is SemanticStatement.Assign { Target: var nonLocalTarget, Value: var assignVal })
            {
                RecordReads(nonLocalTarget, null);
                RecordReads(assignVal, nonLocalTarget.Type as TypeConstraint.ManagedValue);
                continue;
            }

            if (statement is SemanticStatement.Return { Value: { } retVal })
            {
                var unwrappedRet = retVal is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] } ? inner : retVal;
                RecordReads(unwrappedRet, method.ReturnType as TypeConstraint.ManagedValue);
                continue;
            }

            foreach (var root in SemanticExpressionWalk.Roots(statement))
            {
                RecordReads(root, null);
            }
        }

        var lifted = new Dictionary<int, TypeConstraint.ManagedValue>();
        foreach (var (id, rhsList) in defs)
        {
            if (disqualified.Contains(id)
                || rhsList.Count < 1
                || !consumerTypes.TryGetValue(id, out var expected) || expected is null)
            {
                continue;
            }

            var owner = expected.Type;
            if (lookup.IsValueType(owner, context) != true
                || lookup.ValueTypeInstanceFields(owner, context) is not { IsDefaultOrEmpty: false, Length: 1 })
            {
                continue;
            }

            var anyUnwrapped = false;
            var allValid = true;
            foreach (var rhs in rhsList)
            {
                if (TryValueOwner(rhs.Type) is { } rhsOwner && TypeKey.SameDefinition(rhsOwner, owner))
                {
                    continue;
                }

                if (TryUnwrapSoleFieldForType(rhs, expected, lookup, context) is not null)
                {
                    anyUnwrapped = true;
                    continue;
                }

                allValid = false;
                break;
            }

            if (allValid && anyUnwrapped)
            {
                lifted[id] = expected;
            }
        }

        if (lifted.Count == 0)
        {
            return method;
        }

        var blocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            var statements = block.Statements.ToBuilder();
            var blockChanged = false;
            for (var i = 0; i < statements.Count; i++)
            {
                var stmt = statements[i];
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign
                    && lifted.TryGetValue(target.Id, out var expected))
                {
                    var nextVal = TryUnwrapSoleFieldForType(value, expected, lookup, context) ?? value;
                    stmt = assign with { Target = target with { Type = expected }, Value = nextVal };
                    blockChanged = true;
                }
                else if (stmt is SemanticStatement.Return { Value: SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Local retLoc] } } ret
                    && lifted.TryGetValue(retLoc.Id, out var retExpected))
                {
                    stmt = ret with { Value = retLoc with { Type = retExpected } };
                    blockChanged = true;
                }

                var mapped = SemanticExpressionMap.Map(stmt, node =>
                    node is SemanticExpression.Local loc && lifted.TryGetValue(loc.Id, out var m)
                        ? loc with { Type = m }
                        : node);
                if (!ReferenceEquals(mapped, statements[i]))
                {
                    statements[i] = mapped;
                    blockChanged = true;
                }
            }

            blocks.Add(blockChanged ? block with { Statements = statements.ToImmutable() } : block);
        }

        return AccessPathFolding.WithBlocks(method, blocks);

        void RecordReads(SemanticExpression expr, TypeConstraint.ManagedValue? expectedType)
        {
            switch (expr)
            {
                case SemanticExpression.Local loc:
                    if (expectedType is null)
                    {
                        disqualified.Add(loc.Id);
                    }
                    else if (!consumerTypes.TryGetValue(loc.Id, out var prev))
                    {
                        consumerTypes[loc.Id] = expectedType;
                    }
                    else if (prev is null || !TypeKey.SameDefinition(prev.Type, expectedType.Type))
                    {
                        consumerTypes[loc.Id] = null;
                        disqualified.Add(loc.Id);
                    }

                    return;
                case SemanticExpression.Call { Receiver: var recv, Arguments: var args, ParameterTypes: var ptypes }:
                    if (recv is not null) RecordReads(recv, null);
                    for (var i = 0; i < args.Length; i++)
                    {
                        var pManaged = !ptypes.IsDefaultOrEmpty && i < ptypes.Length ? ptypes[i] as TypeConstraint.ManagedValue : null;
                        RecordReads(args[i], pManaged);
                    }

                    return;
                case SemanticExpression.NewObject { Arguments: var args, ParameterTypes: var ptypes }:
                    for (var i = 0; i < args.Length; i++)
                    {
                        var pManaged = !ptypes.IsDefaultOrEmpty && i < ptypes.Length ? ptypes[i] as TypeConstraint.ManagedValue : null;
                        RecordReads(args[i], pManaged);
                    }

                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expr))
                    {
                        RecordReads(child, null);
                    }

                    return;
            }
        }
    }

    private static SemanticExpression RewriteSemanticExpr(
        SemanticExpression expr,
        IInstanceFieldLookup lookup,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal)
    {
        if (TryCollapseSoleFieldNewObject(expr, lookup, context) is { } collapsedNew)
        {
            return collapsedNew;
        }

        // 单字段值类型（如 TimeSpan 仅含 _ticks）上的截断/转换包裹同类型值本身（`truncate(ts):val TimeSpan`）
        // 或唯一字段/内联 getter（`truncate(ts.Ticks):val TimeSpan`）：
        // 直接还原成源值本身 `ts`，避免发射层落成 `Il2CppIntrinsics.Unary<TimeSpan>("truncate", …)`。
        if (expr is SemanticExpression.Unary
            {
                Operator: "truncate" or "cast" or "zero_extend" or "sign_extend",
                Type: TypeConstraint.ManagedValue { Type: var targetValueType },
                Operand: var soleOperand
            } soleUnary)
        {
            if (soleOperand.Type is TypeConstraint.ManagedValue { Type: var operandValueType }
                && TypeKey.SameDefinition(operandValueType, targetValueType))
            {
                return soleOperand;
            }

            if (TryUnwrapSoleFieldForType(soleOperand, soleUnary.Type, lookup, context) is { } unwrappedSole)
            {
                return unwrappedSole;
            }
        }

        if (TryRewriteRawWordOperand(expr, lookup, context, prefix, ref nextLocal) is { } rawWord)
        {
            return rawWord;
        }

        return expr;
    }

    internal static SemanticExpression? TryRewriteStructuredExpr(
        SemanticExpression expr,
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility? accessibility,
        IInlinedAccessorPolicy? policy,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        IReadOnlySet<int>? readonlyLocals = null) =>
        TryCollapseSoleFieldNewObject(expr, lookup, context)
        ?? TryRewriteRaw16ByteConstruction(expr, lookup, context, prefix, ref nextLocal, readonlyLocals)
        ?? TryRewritePrivateField(expr, lookup, accessibility, policy, context, prefix, ref nextLocal, readonlyLocals)
        ?? TryRewriteInaccessibleGetter(expr, lookup, policy, context, prefix, ref nextLocal, readonlyLocals);

    internal static SemanticExpression? TryRewriteStructuredTarget(
        SemanticExpression target,
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility? accessibility,
        IInlinedAccessorPolicy? policy,
        TypeKey context,
        IReadOnlySet<int> initializedLocals,
        IReadOnlySet<int>? readonlyLocals = null)
    {
        if (target is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var fieldKey } field
            || fieldKey.Name == "value__"
            || receiver.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || IsSameOrEnclosingType(context, owner))
        {
            return null;
        }

        var inaccessible = policy is not null
            ? !policy.CanAccessFieldDirectly(fieldKey, context, receiver.Type)
            : accessibility is not null && accessibility.FieldAccessMask(owner, fieldKey.Name) == FieldAttributePrivate;
        if (!inaccessible)
        {
            return null;
        }

        // 写目标必须直接在真实可写左值上取 ref（绝不能拷进临时局部再写，否则写入会丢失；也不对未初始化局部取 ref 避免 CS0165）。
        var writableLValue = receiver switch
        {
            SemanticExpression.Local loc => initializedLocals.Contains(loc.Id) && (readonlyLocals is null || !readonlyLocals.Contains(loc.Id)),
            SemanticExpression.Parameter { Index: >= 0 } => true,
            SemanticExpression.ArrayElement => true,
            _ => false
        };
        if (!writableLValue)
        {
            return null;
        }

        var dummyPrefix = new List<SemanticStatement>();
        var dummyLocal = int.MaxValue - 1;
        var rewritten = TryRewriteUnmanagedFieldAccess(owner, receiver, fieldKey, field.Type, field.Evidence, lookup, context, dummyPrefix, ref dummyLocal, readonlyLocals);
        return dummyPrefix.Count == 0 ? rewritten : null;
    }

    internal static SemanticExpression? TryRewriteInaccessibleExternalField(
        SemanticExpression expr,
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility? accessibility,
        IInlinedAccessorPolicy? policy,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        IReadOnlySet<int>? readonlyLocals = null) =>
        TryRewriteStructuredExpr(expr, lookup, accessibility, policy, context, prefix, ref nextLocal, readonlyLocals);

    /// <summary>
    /// 单字段值类型（如 <c>DateTime</c> 仅有 <c>_dateData</c>）的唯一字段传到期望该值类型的位置
    /// （调用实参、构造实参、赋值右值、返回值、对象初始化器 <c>new T { soleField = src.soleField }</c>）时，等价于 <c>src</c> 本身；
    /// 必须在私有字段改写为 <c>Unsafe.As</c> 之前折叠，避免发射层补出 <c>new DateTime { _dateData = Unsafe.As&lt;...&gt;(ref dt) }</c>（CS0122）。
    /// </summary>
    internal static SemanticExpression? TryCollapseSoleFieldExpression(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (TryCollapseSoleFieldNewObject(expression, lookup, context) is { } collapsedNew)
        {
            return collapsedNew;
        }

        if (expression is SemanticExpression.Call { Arguments.IsDefaultOrEmpty: false, ParameterTypes.IsDefaultOrEmpty: false } call)
        {
            ImmutableArray<SemanticExpression>.Builder? builder = null;
            for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
            {
                if (TryUnwrapSoleFieldForType(call.Arguments[i], call.ParameterTypes[i], lookup, context) is { } unwrapped)
                {
                    builder ??= call.Arguments.ToBuilder();
                    builder[i] = unwrapped;
                }
            }

            if (builder is not null)
            {
                return call with { Arguments = builder.ToImmutable() };
            }
        }

        if (expression is SemanticExpression.NewObject { Arguments.IsDefaultOrEmpty: false, ParameterTypes.IsDefaultOrEmpty: false } created)
        {
            ImmutableArray<SemanticExpression>.Builder? builder = null;
            for (var i = 0; i < created.Arguments.Length && i < created.ParameterTypes.Length; i++)
            {
                if (TryUnwrapSoleFieldForType(created.Arguments[i], created.ParameterTypes[i], lookup, context) is { } unwrapped)
                {
                    builder ??= created.Arguments.ToBuilder();
                    builder[i] = unwrapped;
                }
            }

            if (builder is not null)
            {
                return created with { Arguments = builder.ToImmutable() };
            }
        }

        return null;
    }

    internal static SemanticExpression? TryUnwrapSoleFieldForType(
        SemanticExpression value,
        TypeConstraint expectedType,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (TryValueOwner(expectedType) is not { } owner
            || lookup.IsValueType(owner, context) != true
            || lookup.ValueTypeInstanceFields(owner, context) is not { IsDefaultOrEmpty: false, Length: 1 } fields)
        {
            return null;
        }

        var rhs = value;
        while (rhs is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner })
        {
            rhs = inner;
        }

        if (rhs is SemanticExpression.Field { IsStatic: false, Receiver: { } src, Key: var srcField }
            && srcField.Name == fields[0].Key.Name
            && TryValueOwner(src.Type) is { } srcOwner
            && TypeKey.SameDefinition(srcOwner, owner))
        {
            return src;
        }

        if (rhs is SemanticExpression.Call
            {
                InlinedAccessor: InlinedAccessorKind.Getter,
                InlinedField: { } inlinedField,
                Receiver: { } callSrc
            }
            && inlinedField.Name == fields[0].Key.Name
            && TryValueOwner(callSrc.Type) is { } callSrcOwner
            && TypeKey.SameDefinition(callSrcOwner, owner))
        {
            return callSrc;
        }

        // 条件选择（`cond ? dt._dateData : DateTime.MaxValue`）：若至少一臂剥出同型单字段包装值且两臂均落地为该值类型，整颗选择提升回目标值类型。
        if (rhs is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var cond, var whenTrue, var whenFalse] } select)
        {
            var trueUnwrapped = TryUnwrapSoleFieldForType(whenTrue, expectedType, lookup, context);
            var falseUnwrapped = TryUnwrapSoleFieldForType(whenFalse, expectedType, lookup, context);
            if (trueUnwrapped is not null || falseUnwrapped is not null)
            {
                var trueArm = trueUnwrapped ?? PeelCastCopy(whenTrue);
                var falseArm = falseUnwrapped ?? PeelCastCopy(whenFalse);
                if (TryValueOwner(trueArm.Type) is { } trueOwner && TypeKey.SameDefinition(trueOwner, owner)
                    && TryValueOwner(falseArm.Type) is { } falseOwner && TypeKey.SameDefinition(falseOwner, owner))
                {
                    return select with { Arguments = [cond, trueArm, falseArm], Type = expectedType };
                }
            }
        }

        return null;

        static SemanticExpression PeelCastCopy(SemanticExpression expr)
        {
            while (expr is SemanticExpression.Unary { Operator: "cast" or "copy" or "to_pointer", Operand: var inner })
            {
                expr = inner;
            }

            return expr;
        }
    }

    internal static SemanticExpression? TryCollapseSoleFieldNewObject(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (expression is not SemanticExpression.NewObject
            {
                ObjectType: var owner,
                Arguments: { IsDefaultOrEmpty: false, Length: 1 } args
            } created
            || lookup.IsValueType(owner, context) != true
            || lookup.ValueTypeInstanceFields(owner, context) is not { IsDefaultOrEmpty: false, Length: 1 } fields)
        {
            return null;
        }

        var rhs = args[0];
        while (rhs is SemanticExpression.Unary { Operator: "cast" or "copy" or "to_pointer" or "int_convert" or "uint_convert", Operand: var inner })
        {
            rhs = inner;
        }

        if (!created.Members.IsDefaultOrEmpty)
        {
            if (created.Members.Length != 1 || fields[0].Key.Name != created.Members[0].Name)
            {
                return null;
            }

            if (rhs is SemanticExpression.Field { IsStatic: false, Receiver: { } src, Key: var srcField }
                && srcField.Name == created.Members[0].Name
                && TryValueOwner(src.Type) is { } srcOwner
                && TypeKey.SameDefinition(srcOwner, owner))
            {
                return src;
            }

            return null;
        }

        // 单字段值类型的 1 参非拷贝构造（例如 `TimeSpan(long)`）收到的实参剥去原始位重解释后本身就是同型值类型
        // （例如 `new TimeSpan(cond ? ts2 : ts1)`）：这就是原值本身，不需要再构造。
        if (TryValueOwner(rhs.Type) is { } rhsOwner
            && TypeKey.SameDefinition(rhsOwner, owner)
            && (created.ParameterTypes.IsDefaultOrEmpty
                || TryValueOwner(created.ParameterTypes[0]) is not { } paramOwner
                || !TypeKey.SameDefinition(paramOwner, owner)))
        {
            return rhs;
        }

        return null;
    }

    internal static SemanticStatement? TryCollapseSoleFieldCopy(
        SemanticStatement statement,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Field { IsStatic: false, Receiver: { } dst, Key: var dstField },
                Value: var rawRhs
            } assign
            || TryValueOwner(dst.Type) is not { } owner
            || lookup.ValueTypeInstanceFields(owner, context) is not { Length: 1 } fields
            || fields[0].Key.Name != dstField.Name)
        {
            return null;
        }

        var rhs = rawRhs;
        while (rhs is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner }
            && TryValueOwner(inner.Type) is { } innerOwner
            && TypeKey.SameDefinition(innerOwner, owner))
        {
            rhs = inner;
        }

        if (rhs is SemanticExpression.Field { IsStatic: false, Receiver: { } src, Key: var srcField }
            && srcField.Name == dstField.Name
            && TryValueOwner(src.Type) is { } srcOwner
            && TypeKey.SameDefinition(srcOwner, owner))
        {
            return assign with { Target = dst, Value = src };
        }

        // 单字段非基元值类型（如 readonly struct UniTask.Awaiter { readonly UniTask task; }）：
        // 在宿主自身之外对其唯一字段赋值 `dst.f = v`，若存在经元数据与函数体证明的平凡单参构造 `S(f)`，
        // 则语义上等价于整颗构造 `dst = new S(v)`（消除 readonly/私有字段写触发的 CS0191 / CS0122）。
        if (dst is not SemanticExpression.Parameter { Index: < 0 }
            && dstField.Name != "value__"
            && !FactDbSemanticAdapters.IsPrimitiveValueType(owner)
            && !TypeKey.SameDefinition(context, owner)
            && (lookup as ITrivialConstructorLookup)?.TrivialConstructorFields(owner, 1) is [var ctorField]
            && ctorField.Name == dstField.Name)
        {
            var created = new SemanticExpression.NewObject(
                owner,
                [rawRhs],
                new TypeConstraint.ManagedValue(owner, assign.Evidence),
                assign.Evidence,
                [fields[0].Type]);
            return assign with { Target = dst, Value = created };
        }

        return null;
    }

    private static TypeKey? TryValueOwner(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedValue { Type: var owner } => owner,
        TypeConstraint.ManagedByRef { Type: { } owner } => owner,
        _ => null
    };

    private static SemanticExpression? TryRewritePrivateField(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility? accessibility,
        IInlinedAccessorPolicy? policy,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        IReadOnlySet<int>? readonlyLocals = null)
    {
        if (expression is not SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: var fieldKey } field
            || fieldKey.Name == "value__"
            || receiver.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || IsSameOrEnclosingType(context, owner))
        {
            return null;
        }

        var inaccessible = policy is not null
            ? !policy.CanAccessFieldDirectly(fieldKey, context, receiver.Type)
            : accessibility is not null && accessibility.FieldAccessMask(owner, fieldKey.Name) == FieldAttributePrivate;
        if (!inaccessible)
        {
            return null;
        }

        return TryRewriteUnmanagedFieldAccess(owner, receiver, fieldKey, field.Type, field.Evidence, lookup, context, prefix, ref nextLocal, readonlyLocals);
    }

    private static SemanticExpression? TryRewriteInaccessibleGetter(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        IInlinedAccessorPolicy? policy,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        IReadOnlySet<int>? readonlyLocals = null)
    {
        if (policy is null
            || expression is not SemanticExpression.Call
            {
                InlinedAccessor: InlinedAccessorKind.Getter,
                InlinedField: { } backingField,
                Method: { } getter,
                Receiver: { } receiver
            } call
            || receiver.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || IsSameOrEnclosingType(context, owner)
            || policy.CanCallDirectly(getter, context, receiver.Type))
        {
            return null;
        }

        return TryRewriteUnmanagedFieldAccess(owner, receiver, backingField, call.Type, call.Evidence, lookup, context, prefix, ref nextLocal, readonlyLocals);
    }

    private static SemanticExpression? TryRewriteUnmanagedFieldAccess(
        TypeKey owner,
        SemanticExpression receiver,
        FieldKey fieldKey,
        TypeConstraint fieldType,
        EvidenceSet evidence,
        IInstanceFieldLookup lookup,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        IReadOnlySet<int>? readonlyLocals = null)
    {
        if (!IsUnmanagedValueType(owner, lookup, context, out _)
            || lookup.ValueTypeInstanceFields(owner, context) is not { IsDefaultOrEmpty: false })
        {
            return null;
        }

        var offset = lookup.InstanceFieldOffset(fieldKey);
        if (offset is null)
        {
            var layout = lookup.CompleteUnboxedInstanceFields(owner, context);
            if (layout is not null)
            {
                foreach (var (at, binding) in layout)
                {
                    if (binding.Key.Name == fieldKey.Name)
                    {
                        offset = at;
                        break;
                    }
                }
            }
        }

        if (offset is null || offset.Value < 0)
        {
            return null;
        }

        TypeKey elemKey;
        int elemWidth;
        if (PrimitiveInfo(fieldType) is var (primKey, primWidth, _))
        {
            elemKey = primKey;
            elemWidth = primWidth;
        }
        else if (fieldType is TypeConstraint.ManagedValue { Type: var nestedValue }
            && IsUnmanagedValueType(nestedValue, lookup, context, out var nestedWidth)
            && nestedWidth > 0)
        {
            elemKey = nestedValue;
            elemWidth = nestedWidth;
        }
        else
        {
            return null;
        }

        var lvalue = EnsureLValue(receiver, prefix, ref nextLocal, readonlyLocals);
        if (offset.Value % elemWidth == 0)
        {
            return MakeUnsafeElementRef(owner, lvalue, elemKey, (int)(offset.Value / elemWidth), evidence);
        }

        var byteAt = MakeUnsafeElementRef(owner, lvalue, UInt8Key, (int)offset.Value, evidence);
        return MakeUnsafeElementRef(UInt8Key, byteAt, elemKey, 0, evidence);
    }

    private static SemanticExpression? TryRewriteRawWordOperand(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        IReadOnlySet<int>? readonlyLocals = null)
    {
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "^" or "&" or "|" or ">>" or ">>u" or "<<", Left: var left, Right: var right } binary:
            {
                var preferUnsigned = binary.Operator == ">>u";
                var newLeft = TryReinterpretMultiWordAsWord(left, preferUnsigned, lookup, context, prefix, ref nextLocal, readonlyLocals);
                var newRight = TryReinterpretMultiWordAsWord(right, preferUnsigned, lookup, context, prefix, ref nextLocal, readonlyLocals);
                if (newLeft is null && newRight is null)
                {
                    return null;
                }

                return binary with
                {
                    Left = newLeft ?? left,
                    Right = newRight ?? right,
                    Type = binary.Type is TypeConstraint.ManagedValue
                        ? new TypeConstraint.Integer(64, preferUnsigned ? Signedness.Unsigned : Signedness.Signed, binary.Evidence)
                        : binary.Type
                };
            }

            case SemanticExpression.Unary { Operator: "truncate" or "cast", Operand: var operand } unary
                when unary.Type is TypeConstraint.Integer { Width: 8 or 16 or 32 or 64 } targetInt
                && operand.Type is TypeConstraint.ManagedValue { Type: var owner }
                && IsMultiWordNoIntConversionStruct(owner, lookup, context):
            {
                // ARM64 低寄存器字截取（例如 (byte)encrypted 实际取的是低 64 位的低 8 位，不是 decimal.op_Explicit(decimal) -> byte）。
                var preferUnsigned = targetInt.Signedness == Signedness.Unsigned;
                var word = TryReinterpretMultiWordAsWord(operand, preferUnsigned, lookup, context, prefix, ref nextLocal, readonlyLocals);
                return word is null ? null : unary with { Operand = word };
            }

            case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Type: TypeConstraint.Integer { Width: 64 } selectInt,
                    Arguments: [var cond, var whenTrue, var whenFalse]
                } select:
            {
                var preferUnsigned = selectInt.Signedness == Signedness.Unsigned;
                var newTrue = TryReinterpretMultiWordAsWord(whenTrue, preferUnsigned, lookup, context, prefix, ref nextLocal, readonlyLocals);
                var newFalse = TryReinterpretMultiWordAsWord(whenFalse, preferUnsigned, lookup, context, prefix, ref nextLocal, readonlyLocals);
                if (newTrue is null && newFalse is null)
                {
                    return null;
                }

                return select with { Arguments = [cond, newTrue ?? whenTrue, newFalse ?? whenFalse] };
            }

            default:
                return null;
        }
    }

    private static SemanticExpression? TryReinterpretMultiWordAsWord(
        SemanticExpression operand,
        bool unsigned,
        IInstanceFieldLookup lookup,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        IReadOnlySet<int>? readonlyLocals = null)
    {
        if (operand.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || !IsMultiWordNoIntConversionStruct(owner, lookup, context))
        {
            return null;
        }

        var lvalue = EnsureLValue(operand, prefix, ref nextLocal, readonlyLocals);
        var elemKey = unsigned ? UInt64Key : Int64Key;
        return MakeUnsafeElementRef(owner, lvalue, elemKey, 0, operand.Evidence);
    }

    private static SemanticExpression? TryRewriteRaw16ByteConstruction(
        SemanticExpression expression,
        IInstanceFieldLookup lookup,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        IReadOnlySet<int>? readonlyLocals = null)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.register_lane",
                Arguments: [var outerBase, var outerIndex, var outerValue]
            } outer
            || !SemanticConstants.TryInt64(outerIndex, out var laneB)
            || laneB is not (0 or 1)
            || outerBase is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "insert.register_lane",
                Arguments: [var innerBase, var innerIndex, var innerValue]
            }
            || !SemanticConstants.TryInt64(innerIndex, out var laneA)
            || laneA is not (0 or 1)
            || laneA == laneB
            || !IsDefaultOrZero(innerBase)
            || outer.Type is not TypeConstraint.ManagedValue { Type: var owner }
            || !IsUnmanagedValueType(owner, lookup, context, out var size)
            || size != 16)
        {
            return null;
        }

        var word0 = laneA == 0 ? innerValue : outerValue;
        var word1 = laneA == 1 ? innerValue : outerValue;
        var evidence = outer.Evidence;
        var tmp = new SemanticExpression.Local(nextLocal++, null, outer.Type, evidence);
        var i64 = new TypeConstraint.Integer(64, Signedness.Signed, evidence);

        prefix.Add(new SemanticStatement.Assign(
            tmp,
            new SemanticExpression.RuntimeIntrinsic("Default", [], outer.Type, evidence),
            evidence));
        prefix.Add(new SemanticStatement.Assign(
            MakeUnsafeElementRef(owner, tmp, Int64Key, 0, evidence),
            EnsureInt64(word0, i64, lookup, context, prefix, ref nextLocal, evidence, readonlyLocals),
            evidence));
        prefix.Add(new SemanticStatement.Assign(
            MakeUnsafeElementRef(owner, tmp, Int64Key, 1, evidence),
            EnsureInt64(word1, i64, lookup, context, prefix, ref nextLocal, evidence, readonlyLocals),
            evidence));
        return tmp;
    }

    private static SemanticExpression EnsureInt64(
        SemanticExpression value,
        TypeConstraint.Integer i64,
        IInstanceFieldLookup lookup,
        TypeKey context,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        EvidenceSet evidence,
        IReadOnlySet<int>? readonlyLocals = null)
    {
        if (value.Type is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed })
        {
            return value;
        }

        // 多字非托管值类型（如 decimal / Guid）直接作为低 64 位字传入 lane 0：
        // 语义是低 64 位的按位拷贝（Unsafe.As<T, long>），绝不是数值转换 `(long)decimal`。
        if (value.Type is TypeConstraint.ManagedValue { Type: var srcOwner }
            && IsUnmanagedValueType(srcOwner, lookup, context, out var srcSize)
            && srcSize >= 8)
        {
            var lvalue = EnsureLValue(value, prefix, ref nextLocal, readonlyLocals);
            return MakeUnsafeElementRef(srcOwner, lvalue, Int64Key, 0, evidence);
        }

        return new SemanticExpression.Unary("cast", value, i64, evidence);
    }

    private static SemanticExpression MakeUnsafeElementRef(
        TypeKey fromStruct,
        SemanticExpression lvalue,
        TypeKey toPrimitive,
        int elementIndex,
        EvidenceSet evidence)
    {
        var asCall = new SemanticExpression.Call(
            new MethodKey(UnsafeTypeKey, "As", GenericArity: 2, GenericArguments: [fromStruct, toPrimitive]),
            "Unsafe.As",
            null,
            [lvalue],
            CallDispatch.Direct,
            new TypeConstraint.ManagedByRef(toPrimitive, evidence),
            evidence,
            [new TypeConstraint.ManagedByRef(fromStruct, evidence)])
        {
            GenericArgumentsProven = true
        };

        if (elementIndex == 0)
        {
            return asCall;
        }

        var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        return new SemanticExpression.Call(
            new MethodKey(UnsafeTypeKey, "Add", GenericArity: 1, GenericArguments: [toPrimitive]),
            "Unsafe.Add",
            null,
            [asCall, new SemanticExpression.Constant(elementIndex, i32, evidence)],
            CallDispatch.Direct,
            new TypeConstraint.ManagedByRef(toPrimitive, evidence),
            evidence,
            [new TypeConstraint.ManagedByRef(toPrimitive, evidence), i32])
        {
            GenericArgumentsProven = true
        };
    }

    private static SemanticExpression EnsureLValue(
        SemanticExpression expression,
        List<SemanticStatement> prefix,
        ref int nextLocal,
        IReadOnlySet<int>? readonlyLocals = null)
    {
        // 字段（尤其是 static readonly 如 Guid.Empty / Decimal.Zero，以及实例 readonly 字段）与 foreach 迭代变量
        // 不能直接作为 ref 实参（CS0199 / CS0191 / CS1657）；只读重解释只直接引用可写局部 / 形参 / 数组元素，其余一律先抄进临时局部。
        if (expression is SemanticExpression.Parameter or SemanticExpression.ArrayElement
            || expression is SemanticExpression.Local loc && (readonlyLocals is null || !readonlyLocals.Contains(loc.Id)))
        {
            return expression;
        }

        var tmp = new SemanticExpression.Local(nextLocal++, null, expression.Type, expression.Evidence);
        prefix.Add(new SemanticStatement.Assign(tmp, expression, expression.Evidence));
        return tmp;
    }

    private static bool IsMultiWordNoIntConversionStruct(TypeKey owner, IInstanceFieldLookup lookup, TypeKey context) =>
        IsUnmanagedValueType(owner, lookup, context, out var size) && size > 8;

    private static bool IsUnmanagedValueType(TypeKey owner, IInstanceFieldLookup lookup, TypeKey context, out int size) =>
        IsUnmanagedValueTypeCore(owner, lookup, context, out size, depth: 0);

    private static bool IsUnmanagedValueTypeCore(TypeKey owner, IInstanceFieldLookup lookup, TypeKey context, out int size, int depth)
    {
        size = 0;
        // 按 ECMA-334 §8.8（unmanaged 约束）：
        // 1) ref struct（Span/ReadOnlySpan/ByReference/ManagedSpanWrapper/BlittableArrayWrapper）不能作 Unsafe.As<T, ...> 类型实参（CS0306）；
        // 2) Nullable<T> 的 hasValue/value 由发射层专门还原为 .HasValue/.GetValueOrDefault()；
        // 3) 开放泛型定义、裸类型形参 T、完全共享占位符都无法证明非托管性。
        if (depth > 8
            || SemanticLoweringSession.IsSpanLike(owner)
            || owner is { Namespace: "System", Name: "Nullable`1" or "ByReference`1" }
            || owner is { Namespace: "UnityEngine.Bindings", Name: "ManagedSpanWrapper" or "BlittableArrayWrapper" }
            || (owner.Name.Contains('`', StringComparison.Ordinal) && owner.Arguments.IsDefaultOrEmpty)
            || FactDbSemanticAdapters.IsBareTypeParameter(owner)
            || FullySharedGenericAbi.ContainsMarker(owner.Name)
            || lookup.IsValueType(owner, context) != true
            || lookup.UnboxedInstanceSize(owner, context) is not int unboxed
            || unboxed <= 0)
        {
            return false;
        }

        if (lookup.ValueTypeInstanceFields(owner, context) is not { IsDefaultOrEmpty: false } fields)
        {
            return false;
        }

        foreach (var field in fields)
        {
            switch (field.Type)
            {
                case TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.NativePointer:
                    continue;
                case TypeConstraint.ManagedValue { Type: var nested }:
                    if (!IsUnmanagedValueTypeCore(nested, lookup, context, out _, depth + 1))
                    {
                        return false;
                    }

                    continue;
                default:
                    // ManagedReference / ManagedByRef / Unknown / Conflict 等一律不是非托管字段。
                    return false;
            }
        }

        size = unboxed;
        return true;
    }

    private static bool IsSameOrEnclosingType(TypeKey context, TypeKey owner) =>
        TypeKey.SameDefinition(context, owner)
        || (context.Namespace == owner.Namespace
            && context.Name.StartsWith(owner.Name + "/", StringComparison.Ordinal));

    private static bool IsDefaultOrZero(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 }
        || (expression is SemanticExpression.Constant c && (c.Value is null || (SemanticConstants.TryInt64(c, out var v) && v == 0)));

    private static (TypeKey Key, int Width, TypeConstraint Type)? PrimitiveInfo(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed } => (Int8Key, 1, type),
        TypeConstraint.Integer { Width: 8 } => (UInt8Key, 1, type),
        TypeConstraint.Integer { Width: 16, Signedness: Signedness.Signed } => (Int16Key, 2, type),
        TypeConstraint.Integer { Width: 16 } => (UInt16Key, 2, type),
        TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed } => (Int32Key, 4, type),
        TypeConstraint.Integer { Width: 32 } => (UInt32Key, 4, type),
        TypeConstraint.Integer { Width: 64, Signedness: Signedness.Signed } => (Int64Key, 8, type),
        TypeConstraint.Integer { Width: 64 } => (UInt64Key, 8, type),
        TypeConstraint.Float { Width: 32 } => (Float32Key, 4, type),
        TypeConstraint.Float { Width: 64 } => (Float64Key, 8, type),
        _ => null
    };

    private static int NextLocalId(SemanticMethod method)
    {
        var next = 1;
        foreach (var local in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Local>())
        {
            if (local.Id < SemanticLocalRenumbering.NestedBase)
            {
                next = Math.Max(next, local.Id + 1);
            }
        }

        return next;
    }
}
