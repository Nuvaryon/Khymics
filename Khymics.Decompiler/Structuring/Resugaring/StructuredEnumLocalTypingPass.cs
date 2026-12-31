using Khymics.Decompiler.Emit;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 值是枚举、局部却按寄存器定成整数的写回枚举。AdsRewardsManager.GetAdsItemState 反编译成
/// <c>int num; if (…) num = 2; else num = (GetAdsValue(id) &lt;= total) ? 1 : 0; return (TaskState)num;</c>，源码按 TaskState 写。
///
/// 整数局部每次出现都在下面这些位置上、流进的枚举位置都是同一个枚举 E（有 metadata 枚举表时以它为准）时定成 E：
/// <list type="bullet">
/// <item>定义（整颗赋值的目标）：值是整数常数、布尔值（发射成 <c>c ? E.a : E.b</c>）、零值 / 占位、本身就是 E 的值、同组的另一个局部；</item>
/// <item>流进 E 的位置：E 返回（含 <c>abi.return_cast</c>）、E 类型目标的整颗赋值、E 形参、到 E 的转换；</item>
/// <item>与整数常数的 <c>==</c> / <c>!=</c>（常数一并定成 E）；整颗赋给同组的另一个局部。</item>
/// </list>
/// 别的出现（运算、下标、整数形参、switch、lambda 里……）都不认。最大不动点：先全收，不满足的逐组剔除；互相赋值的局部一组定，
/// 一组里流进的枚举必须只有一个且至少有一处。定成 E 之后每次读到的位型与原来相同，只是写法换成了枚举。
/// </summary>
public sealed class StructuredEnumLocalTypingPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        body = FoldBoxedEnumNewObjects(body, context);
        body = BindConstructorSignaturesAndUnboundEnumArguments(body, context);
        body = FoldStaleRegisterArguments(body, context);
        var returned = EnumOf(context.Semantic.ReturnType, context.Enums);
        var counts = StructuredExpressionWalk.CountLocals(body);
        var localTypes = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .ToDictionary(group => group.Key, group => group.Select(local => local.Type).Distinct().ToList());
        var candidates = localTypes
            .Where(group => group.Key < SemanticLocalRenumbering.NestedBase
                && group.Value.All(type => type is TypeConstraint.Integer { Width: > 1, IsCharacter: false }))
            .Select(group => group.Key)
            .ToHashSet();
        Dictionary<int, TypeConstraint.Enum> typed = [];
        while (candidates.Count > 0)
        {
            var checker = new Checker(candidates, returned, context.Enums);
            checker.Block(body);
            typed = [];
            var rejected = new HashSet<int>();
            foreach (var group in checker.Groups())
            {
                var sinks = group.SelectMany(id => checker.Sinks.GetValueOrDefault(id) ?? []).ToList();
                if (sinks.Count == 0
                    || sinks.Select(sink => sink.Type).Distinct().Count() != 1
                    || group.Any(id => checker.Rejected.Contains(id)
                        || !checker.Defined.Contains(id)
                        || checker.Accounted.GetValueOrDefault(id) != counts.GetValueOrDefault(id)
                        || localTypes[id].Any(localType => !Checker.ParityMatches(localType, sinks[0].Underlying))
                        || checker.Constants.GetValueOrDefault(id)?.Any(constant => !FitsUnderlying(constant, sinks[0].Underlying)) == true))
                {
                    rejected.UnionWith(group);
                    continue;
                }

                foreach (var id in group)
                {
                    typed[id] = sinks[0];
                }
            }

            if (rejected.Count == 0)
            {
                break;
            }

            candidates.ExceptWith(rejected);
            typed = [];
        }

        return typed.Count == 0 ? body : Apply(body, typed);
    }

    private static StructuredStatement.Block FoldBoxedEnumNewObjects(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        var enums = context.Enums;
        var lookup = context.FieldLookup;
        if (enums is null && lookup is null)
        {
            return body;
        }

        var singleDefs = new Dictionary<int, SemanticExpression?>();
        foreach (var stmt in StructuredStatements(body))
        {
            if (stmt is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var rhs
                    }
                })
            {
                if (rhs is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsEmpty: true })
                {
                    continue;
                }

                singleDefs[target.Id] = singleDefs.ContainsKey(target.Id) ? null : rhs;
            }
        }

        var host = context.Semantic.Method.DeclaringType;
        var changed = false;
        var mapped = (StructuredStatement.Block)StructuredExpressionMap.Map(body, expr =>
        {
            if (expr is not SemanticExpression.NewObject
                {
                    ObjectType: var enumType,
                    Arguments: { IsDefaultOrEmpty: false } args,
                    Type: TypeConstraint.ManagedReference { Type: { } refType },
                    Members.IsDefaultOrEmpty: true,
                    ParameterTypes.IsDefaultOrEmpty: true
                } created
                || !TypeKey.SameDefinition(refType, enumType))
            {
                return expr;
            }

            TypeConstraint.Integer? underlying = null;
            if (enums?.IsEnum(enumType) == true)
            {
                underlying = enums.Underlying(enumType) is { } info
                    ? new TypeConstraint.Integer(info.Width, info.Signed ? Signedness.Signed : Signedness.Unsigned, created.Evidence)
                    : new TypeConstraint.Integer(32, Signedness.Signed, created.Evidence);
            }
            else if (lookup is not null)
            {
                var vf = lookup.FindInstanceFieldByName(enumType, "value__", host)
                    ?? (lookup.FindInstanceField(enumType, 0, host) is { Key.Name: "value__" } f0 ? f0 : null);
                underlying = vf?.Type switch
                {
                    TypeConstraint.Integer intType => intType,
                    TypeConstraint.Enum { Underlying: var eu } => eu,
                    _ => null
                };
            }

            if (underlying is null)
            {
                return expr;
            }

            long? singlePayload = null;
            foreach (var rawArg in args)
            {
                var cur = rawArg;
                for (var d = 0; d < 6 && cur is SemanticExpression.Local loc; d++)
                {
                    if (!singleDefs.TryGetValue(loc.Id, out var def) || def is null)
                    {
                        break;
                    }

                    cur = def;
                }

                if (cur is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsEmpty: true }
                    || (cur is SemanticExpression.Unknown { Reason: var r } && r.StartsWith("未绑定的 SSA live-in ", StringComparison.Ordinal)))
                {
                    continue;
                }

                if (cur is SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Enum } c
                    && SemanticConstants.TryInt64(c, out var iv))
                {
                    if (singlePayload is not null)
                    {
                        return expr;
                    }

                    singlePayload = iv;
                    continue;
                }

                return expr;
            }

            changed = true;
            return new SemanticExpression.Constant(
                singlePayload ?? 0L,
                new TypeConstraint.Enum(enumType, underlying, created.Evidence),
                created.Evidence);
        });

        return changed ? mapped : body;
    }

    private static IEnumerable<StructuredStatement> StructuredStatements(StructuredStatement root)
    {
        yield return root;
        if (root is StructuredStatement.Block blk)
        {
            foreach (var item in blk.Statements)
            {
                foreach (var inner in StructuredStatements(item))
                {
                    yield return inner;
                }
            }

            yield break;
        }

        foreach (var child in StructuredBlocks.Children(root))
        {
            foreach (var item in child.Statements)
            {
                foreach (var inner in StructuredStatements(item))
                {
                    yield return inner;
                }
            }
        }
    }

    private static StructuredStatement.Block BindConstructorSignaturesAndUnboundEnumArguments(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        var ctorLookup = context.ConstructorLookup;
        var enums = context.Enums;
        var unboundDefs = new Dictionary<int, bool>();
        foreach (var stmt in StructuredStatements(body))
        {
            if (stmt is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var rhs
                    }
                })
            {
                if (rhs is SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsEmpty: true })
                {
                    continue;
                }

                var isUnbound = IsDirectUnboundLiveIn(rhs);
                unboundDefs[target.Id] = !unboundDefs.ContainsKey(target.Id) && isUnbound;
            }
        }

        var unboundLocals = unboundDefs.Where(kv => kv.Value).Select(kv => kv.Key).ToHashSet();
        if (ctorLookup is null && unboundLocals.Count == 0)
        {
            return body;
        }

        var changed = false;
        var rewritten = (StructuredStatement.Block)StructuredExpressionMap.Map(body, expr =>
        {
            if (expr is SemanticExpression.NewObject created)
            {
                var current = created;
                if (current.ParameterTypes.IsDefaultOrEmpty
                    && current.Members.IsDefaultOrEmpty
                    && ctorLookup?.ConstructorParameterTypes(current.ObjectType, current.Arguments.Length) is { } resolvedParams
                    && resolvedParams.Length == current.Arguments.Length)
                {
                    current = current with { ParameterTypes = resolvedParams };
                    changed = true;
                }

                if (!current.ParameterTypes.IsDefaultOrEmpty
                    && current.Members.IsDefaultOrEmpty
                    && TryFoldUnboundEnumArguments(current.Arguments, current.ParameterTypes, unboundLocals, enums, out var newArgs))
                {
                    current = current with { Arguments = newArgs };
                    changed = true;
                }

                return current;
            }

            if (expr is SemanticExpression.Call call
                && !call.ParameterTypes.IsDefaultOrEmpty
                && TryFoldUnboundEnumArguments(call.Arguments, call.ParameterTypes, unboundLocals, enums, out var callArgs))
            {
                changed = true;
                return call with { Arguments = callArgs };
            }

            return expr;
        });

        return changed ? rewritten : body;

        static bool IsDirectUnboundLiveIn(SemanticExpression expr) =>
            expr is SemanticExpression.Unknown { Reason: var summary }
            && summary.StartsWith("未绑定的 SSA live-in", StringComparison.Ordinal);

        static bool IsUnboundArg(SemanticExpression expr, HashSet<int> locals) =>
            IsDirectUnboundLiveIn(expr)
            || (expr is SemanticExpression.Local loc && locals.Contains(loc.Id));

        static bool TryFoldUnboundEnumArguments(
            System.Collections.Immutable.ImmutableArray<SemanticExpression> arguments,
            System.Collections.Immutable.ImmutableArray<TypeConstraint> parameterTypes,
            HashSet<int> locals,
            IEnumMemberNamer? enumNamer,
            out System.Collections.Immutable.ImmutableArray<SemanticExpression> updated)
        {
            System.Collections.Immutable.ImmutableArray<SemanticExpression>.Builder? builder = null;
            var limit = Math.Min(arguments.Length, parameterTypes.Length);
            for (var i = 0; i < limit; i++)
            {
                if (!IsUnboundArg(arguments[i], locals) || EnumOf(parameterTypes[i], enumNamer) is not { } enumType)
                {
                    continue;
                }

                builder ??= arguments.ToBuilder();
                builder[i] = new SemanticExpression.Constant(0L, enumType, arguments[i].Evidence);
            }

            if (builder is null)
            {
                updated = arguments;
                return false;
            }

            updated = builder.MoveToImmutable();
            return true;
        }
    }

    private static StructuredStatement.Block FoldStaleRegisterArguments(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        var lookup = context.FieldLookup;
        var callees = context.Callees;
        var callerType = context.Semantic.Method.DeclaringType;
        var changed = false;
        var rewritten = (StructuredStatement.Block)StructuredExpressionMap.Map(body, expr =>
        {
            if (expr is SemanticExpression.Call
                {
                    Dispatch: CallDispatch.Direct,
                    Arguments: { IsDefaultOrEmpty: false } callArgs,
                    ParameterTypes: { IsDefaultOrEmpty: false } callParams
                } call)
            {
                if (!CanRewriteCalleeArguments(call.Method, callees, out var calleeBody))
                {
                    return expr;
                }

                if (TryReplaceStaleArguments(callArgs, callParams, calleeBody, callerType, lookup, out var updatedArgs))
                {
                    changed = true;
                    return call with { Arguments = updatedArgs };
                }

                return expr;
            }

            if (expr is SemanticExpression.NewObject
                {
                    Members.IsDefaultOrEmpty: true,
                    CollectionItems.IsDefaultOrEmpty: true,
                    Arguments: { IsDefaultOrEmpty: false } ctorArgs,
                    ParameterTypes: { IsDefaultOrEmpty: false } ctorParams
                } created)
            {
                var ctorKey = new MethodKey(created.ObjectType, ".ctor");
                if (!CanRewriteCalleeArguments(ctorKey, callees, out var ctorBody))
                {
                    return expr;
                }

                if (TryReplaceStaleArguments(ctorArgs, ctorParams, ctorBody, callerType, lookup, out var updatedCtorArgs))
                {
                    changed = true;
                    return created with { Arguments = updatedCtorArgs };
                }
            }

            return expr;
        });

        return changed ? rewritten : body;

        static bool CanRewriteCalleeArguments(
            MethodKey? target,
            ICalleeOutliningFacts? calleeFacts,
            out SemanticMethod? resolvedBody)
        {
            resolvedBody = null;
            if (calleeFacts is null || target is not { } mk)
            {
                return true;
            }

            if (calleeFacts.ResolveMethod(mk) is not { } member)
            {
                return true;
            }

            resolvedBody = calleeFacts.MemberBody(member);
            return resolvedBody is not null;
        }

        static bool TryReplaceStaleArguments(
            System.Collections.Immutable.ImmutableArray<SemanticExpression> arguments,
            System.Collections.Immutable.ImmutableArray<TypeConstraint> parameterTypes,
            SemanticMethod? calleeBody,
            TypeKey caller,
            IInstanceFieldLookup? fieldLookup,
            out System.Collections.Immutable.ImmutableArray<SemanticExpression> updated)
        {
            HashSet<int>? usedParamIndices = null;
            System.Collections.Immutable.ImmutableArray<SemanticExpression>.Builder? builder = null;
            var limit = Math.Min(arguments.Length, parameterTypes.Length);
            for (var i = 0; i < limit; i++)
            {
                var arg = arguments[i];
                var formal = parameterTypes[i];
                if (!IsDefinitelyStaleArgument(arg, formal, caller, fieldLookup))
                {
                    continue;
                }

                if (calleeBody is not null)
                {
                    usedParamIndices ??= calleeBody.Blocks
                        .SelectMany(b => b.Statements)
                        .SelectMany(SemanticExpressionWalk.All)
                        .OfType<SemanticExpression.Parameter>()
                        .Select(p => p.Index)
                        .ToHashSet();
                    if (usedParamIndices.Contains(i))
                    {
                        continue;
                    }
                }

                builder ??= arguments.ToBuilder();
                builder[i] = new SemanticExpression.RuntimeIntrinsic("Default", [], formal, arg.Evidence);
            }

            if (builder is null)
            {
                updated = arguments;
                return false;
            }

            updated = builder.MoveToImmutable();
            return true;
        }

        static bool IsDefinitelyStaleArgument(
            SemanticExpression argument,
            TypeConstraint formal,
            TypeKey caller,
            IInstanceFieldLookup? fieldLookup)
        {
            if (formal is TypeConstraint.Unknown or TypeConstraint.Conflict or TypeConstraint.ManagedByRef
                || formal is TypeConstraint.ManagedReference
                {
                    Type: { Namespace: "System", Name: "Object" or "ValueType" or "Enum" or "Delegate" or "MulticastDelegate" }
                })
            {
                return false;
            }

            if (argument is SemanticExpression.RuntimeIntrinsic { Name: var rn }
                && rn.StartsWith("metadata.type:", StringComparison.Ordinal))
            {
                return formal is not TypeConstraint.ManagedReference
                {
                    Type: { Namespace: "System", Name: "Type" }
                        or { Namespace: "System.Reflection", Name: "MemberInfo" or "TypeInfo" }
                };
            }

            if (argument is not SemanticExpression.Parameter param
                || param.Type is TypeConstraint.Unknown or TypeConstraint.Conflict)
            {
                return false;
            }

            if (param.Type is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.NativePointer or TypeConstraint.ManagedValue
                && formal is TypeConstraint.ManagedReference)
            {
                return true;
            }

            if (param.Type is TypeConstraint.ManagedReference
                && formal is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum or TypeConstraint.NativePointer or TypeConstraint.ManagedValue)
            {
                return true;
            }

            if (param.Type is TypeConstraint.ManagedReference { Type: { } argKey }
                && formal is TypeConstraint.ManagedReference { Type: { } formalKey })
            {
                if (TypeKey.SameDefinition(argKey, formalKey))
                {
                    return false;
                }

                return fieldLookup?.IsAssignableTo(argKey, formalKey, caller) is false;
            }

            return false;
        }
    }

    /// <summary>枚举类型：<c>Enum</c> 约束（有枚举表时须经它确认，约束上的标记错过：Nullable`1）或枚举表认得的值类型。</summary>
    private static TypeConstraint.Enum? EnumOf(TypeConstraint? type, IEnumMemberNamer? enums) =>
        type switch
        {
            TypeConstraint.Enum { Type: var key } typed when enums is null || enums.IsEnum(key) => typed,
            TypeConstraint.ManagedValue { Type: var key } value when enums?.IsEnum(key) == true =>
                new TypeConstraint.Enum(
                    key,
                    enums.Underlying(key) is { } underlying
                        ? new TypeConstraint.Integer(underlying.Width, underlying.Signed ? Signedness.Signed : Signedness.Unsigned, value.Evidence)
                        : new TypeConstraint.Integer(32, Signedness.Signed, value.Evidence),
                    value.Evidence),
            _ => null
        };

    private static bool FitsUnderlying(SemanticExpression.Constant constant, TypeConstraint.Integer underlying)
    {
        if (constant.Value is bool)
        {
            return underlying.Width >= 1;
        }

        Int128 value;
        switch (constant.Value)
        {
            case sbyte v:
                value = v;
                break;
            case byte v:
                value = v;
                break;
            case short v:
                value = v;
                break;
            case ushort v:
                value = v;
                break;
            case int v:
                value = v;
                break;
            case uint v:
                value = v;
                break;
            case long v:
                value = v;
                break;
            case ulong v:
                value = v;
                break;
            case char v:
                value = v;
                break;
            default:
                return false;
        }

        var width = underlying.Width;
        if (width <= 0)
        {
            return false;
        }

        if (underlying.Signedness == Signedness.Unsigned)
        {
            if (width >= 64)
            {
                return value >= 0 && value <= ulong.MaxValue;
            }

            var max = ((Int128)1 << width) - 1;
            return value >= 0 && value <= max;
        }

        if (underlying.Signedness == Signedness.Signed)
        {
            if (width >= 64)
            {
                return value >= long.MinValue && value <= long.MaxValue;
            }

            var min = -((Int128)1 << (width - 1));
            var max = ((Int128)1 << (width - 1)) - 1;
            return value >= min && value <= max;
        }

        if (width >= 64)
        {
            return value >= 0 && value <= long.MaxValue;
        }

        var unknownMin = -((Int128)1 << (width - 1));
        var unknownMax = ((Int128)1 << (width - 1)) - 1;
        return value >= unknownMin && value <= unknownMax;
    }

    private static StructuredStatement.Block Apply(StructuredStatement.Block body, IReadOnlyDictionary<int, TypeConstraint.Enum> typed) =>
        StructuredExpressionMap.Map(body, expression => expression switch
        {
            SemanticExpression.Local local when typed.TryGetValue(local.Id, out var type) => local with { Type = type },
            SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Local { Type: TypeConstraint.Enum type } left, Right: SemanticExpression.Constant { Value: not (float or double or string or null or bool) } constant } binary
                when typed.ContainsKey(left.Id) => binary with { Right = constant with { Type = type } },
            SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Constant { Value: not (float or double or string or null or bool) } constant, Right: SemanticExpression.Local { Type: TypeConstraint.Enum type } right } binary
                when typed.ContainsKey(right.Id) => binary with { Left = constant with { Type = type } },
            _ => expression
        });

    /// <summary>
    /// 数候选局部的出现：认得的位置计入 <see cref="Accounted"/>，流进的枚举记进 <see cref="Sinks"/>，同组关系记成边；
    /// 定义的值不认得的记为拒绝。别的出现不计数——与总数对不上就整组剔除。
    /// </summary>
    private sealed class Checker(IReadOnlySet<int> candidates, TypeConstraint.Enum? returned, IEnumMemberNamer? enums)
    {
        private readonly Dictionary<int, List<int>> _links = [];

        public Dictionary<int, int> Accounted { get; } = [];

        public Dictionary<int, List<TypeConstraint.Enum>> Sinks { get; } = [];

        public HashSet<int> Defined { get; } = [];

        public HashSet<int> Rejected { get; } = [];

        public Dictionary<int, List<SemanticExpression.Constant>> Constants { get; } = [];

        /// <summary>互相赋值连起来的候选局部（连通分量）。</summary>
        public IEnumerable<List<int>> Groups()
        {
            var seen = new HashSet<int>();
            foreach (var id in candidates)
            {
                if (!seen.Add(id))
                {
                    continue;
                }

                var group = new List<int>();
                var pending = new Stack<int>([id]);
                while (pending.Count > 0)
                {
                    var current = pending.Pop();
                    group.Add(current);
                    foreach (var next in _links.GetValueOrDefault(current) ?? [])
                    {
                        if (seen.Add(next))
                        {
                            pending.Push(next);
                        }
                    }
                }

                yield return group;
            }
        }

        public void Block(StructuredStatement.Block block)
        {
            foreach (var statement in block.Statements)
            {
                Statement(statement);
            }
        }

        private void Statement(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.Semantic semantic:
                    Semantic(semantic.Statement);
                    break;
                case StructuredStatement.Block block:
                    Block(block);
                    break;
                case StructuredStatement.If conditional:
                    Scan(conditional.Condition);
                    Block(conditional.Then);
                    if (conditional.Else is { } otherwise)
                    {
                        Block(otherwise);
                    }

                    break;
                case StructuredStatement.While loop:
                    Scan(loop.Condition);
                    Block(loop.Body);
                    break;
                case StructuredStatement.DoWhile loop:
                    Block(loop.Body);
                    Scan(loop.Condition);
                    break;
                case StructuredStatement.For loop:
                    Semantic(loop.Initializer);
                    if (!loop.ExtraInitializers.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraInitializers)
                        {
                            Semantic(extra);
                        }
                    }

                    Scan(loop.Condition);
                    Semantic(loop.Iterator);
                    if (!loop.ExtraIterators.IsDefaultOrEmpty)
                    {
                        foreach (var extra in loop.ExtraIterators)
                        {
                            Semantic(extra);
                        }
                    }

                    Block(loop.Body);
                    break;
                case StructuredStatement.Switch selection:
                    Scan(selection.Selector);
                    foreach (var item in selection.Cases)
                    {
                        if (!item.Matches.IsDefaultOrEmpty)
                        {
                            foreach (var match in item.Matches)
                            {
                                Scan(match);
                            }
                        }

                        Block(item.Body);
                    }

                    Block(selection.Default);
                    break;
                case StructuredStatement.GotoCase gotoCase:
                    Scan(gotoCase.CaseValue);
                    break;
                case StructuredStatement.Try guarded:
                    Block(guarded.Body);
                    Block(guarded.Handler);
                    if (!guarded.Catches.IsDefaultOrEmpty)
                    {
                        foreach (var clause in guarded.Catches)
                        {
                            Scan(clause.Filter);
                            Block(clause.Body);
                        }
                    }

                    if (guarded.Finally is { } @finally)
                    {
                        Block(@finally);
                    }

                    break;
                case StructuredStatement.ForEach loop:
                    Scan(loop.Collection);
                    Block(loop.Body);
                    break;
                case StructuredStatement.Using scope:
                    Scan(scope.Initializer);
                    Block(scope.Body);
                    break;
            }
        }

        private void Semantic(SemanticStatement? statement)
        {
            switch (statement)
            {
                case null:
                    return;
                case SemanticStatement.Assign { Target: SemanticExpression.Local target } assign when candidates.Contains(target.Id):
                    Count(target.Id);
                    Defined.Add(target.Id);
                    Definition(target.Id, assign.Value);
                    return;
                case SemanticStatement.Assign { Value: SemanticExpression.Local source } assign when candidates.Contains(source.Id):
                    foreach (var child in SemanticExpressionWalk.Children(assign.Target))
                    {
                        Scan(child);
                    }

                    if (EnumOf(assign.Target.Type, enums) is { } sink
                        && ParityMatches(source.Type, sink.Underlying))
                    {
                        Count(source.Id);
                        Sink(source.Id, sink);
                    }

                    return;
                case SemanticStatement.Return { Value: { } value }
                    when returned is not null
                         && Peel(value, returned.Underlying) is SemanticExpression.Local local
                         && candidates.Contains(local.Id)
                         && ParityMatches(local.Type, returned.Underlying):
                    Count(local.Id);
                    Sink(local.Id, returned);
                    return;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(statement))
                    {
                        Scan(root);
                    }

                    return;
            }
        }

        /// <summary>定义的值：整数常数、布尔值、零值 / 占位、本身就是枚举的值、同组的局部；别的拒绝。</summary>
        private void Definition(int id, SemanticExpression value)
        {
            var peeled = Peel(value);
            switch (peeled)
            {
                case SemanticExpression.Constant { Value: not (float or double or string or null) } constant:
                    RecordConstant(id, constant);
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: "Default" or "Uninitialized" }:
                    return;
                // 两臂都是整数常数的选择（csel 两个立即数）：选出来的是其中一个常数，发射时两臂各按枚举写。
                case SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments:
                    [
                        var condition,
                        SemanticExpression.Constant { Value: not (float or double or string or null or bool) } whenTrue,
                        SemanticExpression.Constant { Value: not (float or double or string or null or bool) } whenFalse
                    ]
                }:
                    RecordConstant(id, whenTrue);
                    RecordConstant(id, whenFalse);
                    Scan(condition);
                    return;
                case SemanticExpression.Local other when candidates.Contains(other.Id):
                    Count(other.Id);
                    Link(id, other.Id);
                    return;
            }

            if (EnumOf(peeled.Type, enums) is { } source)
            {
                Sink(id, source);
                Scan(peeled);
                return;
            }

            if (IsBoolean(peeled))
            {
                Scan(peeled);
                return;
            }

            Rejected.Add(id);
            Scan(value);
        }

        /// <summary>值位置：往里找候选局部认得的出现（到枚举的转换、枚举形参、与常数的相等比较）。</summary>
        private void Scan(SemanticExpression? expression)
        {
            switch (expression)
            {
                case null:
                    return;
                case SemanticExpression.Unary { Operator: "cast", Operand: SemanticExpression.Local local } cast
                    when candidates.Contains(local.Id)
                         && EnumOf(cast.Type, enums) is { } sink
                         && ParityMatches(local.Type, sink.Underlying):
                    Count(local.Id);
                    Sink(local.Id, sink);
                    return;
                case SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Local local, Right: SemanticExpression.Constant { Value: not (float or double or string or null or bool) } constant }
                    when candidates.Contains(local.Id):
                    Count(local.Id);
                    RecordConstant(local.Id, constant);
                    return;
                case SemanticExpression.Binary { Operator: "==" or "!=", Left: SemanticExpression.Constant { Value: not (float or double or string or null or bool) } constant, Right: SemanticExpression.Local local }
                    when candidates.Contains(local.Id):
                    Count(local.Id);
                    RecordConstant(local.Id, constant);
                    return;
                case SemanticExpression.Call call:
                    Scan(call.Receiver);
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (call.Arguments[index] is SemanticExpression.Local local
                            && candidates.Contains(local.Id)
                            && !call.ParameterTypes.IsDefault
                            && index < call.ParameterTypes.Length
                            && EnumOf(call.ParameterTypes[index], enums) is { } sink
                            && ParityMatches(local.Type, sink.Underlying))
                        {
                            Count(local.Id);
                            Sink(local.Id, sink);
                        }
                        else
                        {
                            Scan(call.Arguments[index]);
                        }
                    }

                    Scan(call.StructureReturn);
                    return;
                case SemanticExpression.Lambda:
                    return;
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expression))
                    {
                        Scan(child);
                    }

                    return;
            }
        }

        private void RecordConstant(int id, SemanticExpression.Constant constant)
        {
            if (!Constants.TryGetValue(id, out var list))
            {
                Constants[id] = list = [];
            }

            list.Add(constant);
        }

        private void Count(int id) => Accounted[id] = Accounted.GetValueOrDefault(id) + 1;

        private void Sink(int id, TypeConstraint.Enum type)
        {
            if (!Sinks.TryGetValue(id, out var list))
            {
                Sinks[id] = list = [];
            }

            list.Add(type);
        }

        private void Link(int left, int right)
        {
            foreach (var (from, to) in new[] { (left, right), (right, left) })
            {
                if (!_links.TryGetValue(from, out var list))
                {
                    _links[from] = list = [];
                }

                list.Add(to);
            }
        }

        /// <summary>返回位上的 <c>abi.return_cast</c> 与宽度转换不改变是哪个值。</summary>
        private static SemanticExpression Peel(SemanticExpression expression, TypeConstraint.Integer? targetUnderlying = null)
        {
            while (true)
            {
                if (expression is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var inner] })
                {
                    expression = inner;
                    continue;
                }

                if (expression is SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert" } unary
                    && !(unary.Operator == "truncate"
                         && unary.Type is TypeConstraint.Integer target
                         && unary.Operand.Type is TypeConstraint.Integer source
                         && target.Width < source.Width
                         && (targetUnderlying is null || target.Width < targetUnderlying.Width)))
                {
                    expression = unary.Operand;
                    continue;
                }

                return expression;
            }
        }

        public static bool ParityMatches(TypeConstraint localType, TypeConstraint.Integer? underlying) =>
            localType is not TypeConstraint.Integer localInt
            || underlying is null
            || (localInt.Width == underlying.Width
                || (localInt.Width >= underlying.Width && underlying.Width <= 32))
                && (localInt.Signedness == underlying.Signedness
                    || localInt.Signedness == Signedness.Unknown
                    || underlying.Signedness == Signedness.Unknown
                    || localInt.Width <= underlying.Width);

        private static bool IsBoolean(SemanticExpression expression) =>
            expression.Type is TypeConstraint.Integer { Width: 1 }
            || expression is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "&&" or "||" }
            || expression is SemanticExpression.Unary { Operator: "!" };
    }
}
