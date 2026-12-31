using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 两臂各只给同一个局部赋一次值的 if / else 写回条件表达式：<c>if (c) { x = a; } else { x = b; }</c> → <c>x = c ? a : b;</c>。
/// LLVM 之后两种写法是同一个 φ：臂里有调用时是真分支，结构化出来就是 if / else（LocaleFontSwitcher.GetGeneratedFontCacheKey 的
/// <c>string part = (fallback != null) ? fallback.GetInstanceID().ToString() : "null";</c>）。源码里条件表达式远比这种 if / else 常见
/// （game_1 25 : 4、game_2 229 : 40），C# 的 <c>?:</c> 也只求值走到的那一臂，与分支同义。
/// 一臂已经是条件表达式的不收（不造嵌套的 ?:），lambda、声明占位不收。
/// 放在结构化的最后几趟（只剩控制流与声明的整理）：前面各趟把 select 当作 csel 那样两臂都已算好、没有副作用的值，
/// 带调用的臂不能在它们眼前出现。
/// </summary>
public sealed class StructuredIfElseSelectPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        var hierarchy = context.FieldLookup is { } lookup
            ? (lookup, context.Semantic.Method.DeclaringType)
            : ((IInstanceFieldLookup Lookup, Model.TypeKey Context)?)null;
        return new Runner(hierarchy, context.BodyReturnType).Run(body);
    }

    private sealed class Runner((IInstanceFieldLookup Lookup, Model.TypeKey Context)? hierarchy, TypeConstraint? bodyReturnType)
    {
        private readonly bool _returnsBool =
            bodyReturnType is TypeConstraint.Integer { Width: 1 }
                or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } };

        public StructuredStatement.Block Run(StructuredStatement.Block body) =>
            WholeBodyReturn(Block(body), bodyReturnType);

        private TypeConstraint? JoinedType(TypeConstraint left, TypeConstraint right)
        {
            if (left is not TypeConstraint.ManagedReference { Type: { } leftKey }
                || right is not TypeConstraint.ManagedReference { Type: { } rightKey })
            {
                // 非引用类型（如 int 与 float、或不同结构体）：三元运算符会做隐式数值提升改变装箱/运行期类型，
                // 仅当两臂类型一致（或一侧为 Unknown）时才允许合并！
                if (left is TypeConstraint.Unknown)
                {
                    return right;
                }

                if (right is TypeConstraint.Unknown || TypeConstraintShape.Same(left, right))
                {
                    return left;
                }

                return null;
            }

            if (leftKey.Equals(rightKey))
            {
                return left;
            }

            if (hierarchy is not var (lookup, context))
            {
                return null;
            }

            var common = lookup.IsAssignableTo(leftKey, rightKey, context) == true
                ? rightKey
                : lookup.IsAssignableTo(rightKey, leftKey, context) == true
                    ? leftKey
                    : lookup.CommonSupertype([leftKey, rightKey], context);
            return common is { } key ? new TypeConstraint.ManagedReference(key, left.Evidence.Union(right.Evidence)) : null;
        }

        /// <summary>
        /// 校验三元表达式两臂右值本身在 C# 下类型兼容且不会改变装箱类型（杜绝 CS0173 如 <c>object x = c ? 1 : "hi"</c>，
        /// 以及隐式数值提升改变装箱运行期类型如 <c>object x = c ? 1 : 2.0f</c>）。
        /// </summary>
        private bool ArmsCompatible(SemanticExpression whenTrue, SemanticExpression whenFalse, TypeConstraint targetType)
        {
            if (IsNull(whenTrue) || IsNull(whenFalse))
            {
                return true;
            }

            if (JoinedType(whenTrue.Type, whenFalse.Type) is not null)
            {
                return true;
            }

            // 同宽度整数字面量与整数/枚举目标（如 `c ? 1 : flag`）在非 object 目标上合法。
            if (targetType is not TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } }
                && (whenTrue is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" }
                    || whenFalse is SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default" })
                && targetType is TypeConstraint.Integer or TypeConstraint.Float or TypeConstraint.Enum)
            {
                return true;
            }

            return false;
        }

        private bool TryAlignArms(
            SemanticExpression whenTrue,
            SemanticExpression whenFalse,
            TypeConstraint targetType,
            out SemanticExpression alignedTrue,
            out SemanticExpression alignedFalse)
        {
            alignedTrue = whenTrue;
            alignedFalse = whenFalse;
            if (!ArmsCompatible(whenTrue, whenFalse, targetType))
            {
                return false;
            }

            if (whenTrue.Type is TypeConstraint.ManagedReference { Type: { } leftKey }
                && whenFalse.Type is TypeConstraint.ManagedReference { Type: { } rightKey }
                && !leftKey.Equals(rightKey)
                && hierarchy is var (lookup, context)
                && lookup.IsAssignableTo(leftKey, rightKey, context) != true
                && lookup.IsAssignableTo(rightKey, leftKey, context) != true
                && JoinedType(whenTrue.Type, whenFalse.Type) is TypeConstraint.ManagedReference { Type: { } commonKey } commonType)
            {
                if (!IsNull(whenTrue) && !leftKey.Equals(commonKey))
                {
                    alignedTrue = new SemanticExpression.Unary("cast", whenTrue, commonType, whenTrue.Evidence);
                }

                if (!IsNull(whenFalse) && !rightKey.Equals(commonKey))
                {
                    alignedFalse = new SemanticExpression.Unary("cast", whenFalse, commonType, whenFalse.Evidence);
                }
            }

            return true;
        }

        private StructuredStatement.Block WholeBodyReturn(StructuredStatement.Block body, TypeConstraint? returnType)
        {
            if (returnType is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } }
                || body.Statements is not [StructuredStatement.If { Then.Statements: [var taken], Condition: var condition } conditional, .. var rest]
                || (conditional.Else is { Statements: [_] } ? rest.Length != 0 : rest.Length != 1 || conditional.Else is { Statements.IsEmpty: false }))
            {
                return body;
            }

            var fallen = conditional.Else is { Statements: [var arm] } ? arm : rest[0];
            if (taken is not StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } returnedTrue } }
                || fallen is not StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } returnedFalse } }
                || !Selectable(returnedTrue)
                || !Selectable(returnedFalse))
            {
                return body;
            }

            var whenTrue = returnedTrue is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Constant literalTrue] } ? literalTrue : returnedTrue;
            var whenFalse = returnedFalse is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Constant literalFalse] } ? literalFalse : returnedFalse;
            var effectiveReturn = returnType ?? JoinedType(whenTrue.Type, whenFalse.Type);
            if (effectiveReturn is null)
            {
                return body;
            }

            if (effectiveReturn is TypeConstraint.ManagedReference { Type: { Namespace: "System", Name: "Object" } }
                && whenTrue.Type is not TypeConstraint.Unknown
                && whenFalse.Type is not TypeConstraint.Unknown
                && !(whenTrue.Type is TypeConstraint.ManagedReference && whenFalse.Type is TypeConstraint.ManagedReference)
                && !TypeConstraintShape.Same(whenTrue.Type, whenFalse.Type))
            {
                return body;
            }

            if (!TryAlignArms(whenTrue, whenFalse, effectiveReturn, out var alignedTrue, out var alignedFalse))
            {
                return body;
            }

            SemanticExpression value = (Truth(whenTrue), Truth(whenFalse)) switch
            {
                (true, false) when IsBooleanCondition(condition) => condition,
                (false, true) when IsBooleanCondition(condition) => StructuredStatementFactory.Negate(condition),
                (null, false) when IsBooleanExpression(whenTrue) => new SemanticExpression.Binary("&&", condition, whenTrue, effectiveReturn, conditional.Evidence),
                (false, null) when IsBooleanExpression(whenFalse) => new SemanticExpression.Binary("&&", StructuredStatementFactory.Negate(condition), whenFalse, effectiveReturn, conditional.Evidence),
                (true, null) when IsBooleanExpression(whenFalse) => new SemanticExpression.Binary("||", condition, whenFalse, effectiveReturn, conditional.Evidence),
                (null, true) when IsBooleanExpression(whenTrue) => new SemanticExpression.Binary("||", StructuredStatementFactory.Negate(condition), whenTrue, effectiveReturn, conditional.Evidence),
                _ => new SemanticExpression.RuntimeIntrinsic("ssa.select", [condition, alignedTrue, alignedFalse], effectiveReturn, conditional.Evidence)
            };
            return body with { Statements = [new StructuredStatement.Semantic(new SemanticStatement.Return(value, conditional.Evidence), conditional.Evidence)] };

            bool IsBooleanExpression(SemanticExpression arm) =>
                arm.Type is TypeConstraint.Integer { Width: 1 } or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
                || arm is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" or "&&" or "||" }
                || arm is SemanticExpression.Unary { Operator: "!" };

            bool? Truth(SemanticExpression arm) =>
                effectiveReturn is TypeConstraint.Integer { Width: 1 } or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
                    ? BooleanReturnConstant(arm)
                    : null;
        }

        private StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var changed = false;
            var statements = new List<StructuredStatement>(block.Statements.Length);
            for (var stmtIdx = 0; stmtIdx < block.Statements.Length; stmtIdx++)
            {
                var statement = block.Statements[stmtIdx];
                if (statement is StructuredStatement.If { Else: { } rawElse } multiCandidate
                    && stmtIdx + 1 < block.Statements.Length
                    && IsCtorChainStatement(block.Statements[stmtIdx + 1])
                    && TryMultiLocalSelects(Block(multiCandidate.Then), Block(rawElse), multiCandidate.Condition, multiCandidate.Evidence) is { Count: >= 2 } multiSelects)
                {
                    var writtenIds = multiSelects
                        .Select(item => item is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local loc } } ? loc.Id : -1)
                        .ToHashSet();
                    while (statements.Count > 0
                        && statements[^1] is StructuredStatement.Semantic
                        {
                            Statement: SemanticStatement.Assign
                            {
                                Target: SemanticExpression.Local declaredId,
                                Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.Length: 0 }
                            }
                        }
                        && writtenIds.Remove(declaredId.Id))
                    {
                        statements.RemoveAt(statements.Count - 1);
                    }

                    statements.AddRange(multiSelects);
                    changed = true;
                    continue;
                }

                var next = Statement(statement);
                changed |= !ReferenceEquals(next, statement);
                if (statement is StructuredStatement.If
                    && next is StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local written } }
                    && statements.Count > 0
                    && statements[^1] is StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local declared,
                            Value: SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.Length: 0 }
                        }
                    }
                    && declared.Id == written.Id)
                {
                    statements.RemoveAt(statements.Count - 1);
                }

                statements.Add(next);
            }

            if (_returnsBool)
            {
                for (var index = 0; index < statements.Count; index++)
                {
                    if (statements[index] is not StructuredStatement.If { Then.Statements: [var taken], Condition: var condition } branch)
                    {
                        continue;
                    }

                    var implicitElse = branch.Else is null or { Statements.IsEmpty: true };
                    StructuredStatement? otherwise = branch.Else is { Statements: [var arm] }
                        ? arm
                        : implicitElse && index + 1 < statements.Count ? statements[index + 1] : null;
                    if (BooleanReturnStatementConstant(taken) is not { } whenTrue
                        || otherwise is null
                        || BooleanReturnStatementConstant(otherwise) is not { } whenFalse
                        || whenTrue == whenFalse
                        || !IsBooleanCondition(condition))
                    {
                        continue;
                    }

                    var returned = whenTrue ? condition : StructuredStatementFactory.Negate(condition);
                    statements[index] = new StructuredStatement.Semantic(new SemanticStatement.Return(returned, branch.Evidence), branch.Evidence);
                    if (implicitElse)
                    {
                        statements.RemoveAt(index + 1);
                    }

                    changed = true;
                }
            }

            return changed ? StructuredStatementFactory.Block(statements) : block;
        }

        private StructuredStatement Statement(StructuredStatement statement)
        {
            switch (statement)
            {
                case StructuredStatement.If { Else: { } otherwise } conditional:
                {
                    var then = Block(conditional.Then);
                    var other = Block(otherwise);
                    if (Single(then) is { Target: var target, Value: var whenTrue } first
                        && Single(other) is { Target: var again, Value: var whenFalse } second
                        && (target is SemanticExpression.Local local && again is SemanticExpression.Local otherLocal && local.Id == otherLocal.Id
                            || SameDelegateField(first, second, conditional.Condition))
                        && Selectable(whenTrue)
                        && Selectable(whenFalse)
                        && JoinedType(target.Type, again.Type) is { } joined
                        && TryAlignArms(whenTrue, whenFalse, joined, out var alignedTrue, out var alignedFalse))
                    {
                        if (NullPassThrough(conditional.Condition, whenTrue, whenFalse) is { } same)
                        {
                            return new StructuredStatement.Semantic(first with { Value = same }, conditional.Evidence);
                        }

                        var select = new SemanticExpression.RuntimeIntrinsic(
                            "ssa.select",
                            [conditional.Condition, alignedTrue, alignedFalse],
                            joined,
                            conditional.Evidence);
                        var destination = target is SemanticExpression.Local typed ? typed with { Type = joined } : target;
                        return new StructuredStatement.Semantic(first with { Target = destination, Value = select }, conditional.Evidence);
                    }

                    return ReferenceEquals(then, conditional.Then) && ReferenceEquals(other, otherwise)
                        ? conditional
                        : conditional with { Then = then, Else = other };
                }

                case StructuredStatement.If conditional:
                    return Block(conditional.Then) is var only && ReferenceEquals(only, conditional.Then) ? conditional : conditional with { Then = only };
                case StructuredStatement.Block nested:
                    return Block(nested);
                case StructuredStatement.While loop:
                    return Block(loop.Body) is var whileBody && ReferenceEquals(whileBody, loop.Body) ? loop : loop with { Body = whileBody };
                case StructuredStatement.DoWhile loop:
                    return Block(loop.Body) is var doBody && ReferenceEquals(doBody, loop.Body) ? loop : loop with { Body = doBody };
                case StructuredStatement.For loop:
                    return Block(loop.Body) is var forBody && ReferenceEquals(forBody, loop.Body) ? loop : loop with { Body = forBody };
                case StructuredStatement.ForEach loop:
                    return Block(loop.Body) is var eachBody && ReferenceEquals(eachBody, loop.Body) ? loop : loop with { Body = eachBody };
                case StructuredStatement.Using scoped:
                    return Block(scoped.Body) is var usingBody && ReferenceEquals(usingBody, scoped.Body) ? scoped : scoped with { Body = usingBody };
                case StructuredStatement.Switch selection:
                    return selection with
                    {
                        Cases = [.. selection.Cases.Select(item => item with { Body = Block(item.Body) })],
                        Default = Block(selection.Default)
                    };
                case StructuredStatement.Try guarded:
                    return guarded with
                    {
                        Body = Block(guarded.Body),
                        Handler = Block(guarded.Handler),
                        Catches = guarded.Catches.IsDefaultOrEmpty
                            ? guarded.Catches
                            : [.. guarded.Catches.Select(c => c with { Body = Block(c.Body) })],
                        Finally = guarded.Finally is { } fin ? Block(fin) : null
                    };
                default:
                    return statement;
            }
        }

        private List<StructuredStatement>? TryMultiLocalSelects(
            StructuredStatement.Block thenBlock,
            StructuredStatement.Block elseBlock,
            SemanticExpression condition,
            Khymics.Decompiler.Evidence.EvidenceSet evidence)
        {
            if (!ConditionalAssignPass.IsPureAndNonThrowing(condition))
            {
                return null;
            }

            var thenAssigns = thenBlock.Statements
                .Where(item => !StructuredContinuation.IsInvisible(item))
                .Select(item => item is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } ? assign : null)
                .ToArray();
            var elseAssigns = elseBlock.Statements
                .Where(item => !StructuredContinuation.IsInvisible(item))
                .Select(item => item is StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign } ? assign : null)
                .ToArray();
            if (thenAssigns.Length < 2
                || thenAssigns.Any(item => item is null || item.Target is not SemanticExpression.Local)
                || elseAssigns.Length != thenAssigns.Length
                || elseAssigns.Any(item => item is null || item.Target is not SemanticExpression.Local))
            {
                return null;
            }

            var elseByLocal = new Dictionary<int, SemanticStatement.Assign>(elseAssigns.Length);
            foreach (var assign in elseAssigns)
            {
                var loc = (SemanticExpression.Local)assign!.Target;
                if (!elseByLocal.TryAdd(loc.Id, assign))
                {
                    return null;
                }
            }

            var condLocals = SemanticExpressionWalk.All(condition).OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
            if (condLocals.Overlaps(elseByLocal.Keys))
            {
                return null;
            }

            var writtenSoFar = new HashSet<int>();
            var results = new List<StructuredStatement>(thenAssigns.Length);
            foreach (var first in thenAssigns)
            {
                var targetLocal = (SemanticExpression.Local)first!.Target;
                if (!writtenSoFar.Add(targetLocal.Id)
                    || !elseByLocal.TryGetValue(targetLocal.Id, out var second))
                {
                    return null;
                }

                var otherLocal = (SemanticExpression.Local)second.Target;
                var whenTrue = first.Value;
                var whenFalse = second.Value;
                if (!Selectable(whenTrue)
                    || !Selectable(whenFalse)
                    || SemanticSubstitution.HasSideEffects(whenTrue)
                    || SemanticSubstitution.HasSideEffects(whenFalse)
                    || SemanticExpressionWalk.All(whenTrue).Concat(SemanticExpressionWalk.All(whenFalse))
                        .Any(node => node is SemanticExpression.Local read && writtenSoFar.Contains(read.Id))
                    || JoinedType(targetLocal.Type, otherLocal.Type) is not { } joined
                    || !TryAlignArms(whenTrue, whenFalse, joined, out var alignedTrue, out var alignedFalse))
                {
                    return null;
                }

                var select = new SemanticExpression.RuntimeIntrinsic(
                    "ssa.select",
                    [condition, alignedTrue, alignedFalse],
                    joined,
                    evidence);
                results.Add(new StructuredStatement.Semantic(
                    first with { Target = targetLocal with { Type = joined }, Value = select },
                    evidence));
            }

            return results;
        }

        private static bool IsCtorChainStatement(StructuredStatement statement) =>
            statement is StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call
                    {
                        Method.Name: ".ctor",
                        Receiver: SemanticExpression.Parameter { Index: -1 }
                    }
                }
            };
    }

    // 两臂分开的方法组构造可依赖字段的委托类型。合并会把接收者的读取移到条件前面，只允许稳定的引用局部。
    private static bool SameDelegateField(SemanticStatement.Assign first, SemanticStatement.Assign second, SemanticExpression condition) =>
        first.Target is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Local { Type: TypeConstraint.ManagedReference } } field
        && second.Target is SemanticExpression.Field other
        && StructuredEquality.Same(field, other)
        && TypeConstraintShape.Same(field.Type, other.Type)
        && CreatesDelegate(first.Value, field.Type)
        && CreatesDelegate(second.Value, field.Type)
        && ConditionalAssignPass.IsPureAndNonThrowing(condition);

    private static bool CreatesDelegate(SemanticExpression value, TypeConstraint type) =>
        value is SemanticExpression.NewObject { Arguments: [_, SemanticExpression.RuntimeIntrinsic { IsSlotAddress: false } method], Members.IsDefault: true }
        && StructuredDelegateMethodChoicePass.IsMethodUsage(method)
        && type is TypeConstraint.ManagedReference { Type: not null }
        && TypeConstraintShape.Same(value.Type, type);

    /// <summary>块里唯一一句可见语句是赋值时返回它。</summary>
    private static SemanticStatement.Assign? Single(StructuredStatement.Block block) =>
        block.Statements.Where(item => !StructuredContinuation.IsInvisible(item)).ToArray() is
            [StructuredStatement.Semantic { Statement: SemanticStatement.Assign assign }]
            ? assign
            : null;

    private static bool Selectable(SemanticExpression value) =>
        value is not (SemanticExpression.Lambda
            or SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect" or "Uninitialized" });

    /// <summary>
    /// <c>x == null ? null : x</c> / <c>x != null ? x : null</c> 两臂得到的都是 x：内联的 castclass 把 null 单走一路
    /// （ConsentMessenger.Broadcast 的 <c>(SpConsents)list[0]</c>：<c>if (x == null) consents = null; else consents = x;</c>，
    /// 以前写成 <c>consents = x ?? 0L</c>）。只认裸引用比较、x 是局部 / 形参：重载运算符的假空对象判等于 null 却不是 null 引用。
    /// </summary>
    private static SemanticExpression? NullPassThrough(SemanticExpression condition, SemanticExpression whenTrue, SemanticExpression whenFalse)
    {
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } test)
        {
            return null;
        }

        var tested = IsNull(test.Right) ? test.Left : IsNull(test.Left) ? test.Right : null;
        if (tested is not (SemanticExpression.Local or SemanticExpression.Parameter) || tested.Type is not TypeConstraint.ManagedReference)
        {
            return null;
        }

        var (onNull, onValue) = test.Operator == "==" ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
        return IsNull(onNull) && StructuredEquality.Same(onValue, tested) ? onValue : null;
    }

    private static bool IsNull(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var zero) && zero == 0;

    private static bool IsBooleanCondition(SemanticExpression condition) =>
        condition.Type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
        || condition is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" or "&&" or "||" }
        || condition is SemanticExpression.Unary { Operator: "!" }
        || condition is SemanticExpression.Constant { Value: bool };

    private static bool? BooleanReturnConstant(SemanticExpression expression)
    {
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [SemanticExpression.Constant inner] })
        {
            expression = inner;
        }

        if (expression is not SemanticExpression.Constant value)
        {
            return null;
        }

        if (value.Value is bool flag)
        {
            return flag;
        }

        return value.Value is not char
            && value.Type is not TypeConstraint.Integer { IsCharacter: true }
            && SemanticConstants.TryInt64(value, out var number)
            && number is 0 or 1
                ? number == 1
                : null;
    }

    private static bool? BooleanReturnStatementConstant(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic { Statement: SemanticStatement.Return { Value: { } returned } }
            ? BooleanReturnConstant(returned)
            : null;
}
