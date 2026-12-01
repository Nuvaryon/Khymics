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
        return new Runner(hierarchy).Run(body, context.BodyReturnType);
    }

    private sealed class Runner((IInstanceFieldLookup Lookup, Model.TypeKey Context)? hierarchy)
    {
        public StructuredStatement.Block Run(StructuredStatement.Block body, TypeConstraint? returnType) =>
            WholeBodyReturn(Block(body), returnType);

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

            SemanticExpression value = (Truth(whenTrue), Truth(whenFalse)) switch
            {
                (null, false) when IsBooleanExpression(whenTrue) => new SemanticExpression.Binary("&&", condition, whenTrue, effectiveReturn, conditional.Evidence),
                (false, null) when IsBooleanExpression(whenFalse) => new SemanticExpression.Binary("&&", StructuredStatementFactory.Negate(condition), whenFalse, effectiveReturn, conditional.Evidence),
                (true, null) when IsBooleanExpression(whenFalse) => new SemanticExpression.Binary("||", condition, whenFalse, effectiveReturn, conditional.Evidence),
                (null, true) when IsBooleanExpression(whenTrue) => new SemanticExpression.Binary("||", StructuredStatementFactory.Negate(condition), whenTrue, effectiveReturn, conditional.Evidence),
                _ => new SemanticExpression.RuntimeIntrinsic("ssa.select", [condition, whenTrue, whenFalse], effectiveReturn, conditional.Evidence)
            };
            return body with { Statements = [new StructuredStatement.Semantic(new SemanticStatement.Return(value, conditional.Evidence), conditional.Evidence)] };

            bool IsBooleanExpression(SemanticExpression arm) =>
                arm.Type is TypeConstraint.Integer { Width: 1 } or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
                || arm is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "<u" or "<=u" or ">u" or ">=u" or "&&" or "||" }
                || arm is SemanticExpression.Unary { Operator: "!" };

            bool? Truth(SemanticExpression arm) =>
                effectiveReturn is TypeConstraint.Integer { Width: 1 } or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
                && arm is SemanticExpression.Constant { Value: var constant }
                    ? constant is bool flag ? flag : SemanticConstants.TryInt64(arm, out var number) && number is 0 or 1 ? number == 1 : null
                    : null;
        }

        private StructuredStatement.Block Block(StructuredStatement.Block block)
        {
            var changed = false;
            var statements = new List<StructuredStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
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
                    if (Single(then) is { Target: SemanticExpression.Local target, Value: var whenTrue } first
                        && Single(other) is { Target: SemanticExpression.Local again, Value: var whenFalse }
                        && again.Id == target.Id
                        && Selectable(whenTrue)
                        && Selectable(whenFalse)
                        && JoinedType(target.Type, again.Type) is { } joined
                        && ArmsCompatible(whenTrue, whenFalse, joined))
                    {
                        if (NullPassThrough(conditional.Condition, whenTrue, whenFalse) is { } same)
                        {
                            return new StructuredStatement.Semantic(first with { Value = same }, conditional.Evidence);
                        }

                        var select = new SemanticExpression.RuntimeIntrinsic(
                            "ssa.select",
                            [conditional.Condition, whenTrue, whenFalse],
                            joined,
                            conditional.Evidence);
                        return new StructuredStatement.Semantic(first with { Target = target with { Type = joined }, Value = select }, conditional.Evidence);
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
    }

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
}
