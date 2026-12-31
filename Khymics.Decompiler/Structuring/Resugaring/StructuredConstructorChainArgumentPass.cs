using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// <c>public X(X other, int a) : this(a, other != null ? other.b : -1f)</c>：实参的三目编成 if/else 给局部赋值，汇合后才调本类 / 基类构造。
/// 构造初始化器里只能写表达式，局部提不上去，发射层只能留 <c>CallUnknown(".ctor", …)</c>。
/// 紧挨着构造调用的 if/else 两臂都只是给同一组局部赋纯读、这些局部又只当这次调用的实参时，收回三目。
/// </summary>
public sealed class StructuredConstructorChainArgumentPass : IStructuredResugaringPass
{
    public StructuredStatement.Block Rewrite(StructuredStatement.Block body, StructuredResugaringContext context)
    {
        ArgumentNullException.ThrowIfNull(body);
        ArgumentNullException.ThrowIfNull(context);
        if (context.Semantic.Method.Name != ".ctor" || context.Semantic.IsStatic)
        {
            return body;
        }

        var statements = UnifyBranchDuplicatedChainCall(body.Statements);
        var chain = -1;
        for (var index = 0; index < statements.Length && chain < 0; index++)
        {
            if (ChainCall(statements[index]) is not null)
            {
                chain = index;
            }
        }

        while (chain > 0 && ChainCall(statements[chain]) is { } call)
        {
            var currentBody = StructuredStatementFactory.Block(statements);
            if (statements[chain - 1] is StructuredStatement.If { Else: { } otherwise } conditional
                && !StructuredLabels.ContainsJumpOrLabel(conditional)
                && IsPure(conditional.Condition)
                && Assignments(conditional.Then) is { } whenTrue
                && Assignments(otherwise) is { } whenFalse
                && whenTrue.Count > 0
                && whenTrue.Keys.ToHashSet().SetEquals(whenFalse.Keys))
            {
                var keys = whenTrue.Keys.ToHashSet();
                if (!MentionsAny(conditional.Condition, keys)
                    && !whenTrue.Values.Concat(whenFalse.Values).Any(value => MentionsAny(value, keys))
                    && (whenTrue.Count == 1 || CannotThrowPure(conditional.Condition))
                    && OnlyChainArguments(currentBody, call, keys, out var maxSlot)
                    && PrecedingArgumentsArePure(call, maxSlot)
                    && !ArgumentsReadVariablesMutatedBy(call, maxSlot, conditional))
                {
                    var arguments = call.Arguments.Select(argument => argument is SemanticExpression.Local local && whenTrue.TryGetValue(local.Id, out var value)
                        ? new SemanticExpression.RuntimeIntrinsic("ssa.select", [conditional.Condition, value, whenFalse[local.Id]], local.Type, argument.Evidence)
                        : argument).ToImmutableArray();
                    var site = (StructuredStatement.Semantic)statements[chain];
                    statements = statements
                        .SetItem(chain, site with { Statement = new SemanticStatement.Expression(call with { Arguments = arguments }, site.Statement.Evidence) })
                        .RemoveAt(chain - 1);
                    chain--;
                    continue;
                }
            }

            // 单臂条件赋值（C# `x = a ?? b` 在构造初始化器里降成 `t = a; if (t == null) { t = b; } this..ctor(t);`）：
            // 初值纯无副作用且 t 仅在这两句与构造调用中出现时，收回 `ssa.select` 条件表达式并代入初始化器。
            if (chain >= 2
                && statements[chain - 1] is StructuredStatement.If { Else: null } singleArm
                && !StructuredLabels.ContainsJumpOrLabel(singleArm)
                && CannotThrowPure(singleArm.Condition)
                && singleArm.Then.Statements is
                [
                    StructuredStatement.Semantic
                    {
                        Statement: SemanticStatement.Assign { Target: SemanticExpression.Local fallbackTarget, Value: var fallbackValue }
                    }
                ]
                && IsChainArgumentExpression(fallbackValue)
                && !SemanticExpressionWalk.All(fallbackValue).OfType<SemanticExpression.Local>().Any(l => l.Id == fallbackTarget.Id)
                && statements[chain - 2] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local initTarget, Value: var initValue }
                }
                && initTarget.Id == fallbackTarget.Id
                && CannotThrowPure(initValue)
                && MentionsInExpression(initValue, initTarget.Id) == 0
                && TrySingleChainArgumentIndex(call, initTarget.Id, out var singleArgIndex)
                && PrecedingArgumentsArePure(call, singleArgIndex)
                && !PrecedingArgumentsMutatedBy(call, singleArgIndex, fallbackValue, initValue, singleArm.Condition)
                && MentionsIn(currentBody, initTarget.Id) == 3 + MentionsInExpression(singleArm.Condition, initTarget.Id))
            {
                var substitutedCondition = SemanticExpressionMap.Map(
                    singleArm.Condition,
                    expr => expr is SemanticExpression.Local l && l.Id == initTarget.Id ? initValue : expr);
                var selected = new SemanticExpression.RuntimeIntrinsic(
                    "ssa.select",
                    [substitutedCondition, fallbackValue, initValue],
                    initTarget.Type,
                    call.Arguments[singleArgIndex].Evidence);
                var site = (StructuredStatement.Semantic)statements[chain];
                var arguments = call.Arguments.SetItem(singleArgIndex, selected);
                statements = statements
                    .SetItem(chain, site with { Statement = new SemanticStatement.Expression(call with { Arguments = arguments }, site.Statement.Evidence) })
                    .RemoveAt(chain - 1)
                    .RemoveAt(chain - 2);
                chain -= 2;
                continue;
            }

            // ECMA-334 §15.11.2：`: this(a, new B())` / `: base(...)` 实参从左到右求值；
            // 紧邻在构造链调用前的单次使用临时局部（如 `FormatterConverter fc = new FormatterConverter(); this..ctor(default, fc);`）
            // 在其左侧实参均无副作用时可直接代入初始化器，避免发射层退回 CallUnknown(".ctor", this, ...)。
            if (statements[chain - 1] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign { Target: SemanticExpression.Local temp, Value: var initializerValue }
                }
                && IsChainArgumentExpression(initializerValue)
                && MentionsInExpression(initializerValue, temp.Id) == 0
                && TrySingleChainArgumentIndex(call, temp.Id, out var argIndex)
                && PrecedingArgumentsArePure(call, argIndex)
                && !PrecedingArgumentsMutatedBy(call, argIndex, initializerValue)
                && MentionsIn(currentBody, temp.Id) == 2)
            {
                var site = (StructuredStatement.Semantic)statements[chain];
                var arguments = call.Arguments.SetItem(argIndex, initializerValue);
                statements = statements
                    .SetItem(chain, site with { Statement = new SemanticStatement.Expression(call with { Arguments = arguments }, site.Statement.Evidence) })
                    .RemoveAt(chain - 1);
                chain--;
                continue;
            }

            break;
        }

        return statements == body.Statements ? body : StructuredStatementFactory.Block(statements);
    }

    private static int MentionsInExpression(SemanticExpression expression, int localId) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Count(l => l.Id == localId);

    private static bool MentionsAny(SemanticExpression expression, IReadOnlySet<int> ids) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => ids.Contains(local.Id));

    private static bool IsChainArgumentExpression(SemanticExpression expression) =>
        expression.Type is not TypeConstraint.ManagedByRef
        && expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
            SemanticExpression.Field field => field.Receiver is null || IsChainArgumentExpression(field.Receiver),
            SemanticExpression.Unary unary => IsAllowedUnary(unary.Operator)
                && unary.Operand.Type is not TypeConstraint.ManagedByRef
                && IsChainArgumentExpression(unary.Operand),
            SemanticExpression.Binary binary => IsChainArgumentExpression(binary.Left) && IsChainArgumentExpression(binary.Right),
            SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true } => true,
            SemanticExpression.Call call => call.StructureReturn is null
                && (call.ParameterTypes.IsDefault || !call.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef))
                && (call.Receiver is null || IsChainArgumentExpression(call.Receiver))
                && call.Arguments.All(IsChainArgumentExpression),
            SemanticExpression.NewObject created => (created.ParameterTypes.IsDefault || !created.ParameterTypes.Any(type => type is TypeConstraint.ManagedByRef))
                && created.Arguments.All(IsChainArgumentExpression),
            SemanticExpression.NewArray array => IsChainArgumentExpression(array.Length)
                && (array.ExtraLengths.IsDefaultOrEmpty || array.ExtraLengths.All(IsChainArgumentExpression))
                && array.Elements.All(IsChainArgumentExpression),
            _ => false
        };

    private static bool IsAllowedUnary(string op) =>
        op is not (
            "++" or "--" or "post++" or "post--" or "pre_inc" or "post_inc" or "pre_dec" or "post_dec"
            or "&" or "ref" or "out" or "byref" or "address_of" or "addressof");

    private static bool TrySingleChainArgumentIndex(SemanticExpression.Call call, int localId, out int argIndex)
    {
        argIndex = -1;
        for (var i = 0; i < call.Arguments.Length; i++)
        {
            if (call.Arguments[i] is SemanticExpression.Local local && local.Id == localId)
            {
                if (argIndex >= 0)
                {
                    return false;
                }

                argIndex = i;
            }
            else if (SemanticExpressionWalk.All(call.Arguments[i]).OfType<SemanticExpression.Local>().Any(l => l.Id == localId))
            {
                return false;
            }
        }

        return argIndex >= 0;
    }

    private static bool PrecedingArgumentsArePure(SemanticExpression.Call call, int argIndex)
    {
        for (var i = 0; i < argIndex; i++)
        {
            var arg = call.Arguments[i];
            if (!CannotThrowPure(arg) && arg is not SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true })
            {
                return false;
            }
        }

        return true;
    }

    private static bool ArgumentsReadVariablesMutatedBy(SemanticExpression.Call call, int upToIndex, StructuredStatement.If conditional)
    {
        var mutatedLocals = new HashSet<int>();
        var mutatedParams = new HashSet<int>();
        var anything = false;
        void ScanExpr(SemanticExpression expression)
        {
            var m = StructuredLocalWrites.MutatedVariablesOf(new SemanticStatement.Expression(expression, expression.Evidence));
            anything |= m.Anything;
            mutatedLocals.UnionWith(m.Locals);
            mutatedParams.UnionWith(m.Parameters);
        }

        void ScanBlock(StructuredStatement.Block b)
        {
            foreach (var stmt in b.Statements)
            {
                if (stmt is StructuredStatement.Semantic sem)
                {
                    var m = StructuredLocalWrites.MutatedVariablesOf(sem.Statement);
                    anything |= m.Anything;
                    mutatedLocals.UnionWith(m.Locals);
                    mutatedParams.UnionWith(m.Parameters);
                }
            }
        }

        ScanExpr(conditional.Condition);
        ScanBlock(conditional.Then);
        if (conditional.Else is { } els)
        {
            ScanBlock(els);
        }

        if (anything)
        {
            return true;
        }

        var mutated = (mutatedLocals, mutatedParams, anything);
        for (var i = 0; i < upToIndex; i++)
        {
            if (ReadsMutated(call.Arguments[i], mutated))
            {
                return true;
            }
        }

        return false;
    }

    private static bool PrecedingArgumentsMutatedBy(SemanticExpression.Call call, int upToIndex, params SemanticExpression[] expressions)
    {
        var hasWrite = false;
        foreach (var expr in expressions)
        {
            if (MayMutateMemoryOrLocals(expr))
            {
                hasWrite = true;
                break;
            }
        }

        if (!hasWrite)
        {
            return false;
        }

        for (var i = 0; i < upToIndex; i++)
        {
            var arg = call.Arguments[i];
            if (arg is not (SemanticExpression.Constant or SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true }))
            {
                return true;
            }
        }

        return false;
    }

    private static bool MayMutateMemoryOrLocals(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(node => node is
            SemanticExpression.Call
            or SemanticExpression.NewObject
            or SemanticExpression.NewArray
            or SemanticExpression.AddressOf
            or SemanticExpression.Await
            or SemanticExpression.Lambda
            || (node is SemanticExpression.Unary unary && !IsAllowedUnary(unary.Operator)));

    private static bool ReadsMutated(SemanticExpression expression, (HashSet<int> Locals, HashSet<int> Parameters, bool Anything) mutated) =>
        SemanticExpressionWalk.All(expression).Any(node => node switch
        {
            SemanticExpression.Local local => mutated.Locals.Contains(local.Id),
            SemanticExpression.Parameter param => mutated.Parameters.Contains(param.Index),
            _ => false
        });

    private static int MentionsIn(StructuredStatement.Block body, int localId) =>
        StructuredExpressionWalk.CountLocals(body).GetValueOrDefault(localId);

    private static SemanticExpression.Call? ChainCall(StructuredStatement statement) =>
        statement is StructuredStatement.Semantic
        {
            Statement: SemanticStatement.Expression
            {
                Value: SemanticExpression.Call { Method.Name: ".ctor", Receiver: SemanticExpression.Parameter { Index: -1 } } call
            }
        }
            ? call
            : null;

    /// <summary>一臂的语句全是给局部赋纯读（每个局部一次）时的 局部 → 值。</summary>
    private static Dictionary<int, SemanticExpression>? Assignments(StructuredStatement.Block arm)
    {
        var values = new Dictionary<int, SemanticExpression>();
        foreach (var statement in arm.Statements)
        {
            if (statement is not StructuredStatement.Semantic { Statement: SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } }
                || !IsPure(value)
                || !values.TryAdd(target.Id, value))
            {
                return null;
            }
        }

        return values;
    }

    private static bool IsPure(SemanticExpression expression) =>
        expression.Type is not TypeConstraint.ManagedByRef
        && expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
            SemanticExpression.Field field => !field.IsStatic && (field.Receiver is null || IsPure(field.Receiver)),
            SemanticExpression.Unary unary => IsNonThrowingPureUnary(unary.Operator)
                && unary.Operand.Type is not TypeConstraint.ManagedByRef
                && IsPure(unary.Operand),
            SemanticExpression.Binary binary => IsNonThrowingBinary(binary.Operator)
                && IsPure(binary.Left)
                && IsPure(binary.Right),
            _ => false
        };

    private static bool CannotThrowPure(SemanticExpression expression) =>
        expression.Type is not TypeConstraint.ManagedByRef
        && expression switch
        {
            SemanticExpression.Constant or SemanticExpression.Parameter or SemanticExpression.Local => true,
            SemanticExpression.Field field => !field.IsStatic
                && (field.Receiver is SemanticExpression.Parameter { Index: < 0 }
                    || (field.Receiver is { Type: TypeConstraint.ManagedValue } && CannotThrowPure(field.Receiver))),
            SemanticExpression.Unary unary => IsNonThrowingPureUnary(unary.Operator)
                && unary.Operand.Type is not TypeConstraint.ManagedByRef
                && CannotThrowPure(unary.Operand),
            SemanticExpression.Binary binary => IsNonThrowingBinary(binary.Operator)
                && CannotThrowPure(binary.Left)
                && CannotThrowPure(binary.Right),
            _ => false
        };

    private static bool IsNonThrowingPureUnary(string op) =>
        IsAllowedUnary(op)
        && op is not ("as" or "cast" or "unbox" or "unbox_any" or "checked_cast" or "*" or "deref" or "box");

    private static bool IsNonThrowingBinary(string op) =>
        op is not ("/" or "%" or "/u" or "%u" or "sdiv" or "udiv" or "srem" or "urem" or "div.un" or "rem.un");

    /// <summary>这组局部在这个 if/else 之外只作为这次调用的整条实参出现。</summary>
    private static bool OnlyChainArguments(
        StructuredStatement.Block body,
        SemanticExpression.Call call,
        IEnumerable<int> locals,
        out int maxSlot)
    {
        maxSlot = -1;
        var ids = locals.ToHashSet();
        var counts = StructuredExpressionWalk.CountLocals(body);
        foreach (var id in ids)
        {
            var slot = -1;
            var matches = 0;
            for (var i = 0; i < call.Arguments.Length; i++)
            {
                if (call.Arguments[i] is SemanticExpression.Local local && local.Id == id)
                {
                    slot = i;
                    matches++;
                }
            }

            if (matches != 1 || counts.GetValueOrDefault(id) != 3)
            {
                return false;
            }

            if (slot > maxSlot)
            {
                maxSlot = slot;
            }
        }

        return maxSlot >= 0;
    }

    private static ImmutableArray<StructuredStatement> UnifyBranchDuplicatedChainCall(
        ImmutableArray<StructuredStatement> statements)
    {
        if (statements.IsDefaultOrEmpty)
        {
            return statements;
        }

        var preludeAliases = new Dictionary<int, SemanticExpression>();
        var ifIndex = 0;
        while (ifIndex < statements.Length)
        {
            if (statements[ifIndex] is StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local aliasLoc,
                        Value: var aliasVal
                    }
                }
                && IsPureThisOrConditionalThisAlias(aliasVal)
                && !preludeAliases.ContainsKey(aliasLoc.Id))
            {
                preludeAliases[aliasLoc.Id] = aliasVal;
                ifIndex++;
                continue;
            }

            break;
        }

        if (ifIndex >= statements.Length
            || statements[ifIndex] is not StructuredStatement.If { Else: { } elseBlock } branch
            || StructuredLabels.ContainsJumpOrLabel(branch)
            || !IsChainArgumentExpression(branch.Condition))
        {
            return statements;
        }

        if (!TryExtractArmChainCall(branch.Then, preludeAliases, branch.Condition, branchValue: true, out var callT, out var thisParamT, out var argsT, out var armLocalsT)
            || !TryExtractArmChainCall(elseBlock, preludeAliases, branch.Condition, branchValue: false, out var callF, out _, out var argsF, out var armLocalsF))
        {
            return statements;
        }

        if (!SameConstructorTarget(callT.Method, callF.Method)
            || argsT.Length != argsF.Length)
        {
            return statements;
        }

        var transientLocals = new HashSet<int>(preludeAliases.Keys);
        transientLocals.UnionWith(armLocalsT);
        transientLocals.UnionWith(armLocalsF);
        if (transientLocals.Count > 0)
        {
            for (var tail = ifIndex + 1; tail < statements.Length; tail++)
            {
                var tailBlock = StructuredStatementFactory.Block([statements[tail]]);
                var tailCounts = StructuredExpressionWalk.CountLocals(tailBlock);
                if (transientLocals.Any(id => tailCounts.GetValueOrDefault(id) > 0))
                {
                    return statements;
                }
            }
        }

        var condCannotThrow = CannotThrowPure(branch.Condition);
        var condHasEffects = MayMutateMemoryOrLocals(branch.Condition);
        var firstDiff = -1;
        var diffCount = 0;
        for (var i = 0; i < argsT.Length; i++)
        {
            if (!SemanticDefinitions.StructurallyEqual(argsT[i], argsF[i]))
            {
                if (firstDiff < 0)
                {
                    firstDiff = i;
                }

                diffCount++;
            }
        }

        if (firstDiff > 0 && (!condCannotThrow || condHasEffects))
        {
            for (var i = 0; i < firstDiff; i++)
            {
                if (!CannotThrowPure(argsT[i]))
                {
                    return statements;
                }
            }
        }

        if (diffCount > 1)
        {
            if (condHasEffects || !IsPure(branch.Condition))
            {
                return statements;
            }

            for (var i = firstDiff; i < argsT.Length; i++)
            {
                if (!IsPure(argsT[i]) || !IsPure(argsF[i]))
                {
                    return statements;
                }
            }
        }

        var mergedArgs = ImmutableArray.CreateBuilder<SemanticExpression>(argsT.Length);
        for (var i = 0; i < argsT.Length; i++)
        {
            if (SemanticDefinitions.StructurallyEqual(argsT[i], argsF[i]))
            {
                mergedArgs.Add(argsT[i]);
            }
            else
            {
                var slotType = !callT.ParameterTypes.IsDefaultOrEmpty && i < callT.ParameterTypes.Length
                    ? callT.ParameterTypes[i]
                    : argsT[i].Type;
                mergedArgs.Add(new SemanticExpression.RuntimeIntrinsic(
                    "ssa.select",
                    [branch.Condition, argsT[i], argsF[i]],
                    slotType,
                    argsT[i].Evidence));
            }
        }

        var unifiedCall = callT with
        {
            Receiver = thisParamT,
            Arguments = mergedArgs.MoveToImmutable()
        };
        var unifiedStmt = new StructuredStatement.Semantic(
            new SemanticStatement.Expression(unifiedCall, unifiedCall.Evidence),
            unifiedCall.Evidence);

        var result = ImmutableArray.CreateBuilder<StructuredStatement>(statements.Length - ifIndex);
        result.Add(unifiedStmt);
        for (var tail = ifIndex + 1; tail < statements.Length; tail++)
        {
            result.Add(statements[tail]);
        }

        return result.MoveToImmutable();
    }

    private static bool SameConstructorTarget(Model.MethodKey? aOpt, Model.MethodKey? bOpt) =>
        aOpt is { Name: ".ctor" } a
        && bOpt is { Name: ".ctor" } b
        && Model.TypeKey.SameDefinition(a.DeclaringType, b.DeclaringType)
        && (a.Token is null || b.Token is null || a.Token == b.Token);

    private static bool IsPureThisOrConditionalThisAlias(SemanticExpression expr) =>
        expr switch
        {
            SemanticExpression.Parameter { Index: -1 } => true,
            SemanticExpression.Constant { Value: null } => true,
            SemanticExpression.Constant when SemanticConstants.TryInt64(expr, out var z) && z == 0 => true,
            SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner } => IsPureThisOrConditionalThisAlias(inner),
            SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var cond, var t, var f]
            } => IsChainArgumentExpression(cond) && IsPureThisOrConditionalThisAlias(t) && IsPureThisOrConditionalThisAlias(f),
            _ => false
        };

    private static bool TryExtractArmChainCall(
        StructuredStatement.Block arm,
        IReadOnlyDictionary<int, SemanticExpression> preludeAliases,
        SemanticExpression branchCondition,
        bool branchValue,
        out SemanticExpression.Call ctorCall,
        out SemanticExpression.Parameter thisParam,
        out ImmutableArray<SemanticExpression> substitutedArgs,
        out HashSet<int> armLocals)
    {
        ctorCall = default!;
        thisParam = default!;
        substitutedArgs = [];
        armLocals = [];
        if (arm.Statements.IsDefaultOrEmpty)
        {
            return false;
        }

        var armMap = new Dictionary<int, SemanticExpression>();
        for (var i = 0; i < arm.Statements.Length - 1; i++)
        {
            if (arm.Statements[i] is not StructuredStatement.Semantic
                {
                    Statement: SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var rhs
                    }
                })
            {
                return false;
            }

            if (armMap.ContainsKey(target.Id))
            {
                return false;
            }

            var expandedRhs = SubstituteArmLocals(rhs, armMap);
            armMap[target.Id] = expandedRhs;
            armLocals.Add(target.Id);
        }

        if (arm.Statements[^1] is not StructuredStatement.Semantic
            {
                Statement: SemanticStatement.Expression
                {
                    Value: SemanticExpression.Call { Method.Name: ".ctor", Receiver: { } rawRecv } call
                }
            })
        {
            return false;
        }

        if (!TryResolveArmThisReceiver(rawRecv, armMap, preludeAliases, branchCondition, branchValue, out thisParam))
        {
            return false;
        }

        var useCounts = new Dictionary<int, int>();
        foreach (var arg in call.Arguments)
        {
            foreach (var loc in SemanticExpressionWalk.All(arg).OfType<SemanticExpression.Local>())
            {
                if (armMap.ContainsKey(loc.Id))
                {
                    useCounts[loc.Id] = useCounts.GetValueOrDefault(loc.Id) + 1;
                }
            }
        }

        foreach (var (id, exprVal) in armMap)
        {
            var uses = useCounts.GetValueOrDefault(id);
            if (uses == 0 && MayMutateMemoryOrLocals(exprVal))
            {
                return false;
            }

            if (uses > 1 && !IsPure(exprVal))
            {
                return false;
            }
        }

        var argsBuilder = ImmutableArray.CreateBuilder<SemanticExpression>(call.Arguments.Length);
        foreach (var arg in call.Arguments)
        {
            var sub = SubstituteArmLocals(arg, armMap);
            if (!IsChainArgumentExpression(sub)
                || SemanticExpressionWalk.All(sub).OfType<SemanticExpression.Local>().Any(l => preludeAliases.ContainsKey(l.Id)))
            {
                return false;
            }

            argsBuilder.Add(sub);
        }

        ctorCall = call;
        substitutedArgs = argsBuilder.MoveToImmutable();
        return true;
    }

    private static SemanticExpression SubstituteArmLocals(
        SemanticExpression expr,
        IReadOnlyDictionary<int, SemanticExpression> map) =>
        map.Count == 0
            ? expr
            : SemanticExpressionMap.Map(expr, node =>
                node is SemanticExpression.Local loc && map.TryGetValue(loc.Id, out var val) ? val : node);

    private static bool TryResolveArmThisReceiver(
        SemanticExpression receiver,
        IReadOnlyDictionary<int, SemanticExpression> armMap,
        IReadOnlyDictionary<int, SemanticExpression> preludeAliases,
        SemanticExpression branchCondition,
        bool branchValue,
        out SemanticExpression.Parameter thisParam)
    {
        thisParam = default!;
        var cur = SubstituteArmLocals(receiver, armMap);
        while (cur is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var inner })
        {
            cur = inner;
        }

        if (cur is SemanticExpression.Local loc && preludeAliases.TryGetValue(loc.Id, out var aliasInit))
        {
            cur = aliasInit;
            while (cur is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var innerAlias })
            {
                cur = innerAlias;
            }
        }

        if (cur is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var selCond, var whenT, var whenF]
            })
        {
            var samePolarity = SemanticDefinitions.StructurallyEqual(selCond, branchCondition);
            var oppositePolarity = !samePolarity
                && (SemanticDefinitions.StructurallyEqual(StructuredStatementFactory.Negate(selCond), branchCondition)
                    || SemanticDefinitions.StructurallyEqual(selCond, StructuredStatementFactory.Negate(branchCondition)));
            if (samePolarity || oppositePolarity)
            {
                var pickTrue = samePolarity ? branchValue : !branchValue;
                cur = pickTrue ? whenT : whenF;
                while (cur is SemanticExpression.Unary { Operator: "cast" or "copy", Operand: var innerArm })
                {
                    cur = innerArm;
                }
            }
        }

        if (cur is SemanticExpression.Parameter { Index: -1 } p)
        {
            thisParam = p;
            return true;
        }

        return false;
    }
}
