using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public static partial class CallResultRegisterBinding
{
    private const string CallerSavedPrefix = "调用破坏了 caller-saved 寄存器";
    private const string CallerSavedV0 = "调用破坏了 caller-saved 寄存器 v0";

    /// <summary>
    /// Standalone register-result clobber binding when <see cref="Analysis.Origins.OriginScope.Current"/> is absent:
    /// 1) Binds declared <c>float</c>/<c>double</c> call returns to an immediately following <c>v0</c> clobber local
    ///    and/or dominated inline <c>v0</c> clobber reads prior to the next call or clobber.
    /// 2) When <paramref name="declaredOnly"/> is <see langword="false"/>, connects an unresolved <c>call.unknown</c>
    ///    statement to an immediately following caller-saved clobber local whose uses are exclusively floating-point.
    /// </summary>
    public static CallResultRegisterBindingResult ApplyStandalone(SemanticMethod method, bool declaredOnly = false)
    {
        ArgumentNullException.ThrowIfNull(method);
        var current = method;
        var totalBound = 0;

        var declaredResult = BindStandaloneDeclaredFloatReturns(current);
        if (declaredResult.Bound > 0)
        {
            current = declaredResult.Method;
            totalBound += declaredResult.Bound;
        }

        if (!declaredOnly)
        {
            var consumedResult = BindStandaloneFloatConsumedUnknownCalls(current);
            if (consumedResult.Bound > 0)
            {
                current = consumedResult.Method;
                totalBound += consumedResult.Bound;
            }
        }

        return new CallResultRegisterBindingResult(current, totalBound);
    }

    private static int? DeclaredFloatWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Float { Width: (32 or 64) and var width } => width,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Single" } } => 32,
        TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Double" } } => 64,
        _ => null
    };

    private static bool IsStandaloneV0Clobber(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown { Address: null, Reason: CallerSavedV0 };

    private static bool IsStandaloneGenericClobber(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown { Address: null, Reason: CallerSavedPrefix or CallerSavedV0 };

    private static bool IsStandaloneAnyClobber(SemanticExpression expression) =>
        expression is SemanticExpression.Unknown { Address: null, Reason: var reason }
        && reason.StartsWith(CallerSavedPrefix, StringComparison.Ordinal);

    private static CallResultRegisterBindingResult BindStandaloneDeclaredFloatReturns(SemanticMethod method)
    {
        var blocksById = method.Blocks.ToDictionary(b => b.Id);
        var predecessors = new Dictionary<int, List<int>>();
        foreach (var blk in method.Blocks)
        {
            foreach (var succ in SemanticReachability.Successors(blk))
            {
                if (!predecessors.TryGetValue(succ, out var list))
                {
                    predecessors[succ] = list = [];
                }

                list.Add(blk.Id);
            }
        }

        var statementOverrides = new Dictionary<(int BlockId, int Index), SemanticStatement?>();
        var retypedLocals = new Dictionary<int, TypeConstraint>();
        var nextLocalId = HfaReturnUseFolding.NextLocalId(method);
        var bound = 0;

        SemanticStatement GetCurrentStatement(int blockId, int index) =>
            statementOverrides.TryGetValue((blockId, index), out var overridden) && overridden is not null
                ? overridden
                : blocksById[blockId].Statements[index];

        bool IsRemoved(int blockId, int index) =>
            statementOverrides.TryGetValue((blockId, index), out var overridden) && overridden is null;

        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (IsRemoved(block.Id, index))
                {
                    continue;
                }

                if (GetCurrentStatement(block.Id, index) is not SemanticStatement.Expression
                    {
                        Value: SemanticExpression.Call call
                    } callStmt
                    || DeclaredFloatWidth(call.Type) is not { } floatWidth)
                {
                    continue;
                }

                var floatType = new TypeConstraint.Float(floatWidth, call.Evidence);
                SemanticExpression.Local? carrier = null;
                var startScanIndex = index + 1;

                if (index + 1 < block.Statements.Length
                    && !IsRemoved(block.Id, index + 1)
                    && GetCurrentStatement(block.Id, index + 1) is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local { PreferredName: "v0" } clobberLocal,
                        Value: var clobberRhs
                    }
                    && IsStandaloneV0Clobber(clobberRhs))
                {
                    carrier = clobberLocal with { Type = floatType };
                    statementOverrides[(block.Id, index)] = new SemanticStatement.Assign(carrier, call, callStmt.Evidence);
                    statementOverrides[(block.Id, index + 1)] = null;
                    retypedLocals[carrier.Id] = floatType;
                    startScanIndex = index + 2;
                    bound++;
                }

                // Scan dominated single-predecessor path for inline v0 clobber reads before next call or clobber.
                var pendingInlineReplacements = new List<(int BlockId, int Index, SemanticStatement Rewritten)>();
                var candidateCarrier = carrier ?? new SemanticExpression.Local(nextLocalId, "v0", floatType, call.Evidence);
                var seenCall = false;
                var visitedBlocks = new HashSet<int> { block.Id };
                var curBlockId = block.Id;
                var curIndex = startScanIndex;

                while (!seenCall && blocksById.TryGetValue(curBlockId, out var curBlock))
                {
                    for (; curIndex < curBlock.Statements.Length && !seenCall; curIndex++)
                    {
                        if (IsRemoved(curBlockId, curIndex))
                        {
                            continue;
                        }

                        var stmt = GetCurrentStatement(curBlockId, curIndex);
                        if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var rhs }
                            && IsStandaloneAnyClobber(rhs))
                        {
                            seenCall = true;
                            break;
                        }

                        var replacedInStmt = 0;
                        var nextStmt = RewriteInlineV0InStatement(stmt, candidateCarrier, ref seenCall, ref replacedInStmt);
                        if (replacedInStmt > 0)
                        {
                            pendingInlineReplacements.Add((curBlockId, curIndex, nextStmt));
                        }

                        if (stmt is SemanticStatement.Branch { TargetBlock: var nextBlockId })
                        {
                            if (!seenCall
                                && curBlock.ExceptionSuccessors.IsDefaultOrEmpty
                                && predecessors.TryGetValue(nextBlockId, out var nextPreds)
                                && nextPreds.Count == 1
                                && visitedBlocks.Add(nextBlockId))
                            {
                                curBlockId = nextBlockId;
                                curIndex = 0;
                                goto ContinueNextBlock;
                            }

                            seenCall = true;
                            break;
                        }

                        if (stmt is SemanticStatement.ConditionalBranch or SemanticStatement.IndirectBranch
                            or SemanticStatement.Return or SemanticStatement.Throw)
                        {
                            seenCall = true;
                            break;
                        }
                    }

                    break;
                ContinueNextBlock:
                    ;
                }

                if (pendingInlineReplacements.Count > 0)
                {
                    if (carrier is null)
                    {
                        carrier = candidateCarrier;
                        nextLocalId++;
                        statementOverrides[(block.Id, index)] = new SemanticStatement.Assign(carrier, call, callStmt.Evidence);
                        bound++;
                    }

                    foreach (var (repBlockId, repIdx, repStmt) in pendingInlineReplacements)
                    {
                        statementOverrides[(repBlockId, repIdx)] = repStmt;
                    }
                }
            }
        }

        if (bound == 0)
        {
            return new CallResultRegisterBindingResult(method, 0);
        }

        var rebuiltBlocks = new List<SemanticBlock>(method.Blocks.Count);
        foreach (var blk in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(blk.Statements.Length);
            var blkChanged = false;
            for (var i = 0; i < blk.Statements.Length; i++)
            {
                if (statementOverrides.TryGetValue((blk.Id, i), out var ov))
                {
                    blkChanged = true;
                    if (ov is not null)
                    {
                        builder.Add(RetypeLocalRefs(ov, retypedLocals));
                    }

                    continue;
                }

                var retyped = RetypeLocalRefs(blk.Statements[i], retypedLocals);
                blkChanged |= !ReferenceEquals(retyped, blk.Statements[i]);
                builder.Add(retyped);
            }

            rebuiltBlocks.Add(blkChanged ? blk with { Statements = builder.ToImmutable() } : blk);
        }

        return new CallResultRegisterBindingResult(SemanticReachability.WithBlocks(method, rebuiltBlocks), bound);
    }

    private static SemanticStatement RetypeLocalRefs(SemanticStatement stmt, Dictionary<int, TypeConstraint> retyped)
    {
        if (retyped.Count == 0)
        {
            return stmt;
        }

        return SemanticExpressionMap.Map(
            stmt,
            expr => expr is SemanticExpression.Local loc
                && retyped.TryGetValue(loc.Id, out var newType)
                && !Equals(loc.Type, newType)
                    ? loc with { Type = newType }
                    : expr);
    }

    private static SemanticStatement RewriteInlineV0InStatement(
        SemanticStatement stmt,
        SemanticExpression.Local replacement,
        ref bool seenCall,
        ref int replacedCount)
    {
        switch (stmt)
        {
            case SemanticStatement.Assign assign:
            {
                var nextTarget = RewriteInlineV0InTarget(assign.Target, replacement, ref seenCall, ref replacedCount);
                var nextValue = RewriteInlineV0InExpr(assign.Value, replacement, ref seenCall, ref replacedCount);
                return !ReferenceEquals(nextTarget, assign.Target) || !ReferenceEquals(nextValue, assign.Value)
                    ? assign with { Target = nextTarget, Value = nextValue }
                    : stmt;
            }
            case SemanticStatement.Expression exprStmt:
            {
                var nextVal = RewriteInlineV0InExpr(exprStmt.Value, replacement, ref seenCall, ref replacedCount);
                return !ReferenceEquals(nextVal, exprStmt.Value)
                    ? exprStmt with { Value = nextVal }
                    : stmt;
            }
            case SemanticStatement.Return { Value: { } retVal } ret:
            {
                var nextRet = RewriteInlineV0InExpr(retVal, replacement, ref seenCall, ref replacedCount);
                return !ReferenceEquals(nextRet, retVal)
                    ? ret with { Value = nextRet }
                    : stmt;
            }
            case SemanticStatement.ConditionalBranch cond:
            {
                var nextCond = RewriteInlineV0InExpr(cond.Condition, replacement, ref seenCall, ref replacedCount);
                return !ReferenceEquals(nextCond, cond.Condition)
                    ? cond with { Condition = nextCond }
                    : stmt;
            }
            case SemanticStatement.StoreIntrinsic store:
            {
                var nextArgs = RewriteInlineV0InArgs(store.Arguments, replacement, ref seenCall, ref replacedCount);
                return !nextArgs.SequenceEqual(store.Arguments)
                    ? store with { Arguments = nextArgs }
                    : stmt;
            }
            default:
                return stmt;
        }
    }

    private static SemanticExpression RewriteInlineV0InTarget(
        SemanticExpression target,
        SemanticExpression.Local replacement,
        ref bool seenCall,
        ref int replacedCount) => target switch
    {
        SemanticExpression.Field { Receiver: { } r } f =>
            RewriteInlineV0InExpr(r, replacement, ref seenCall, ref replacedCount) is var nr && !ReferenceEquals(nr, r)
                ? f with { Receiver = nr }
                : target,
        SemanticExpression.ArrayElement ae => RewriteInlineV0InArrayElement(ae, replacement, ref seenCall, ref replacedCount),
        _ => target
    };

    private static SemanticExpression RewriteInlineV0InExpr(
        SemanticExpression expr,
        SemanticExpression.Local replacement,
        ref bool seenCall,
        ref int replacedCount)
    {
        if (seenCall)
        {
            return expr;
        }

        if (IsStandaloneV0Clobber(expr))
        {
            replacedCount++;
            return replacement;
        }

        switch (expr)
        {
            case SemanticExpression.Call call:
            {
                var nextRecv = call.Receiver is { } r
                    ? RewriteInlineV0InExpr(r, replacement, ref seenCall, ref replacedCount)
                    : null;
                var nextArgs = RewriteInlineV0InArgs(call.Arguments, replacement, ref seenCall, ref replacedCount);
                seenCall = true;
                return !ReferenceEquals(nextRecv, call.Receiver) || !nextArgs.SequenceEqual(call.Arguments)
                    ? call with { Receiver = nextRecv, Arguments = nextArgs }
                    : expr;
            }
            case SemanticExpression.NewObject created:
            {
                var nextArgs = RewriteInlineV0InArgs(created.Arguments, replacement, ref seenCall, ref replacedCount);
                seenCall = true;
                return !nextArgs.SequenceEqual(created.Arguments)
                    ? created with { Arguments = nextArgs }
                    : expr;
            }
            case SemanticExpression.RuntimeIntrinsic intr:
            {
                var nextArgs = RewriteInlineV0InArgs(intr.Arguments, replacement, ref seenCall, ref replacedCount);
                if (intr.CallsResolvedMethod
                    || intr.Operation is not null
                    || intr.Name.StartsWith("call.", StringComparison.Ordinal))
                {
                    seenCall = true;
                }

                return !nextArgs.SequenceEqual(intr.Arguments)
                    ? intr with { Arguments = nextArgs }
                    : expr;
            }
            case SemanticExpression.Await:
            {
                seenCall = true;
                return expr;
            }
            case SemanticExpression.Unary u:
            {
                var nextOp = RewriteInlineV0InExpr(u.Operand, replacement, ref seenCall, ref replacedCount);
                return !ReferenceEquals(nextOp, u.Operand) ? u with { Operand = nextOp } : expr;
            }
            case SemanticExpression.Binary b:
            {
                var nextL = RewriteInlineV0InExpr(b.Left, replacement, ref seenCall, ref replacedCount);
                var nextR = RewriteInlineV0InExpr(b.Right, replacement, ref seenCall, ref replacedCount);
                return !ReferenceEquals(nextL, b.Left) || !ReferenceEquals(nextR, b.Right)
                    ? b with { Left = nextL, Right = nextR }
                    : expr;
            }
            case SemanticExpression.Field { Receiver: { } r } f:
            {
                var nextR = RewriteInlineV0InExpr(r, replacement, ref seenCall, ref replacedCount);
                return !ReferenceEquals(nextR, r) ? f with { Receiver = nextR } : expr;
            }
            case SemanticExpression.ArrayElement ae:
                return RewriteInlineV0InArrayElement(ae, replacement, ref seenCall, ref replacedCount);
            default:
                return expr;
        }
    }

    private static SemanticExpression RewriteInlineV0InArrayElement(
        SemanticExpression.ArrayElement ae,
        SemanticExpression.Local replacement,
        ref bool seenCall,
        ref int replacedCount)
    {
        var nextArr = RewriteInlineV0InExpr(ae.Array, replacement, ref seenCall, ref replacedCount);
        var nextIdx = RewriteInlineV0InExpr(ae.Index, replacement, ref seenCall, ref replacedCount);
        var nextSec = ae.Second is { } s ? RewriteInlineV0InExpr(s, replacement, ref seenCall, ref replacedCount) : null;
        var nextExtra = ae.ExtraIndices.IsDefaultOrEmpty
            ? ae.ExtraIndices
            : RewriteInlineV0InArgs(ae.ExtraIndices, replacement, ref seenCall, ref replacedCount);
        return !ReferenceEquals(nextArr, ae.Array)
            || !ReferenceEquals(nextIdx, ae.Index)
            || !ReferenceEquals(nextSec, ae.Second)
            || !nextExtra.SequenceEqual(ae.ExtraIndices)
                ? ae with { Array = nextArr, Index = nextIdx, Second = nextSec, ExtraIndices = nextExtra }
                : ae;
    }

    private static ImmutableArray<SemanticExpression> RewriteInlineV0InArgs(
        ImmutableArray<SemanticExpression> args,
        SemanticExpression.Local replacement,
        ref bool seenCall,
        ref int replacedCount)
    {
        if (args.IsDefaultOrEmpty)
        {
            return args;
        }

        ImmutableArray<SemanticExpression>.Builder? builder = null;
        for (var i = 0; i < args.Length; i++)
        {
            var next = RewriteInlineV0InExpr(args[i], replacement, ref seenCall, ref replacedCount);
            if (!ReferenceEquals(next, args[i]))
            {
                builder ??= args.ToBuilder();
                builder[i] = next;
            }
        }

        return builder is null ? args : builder.ToImmutable();
    }

    private static CallResultRegisterBindingResult BindStandaloneFloatConsumedUnknownCalls(SemanticMethod method)
    {
        var bound = 0;
        var rebuiltBlocks = new List<SemanticBlock>(method.Blocks.Count);

        foreach (var block in method.Blocks)
        {
            var builder = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var blockChanged = false;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                if (i + 1 < block.Statements.Length
                    && block.Statements[i] is SemanticStatement.Expression
                    {
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "call.unknown" } unknownCall
                    } exprStmt
                    && block.Statements[i + 1] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local clobberLocal,
                        Value: var clobberVal
                    }
                    && IsStandaloneGenericClobber(clobberVal)
                    && IsExclusivelyFloatConsumed(method, clobberLocal.Id))
                {
                    builder.Add(new SemanticStatement.Assign(clobberLocal, unknownCall, exprStmt.Evidence));
                    i++; // Skip the clobber assignment
                    blockChanged = true;
                    bound++;
                    continue;
                }

                builder.Add(block.Statements[i]);
            }

            rebuiltBlocks.Add(blockChanged ? block with { Statements = builder.ToImmutable() } : block);
        }

        return bound == 0
            ? new CallResultRegisterBindingResult(method, 0)
            : new CallResultRegisterBindingResult(SemanticReachability.WithBlocks(method, rebuiltBlocks), bound);
    }

    private static bool IsExclusivelyFloatConsumed(SemanticMethod method, int localId)
    {
        var hasFloatUse = false;
        var hasNonFloatUse = false;

        void InspectExpr(SemanticExpression expr, TypeConstraint? expectedType)
        {
            if (expr is SemanticExpression.Local loc && loc.Id == localId)
            {
                if (expectedType is not null && DeclaredFloatWidth(expectedType) is not null)
                {
                    hasFloatUse = true;
                }
                else
                {
                    hasNonFloatUse = true;
                }

                return;
            }

            switch (expr)
            {
                case SemanticExpression.Call call:
                    if (call.Receiver is { } r)
                    {
                        InspectExpr(r, null);
                    }

                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        var paramType = !call.ParameterTypes.IsDefault && i < call.ParameterTypes.Length
                            ? call.ParameterTypes[i]
                            : null;
                        InspectExpr(call.Arguments[i], paramType);
                    }

                    break;
                case SemanticExpression.NewObject created:
                    for (var i = 0; i < created.Arguments.Length; i++)
                    {
                        var paramType = !created.ParameterTypes.IsDefault && i < created.ParameterTypes.Length
                            ? created.ParameterTypes[i]
                            : null;
                        InspectExpr(created.Arguments[i], paramType);
                    }

                    break;
                case SemanticExpression.Binary bin:
                {
                    var isFloatBin = bin.Operator is "+f" or "-f" or "*f" or "/f" or "%f" or "compare.f"
                        || DeclaredFloatWidth(bin.Type) is not null
                        || DeclaredFloatWidth(bin.Left.Type) is not null
                        || DeclaredFloatWidth(bin.Right.Type) is not null;
                    var childExpected = isFloatBin ? new TypeConstraint.Float(64, bin.Evidence) : null;
                    InspectExpr(bin.Left, childExpected);
                    InspectExpr(bin.Right, childExpected);
                    break;
                }
                case SemanticExpression.Unary un:
                {
                    var childExpected = DeclaredFloatWidth(un.Type) is not null ? un.Type : null;
                    InspectExpr(un.Operand, childExpected);
                    break;
                }
                default:
                    foreach (var child in SemanticExpressionWalk.Children(expr))
                    {
                        InspectExpr(child, null);
                    }

                    break;
            }
        }

        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            switch (stmt)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var tid }, Value: var rhs } when tid == localId:
                    if (!IsStandaloneGenericClobber(rhs))
                    {
                        return false;
                    }

                    break;
                case SemanticStatement.Assign assign:
                    if (assign.Target is not SemanticExpression.Local)
                    {
                        InspectExpr(assign.Target, null);
                    }

                    InspectExpr(assign.Value, assign.Target.Type);
                    break;
                case SemanticStatement.Return { Value: { } retVal }:
                    InspectExpr(retVal, method.ReturnType);
                    break;
                default:
                    foreach (var root in SemanticExpressionWalk.Roots(stmt))
                    {
                        InspectExpr(root, null);
                    }

                    break;
            }
        }

        return hasFloatUse && !hasNonFloatUse;
    }
}
