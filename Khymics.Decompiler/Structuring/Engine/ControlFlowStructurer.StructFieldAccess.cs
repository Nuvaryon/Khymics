using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

public sealed partial class ControlFlowStructurer
{
    /// <summary>
    /// 结构化终态的私有/不可访问值类型字段降级（ECMA-335 字段可见性 + ECMA-334 §9.4.1 确定性赋值）：
    /// <list type="number">
    /// <item>单字段值类型实参归并：<c>Callee(dt._dateData)</c>（被调形参正是该值类型 <c>DateTime</c>）直接收回 <c>Callee(dt)</c>；</item>
    /// <item>已确定赋值的左值接收者上的不可访问字段写：<c>ready._b = 42</c> 降级为 <c>Unsafe.Add(ref Unsafe.As&lt;S, F&gt;(ref ready), idx) = 42</c>，
    /// 未确定赋值的局部（如 <c>uninit._a = 7</c>）保持字段写以避免 CS0165；</item>
    /// <item>不可访问字段读：直接可取 <c>ref</c> 的已赋值左值原地发射 <c>Unsafe.As</c> / <c>Unsafe.Add</c>；无条件求值位置上的静态/只读/右值接收者
    /// （如 <c>Guid.Empty._a</c>）先拷入临时局部再取 <c>ref</c>（避免 CS0199），短路条件右臂等有条件求值位置绝不跨越条件外提。</item>
    /// </list>
    /// </summary>
    private static StructuredStatement.Block LowerInaccessibleStructFields(
        StructuredStatement.Block body,
        StructuredResugaringContext context)
    {
        if (context.FieldLookup is not IDeclaredFieldAccessibility accessibility || context.FieldLookup is not { } lookup)
        {
            return body;
        }

        var callerType = context.Semantic.Method.DeclaringType;
        if (!ContainsInaccessibleStructField(body, lookup, accessibility, callerType))
        {
            return body;
        }

        var coreLib = SemanticLayoutHelper.CoreLibAssembly(context.Semantic, lookup);
        var unsafeType = new TypeKey(coreLib, "System.Runtime.CompilerServices", "Unsafe");
        var pointerSize = (lookup as IAbiLayoutClassifier)?.PointerSize ?? 8;
        var nextLocalId = StructuredExpressionWalk.All(body)
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .Concat(context.Semantic.Locals.Symbols.Keys)
            .DefaultIfEmpty(0)
            .Max() + 1;

        var walker = new InaccessibleStructFieldLowerer(
            lookup,
            accessibility,
            lookup as IInitOnlyFieldLookup,
            callerType,
            coreLib,
            unsafeType,
            pointerSize,
            nextLocalId);
        return walker.RewriteBlock(body, new DefState());
    }

    private static bool ContainsInaccessibleStructField(
        StructuredStatement.Block body,
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility accessibility,
        TypeKey callerType)
    {
        foreach (var expr in StructuredExpressionWalk.All(body))
        {
            if (expr is SemanticExpression.Field { IsStatic: false, Key: var fk }
                && !IsAccessibleField(fk, callerType, accessibility)
                && lookup.IsValueType(fk.DeclaringType, callerType) == true)
            {
                return true;
            }
        }

        return false;
    }

    internal static bool IsAccessibleField(
        FieldKey field,
        TypeKey callerType,
        IDeclaredFieldAccessibility accessibility)
    {
        if (TypeKey.SameDefinition(field.DeclaringType, callerType))
        {
            return true;
        }

        if (field.DeclaringType.Assembly == callerType.Assembly
            && field.DeclaringType.Namespace == callerType.Namespace
            && callerType.Name.StartsWith(field.DeclaringType.Name + "+", StringComparison.Ordinal))
        {
            return true;
        }

        if (accessibility.FieldAccessMask(field.DeclaringType, field.Name) is not { } rawMask)
        {
            return true;
        }

        var mask = rawMask & 0x7;
        return field.DeclaringType.Assembly == callerType.Assembly
            ? mask is 3 or 5 or 6
            : mask == 6;
    }

    private sealed class DefState
    {
        public HashSet<int> AssignedLocals { get; }
        public Dictionary<int, HashSet<string>> AssignedFields { get; }

        public DefState()
        {
            AssignedLocals = [];
            AssignedFields = [];
        }

        private DefState(HashSet<int> locals, Dictionary<int, HashSet<string>> fields)
        {
            AssignedLocals = [.. locals];
            AssignedFields = fields.ToDictionary(kv => kv.Key, kv => new HashSet<string>(kv.Value, StringComparer.Ordinal));
        }

        public DefState Clone() => new(AssignedLocals, AssignedFields);

        public void IntersectWith(DefState other)
        {
            AssignedLocals.IntersectWith(other.AssignedLocals);
            foreach (var key in AssignedFields.Keys.ToList())
            {
                if (!other.AssignedFields.TryGetValue(key, out var otherSet))
                {
                    AssignedFields.Remove(key);
                    continue;
                }

                AssignedFields[key].IntersectWith(otherSet);
                if (AssignedFields[key].Count == 0)
                {
                    AssignedFields.Remove(key);
                }
            }
        }
    }

    private sealed class InaccessibleStructFieldLowerer(
        IInstanceFieldLookup lookup,
        IDeclaredFieldAccessibility accessibility,
        IInitOnlyFieldLookup? initOnly,
        TypeKey callerType,
        string coreLib,
        TypeKey unsafeType,
        int pointerSize,
        int initialNextLocalId)
    {
        private int _nextLocalId = initialNextLocalId;

        public StructuredStatement.Block RewriteBlock(StructuredStatement.Block block, DefState state)
        {
            var changed = false;
            var output = new List<StructuredStatement>(block.Statements.Length);
            foreach (var stmt in block.Statements)
            {
                var pre = new List<StructuredStatement>();
                var rewritten = RewriteStatement(stmt, state, pre);
                if (pre.Count > 0)
                {
                    changed = true;
                    output.AddRange(pre);
                }

                changed |= !ReferenceEquals(rewritten, stmt);
                output.Add(rewritten);
            }

            return changed ? StructuredStatementFactory.Block(output) : block;
        }

        private StructuredStatement RewriteStatement(
            StructuredStatement stmt,
            DefState state,
            List<StructuredStatement> hoistTarget)
        {
            switch (stmt)
            {
                case StructuredStatement.Semantic semantic:
                {
                    var nextSem = RewriteSemanticStatement(semantic.Statement, state, hoistTarget, allowHoist: true);
                    AdvanceDefState(semantic.Statement, state);
                    return ReferenceEquals(nextSem, semantic.Statement) ? stmt : semantic with { Statement = nextSem };
                }

                case StructuredStatement.Block inner:
                    return RewriteBlock(inner, state);

                case StructuredStatement.If branch:
                {
                    var nextCond = RewriteExpression(branch.Condition, state, hoistTarget, allowHoist: true);
                    AdvanceExprOutArgs(branch.Condition, state);
                    var thenState = state.Clone();
                    var nextThen = RewriteBlock(branch.Then, thenState);
                    if (branch.Else is { } els)
                    {
                        var elseState = state.Clone();
                        var nextElse = RewriteBlock(els, elseState);
                        var thenCompletes = StructuredContinuation.CanCompleteNormally(nextThen);
                        var elseCompletes = StructuredContinuation.CanCompleteNormally(nextElse);
                        if (thenCompletes && elseCompletes)
                        {
                            thenState.IntersectWith(elseState);
                            CopyState(thenState, state);
                        }
                        else if (thenCompletes)
                        {
                            CopyState(thenState, state);
                        }
                        else if (elseCompletes)
                        {
                            CopyState(elseState, state);
                        }

                        return ReferenceEquals(nextCond, branch.Condition) && ReferenceEquals(nextThen, branch.Then) && ReferenceEquals(nextElse, els)
                            ? stmt
                            : branch with { Condition = nextCond, Then = nextThen, Else = nextElse };
                    }

                    return ReferenceEquals(nextCond, branch.Condition) && ReferenceEquals(nextThen, branch.Then)
                        ? stmt
                        : branch with { Condition = nextCond, Then = nextThen };
                }

                case StructuredStatement.While loop:
                {
                    var nextCond = RewriteExpression(loop.Condition, state, hoistTarget, allowHoist: false);
                    var bodyState = state.Clone();
                    var nextBody = RewriteBlock(loop.Body, bodyState);
                    return ReferenceEquals(nextCond, loop.Condition) && ReferenceEquals(nextBody, loop.Body)
                        ? stmt
                        : loop with { Condition = nextCond, Body = nextBody };
                }

                case StructuredStatement.DoWhile loop:
                {
                    var bodyState = state.Clone();
                    var nextBody = RewriteBlock(loop.Body, bodyState);
                    var nextCond = RewriteExpression(loop.Condition, bodyState, hoistTarget, allowHoist: false);
                    CopyState(bodyState, state);
                    return ReferenceEquals(nextBody, loop.Body) && ReferenceEquals(nextCond, loop.Condition)
                        ? stmt
                        : loop with { Body = nextBody, Condition = nextCond };
                }

                case StructuredStatement.For loop:
                {
                    var nextInit = (SemanticStatement.Assign)RewriteSemanticStatement(loop.Initializer, state, hoistTarget, allowHoist: true);
                    AdvanceDefState(loop.Initializer, state);
                    var extraInitsChanged = false;
                    var extraInits = loop.ExtraInitializers;
                    if (!extraInits.IsDefaultOrEmpty)
                    {
                        var b = extraInits.ToBuilder();
                        for (var i = 0; i < b.Count; i++)
                        {
                            var ni = (SemanticStatement.Assign)RewriteSemanticStatement(b[i], state, hoistTarget, allowHoist: true);
                            extraInitsChanged |= !ReferenceEquals(ni, b[i]);
                            AdvanceDefState(b[i], state);
                            b[i] = ni;
                        }

                        if (extraInitsChanged)
                        {
                            extraInits = b.ToImmutable();
                        }
                    }

                    var nextCond = RewriteExpression(loop.Condition, state, hoistTarget, allowHoist: false);
                    var bodyState = state.Clone();
                    var nextBody = RewriteBlock(loop.Body, bodyState);
                    var nextIter = (SemanticStatement.Assign)RewriteSemanticStatement(loop.Iterator, bodyState, hoistTarget, allowHoist: false);
                    var extraItersChanged = false;
                    var extraIters = loop.ExtraIterators;
                    if (!extraIters.IsDefaultOrEmpty)
                    {
                        var b = extraIters.ToBuilder();
                        for (var i = 0; i < b.Count; i++)
                        {
                            var ni = (SemanticStatement.Assign)RewriteSemanticStatement(b[i], bodyState, hoistTarget, allowHoist: false);
                            extraItersChanged |= !ReferenceEquals(ni, b[i]);
                            b[i] = ni;
                        }

                        if (extraItersChanged)
                        {
                            extraIters = b.ToImmutable();
                        }
                    }

                    return ReferenceEquals(nextInit, loop.Initializer)
                        && !extraInitsChanged
                        && ReferenceEquals(nextCond, loop.Condition)
                        && ReferenceEquals(nextBody, loop.Body)
                        && ReferenceEquals(nextIter, loop.Iterator)
                        && !extraItersChanged
                        ? stmt
                        : loop with
                        {
                            Initializer = nextInit,
                            ExtraInitializers = extraInits,
                            Condition = nextCond,
                            Body = nextBody,
                            Iterator = nextIter,
                            ExtraIterators = extraIters
                        };
                }

                case StructuredStatement.ForEach loop:
                {
                    var nextColl = RewriteExpression(loop.Collection, state, hoistTarget, allowHoist: true);
                    var bodyState = state.Clone();
                    if (loop.Item is { } item)
                    {
                        bodyState.AssignedLocals.Add(item.Id);
                    }

                    var nextBody = RewriteBlock(loop.Body, bodyState);
                    return ReferenceEquals(nextColl, loop.Collection) && ReferenceEquals(nextBody, loop.Body)
                        ? stmt
                        : loop with { Collection = nextColl, Body = nextBody };
                }

                case StructuredStatement.Using scope:
                {
                    var nextInit = RewriteExpression(scope.Initializer, state, hoistTarget, allowHoist: true);
                    state.AssignedLocals.Add(scope.Resource.Id);
                    var nextBody = RewriteBlock(scope.Body, state);
                    return ReferenceEquals(nextInit, scope.Initializer) && ReferenceEquals(nextBody, scope.Body)
                        ? stmt
                        : scope with { Initializer = nextInit, Body = nextBody };
                }

                case StructuredStatement.Switch sw:
                {
                    var nextSel = RewriteExpression(sw.Selector, state, hoistTarget, allowHoist: true);
                    AdvanceExprOutArgs(sw.Selector, state);
                    var casesChanged = false;
                    var casesBuilder = sw.Cases.ToBuilder();
                    for (var i = 0; i < casesBuilder.Count; i++)
                    {
                        var armState = state.Clone();
                        var nb = RewriteBlock(casesBuilder[i].Body, armState);
                        if (!ReferenceEquals(nb, casesBuilder[i].Body))
                        {
                            casesChanged = true;
                            casesBuilder[i] = casesBuilder[i] with { Body = nb };
                        }
                    }

                    var defState = state.Clone();
                    var nextDef = RewriteBlock(sw.Default, defState);
                    return ReferenceEquals(nextSel, sw.Selector) && !casesChanged && ReferenceEquals(nextDef, sw.Default)
                        ? stmt
                        : sw with
                        {
                            Selector = nextSel,
                            Cases = casesChanged ? casesBuilder.ToImmutable() : sw.Cases,
                            Default = nextDef
                        };
                }

                case StructuredStatement.Try guarded:
                {
                    var bodyState = state.Clone();
                    var nextBody = RewriteBlock(guarded.Body, bodyState);
                    var nextHandler = RewriteBlock(guarded.Handler, state.Clone());
                    var catchesChanged = false;
                    var catches = guarded.Catches;
                    if (!catches.IsDefaultOrEmpty)
                    {
                        var b = catches.ToBuilder();
                        for (var i = 0; i < b.Count; i++)
                        {
                            var cs = state.Clone();
                            if (b[i].Exception is { } ex)
                            {
                                cs.AssignedLocals.Add(ex.Id);
                            }

                            var nf = b[i].Filter is { } flt ? RewriteExpression(flt, cs, hoistTarget, allowHoist: false) : null;
                            var nb = RewriteBlock(b[i].Body, cs);
                            if (!ReferenceEquals(nf, b[i].Filter) || !ReferenceEquals(nb, b[i].Body))
                            {
                                catchesChanged = true;
                                b[i] = b[i] with { Filter = nf, Body = nb };
                            }
                        }

                        if (catchesChanged)
                        {
                            catches = b.ToImmutable();
                        }
                    }

                    var nextFin = guarded.Finally is { } fin ? RewriteBlock(fin, state.Clone()) : null;
                    return ReferenceEquals(nextBody, guarded.Body)
                        && ReferenceEquals(nextHandler, guarded.Handler)
                        && !catchesChanged
                        && ReferenceEquals(nextFin, guarded.Finally)
                        ? stmt
                        : guarded with
                        {
                            Body = nextBody,
                            Handler = nextHandler,
                            Catches = catches,
                            Finally = nextFin
                        };
                }

                default:
                    return stmt;
            }
        }

        private SemanticStatement RewriteSemanticStatement(
            SemanticStatement stmt,
            DefState state,
            List<StructuredStatement> hoistTarget,
            bool allowHoist)
        {
            switch (stmt)
            {
                case SemanticStatement.Assign assign:
                {
                    var nextTarget = RewriteLvalueTarget(assign.Target, state, hoistTarget, allowHoist);
                    var nextValue = RewriteExpression(assign.Value, state, hoistTarget, allowHoist);
                    return ReferenceEquals(nextTarget, assign.Target) && ReferenceEquals(nextValue, assign.Value)
                        ? stmt
                        : assign with { Target = nextTarget, Value = nextValue };
                }

                case SemanticStatement.Expression exprStmt:
                {
                    var nextVal = RewriteExpression(exprStmt.Value, state, hoistTarget, allowHoist);
                    return ReferenceEquals(nextVal, exprStmt.Value) ? stmt : exprStmt with { Value = nextVal };
                }

                case SemanticStatement.Return { Value: { } retVal } retStmt:
                {
                    var nextVal = RewriteExpression(retVal, state, hoistTarget, allowHoist);
                    return ReferenceEquals(nextVal, retVal) ? stmt : retStmt with { Value = nextVal };
                }

                case SemanticStatement.Throw thrStmt:
                {
                    var nextVal = RewriteExpression(thrStmt.Value, state, hoistTarget, allowHoist);
                    return ReferenceEquals(nextVal, thrStmt.Value) ? stmt : thrStmt with { Value = nextVal };
                }

                case SemanticStatement.ConditionalBranch condBr:
                {
                    var nextCond = RewriteExpression(condBr.Condition, state, hoistTarget, allowHoist);
                    return ReferenceEquals(nextCond, condBr.Condition) ? stmt : condBr with { Condition = nextCond };
                }

                case SemanticStatement.StoreIntrinsic store:
                {
                    var nextArgs = RewriteArguments(store.Arguments, default, state, hoistTarget, allowHoist);
                    return nextArgs.Equals(store.Arguments) ? stmt : store with { Arguments = nextArgs };
                }

                default:
                    return stmt;
            }
        }

        private SemanticExpression RewriteLvalueTarget(
            SemanticExpression target,
            DefState state,
            List<StructuredStatement> hoistTarget,
            bool allowHoist)
        {
            if (target is SemanticExpression.Field { IsStatic: false, Receiver: { } recv, Key: var fk } fieldTarget)
            {
                var nextRecv = RewriteLvalueTarget(recv, state, hoistTarget, allowHoist);
                if (!IsAccessibleField(fk, callerType, accessibility)
                    && TryResolveStructFieldLayout(fk, fieldTarget.Type, out var structKey, out var fieldTypeKey, out var offset, out var elemSize)
                    && IsWritableRefTarget(nextRecv, state))
                {
                    return BuildUnsafeFieldAccess(nextRecv, structKey, fieldTypeKey, offset, elemSize, fieldTarget.Evidence);
                }

                return ReferenceEquals(nextRecv, recv) ? target : fieldTarget with { Receiver = nextRecv };
            }

            if (target is SemanticExpression.ArrayElement arrElem)
            {
                var nextArr = RewriteExpression(arrElem.Array, state, hoistTarget, allowHoist);
                var nextIdx = RewriteExpression(arrElem.Index, state, hoistTarget, allowHoist);
                var nextSec = arrElem.Second is { } sec ? RewriteExpression(sec, state, hoistTarget, allowHoist) : null;
                var nextExt = arrElem.ExtraIndices.IsDefaultOrEmpty
                    ? arrElem.ExtraIndices
                    : RewriteArguments(arrElem.ExtraIndices, default, state, hoistTarget, allowHoist);
                return ReferenceEquals(nextArr, arrElem.Array)
                    && ReferenceEquals(nextIdx, arrElem.Index)
                    && ReferenceEquals(nextSec, arrElem.Second)
                    && nextExt.Equals(arrElem.ExtraIndices)
                    ? target
                    : arrElem with { Array = nextArr, Index = nextIdx, Second = nextSec, ExtraIndices = nextExt };
            }

            if (target is SemanticExpression.Dereference deref)
            {
                var nextPtr = RewriteExpression(deref.Pointer, state, hoistTarget, allowHoist);
                return ReferenceEquals(nextPtr, deref.Pointer) ? target : deref with { Pointer = nextPtr };
            }

            return target;
        }

        private SemanticExpression RewriteExpression(
            SemanticExpression expr,
            DefState state,
            List<StructuredStatement> hoistTarget,
            bool allowHoist)
        {
            switch (expr)
            {
                case SemanticExpression.Field { IsStatic: false, Receiver: { } recv, Key: var fk } fieldRead:
                {
                    var nextRecv = RewriteExpression(recv, state, hoistTarget, allowHoist);
                    if (!IsAccessibleField(fk, callerType, accessibility)
                        && TryResolveStructFieldLayout(fk, fieldRead.Type, out var structKey, out var fieldTypeKey, out var offset, out var elemSize))
                    {
                        if (IsDirectReadableRefTarget(nextRecv, state))
                        {
                            return BuildUnsafeFieldAccess(nextRecv, structKey, fieldTypeKey, offset, elemSize, fieldRead.Evidence);
                        }

                        if (allowHoist && nextRecv is not SemanticExpression.Local)
                        {
                            var tempType = new TypeConstraint.ManagedValue(structKey, nextRecv.Evidence);
                            var tempLocal = new SemanticExpression.Local(_nextLocalId++, null, tempType, nextRecv.Evidence);
                            hoistTarget.Add(new StructuredStatement.Semantic(
                                new SemanticStatement.Assign(tempLocal, nextRecv, fieldRead.Evidence),
                                fieldRead.Evidence));
                            state.AssignedLocals.Add(tempLocal.Id);
                            return BuildUnsafeFieldAccess(tempLocal, structKey, fieldTypeKey, offset, elemSize, fieldRead.Evidence);
                        }
                    }

                    return ReferenceEquals(nextRecv, recv) ? expr : fieldRead with { Receiver = nextRecv };
                }

                case SemanticExpression.Binary { Operator: "&&" or "||" } shortCircuit:
                {
                    var nextLeft = RewriteExpression(shortCircuit.Left, state, hoistTarget, allowHoist);
                    var nextRight = RewriteExpression(shortCircuit.Right, state, hoistTarget, allowHoist: false);
                    return ReferenceEquals(nextLeft, shortCircuit.Left) && ReferenceEquals(nextRight, shortCircuit.Right)
                        ? expr
                        : shortCircuit with { Left = nextLeft, Right = nextRight };
                }

                case SemanticExpression.Binary bin:
                {
                    var nl = RewriteExpression(bin.Left, state, hoistTarget, allowHoist);
                    var nr = RewriteExpression(bin.Right, state, hoistTarget, allowHoist);
                    return ReferenceEquals(nl, bin.Left) && ReferenceEquals(nr, bin.Right)
                        ? expr
                        : bin with { Left = nl, Right = nr };
                }

                case SemanticExpression.Unary un:
                {
                    var no = RewriteExpression(un.Operand, state, hoistTarget, allowHoist);
                    return ReferenceEquals(no, un.Operand) ? expr : un with { Operand = no };
                }

                case SemanticExpression.Call call:
                {
                    var nextRecv = call.Receiver is { } r ? RewriteExpression(r, state, hoistTarget, allowHoist) : null;
                    var nextArgs = RewriteArguments(call.Arguments, call.ParameterTypes, state, hoistTarget, allowHoist);
                    return ReferenceEquals(nextRecv, call.Receiver) && nextArgs.Equals(call.Arguments)
                        ? expr
                        : call with { Receiver = nextRecv, Arguments = nextArgs };
                }

                case SemanticExpression.NewObject created:
                {
                    var nextArgs = RewriteArguments(created.Arguments, created.ParameterTypes, state, hoistTarget, allowHoist);
                    return nextArgs.Equals(created.Arguments) ? expr : created with { Arguments = nextArgs };
                }

                case SemanticExpression.NewArray arr:
                {
                    var nl = RewriteExpression(arr.Length, state, hoistTarget, allowHoist);
                    var ne = arr.ExtraLengths.IsDefaultOrEmpty
                        ? arr.ExtraLengths
                        : RewriteArguments(arr.ExtraLengths, default, state, hoistTarget, allowHoist);
                    var nel = arr.Elements.IsDefaultOrEmpty
                        ? arr.Elements
                        : RewriteArguments(arr.Elements, default, state, hoistTarget, allowHoist);
                    return ReferenceEquals(nl, arr.Length) && ne.Equals(arr.ExtraLengths) && nel.Equals(arr.Elements)
                        ? expr
                        : arr with { Length = nl, ExtraLengths = ne, Elements = nel };
                }

                case SemanticExpression.ArrayElement el:
                {
                    var na = RewriteExpression(el.Array, state, hoistTarget, allowHoist);
                    var ni = RewriteExpression(el.Index, state, hoistTarget, allowHoist);
                    var ns = el.Second is { } s ? RewriteExpression(s, state, hoistTarget, allowHoist) : null;
                    var nx = el.ExtraIndices.IsDefaultOrEmpty
                        ? el.ExtraIndices
                        : RewriteArguments(el.ExtraIndices, default, state, hoistTarget, allowHoist);
                    return ReferenceEquals(na, el.Array) && ReferenceEquals(ni, el.Index) && ReferenceEquals(ns, el.Second) && nx.Equals(el.ExtraIndices)
                        ? expr
                        : el with { Array = na, Index = ni, Second = ns, ExtraIndices = nx };
                }

                case SemanticExpression.Dereference deref:
                {
                    var np = RewriteExpression(deref.Pointer, state, hoistTarget, allowHoist);
                    return ReferenceEquals(np, deref.Pointer) ? expr : deref with { Pointer = np };
                }

                case SemanticExpression.AddressOf addr:
                {
                    var nt = RewriteExpression(addr.Target, state, hoistTarget, allowHoist);
                    return ReferenceEquals(nt, addr.Target) ? expr : addr with { Target = nt };
                }

                case SemanticExpression.Await aw:
                {
                    var ne = RewriteExpression(aw.Expression, state, hoistTarget, allowHoist);
                    return ReferenceEquals(ne, aw.Expression) ? expr : aw with { Expression = ne };
                }

                case SemanticExpression.RuntimeIntrinsic select when SemanticSubstitution.IsSelect(select.Name) && select.Arguments.Length == 3:
                {
                    var c = RewriteExpression(select.Arguments[0], state, hoistTarget, allowHoist);
                    var t = RewriteExpression(select.Arguments[1], state, hoistTarget, allowHoist: false);
                    var f = RewriteExpression(select.Arguments[2], state, hoistTarget, allowHoist: false);
                    return ReferenceEquals(c, select.Arguments[0]) && ReferenceEquals(t, select.Arguments[1]) && ReferenceEquals(f, select.Arguments[2])
                        ? expr
                        : select with { Arguments = [c, t, f] };
                }

                case SemanticExpression.RuntimeIntrinsic intrinsic:
                {
                    var na = RewriteArguments(intrinsic.Arguments, default, state, hoistTarget, allowHoist);
                    return na.Equals(intrinsic.Arguments) ? expr : intrinsic with { Arguments = na };
                }

                default:
                    return expr;
            }
        }

        private ImmutableArray<SemanticExpression> RewriteArguments(
            ImmutableArray<SemanticExpression> args,
            ImmutableArray<TypeConstraint> paramTypes,
            DefState state,
            List<StructuredStatement> hoistTarget,
            bool allowHoist)
        {
            if (args.IsDefaultOrEmpty)
            {
                return args;
            }

            var changed = false;
            var builder = args.ToBuilder();
            for (var i = 0; i < builder.Count; i++)
            {
                var arg = builder[i];
                if (!paramTypes.IsDefaultOrEmpty
                    && i < paramTypes.Length
                    && paramTypes[i] is TypeConstraint.ManagedValue { Type: var expectedStruct }
                    && arg is SemanticExpression.Field { IsStatic: false, Receiver: { } soleRecv, Key: var soleFk }
                    && !IsAccessibleField(soleFk, callerType, accessibility)
                    && TypeKey.SameDefinition(soleFk.DeclaringType, expectedStruct)
                    && IsSoleFullSpanField(soleFk, arg.Type))
                {
                    var nextSoleRecv = RewriteExpression(soleRecv, state, hoistTarget, allowHoist);
                    builder[i] = nextSoleRecv;
                    changed = true;
                    continue;
                }

                var nextArg = RewriteExpression(arg, state, hoistTarget, allowHoist);
                if (!ReferenceEquals(nextArg, arg))
                {
                    builder[i] = nextArg;
                    changed = true;
                }
            }

            return changed ? builder.ToImmutable() : args;
        }

        private bool IsSoleFullSpanField(FieldKey fk, TypeConstraint fieldType)
        {
            var structSize = lookup.UnboxedInstanceSize(fk.DeclaringType, callerType);
            if (lookup.ValueTypeInstanceFields(fk.DeclaringType, callerType) is not { Length: 1 } fields
                || !FieldKey.TokenCompatibleEquals(fields[0].Key, fk)
                || fields[0].Offset != 0)
            {
                return false;
            }

            if (structSize is { } sz && ByteSizeOf(fields[0].Type.GetType() == typeof(TypeConstraint.Unknown) ? fieldType : fields[0].Type) is { } fsz)
            {
                return sz == fsz;
            }

            return true;
        }

        private bool TryResolveStructFieldLayout(
            FieldKey fk,
            TypeConstraint fallbackType,
            out TypeKey structKey,
            out TypeKey fieldTypeKey,
            out long offset,
            out int elemByteSize)
        {
            structKey = fk.DeclaringType;
            fieldTypeKey = default;
            offset = -1;
            elemByteSize = 0;

            if (lookup.IsValueType(structKey, callerType) != true)
            {
                return false;
            }

            TypeConstraint effectiveFieldType = fallbackType;
            if (lookup.ValueTypeInstanceFields(structKey, callerType) is { IsDefaultOrEmpty: false } vFields)
            {
                foreach (var vf in vFields)
                {
                    if (vf.Key.Name == fk.Name)
                    {
                        offset = vf.Offset;
                        if (vf.Type is not TypeConstraint.Unknown)
                        {
                            effectiveFieldType = vf.Type;
                        }

                        break;
                    }
                }
            }

            if (offset < 0 && lookup.InstanceFieldOffset(structKey, fk, callerType) is { } directOff)
            {
                offset = directOff;
            }

            if (offset < 0
                || ByteSizeOf(effectiveFieldType) is not { } size
                || size <= 0
                || !TryGetTypeKey(effectiveFieldType, out fieldTypeKey))
            {
                return false;
            }

            elemByteSize = size;
            return true;
        }

        private int? ByteSizeOf(TypeConstraint type) =>
            type switch
            {
                TypeConstraint.Integer { Width: > 0 and var w } => (w + 7) / 8,
                TypeConstraint.Float { Width: > 0 and var w } => (w + 7) / 8,
                TypeConstraint.Enum { Underlying.Width: > 0 and var w } => (w + 7) / 8,
                TypeConstraint.ManagedReference or TypeConstraint.NativePointer or TypeConstraint.ManagedByRef => pointerSize,
                TypeConstraint.ManagedValue { Type: var vt } => lookup.UnboxedInstanceSize(vt, callerType),
                _ => null
            };

        private bool TryGetTypeKey(TypeConstraint type, out TypeKey key)
        {
            switch (type)
            {
                case TypeConstraint.Integer { Width: 1 }:
                    key = new TypeKey(coreLib, "System", "Boolean");
                    return true;
                case TypeConstraint.Integer { Width: 8, Signedness: Signedness.Signed }:
                    key = new TypeKey(coreLib, "System", "SByte");
                    return true;
                case TypeConstraint.Integer { Width: 8 }:
                    key = new TypeKey(coreLib, "System", "Byte");
                    return true;
                case TypeConstraint.Integer { Width: 16, IsCharacter: true }:
                    key = new TypeKey(coreLib, "System", "Char");
                    return true;
                case TypeConstraint.Integer { Width: 16, Signedness: Signedness.Unsigned }:
                    key = new TypeKey(coreLib, "System", "UInt16");
                    return true;
                case TypeConstraint.Integer { Width: 16 }:
                    key = new TypeKey(coreLib, "System", "Int16");
                    return true;
                case TypeConstraint.Integer { Width: 32, Signedness: Signedness.Unsigned }:
                    key = new TypeKey(coreLib, "System", "UInt32");
                    return true;
                case TypeConstraint.Integer { Width: 32 }:
                    key = new TypeKey(coreLib, "System", "Int32");
                    return true;
                case TypeConstraint.Integer { Width: 64, IsNativeInteger: true, Signedness: Signedness.Unsigned }:
                    key = new TypeKey(coreLib, "System", "UIntPtr");
                    return true;
                case TypeConstraint.Integer { Width: 64, IsNativeInteger: true }:
                    key = new TypeKey(coreLib, "System", "IntPtr");
                    return true;
                case TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned }:
                    key = new TypeKey(coreLib, "System", "UInt64");
                    return true;
                case TypeConstraint.Integer { Width: 64 }:
                    key = new TypeKey(coreLib, "System", "Int64");
                    return true;
                case TypeConstraint.Float { Width: 32 }:
                    key = new TypeKey(coreLib, "System", "Single");
                    return true;
                case TypeConstraint.Float { Width: 64 }:
                    key = new TypeKey(coreLib, "System", "Double");
                    return true;
                case TypeConstraint.Enum { Type: var ek }:
                    key = ek;
                    return true;
                case TypeConstraint.ManagedValue { Type: var vk }:
                    key = vk;
                    return true;
                case TypeConstraint.ManagedReference { Type: { } rk }:
                    key = rk;
                    return true;
                default:
                    key = default;
                    return false;
            }
        }

        private SemanticExpression.Call BuildUnsafeFieldAccess(
            SemanticExpression receiver,
            TypeKey structKey,
            TypeKey fieldTypeKey,
            long byteOffset,
            int elemByteSize,
            EvidenceSet evidence)
        {
            var fromRef = new TypeConstraint.ManagedByRef(structKey, evidence);
            var toRef = new TypeConstraint.ManagedByRef(fieldTypeKey, evidence);
            var asCall = new SemanticExpression.Call(
                new MethodKey(unsafeType, "As", GenericArity: 2, GenericArguments: [structKey, fieldTypeKey]),
                "Unsafe.As",
                null,
                [receiver],
                CallDispatch.Direct,
                toRef,
                evidence,
                [fromRef])
            {
                GenericArgumentsProven = true
            };

            if (byteOffset == 0)
            {
                return asCall;
            }

            var i32 = new TypeConstraint.Integer(32, Signedness.Signed, evidence);
            if (byteOffset % elemByteSize == 0 && byteOffset / elemByteSize <= int.MaxValue)
            {
                var elemIndex = (int)(byteOffset / elemByteSize);
                return new SemanticExpression.Call(
                    new MethodKey(unsafeType, "Add", GenericArity: 1, GenericArguments: [fieldTypeKey]),
                    "Unsafe.Add",
                    null,
                    [asCall, new SemanticExpression.Constant(elemIndex, i32, evidence)],
                    CallDispatch.Direct,
                    toRef,
                    evidence,
                    [toRef, i32])
                {
                    GenericArgumentsProven = true
                };
            }

            var nintType = new TypeConstraint.Integer(pointerSize * 8, Signedness.Signed, evidence) { IsNativeInteger = true };
            return new SemanticExpression.Call(
                new MethodKey(unsafeType, "AddByteOffset", GenericArity: 1, GenericArguments: [fieldTypeKey]),
                "Unsafe.AddByteOffset",
                null,
                [asCall, new SemanticExpression.Constant(byteOffset, nintType, evidence)],
                CallDispatch.Direct,
                toRef,
                evidence,
                [toRef, nintType])
            {
                GenericArgumentsProven = true
            };
        }

        private bool IsWritableRefTarget(SemanticExpression expr, DefState state) =>
            expr switch
            {
                SemanticExpression.Local loc => state.AssignedLocals.Contains(loc.Id),
                SemanticExpression.Parameter { Index: -1 } => true,
                SemanticExpression.Parameter param =>
                    param.Type is not TypeConstraint.ManagedByRef { Direction: ByRefDirection.In },
                SemanticExpression.ArrayElement => true,
                SemanticExpression.Call { Type: TypeConstraint.ManagedByRef } => true,
                SemanticExpression.Field { IsStatic: false, Receiver: { } r, Key: var k } =>
                    IsAccessibleField(k, callerType, accessibility)
                    && initOnly?.IsInitOnly(k) != true
                    && (r.Type is TypeConstraint.ManagedReference || IsWritableRefTarget(r, state)),
                _ => false
            };

        private bool IsDirectReadableRefTarget(SemanticExpression expr, DefState state) =>
            IsWritableRefTarget(expr, state);

        private void AdvanceDefState(SemanticStatement stmt, DefState state)
        {
            if (stmt is SemanticStatement.Assign assign)
            {
                if (assign.Target is SemanticExpression.Local loc
                    && assign.Value is not SemanticExpression.RuntimeIntrinsic { Name: "Uninitialized", Arguments.IsEmpty: true })
                {
                    state.AssignedLocals.Add(loc.Id);
                }
                else if (assign.Target is SemanticExpression.Field
                         {
                             IsStatic: false,
                             Receiver: SemanticExpression.Local structLoc,
                             Key: var fk
                         })
                {
                    if (!state.AssignedFields.TryGetValue(structLoc.Id, out var set))
                    {
                        set = new HashSet<string>(StringComparer.Ordinal);
                        state.AssignedFields[structLoc.Id] = set;
                    }

                    set.Add(fk.Name);
                    if (lookup.ValueTypeInstanceFields(fk.DeclaringType, callerType) is { IsDefaultOrEmpty: false } allFields
                        && allFields.All(vf => set.Contains(vf.Key.Name)))
                    {
                        state.AssignedLocals.Add(structLoc.Id);
                    }
                }
            }

            foreach (var root in SemanticExpressionWalk.Roots(stmt))
            {
                AdvanceExprOutArgs(root, state);
            }
        }

        private static void AdvanceExprOutArgs(SemanticExpression expr, DefState state)
        {
            foreach (var node in SemanticExpressionWalk.All(expr))
            {
                switch (node)
                {
                    case SemanticExpression.Call { ParameterTypes.IsDefaultOrEmpty: false } call:
                        for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                        {
                            if (call.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out }
                                && UnwrapRefArg(call.Arguments[i]) is SemanticExpression.Local outLoc)
                            {
                                state.AssignedLocals.Add(outLoc.Id);
                            }
                        }

                        break;
                    case SemanticExpression.NewObject { ParameterTypes.IsDefaultOrEmpty: false } no:
                        for (var i = 0; i < no.Arguments.Length && i < no.ParameterTypes.Length; i++)
                        {
                            if (no.ParameterTypes[i] is TypeConstraint.ManagedByRef { Direction: ByRefDirection.Out }
                                && UnwrapRefArg(no.Arguments[i]) is SemanticExpression.Local outLoc)
                            {
                                state.AssignedLocals.Add(outLoc.Id);
                            }
                        }

                        break;
                }
            }

            static SemanticExpression UnwrapRefArg(SemanticExpression arg) =>
                arg switch
                {
                    SemanticExpression.AddressOf ao => ao.Target,
                    SemanticExpression.Unary { Operator: "out" or "ref" or "&" or "address_of" or "byref" } u => u.Operand,
                    _ => arg
                };
        }

        private static void CopyState(DefState from, DefState to)
        {
            to.AssignedLocals.Clear();
            to.AssignedLocals.UnionWith(from.AssignedLocals);
            to.AssignedFields.Clear();
            foreach (var (k, v) in from.AssignedFields)
            {
                to.AssignedFields[k] = new HashSet<string>(v, StringComparer.Ordinal);
            }
        }
    }
}
