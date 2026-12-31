using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

public sealed record ArrayElementTypeCheckFoldingResult(SemanticMethod Method, int Folded);

// A covariant array store can absorb its runtime check only when both paths
// agree on the exception and the checked operands reach the actual write.
internal sealed class ArrayStoreFacts
{
    private const string Mismatch = "ArrayTypeMismatchException";
    private readonly int _bytes;
    private readonly long _elementClass;
    private readonly FrameSlotFacts _frame;
    private readonly ExclusiveCopyFacts _copies;
    private readonly IInstanceFieldLookup? _fields;
    private readonly TypeKey _context;
    private readonly bool _isStaticMethod;
    private readonly HashSet<int> _nonWordDefinitions = [];
    private readonly Dictionary<int, (int Block, int Index, SemanticExpression Value)> _singleDefSites = [];
    private readonly Dictionary<int, List<SemanticExpression>> _localDefinitions = [];
    private readonly HashSet<int> _addressTakenLocals = [];
    private readonly ArrayBoundsFacts _bounds;
    private bool _usedSharedHeaderLoads;

    private ArrayStoreFacts(SemanticMethod method, int bytes, long elementClass, IInstanceFieldLookup? fields)
    {
        _bytes = bytes;
        _elementClass = elementClass;
        _frame = new(method, bytes);
        _copies = new(method, _frame);
        _bounds = new(method, _frame.Cfg.Blocks, ManagedArrayType.LayoutFor(bytes));
        _fields = fields;
        _context = method.Method.DeclaringType;
        _isStaticMethod = method.IsStatic;
        foreach (var block in method.Blocks.Where(b => _frame.Reachable(b.Id)))
        for (var idx = 0; idx < block.Statements.Length; idx++)
        {
            var stmt = block.Statements[idx];
            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Local addrLocal })
                    _addressTakenLocals.Add(addrLocal.Id);
            }
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var rhs })
            {
                if (!Word(local.Type))
                    _nonWordDefinitions.Add(local.Id);
                if (_frame.DefinedOnce(local.Id))
                    _singleDefSites[local.Id] = (block.Id, idx, rhs);
                if (!_localDefinitions.TryGetValue(local.Id, out var defs))
                    _localDefinitions[local.Id] = defs = [];
                defs.Add(rhs);
            }
        }
    }

    internal static ArrayElementTypeCheckFoldingResult SolveAndCollapse(
        SemanticMethod method,
        IAbiLayoutClassifier? abi = null,
        long? elementClassOffset = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (elementClassOffset is not > 0) return new(method, 0);
        var stores = Solve(method, SemanticLayoutHelper.ResolvePointerSize(method, null, abi), elementClassOffset.Value);
        return stores.Folded == 0 ? stores
            : stores with { Method = EmptyBranchCollapse.FoldTrivialBranches(stores.Method).Method };
    }

    internal static ArrayElementTypeCheckFoldingResult Solve(SemanticMethod method, int bytes, long elementClass,
        IInstanceFieldLookup? fields = null)
    {
        if (bytes is not (4 or 8) || elementClass % bytes != 0) return new(method, 0);
        ArrayStoreFacts? facts = null;
        var blocks = method.Blocks.ToDictionary(b => b.Id);
        var exits = new Dictionary<int, int>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var removed = new HashSet<(int Block, int Index)>();
        var solvedChecks = 0;
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || branch.TrueBlock == branch.FalseBlock
                || !NullTestFacts.TryRead(branch.Condition, out var result, out var nullTrue))
                continue;
            var failure = nullTrue ? branch.TrueBlock : branch.FalseBlock;
            var success = nullTrue ? branch.FalseBlock : branch.TrueBlock;
            if (!ExceptionPathFacts.TryProtectedThrow(failure, blocks, Mismatch, out var region, out var thrown))
            {
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ARRAYSTORE") == "1")
                    Console.Error.WriteLine($"[arraystore] B{block.Id} fail=B{failure} TryProtectedThrow=false");
                continue;
            }
            facts ??= new(method, bytes, elementClass, fields);
            if (facts._frame.Cfg.HasUnresolvedIndirectBranch)
            {
                if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ARRAYSTORE") == "1")
                    Console.Error.WriteLine($"[arraystore] B{block.Id} HasUnresolvedIndirectBranch=true");
                return new(method, 0);
            }
            var guards = new Dictionary<int, int>();
            HashSet<(int Block, int Index)> sites = [];
            SemanticBlock? access = null;
            var reachOk = facts._frame.Reachable(block.Id);
            var privOk = reachOk && facts.PrivateFailureWrites(failure);
            var proveOk = privOk && facts.Prove(block, result, success, thrown, region, guards, out sites, out access);
            if (Environment.GetEnvironmentVariable("IL2CPP_TRACE_ARRAYSTORE") == "1" && !proveOk)
                Console.Error.WriteLine($"[arraystore] B{block.Id} reach={reachOk} priv={privOk} prove={proveOk}");
            if (!proveOk
                || exits.ContainsKey(block.Id) || guards.ContainsKey(block.Id)
                || guards.Any(p => exits.TryGetValue(p.Key, out var target) && target != p.Value)
                || (access is not null
                    && rewritten.TryGetValue(access.Id, out var existingAccess)
                    && !existingAccess.ExceptionSuccessors.SequenceEqual(access.ExceptionSuccessors))) continue;
            if (access is not null) rewritten[access.Id] = access;
            foreach (var pair in guards) exits[pair.Key] = pair.Value;
            exits[block.Id] = success;
            removed.UnionWith(sites);
            solvedChecks++;
        }

        var updated = method;
        if (solvedChecks > 0)
        {
            foreach (var id in removed.Select(site => site.Block).Concat(exits.Keys).Distinct())
            {
                var block = rewritten.GetValueOrDefault(id, blocks[id]);
                var statements = block.Statements;
                if (exits.TryGetValue(id, out var success))
                    statements = statements.SetItem(statements.Length - 1,
                        new SemanticStatement.Branch(success, statements[^1].Evidence));
                rewritten[id] = block with
                {
                    Statements = [.. statements.Where((_, i) => !removed.Contains((id, i)))]
                };
            }

            updated = SemanticReachability.KeepReachable(method, rewritten);
            updated = PruneDeadCheckedHeaderLoads(updated, elementClass, bytes);
            updated = DeadLocalElimination.DropUnusedPureLoads(DeadLocalElimination.DropUnusedPureLoads(updated));
        }

        // 递归深入内联多块 Lambda 闭包图（如回调中的 `new object[] { a, b }` 协变检查）
        var lambdaFolded = 0;
        var withLambdas = SemanticExpressionMap.Map(updated, expr =>
        {
            if (expr is SemanticExpression.Lambda { Graph: { Blocks.Count: >= 2 } lambdaGraph } lambda)
            {
                var inner = Solve(lambdaGraph, bytes, elementClass, fields);
                if (inner.Folded > 0)
                {
                    lambdaFolded += inner.Folded;
                    var collapsedInner = EmptyBranchCollapse.FoldTrivialBranches(inner.Method).Method;
                    return lambda with { Graph = collapsedInner };
                }
            }

            return expr;
        });

        return solvedChecks + lambdaFolded == 0
            ? new(method, 0)
            : new(withLambdas, solvedChecks + lambdaFolded);
    }

    // Exceptional successors may read locals written on the failing path.
    // Only definitions private to the validated exception chain can disappear.
    private bool PrivateFailureWrites(int failure)
    {
        var path = new HashSet<int>();
        var writes = new HashSet<int>();
        while (path.Add(failure) && _frame.Cfg.Blocks.TryGetValue(failure, out var block))
        {
            foreach (var statement in block.Statements)
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local })
                    writes.Add(local.Id);
            if (block.Statements.LastOrDefault() is not SemanticStatement.Branch next) break;
            failure = next.TargetBlock;
        }
        return writes.All(id => _frame.DefinedOnce(id) && _copies.OnlyReadIn(id, path));
    }

    private bool Prove(SemanticBlock split, SemanticExpression result, int success,
        ExceptionPathFacts thrown, SemanticBlock region, Dictionary<int, int> guards,
        out HashSet<(int Block, int Index)> sites, out SemanticBlock? access)
    {
        sites = [];
        access = null;
        var plan = new ExclusiveCopyFacts.Plan(_copies, split.Id, WordOrBool);
        var use = (Block: split.Id, Index: split.Statements.Length - 1);
        if (!Consume(ref result, ref use, plan, sites))
            return false;

        SemanticExpression value;
        SemanticExpression target;
        bool provenIsInst;
        if (result is SemanticExpression.RuntimeIntrinsic { Arguments.Length: >= 2, IsTailCall: false } call
            && call.Operation == RuntimeOperation.IsInst
            && RuntimeOperandFacts.TryTypeTest(call, _frame.Definitions, out var callVal, out var callTarget, ignoreLiveFloatRegisters: true)
            && ValueOperand(callVal))
        {
            value = callVal;
            provenIsInst = true;
            var savedUse = use;
            if (TryLoad(ref callTarget, ref use, _elementClass, plan, sites)
                && TryLoad(ref callTarget, ref use, 0, plan, sites)
                && Register(callTarget)
                && ManagedArrayType.TryElement(callTarget.Type, out var rawElemType)
                && ArrayAddressing.RefineValueElement(rawElemType, _fields, _context, _bytes) is TypeConstraint.ManagedReference)
            {
                target = callTarget;
            }
            else
            {
                use = savedUse;
                if (!TryConsumeStaticTypeKey(callTarget, ref use, plan, sites, out var staticElemKey)
                    || !TryIdentifyExactTargetArrayOnSuccess(success, region, value, staticElemKey, use, out target))
                {
                    return false;
                }
            }
        }
        else if (result is SemanticExpression.Unary
            {
                Operator: "as" or "is",
                Operand: var unaryVal,
                Type: TypeConstraint.ManagedReference { Type: { } unaryElemKey }
            }
            && ValueOperand(unaryVal)
            && TryIdentifyExactTargetArrayOnSuccess(success, region, unaryVal, unaryElemKey, use, out target))
        {
            value = unaryVal;
            provenIsInst = true;
        }
        else
        {
            return false;
        }

        if (!plan.Complete) return false;
        sites.UnionWith(plan.Copies);
        if (!ReachesTest(use, split, region, target, value, success, guards, sites)
            || !ReachesStore(success, split.Id, region, target, value, provenIsInst, guards, out access))
            return false;
        TryAbsorbNullOrZeroBypassGuard(use, success, region, value, guards);
        return true;
    }

    private bool TryConsumeStaticTypeKey(
        SemanticExpression operand,
        ref (int Block, int Index) use,
        ExclusiveCopyFacts.Plan plan,
        HashSet<(int Block, int Index)> sites,
        out TypeKey typeKey)
    {
        typeKey = default;
        var resolved = operand;
        if (operand is SemanticExpression.Local local && Word(local.Type))
        {
            if (Consume(ref resolved, ref use, plan, sites))
            {
                // exclusive single-use TypeInfo local consumed
            }
            else if (_singleDefSites.TryGetValue(local.Id, out var defSite)
                && _frame.Available(defSite.Block, defSite.Index, use.Block, use.Index))
            {
                resolved = defSite.Value;
            }
        }

        var token = UnwrapValueWrapper(resolved);
        if (RuntimeTypeHandleFacts.InitializedClass(token) is { } initKlass)
        {
            token = UnwrapValueWrapper(initKlass);
        }

        if (token is SemanticExpression.RuntimeIntrinsic { Arguments.IsDefaultOrEmpty: false } indexed
            && indexed.Arguments.All(a => SemanticConstants.TryInt64(a, out _)))
        {
            token = indexed with { Arguments = [] };
        }

        if (token is SemanticExpression.RuntimeIntrinsic intrinsic
            && BoxingFacts.TypeOf(intrinsic) is { } parsed)
        {
            typeKey = parsed;
            return true;
        }

        return false;
    }

    /// <summary>
    /// 当上游 <see cref="RuntimeStructureFolding"/> 已将精确分配数组的 <c>array-&gt;klass-&gt;element_class</c> 代数化简为 <c>typeof(ElemType)</c>、
    /// 或 <see cref="RuntimeHelperCallFolding"/> 已将 <c>IsInst(v, typeof(ElemType))</c> 化简为 <c>v as ElemType</c> 时，
    /// 从成功分支首条 <c>ArrayElement</c> 写入逆向唯一锚定目标数组，并严格证明该数组在检查点必非空且运行时精确元素类型等于 <paramref name="testedElemKey"/>。
    /// </summary>
    private bool TryIdentifyExactTargetArrayOnSuccess(
        int startId,
        SemanticBlock region,
        SemanticExpression value,
        TypeKey testedElemKey,
        (int Block, int Index) checkUse,
        out SemanticExpression targetArray)
    {
        targetArray = default!;
        var visited = new HashSet<int>();
        var id = startId;
        while (visited.Add(id) && _frame.Cfg.Blocks.TryGetValue(id, out var block))
        {
            var sameRegion = ExceptionPathFacts.SameHandlers(region, block, _frame.Cfg.Blocks);
            if (!sameRegion && !block.ExceptionSuccessors.IsDefaultOrEmpty)
                return false;

            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement element } write)
                {
                    if (StoreArray(element) is not { } basis || !Register(basis) || !ValueOperand(write.Value))
                        return false;

                    var candidate = Source(basis);
                    if (!Register(candidate)
                        || !ManagedArrayType.TryElement(candidate.Type, out var elemConstraint)
                        || ArrayAddressing.RefineValueElement(elemConstraint, _fields, _context, _bytes)
                            is not TypeConstraint.ManagedReference { Type: { } storeElemKey }
                        || !SameElementTypeKey(storeElemKey, testedElemKey))
                    {
                        return false;
                    }

                    if (!IsExactArrayOriginAtCheck(candidate, testedElemKey, checkUse))
                        return false;

                    targetArray = candidate;
                    return true;
                }

                if (stmt is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
                    break;

                if (stmt is not SemanticStatement.Assign { Target: SemanticExpression.Local local })
                    return false;

                if (MentionsValueLocal(value, local.Id))
                    return false;
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.Branch jump)
            {
                id = jump.TargetBlock;
                continue;
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch { Condition: SemanticExpression.Binary cmp } branch
                && _bounds.Resolve(block, cmp, branch.TrueBlock, branch.FalseBlock, out _, region) is { } nextBounds)
            {
                id = nextBounds;
                continue;
            }

            if (block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch preservedBranch)
            {
                if (IsCompatibleBoundsFailure(preservedBranch.TrueBlock, region))
                {
                    id = preservedBranch.FalseBlock;
                    continue;
                }

                if (IsCompatibleBoundsFailure(preservedBranch.FalseBlock, region))
                {
                    id = preservedBranch.TrueBlock;
                    continue;
                }
            }

            return false;
        }

        return false;
    }

    private static bool SameElementTypeKey(TypeKey a, TypeKey b) =>
        AccessPathFacts.SameType(a, b)
        || (TypeKey.SameDefinition(a, b) && !a.IsConstructed && !b.IsConstructed);

    private bool IsExactArrayOriginAtCheck(SemanticExpression candidate, TypeKey testedElemKey, (int Block, int Index) checkUse)
    {
        if (candidate is not SemanticExpression.Local arrLocal || _addressTakenLocals.Contains(arrLocal.Id))
            return false;

        if (_singleDefSites.TryGetValue(arrLocal.Id, out var defSite))
        {
            return IsExactNewArrayForElement(defSite.Value, testedElemKey)
                && _frame.Available(defSite.Block, defSite.Index, checkUse.Block, checkUse.Index);
        }

        var visited = new HashSet<int>();
        var pending = new Stack<int>();
        pending.Push(arrLocal.Id);
        var sawExactNewArray = false;
        while (pending.TryPop(out var localId))
        {
            if (!visited.Add(localId))
                continue;
            if (_addressTakenLocals.Contains(localId)
                || _nonWordDefinitions.Contains(localId)
                || !_localDefinitions.TryGetValue(localId, out var defs)
                || defs.Count == 0)
            {
                return false;
            }

            foreach (var rhs in defs)
            {
                var stripped = UnwrapValueWrapper(rhs);
                if (stripped is SemanticExpression.Local copiedLocal)
                {
                    pending.Push(copiedLocal.Id);
                    continue;
                }

                if (IsNullArrayInitializer(stripped))
                    continue;

                if (IsExactNewArrayForElement(stripped, testedElemKey))
                {
                    sawExactNewArray = true;
                    continue;
                }

                return false;
            }
        }

        return sawExactNewArray;
    }

    private bool IsExactNewArrayForElement(SemanticExpression expr, TypeKey testedElemKey) =>
        expr is SemanticExpression.NewArray newArr
        && ManagedArrayType.TryElement(newArr.Type, out var elemConstraint)
        && ArrayAddressing.RefineValueElement(elemConstraint, _fields, _context, _bytes)
            is TypeConstraint.ManagedReference { Type: { } allocElemKey }
        && SameElementTypeKey(allocElemKey, testedElemKey);

    private static bool IsNullArrayInitializer(SemanticExpression expr) =>
        expr is SemanticExpression.Constant { Value: null }
        || (SemanticConstants.TryInt64(expr, out var zero) && zero == 0)
        || expr is SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.IsDefaultOrEmpty: true };

    private bool Word(TypeConstraint type) => type is TypeConstraint.Unknown or TypeConstraint.ManagedReference
        or TypeConstraint.NativePointer || type is TypeConstraint.Integer integer && integer.Width == _bytes * 8;

    private bool WordOrBool(TypeConstraint type) => Word(type)
        || type is TypeConstraint.Integer { Width: 1 or 8 };

    private bool Register(SemanticExpression expression) => Word(expression.Type)
        && (expression is SemanticExpression.Parameter
            || expression is SemanticExpression.Local local && !_nonWordDefinitions.Contains(local.Id));

    private static bool Literal(SemanticExpression expression) =>
        expression is SemanticExpression.Constant
        {
            Value: string, Type: TypeConstraint.ManagedReference
            { Type: { Namespace: "System", Name: "String", IsConstructed: false } type }
        } && TypeKey.IsCoreLibAssembly(type.Assembly);

    private static bool ScalarConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant
        {
            Value: null or bool or char or sbyte or byte or short or ushort or int or uint or long or ulong or float or double
        };

    /// <summary>
    /// 装箱折叠（<see cref="ValueBoxFolding"/>）在协变检查之前已把 <c>Box(T, &amp;v)</c> 还原为值本身（标量参数/局部、结构体、枚举、
    /// <c>box</c> 一元包装或稳定接收者上的字段/内联 getter）。只要无副作用且与实际数组元素写入严格同源即可吸收类型检查。
    /// </summary>
    private bool ValueOperand(SemanticExpression expression) =>
        Register(expression)
        || Literal(expression)
        || ScalarConstant(expression)
        || expression is SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef }
        || expression is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef }
        || expression is SemanticExpression.Unary
            {
                Operator: "box" or "as" or "cast" or "zero_extend" or "sign_extend" or "truncate" or "float_convert" or "int_convert" or "uint_convert",
                Operand: var inner
            } && ValueOperand(inner)
        || expression is SemanticExpression.Field { Receiver: var fieldRecv }
            && (fieldRecv is null || PureValueRoot(fieldRecv))
        || expression is SemanticExpression.Call
            {
                InlinedAccessor: InlinedAccessorKind.Getter,
                Arguments.IsEmpty: true,
                Receiver: var getterRecv
            } && (getterRecv is null || PureValueRoot(getterRecv));

    private bool PureValueRoot(SemanticExpression expression) =>
        expression is SemanticExpression.Parameter { Type: not TypeConstraint.ManagedByRef } p && !_frame.MutableParameter(p.Index)
        || expression is SemanticExpression.Local { Type: not TypeConstraint.ManagedByRef };

    private bool Consume(ref SemanticExpression operand, ref (int Block, int Index) use,
        ExclusiveCopyFacts.Plan plan, HashSet<(int Block, int Index)> sites)
    {
        if (!WordOrBool(operand.Type)) return false;
        if (operand is not SemanticExpression.Local local) return true;
        if (!plan.Consume(local, use, out var origin)) return false;
        use = (origin.Block, origin.Index);
        operand = origin.Value;
        return sites.Add(use);
    }

    private bool TryLoad(ref SemanticExpression operand, ref (int Block, int Index) use, long offset,
        ExclusiveCopyFacts.Plan plan, HashSet<(int Block, int Index)> sites)
    {
        SemanticExpression resolvedOperand = operand;
        var usedSharedDef = false;
        if (!Consume(ref resolvedOperand, ref use, plan, sites))
        {
            if (operand is SemanticExpression.Local sharedLocal
                && Word(sharedLocal.Type)
                && _singleDefSites.TryGetValue(sharedLocal.Id, out var defSite)
                && _frame.Available(defSite.Block, defSite.Index, use.Block, use.Index))
            {
                resolvedOperand = defSite.Value;
                usedSharedDef = true;
            }
            else
            {
                return false;
            }
        }

        if (resolvedOperand is not SemanticExpression.RuntimeIntrinsic
                { Name: "load.unknown" or "load.compound", Arguments.Length: 1 or 2,
                    ArgumentRegisters.IsDefaultOrEmpty: true, MarksReference: false } load
            || !Fgs.FgsProtocolLifter.IsPlain(load)
            || FrameByteIntervals.IsVolatileOrAcquireLoad(load)
            || load.AccessWidth != 0 && load.AccessWidth != _bytes
            || (load.Arguments.Length == 1 ? offset != 0
                : !SemanticConstants.TryInt64(load.Arguments[1], out var actual) || actual != offset))
            return false;
        if (usedSharedDef)
        {
            _usedSharedHeaderLoads = true;
        }

        operand = load.Arguments[0];
        return true;
    }

    // The first header access must execute only on the path to this branch.
    // Do not remove an earlier definition reached by unrelated control flow.
    private bool ReachesTest((int Block, int Index) start, SemanticBlock split, SemanticBlock region,
        SemanticExpression targetArray, SemanticExpression testedValue, int success,
        Dictionary<int, int> guards, HashSet<(int Block, int Index)> sites)
    {
        var visited = new HashSet<int>();
        var (id, index) = start;
        var consumed = 0;
        var expectedArray = Source(targetArray);
        while (visited.Add(id) && _frame.Cfg.Blocks.TryGetValue(id, out var block))
        {
            var isHoistedGuard = id != split.Id
                && block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch guardBranch
                && TryMatchHoistedBypassGuard(id, block, guardBranch, split.Id, success, region, testedValue);
            if (!ExceptionPathFacts.SameHandlers(region, block, _frame.Cfg.Blocks)
                && !isHoistedGuard
                && !(block.ExceptionSuccessors.IsDefaultOrEmpty
                    && (block.Statements.LastOrDefault() is SemanticStatement.Branch
                        || id == split.Id
                            && block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch { Condition: var condition }
                            && ConditionEvaluation.CanDiscard(condition)))) return false;
            for (; index < block.Statements.Length - 1; index++)
            {
                if (sites.Contains((id, index)))
                {
                    consumed++;
                    continue;
                }

                // 连续多元素初始化（如 `array[0] = a; array[1] = b;`）中，`klass = load(array)` 常置于 `array[0] = a` 之前、
                // `elemClass = load(klass, 64)` 置于其后：中间对同一不可变头数组的无副作用元素写不改变 `array` 及其 `klass`。
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement elem, Value: var elemVal }
                    && StoreArray(elem) is { } elemBasis
                    && SameRegister(Source(elemBasis), expectedArray)
                    && elem.Indices.All(i => ArrayIndexFacts.Effects(i) == ConditionEffects.Registers)
                    && ValueOperand(elemVal))
                {
                    continue;
                }

                // LLVM 指令调度常将下标符号扩展等纯寄存器局部赋值（如 `x22 = i`）填进 `klass = load(array)` 与 `load(klass, 64)` 之间的访存延迟槽：
                // 只要该局部不覆盖被测数组/被测值/已消费的头读取局部、右值绝不抛异常且对异常处理器不可见，原位保留完全保义。
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local interLocal, Value: var interRhs }
                    && interLocal.Type is not TypeConstraint.ManagedByRef
                    && !SameRegister(interLocal, targetArray)
                    && !SameRegister(interLocal, expectedArray)
                    && !MentionsValueLocal(testedValue, interLocal.Id)
                    && !IsLocalLiveInHandlers(interLocal.Id, region)
                    && ConditionEvaluation.Analyze(interRhs) == ConditionEffects.Registers
                    && !sites.Any(s => _frame.Cfg.Blocks.TryGetValue(s.Block, out var sb)
                        && s.Index < sb.Statements.Length
                        && sb.Statements[s.Index] is SemanticStatement.Assign { Target: SemanticExpression.Local sl }
                        && sl.Id == interLocal.Id))
                {
                    continue;
                }

                return false;
            }
            if (id == split.Id) return consumed == sites.Count;
            if (isHoistedGuard)
            {
                guards[id] = success;
                id = split.Id;
                index = 0;
                continue;
            }
            if (block.Statements.LastOrDefault() is not SemanticStatement.Branch jump) return false;
            id = jump.TargetBlock;
            index = 0;
        }
        return false;
    }

    private bool ReachesStore(int id, int splitBlockId, SemanticBlock region, SemanticExpression array, SemanticExpression value,
        bool identified, Dictionary<int, int> guards, out SemanticBlock? access)
    {
        access = null;
        // Take a snapshot on the success edge. Other incoming edges may put a
        // different value (e.g. null) into the local used by the shared store.
        if (!identified && !ValueOperand(value)) return false;
        var expectedArray = identified ? Source(array) : array;
        var expectedValue = identified ? ValueSource(value) : value;
        var incoming = new Dictionary<int, SemanticExpression>();
        SemanticExpression ReadArray(SemanticExpression expression) =>
            !identified ? expression :
                expression is SemanticExpression.Local local && incoming.TryGetValue(local.Id, out var current)
                    ? current : Source(expression);
        SemanticExpression ReadValue(SemanticExpression expression) =>
            !identified ? expression :
                expression is SemanticExpression.Local local && incoming.TryGetValue(local.Id, out var current)
                    ? current : ValueSource(expression);

        var knownKlassLocals = new HashSet<int>();
        bool IsCheckedArrayHeaderLoad(SemanticExpression expr, long expectedDisp)
        {
            if (expr is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1 or 2,
                    ArgumentRegisters.IsDefaultOrEmpty: true,
                    MarksReference: false
                } hdrLoad
                || !Fgs.FgsProtocolLifter.IsPlain(hdrLoad)
                || FrameByteIntervals.IsVolatileOrAcquireLoad(hdrLoad)
                || (hdrLoad.AccessWidth != 0 && hdrLoad.AccessWidth != _bytes)
                || (hdrLoad.Arguments.Length == 1 ? expectedDisp != 0
                    : !SemanticConstants.TryInt64(hdrLoad.Arguments[1], out var disp) || disp != expectedDisp))
            {
                return false;
            }

            if (expectedDisp == 0)
            {
                return SameRegister(ReadArray(hdrLoad.Arguments[0]), expectedArray);
            }

            return hdrLoad.Arguments[0] is SemanticExpression.Local kl
                && (knownKlassLocals.Contains(kl.Id)
                    || (_singleDefSites.TryGetValue(kl.Id, out var kDef) && IsCheckedArrayHeaderLoad(kDef.Value, 0)));
        }

        var visited = new HashSet<int>();
        while (visited.Add(id) && _frame.Cfg.Blocks.TryGetValue(id, out var block))
        {
            if (access is not null && id == access.Id) block = access;
            var sameRegion = ExceptionPathFacts.SameHandlers(region, block, _frame.Cfg.Blocks);
            if (!sameRegion && !block.ExceptionSuccessors.IsDefaultOrEmpty) return false;
            if (!sameRegion)
            {
                foreach (var predId in _frame.Cfg.PredecessorsOf(block.Id))
                {
                    if (predId == splitBlockId || visited.Contains(predId)) continue;
                    if (!_frame.Cfg.Blocks.TryGetValue(predId, out var predBlock)
                        || !ExceptionPathFacts.SameHandlers(region, predBlock, _frame.Cfg.Blocks))
                        return false;
                }
            }
            var blockHasStore = block.Statements.Any(s => s is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement });
            for (var stmtIdx = 0; stmtIdx < block.Statements.Length; stmtIdx++)
            {
                var statement = block.Statements[stmtIdx];
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement element } write)
                {
                    var matchesOperands = (identified ? StoreArray(element) : element.Array) is { } basis
                        && Register(basis) && ValueOperand(write.Value)
                        && SameRegister(ReadArray(basis), expectedArray) && SameStoredValue(ReadValue(write.Value), expectedValue)
                        && element.Indices.All(i => ArrayIndexFacts.Effects(i) == ConditionEffects.Registers);
                    if (!matchesOperands) return false;
                    if (sameRegion) return true;
                    if (access is not null
                        || !block.ExceptionSuccessors.IsDefaultOrEmpty
                        || !CanInheritCheckedStoreHandlers(block, stmtIdx, region, splitBlockId, visited))
                        return false;
                    access = block with { ExceptionSuccessors = region.ExceptionSuccessors };
                    return true;
                }
                if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch) break;
                if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } copy
                    || local.Type is TypeConstraint.ManagedByRef
                    || SameRegister(local, array) || SameRegister(local, expectedArray)
                    || MentionsValueLocal(value, local.Id) || MentionsValueLocal(expectedValue, local.Id)
                    || IsLocalLiveInHandlers(local.Id, region))
                    return false;

                var rhs = copy.Value;
                SemanticExpression? trackedRhs = null;
                var validCopy = false;
                var wroteKlassLocal = false;
                var canDereferenceArrayHere = sameRegion || blockHasStore;

                // The header load already dereferenced this array on the checked
                // edge. Its length, klass, and element_class cannot fault independently.
                if (identified && canDereferenceArrayHere && rhs is SemanticExpression.Field
                    { IsStatic: false, Key.Name: "Length", Receiver: { } owner, Type: TypeConstraint.Integer }
                    && ManagedArrayType.RankOf(owner.Type) > 0 && SameRegister(ReadArray(owner), expectedArray)
                    && local.Type is TypeConstraint.Integer)
                {
                    trackedRhs = rhs;
                    validCopy = true;
                }
                else if (identified && canDereferenceArrayHere && Word(local.Type) && IsCheckedArrayHeaderLoad(rhs, 0))
                {
                    validCopy = true;
                    wroteKlassLocal = true;
                }
                else if (identified && canDereferenceArrayHere && Word(local.Type) && IsCheckedArrayHeaderLoad(rhs, _elementClass))
                {
                    validCopy = true;
                }
                else if (ConditionEvaluation.Analyze(rhs) == ConditionEffects.Registers)
                {
                    validCopy = true;
                    if (identified
                        && ValueOperand(rhs)
                        && !(Word(rhs.Type) && !Word(local.Type)))
                    {
                        trackedRhs = ReadValue(rhs);
                    }
                }

                if (wroteKlassLocal)
                    knownKlassLocals.Add(local.Id);
                else
                    knownKlassLocals.Remove(local.Id);

                if (!validCopy) return false;
                foreach (var staleKey in incoming
                    .Where(pair => pair.Key != local.Id && MentionsValueLocal(pair.Value, local.Id))
                    .Select(pair => pair.Key)
                    .ToArray())
                {
                    incoming.Remove(staleKey);
                }

                if (trackedRhs is not null)
                    incoming[local.Id] = trackedRhs;
                else
                    incoming.Remove(local.Id);
            }
            if (block.Statements.LastOrDefault() is SemanticStatement.Branch jump)
            {
                id = jump.TargetBlock;
                continue;
            }
            // Ask for a range proof on the checked edge. Commit both
            // guards together, after the actual store consumes the operands.
            if (access is null
                && block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch { Condition: SemanticExpression.Binary comparison } branch
                && _bounds.Resolve(block, comparison, branch.TrueBlock, branch.FalseBlock, out access, region) is { } next)
            {
                guards[id] = next;
                id = next;
                continue;
            }

            // 当越界检查因归纳指针变换或受保护尾随语句暂未被消去时，保留越界检查本身不动，仍可在其不抛异常分支上消除冗余的协变类型检查。
            if (access is null
                && block.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch boundsBranch
                && TryStepPreservedBoundsGuard(block, boundsBranch, region, expectedArray, ReadArray, out var preservedNext))
            {
                id = preservedNext;
                continue;
            }

            return false;
        }
        return false;
    }

    private bool TryStepPreservedBoundsGuard(
        SemanticBlock guardBlock,
        SemanticStatement.ConditionalBranch branch,
        SemanticBlock region,
        SemanticExpression expectedArray,
        Func<SemanticExpression, SemanticExpression> readArray,
        out int nonThrowingNext)
    {
        nonThrowingNext = default;
        if (branch.TrueBlock == branch.FalseBlock
            || !IsSideEffectFreeBoundsCondition(branch.Condition, expectedArray, readArray)
            || !ExceptionPathFacts.SameHandlers(region, guardBlock, _frame.Cfg.Blocks))
        {
            return false;
        }

        if (IsCompatibleBoundsFailure(branch.TrueBlock, region))
        {
            nonThrowingNext = branch.FalseBlock;
            return true;
        }

        if (IsCompatibleBoundsFailure(branch.FalseBlock, region))
        {
            nonThrowingNext = branch.TrueBlock;
            return true;
        }

        return false;
    }

    private bool IsSideEffectFreeBoundsCondition(
        SemanticExpression condition,
        SemanticExpression expectedArray,
        Func<SemanticExpression, SemanticExpression> readArray)
    {
        if (ConditionEvaluation.CanDiscard(condition))
        {
            return true;
        }

        foreach (var node in SemanticExpressionWalk.All(condition))
        {
            switch (node)
            {
                case SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter:
                case SemanticExpression.Unary { Operator: "!" or "not" or "-" or "~" or "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert" }:
                case SemanticExpression.Binary { Operator: not ("/" or "%" or "/u" or "%u") }:
                    continue;
                case SemanticExpression.Field { IsStatic: false, Key.Name: "Length", Receiver: { } owner, Type: TypeConstraint.Integer }
                    when ManagedArrayType.RankOf(owner.Type) > 0 && SameRegister(readArray(owner), expectedArray):
                    continue;
                default:
                    return false;
            }
        }

        return true;
    }

    private bool IsCompatibleBoundsFailure(int failBlockId, SemanticBlock region) =>
        ExceptionPathFacts.TryProtectedThrow(failBlockId, _frame.Cfg.Blocks, "IndexOutOfRangeException", out var boundsRegion, out _)
        && (ExceptionPathFacts.SameHandlers(region, boundsRegion, _frame.Cfg.Blocks)
            || boundsRegion.ExceptionSuccessors.IsDefaultOrEmpty && region.ExceptionSuccessors.IsDefaultOrEmpty)
        && PrivateFailureWrites(failBlockId);

    private bool CanInheritCheckedStoreHandlers(
        SemanticBlock storeBlock,
        int storeIndex,
        SemanticBlock region,
        int splitBlockId,
        IReadOnlySet<int> visitedBlocks)
    {
        var nonThrowingTerminator = storeBlock.Statements[^1] switch
        {
            SemanticStatement.Branch => true,
            SemanticStatement.Return { Value: var rv } => rv is null || ConditionEvaluation.CanDiscard(rv),
            SemanticStatement.ConditionalBranch { Condition: var cond } => ConditionEvaluation.CanDiscard(cond),
            _ => false
        };
        if (!nonThrowingTerminator)
        {
            return false;
        }

        // storeIndex 之后的同块尾随语句若仅写异常处理器不可见的局部，且右值为纯寄存器运算或已解引用同一非空数组的头读取，
        // 则在 storeIndex 已验证并解引用该数组之后绝不可能独立抛出任何异常，整块继承 region 异常边严格保义。
        var writtenArray = storeBlock.Statements[storeIndex] is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement targetElem }
            && StoreArray(targetElem) is { } basis
            ? Source(basis)
            : null;
        var localKlassIds = new HashSet<int>();
        for (var pre = 0; pre < storeIndex; pre++)
        {
            if (writtenArray is not null
                && storeBlock.Statements[pre] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local kl,
                    Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var baseArg] } klLoad
                }
                && Fgs.FgsProtocolLifter.IsPlain(klLoad)
                && SameRegister(Source(baseArg), writtenArray))
            {
                localKlassIds.Add(kl.Id);
            }
        }

        bool IsNonThrowingTailValue(SemanticExpression expr) =>
            ConditionEvaluation.Analyze(expr) == ConditionEffects.Registers
            || expr is SemanticExpression.Field { IsStatic: true }
            || (!_isStaticMethod && expr is SemanticExpression.Field { IsStatic: false, Receiver: SemanticExpression.Parameter { Index: -1 } });

        for (var idx = storeIndex + 1; idx < storeBlock.Statements.Length - 1; idx++)
        {
            if (storeBlock.Statements[idx] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Field tailField,
                    Value: var fieldRhs
                })
            {
                var nonThrowingReceiver = tailField.IsStatic
                    || (!_isStaticMethod && tailField.Receiver is SemanticExpression.Parameter { Index: -1 })
                    || (writtenArray is not null && tailField.Receiver is { } fr && SameRegister(Source(fr), writtenArray));
                if (!nonThrowingReceiver || !IsNonThrowingTailValue(fieldRhs))
                {
                    return false;
                }

                continue;
            }

            if (storeBlock.Statements[idx] is not SemanticStatement.Assign { Target: SemanticExpression.Local tailLocal, Value: var tailRhs }
                || tailLocal.Type is TypeConstraint.ManagedByRef
                || IsLocalLiveInHandlers(tailLocal.Id, region))
            {
                return false;
            }

            var safeTail = IsNonThrowingTailValue(tailRhs);
            if (!safeTail && writtenArray is not null
                && tailRhs is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "load.unknown" or "load.compound",
                    Arguments.Length: 1 or 2,
                    ArgumentRegisters.IsDefaultOrEmpty: true,
                    MarksReference: false
                } hdr
                && Fgs.FgsProtocolLifter.IsPlain(hdr)
                && !FrameByteIntervals.IsVolatileOrAcquireLoad(hdr)
                && (hdr.AccessWidth == 0 || hdr.AccessWidth == _bytes))
            {
                if (hdr.Arguments.Length == 1 && SameRegister(Source(hdr.Arguments[0]), writtenArray))
                {
                    safeTail = true;
                    localKlassIds.Add(tailLocal.Id);
                }
                else if (hdr.Arguments.Length == 2
                    && SemanticConstants.TryInt64(hdr.Arguments[1], out var disp)
                    && disp == _elementClass
                    && hdr.Arguments[0] is SemanticExpression.Local klRef
                    && (localKlassIds.Contains(klRef.Id)
                        || (_singleDefSites.TryGetValue(klRef.Id, out var kSite)
                            && kSite.Value is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [var kArr] }
                            && SameRegister(Source(kArr), writtenArray))))
                {
                    safeTail = true;
                }
            }

            if (!safeTail)
            {
                return false;
            }
        }

        foreach (var predId in _frame.Cfg.PredecessorsOf(storeBlock.Id))
        {
            if (predId == splitBlockId || visitedBlocks.Contains(predId))
            {
                continue;
            }

            if (!_frame.Cfg.Blocks.TryGetValue(predId, out var predBlock)
                || !ExceptionPathFacts.SameHandlers(region, predBlock, _frame.Cfg.Blocks))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>
    /// 精确前向 CFG 活性分析：判断 <paramref name="localId"/> 在异常保护区 <paramref name="region"/> 的任何异常处理器入口是否处于活跃状态（在被覆写前可能被读取）。
    /// 只要处理器不可见该局部，成功边在真正执行数组越界检查/元素写入前的纯寄存器赋值绝不会观测到类型不匹配提前抛异常的差异。
    /// </summary>
    private bool IsLocalLiveInHandlers(int localId, SemanticBlock region)
    {
        if (region.ExceptionSuccessors.IsDefaultOrEmpty) return false;
        var worklist = new Queue<int>();
        var visited = new HashSet<int>();
        foreach (var handlerId in region.ExceptionSuccessors)
        {
            if (visited.Add(handlerId)) worklist.Enqueue(handlerId);
        }

        while (worklist.Count > 0)
        {
            var currentId = worklist.Dequeue();
            if (!_frame.Cfg.Blocks.TryGetValue(currentId, out var block)) continue;
            var killed = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local targetLocal } assign)
                {
                    if (MentionsValueLocal(assign.Value, localId)) return true;
                    if (targetLocal.Id == localId)
                    {
                        killed = true;
                        break;
                    }
                    continue;
                }

                if (SemanticExpressionWalk.All(stmt).Any(node => node is SemanticExpression.Local l && l.Id == localId)) return true;
            }

            if (killed) continue;
            foreach (var succ in _frame.Cfg.SuccessorsOf(currentId))
            {
                if (visited.Add(succ)) worklist.Enqueue(succ);
            }
            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                foreach (var eh in block.ExceptionSuccessors)
                {
                    if (visited.Add(eh)) worklist.Enqueue(eh);
                }
            }
        }

        return false;
    }

    private bool TryMatchHoistedBypassGuard(
        int predId,
        SemanticBlock predBlock,
        SemanticStatement.ConditionalBranch predBranch,
        int checkEntryBlock,
        int success,
        SemanticBlock region,
        SemanticExpression value)
    {
        if (guardsContainsConflict(predId)
            || (!ExceptionPathFacts.SameHandlers(region, predBlock, _frame.Cfg.Blocks)
                && !predBlock.ExceptionSuccessors.IsDefaultOrEmpty)
            || _frame.Cfg.PredecessorsOf(checkEntryBlock).Length != 1)
        {
            return false;
        }

        bool zeroToSuccess;
        if (predBranch.TrueBlock == success && predBranch.FalseBlock == checkEntryBlock)
            zeroToSuccess = true;
        else if (predBranch.FalseBlock == success && predBranch.TrueBlock == checkEntryBlock)
            zeroToSuccess = false;
        else
            return false;

        return TryMatchZeroOrNullTest(predBranch.Condition, out var testedSubject, out var isZeroWhenTrue)
            && isZeroWhenTrue == zeroToSuccess
            && SameStoredValue(ValueSource(testedSubject), ValueSource(value));

        static bool guardsContainsConflict(int _) => false;
    }

    private void TryAbsorbNullOrZeroBypassGuard(
        (int Block, int Index) start,
        int success,
        SemanticBlock region,
        SemanticExpression value,
        Dictionary<int, int> guards)
    {
        if (start.Index != 0) return;
        var preds = _frame.Cfg.PredecessorsOf(start.Block);
        if (preds.Length != 1) return;
        var predId = preds[0];
        if (guards.ContainsKey(predId)
            || !_frame.Cfg.Blocks.TryGetValue(predId, out var predBlock)
            || (!ExceptionPathFacts.SameHandlers(region, predBlock, _frame.Cfg.Blocks)
                && !predBlock.ExceptionSuccessors.IsDefaultOrEmpty)
            || predBlock.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch predBranch)
            return;

        if (TryMatchHoistedBypassGuard(predId, predBlock, predBranch, start.Block, success, region, value))
        {
            guards[predId] = success;
        }
    }

    private static SemanticMethod PruneDeadCheckedHeaderLoads(SemanticMethod method, long elementClass, int bytes)
    {
        var arrayWritten = new HashSet<int>();
        foreach (var stmt in method.Blocks.SelectMany(b => b.Statements))
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement { Array: SemanticExpression.Local arr } })
            {
                arrayWritten.Add(arr.Id);
            }
        }

        if (arrayWritten.Count == 0) return method;
        var current = method;
        for (var pass = 0; pass < 2; pass++)
        {
            var reads = new Dictionary<int, int>();
            foreach (var stmt in current.Blocks.SelectMany(b => b.Statements))
            {
                foreach (var node in SemanticExpressionWalk.Roots(stmt).SelectMany(SemanticExpressionWalk.All))
                {
                    if (node is SemanticExpression.Local l)
                    {
                        reads[l.Id] = reads.GetValueOrDefault(l.Id) + 1;
                    }
                }

                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local tl })
                {
                    reads[tl.Id] = reads.GetValueOrDefault(tl.Id) - 1;
                }
            }

            var klassLocals = new HashSet<int>();
            foreach (var stmt in current.Blocks.SelectMany(b => b.Statements))
            {
                if (stmt is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local kl,
                        Value: SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" or "load.compound", Arguments: [SemanticExpression.Local arr] } ld
                    }
                    && arrayWritten.Contains(arr.Id)
                    && Fgs.FgsProtocolLifter.IsPlain(ld))
                {
                    klassLocals.Add(kl.Id);
                }
            }

            var rewritten = new Dictionary<int, SemanticBlock>();
            foreach (var block in current.Blocks)
            {
                System.Collections.Immutable.ImmutableArray<SemanticStatement> kept = [.. block.Statements.Where(stmt =>
                {
                    if (stmt is not SemanticStatement.Assign
                        {
                            Target: SemanticExpression.Local target,
                            Value: SemanticExpression.RuntimeIntrinsic
                            {
                                Name: "load.unknown" or "load.compound",
                                Arguments.Length: 1 or 2,
                                ArgumentRegisters.IsDefaultOrEmpty: true,
                                MarksReference: false
                            } hdr
                        }
                        || reads.GetValueOrDefault(target.Id) > 0
                        || !Fgs.FgsProtocolLifter.IsPlain(hdr)
                        || FrameByteIntervals.IsVolatileOrAcquireLoad(hdr)
                        || (hdr.AccessWidth != 0 && hdr.AccessWidth != bytes))
                    {
                        return true;
                    }

                    if (hdr.Arguments is [SemanticExpression.Local arrLocal] && arrayWritten.Contains(arrLocal.Id))
                        return false;
                    if (hdr.Arguments is [SemanticExpression.Local klLocal, var off]
                        && klassLocals.Contains(klLocal.Id)
                        && SemanticConstants.TryInt64(off, out var d) && d == elementClass)
                        return false;
                    return true;
                })];
                if (kept.Length != block.Statements.Length)
                {
                    rewritten[block.Id] = block with { Statements = kept };
                }
            }

            if (rewritten.Count == 0) break;
            current = SemanticReachability.KeepReachable(current, rewritten);
        }

        return current;
    }

    private static bool TryMatchZeroOrNullTest(
        SemanticExpression condition,
        out SemanticExpression subject,
        out bool isZeroWhenTrue)
    {
        subject = default!;
        isZeroWhenTrue = false;
        if (NullTestFacts.TryRead(condition, out var nullTested, out var nullTrue))
        {
            subject = nullTested;
            isZeroWhenTrue = nullTrue;
            return true;
        }

        var negated = false;
        var current = UnwrapValueWrapper(condition);
        while (current is SemanticExpression.Unary { Operator: "!" or "not", Operand: var inner })
        {
            negated = !negated;
            current = UnwrapValueWrapper(inner);
        }

        if (current is SemanticExpression.Unary { Operator: "is", Operand: var isSubject })
        {
            subject = isSubject;
            isZeroWhenTrue = negated;
            return true;
        }

        if (current is SemanticExpression.Binary { Operator: "==" or "!=" or "eq" or "ne" or "cmp.eq" or "cmp.ne" } cmp)
        {
            var opIsEqual = cmp.Operator is "==" or "eq" or "cmp.eq";
            if (IsZeroConstant(cmp.Right))
            {
                subject = cmp.Left;
                isZeroWhenTrue = negated ? !opIsEqual : opIsEqual;
                return true;
            }

            if (IsZeroConstant(cmp.Left))
            {
                subject = cmp.Right;
                isZeroWhenTrue = negated ? !opIsEqual : opIsEqual;
                return true;
            }
        }

        return false;
    }

    private static bool IsZeroConstant(SemanticExpression expr) =>
        UnwrapValueWrapper(expr) switch
        {
            SemanticExpression.Constant { Value: null or false or 0 or 0L or 0u or 0UL } => true,
            SemanticExpression.Constant { Value: float f } => f == 0f,
            SemanticExpression.Constant { Value: double d } => d == 0d,
            _ => SemanticConstants.TryInt64(expr, out var v) && v == 0
        };

    private static SemanticExpression UnwrapValueWrapper(SemanticExpression expr)
    {
        var current = expr;
        while (current is SemanticExpression.Unary
            {
                Operator: "box" or "as" or "cast" or "zero_extend" or "sign_extend" or "truncate" or "zext" or "sext" or "trunc" or "int_convert" or "uint_convert" or "bitcast",
                Operand: var inner
            })
        {
            current = inner;
        }

        return current;
    }

    private static bool MentionsValueLocal(SemanticExpression expr, int localId) =>
        SemanticExpressionWalk.All(expr).Any(node => node is SemanticExpression.Local l && l.Id == localId);

    private SemanticExpression? StoreArray(SemanticExpression.ArrayElement element)
    {
        if (Register(element.Array)) return element.Array;
        // Consume only a byte displacement proven to be an integral number
        // of managed reference slots. Never follow a stored pointer here.
        if (_bytes != 8 || element.Second is not null
            || element.Array is SemanticExpression.RuntimeIntrinsic op
                && (!Fgs.FgsProtocolLifter.IsPlain(op) || !op.ArgumentRegisters.IsDefaultOrEmpty || op.MarksReference)
            || !TrySubscript(element.Array, _fields, _context, _frame.Definitions,
                out var basis, out var index, out var type, out var holder, out var through)
            || type is not TypeConstraint.ManagedReference || holder is not null || through.Count != 0
            || ArrayIndexFacts.Effects(index) != ConditionEffects.Registers) return null;
        return basis;
    }

    // Only follow global copies of immutable operands. A box or a field read is
    // an identity in its own right, even if another expression has the same text.
    private SemanticExpression Source(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Local local && Register(local) && _frame.Stable(local)
            && _frame.Definitions.TryGetValue(local.Id, out var source) && Register(source)
            && (source is SemanticExpression.Parameter p ? _frame.StableParameter(p.Index) : _frame.Stable(source)))
            expression = source;
        return expression;
    }

    private SemanticExpression ValueSource(SemanticExpression expression)
    {
        var current = UnwrapValueWrapper(expression);
        var seen = new HashSet<int>();
        while (current is SemanticExpression.Local local
            && local.Type is not TypeConstraint.ManagedByRef
            && seen.Add(local.Id)
            && _frame.DefinedOnce(local.Id)
            && _frame.Definitions.TryGetValue(local.Id, out var source)
            && ValueOperand(source)
            && !(Word(source.Type) && (!Word(local.Type) || _nonWordDefinitions.Contains(local.Id)))
            && (source is SemanticExpression.Parameter p
                ? _frame.StableParameter(p.Index)
                : SemanticExpressionWalk.All(source).OfType<SemanticExpression.Local>().All(l => _frame.DefinedOnce(l.Id))
                    && SemanticExpressionWalk.All(source).OfType<SemanticExpression.Parameter>().All(sp => _frame.StableParameter(sp.Index))))
        {
            current = UnwrapValueWrapper(source);
        }

        return current;
    }

    private bool SameStoredValue(SemanticExpression left, SemanticExpression right)
    {
        left = UnwrapValueWrapper(left);
        right = UnwrapValueWrapper(right);
        if (SameRegister(left, right)) return true;
        if (IsOffsetZeroReferenceProjection(left, right) || IsOffsetZeroReferenceProjection(right, left))
            return true;
        return (left, right) switch
        {
            (SemanticExpression.Local l, SemanticExpression.Local r) => l.Id == r.Id,
            (SemanticExpression.Parameter l, SemanticExpression.Parameter r) => l.Index == r.Index,
            (SemanticExpression.Constant l, SemanticExpression.Constant r) => Equals(l.Value, r.Value),
            (SemanticExpression.Field l, SemanticExpression.Field r) =>
                l.IsStatic == r.IsStatic
                && string.Equals(l.Key.Name, r.Key.Name, StringComparison.Ordinal)
                && TypeKey.SameDefinition(l.Key.DeclaringType, r.Key.DeclaringType)
                && ((l.Receiver is null && r.Receiver is null)
                    || (l.Receiver is not null && r.Receiver is not null && SameStoredValue(ValueSource(l.Receiver), ValueSource(r.Receiver)))),
            (SemanticExpression.Call l, SemanticExpression.Call r)
                when l.InlinedAccessor == InlinedAccessorKind.Getter
                    && r.InlinedAccessor == InlinedAccessorKind.Getter
                    && l.Arguments.IsEmpty && r.Arguments.IsEmpty =>
                string.Equals(l.DisplayName, r.DisplayName, StringComparison.Ordinal)
                && ((l.Receiver is null && r.Receiver is null)
                    || (l.Receiver is not null && r.Receiver is not null && SameStoredValue(ValueSource(l.Receiver), ValueSource(r.Receiver)))),
            _ => false
        };
    }

    /// <summary>
    /// AAPCS64 下双寄存器非装箱结构体（如 <c>KeyValuePair&lt;string, T&gt;</c>）在 <c>x0</c> 中直接承载其零偏移引用字段：
    /// 未类型化的 <c>isinst(x0, elemClass)</c> 可能保留整结构体局部 <c>x0:val Struct</c>，而空值旁路与数组元素写入已投影为零偏移引用字段/自动属性 getter。
    /// 经元数据字段布局核实偏移 0 字段确为该托管引用时，二者指向同一 <c>x0</c> 引用值。
    /// </summary>
    private bool IsOffsetZeroReferenceProjection(SemanticExpression projected, SemanticExpression whole)
    {
        if (_fields is null
            || projected.Type is not TypeConstraint.ManagedReference { Type: var projRefType }
            || whole is not (SemanticExpression.Local or SemanticExpression.Parameter)
            || whole.Type is not TypeConstraint.ManagedValue { Type: var structType })
        {
            return false;
        }

        var binding = _fields.FindInstanceField(structType, _bytes * 2, _context)
            ?? _fields.FindInstanceField(structType, 0, _context);
        if (binding is not { Type: TypeConstraint.ManagedReference { Type: var fieldRefType } }
            || !AccessPathFacts.SameType(projRefType, fieldRefType))
        {
            return false;
        }

        if (projected is SemanticExpression.Field { IsStatic: false, Receiver: { } fRecv } field)
        {
            return string.Equals(field.Key.Name, binding.Key.Name, StringComparison.Ordinal)
                && SameStoredValue(ValueSource(fRecv), whole);
        }

        if (projected is SemanticExpression.Call
            {
                InlinedAccessor: InlinedAccessorKind.Getter,
                Arguments.IsEmpty: true,
                Receiver: { } gRecv
            } getter
            && SameStoredValue(ValueSource(gRecv), whole))
        {
            var propName = getter.DisplayName.StartsWith("get_", StringComparison.Ordinal)
                ? getter.DisplayName[4..]
                : getter.DisplayName;
            var rawField = binding.Key.Name;
            return string.Equals(rawField, propName, StringComparison.OrdinalIgnoreCase)
                || string.Equals(rawField, $"<{propName}>k__BackingField", StringComparison.Ordinal)
                || string.Equals(rawField, "_" + propName, StringComparison.OrdinalIgnoreCase);
        }

        return false;
    }

    private bool SameRegister(SemanticExpression left, SemanticExpression right) =>
        Register(left) && (left, right) switch
        {
            (SemanticExpression.Local l, SemanticExpression.Local r) => l.Id == r.Id,
            (SemanticExpression.Parameter l, SemanticExpression.Parameter r) => l.Index == r.Index,
            _ => false
        };

    internal static bool TrySubscript(
        SemanticExpression address,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out SemanticExpression array,
        out SemanticExpression index,
        out TypeConstraint elementType,
        out SemanticExpression.Local? holder,
        out List<SemanticExpression> through,
        IReadOnlySet<int>? zeroLow32 = null,
        Func<int, SemanticExpression?>? resolveReaching = null)
    {
        array = address;
        index = address;
        elementType = address.Type;
        holder = null;
        through = [];
        SemanticExpression left;
        SemanticExpression right;
        if (address is SemanticExpression.Local held
            && (definitions.TryGetValue(held.Id, out var definition)
                || (resolveReaching?.Invoke(held.Id) is { } reached && (definition = reached) is not null))
            && definition is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" } or SemanticExpression.Binary { Operator: "+" or "add" })
        {
            holder = held;
            address = definition;
        }

        switch (address)
        {
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var first, var second] }:
                left = first;
                right = second;
                break;
            case SemanticExpression.Binary { Operator: "+" or "add" } sum:
                left = sum.Left;
                right = sum.Right;
                break;
            default:
                return false;
        }

        foreach (var (candidate, scaled) in new[] { (left, right), (right, left) })
        {
            var arrayType = candidate.Type is TypeConstraint.ManagedValue { Type: { } viewed } view && ManagedArrayType.RankOf(viewed.Name) >= 1
                ? new TypeConstraint.ManagedReference(viewed, view.Evidence)
                : candidate.Type;
            if (!ManagedArrayType.TryElement(arrayType, out var element))
            {
                continue;
            }

            var refined = ArrayAddressing.RefineValueElement(element, lookup, context);
            var lookedThrough = new List<SemanticExpression>();
            if (!ArrayAddressing.TryElementStride(refined, lookup, context, out var stride)
                || stride <= 0
                || UnscaledSubscript(scaled, stride, definitions, 0, lookedThrough, zeroLow32) is not { } unscaled)
            {
                continue;
            }

            through = lookedThrough;
            array = candidate;
            index = unscaled;
            elementType = refined;
            return true;
        }

        return false;
    }

    private static SemanticExpression? UnscaledSubscript(
        SemanticExpression scaled,
        int stride,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        int depth,
        List<SemanticExpression> through,
        IReadOnlySet<int>? zeroLow32)
    {
        if (SemanticConstants.TryInt64(scaled, out var bytes))
        {
            return bytes >= 0 && bytes % stride == 0
                ? new SemanticExpression.Constant(
                    bytes / stride,
                    new TypeConstraint.Integer(32, Signedness.Signed, scaled.Evidence),
                    scaled.Evidence)
                : null;
        }

        if (depth < 2
            && scaled is SemanticExpression.Local local
            && definitions.TryGetValue(local.Id, out var defined)
            && defined is SemanticExpression.Binary { Operator: "<<" or "*" or ">>" or ">>u" }
            && UnscaledSubscript(defined, stride, definitions, depth + 1, through, zeroLow32) is { } throughDefinition)
        {
            through.Add(defined);
            return throughDefinition;
        }

        switch (scaled)
        {
            case SemanticExpression.Binary { Operator: "<<", Right: var shift } shifted
                when SemanticConstants.TryInt64(shift, out var bits) && bits is >= 0 and < 31 && 1L << (int)bits == stride:
                return IsSubscriptIndex(shifted.Left) ? shifted.Left : null;
            case SemanticExpression.Binary { Operator: ">>" or ">>u", Right: var shift } shiftedIv
                when zeroLow32 is not null
                    && SemanticConstants.TryInt64(shift, out var downBits)
                    && downBits is >= 16 and <= 31
                    && 1L << (int)(32 - downBits) == stride
                    && AccessPathFacts.ExprHasZeroLow32(shiftedIv.Left, zeroLow32):
                return new SemanticExpression.Binary(
                    shiftedIv.Operator,
                    shiftedIv.Left,
                    new SemanticExpression.Constant(32, new TypeConstraint.Integer(32, Signedness.Signed, shiftedIv.Evidence), shiftedIv.Evidence),
                    new TypeConstraint.Integer(32, shiftedIv.Operator == ">>u" ? Signedness.Unsigned : Signedness.Signed, shiftedIv.Evidence),
                    shiftedIv.Evidence);
            case SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Right, out var factor) && factor == stride:
                return IsSubscriptIndex(product.Left) ? product.Left : null;
            case SemanticExpression.Binary { Operator: "*" } product
                when SemanticConstants.TryInt64(product.Left, out var factor) && factor == stride:
                return IsSubscriptIndex(product.Right) ? product.Right : null;
            default:
                if (stride == 1 && IsSubscriptIndex(scaled))
                {
                    return scaled;
                }

                if (stride > 1
                    && ArrayAddressing.TryLinearScale(scaled, definitions, 0, out var linearVar, out var linearFactor)
                    && linearFactor == stride
                    && IsSubscriptIndex(linearVar))
                {
                    if (scaled is SemanticExpression.Local scaledLocal
                        && definitions.TryGetValue(scaledLocal.Id, out var scaledDef))
                    {
                        through.Add(scaledDef);
                    }

                    return linearVar;
                }

                return null;
        }
    }

    private static bool IsSubscriptIndex(SemanticExpression expression) =>
        expression is not SemanticExpression.Constant
        && expression.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum;
}
