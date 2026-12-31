using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Metadata;
using Khymics.Decompiler.Model;
using Khymics.Decompiler.Semantics.Analyst;
using Khymics.Decompiler.Semantics.Fgs;
using Khymics.Decompiler.Structuring;
using static Khymics.Decompiler.Semantics.SemanticMethodWalk;

namespace Khymics.Decompiler.Semantics.JointSolver;

public static partial class UnifiedTypeConstraintSolver
{
    private static partial class LocalHmSolver
    {
    private const int MaxRounds = 32;

    private static readonly TypeKey SystemException = new("mscorlib.dll", "System", "Exception");

    private static bool IsBeginCatch(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: var name } && name.EndsWith("__cxa_begin_catch", StringComparison.Ordinal);

    public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method, IInstanceFieldLookup? lookup, bool useCatchFact = true)
    {
        ArgumentNullException.ThrowIfNull(method);
        var context = method.Method.DeclaringType;
        var returns = lookup as IMethodReturnTypeLookup;
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        var addressTaken = new HashSet<int>();
        var lambdaMutatedLocals = new HashSet<int>();
        var hasRefinements = false;
        var hasNestedLambdaGraphs = false;
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local, Value: var value })
            {
                if (!definitions.TryGetValue(local.Id, out var list))
                {
                    definitions[local.Id] = list = [];
                }

                list.Add(value is SemanticExpression.Local read ? read.WithoutRefinement() : value);
            }

            foreach (var expr in SemanticExpressionWalk.Evaluated(statement))
            {
                hasRefinements |= expr is SemanticExpression.Local { Refinement: not null };
                if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed })
                {
                    addressTaken.Add(addressed.Id);
                }
                else if (expr is SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                    && (unary.Operator.Contains("addr", StringComparison.OrdinalIgnoreCase)
                        || unary.Operator is "&" or "ref" or "out"))
                {
                    addressTaken.Add(operand.Id);
                }
                else if (expr is SemanticExpression.Lambda nestedLambda)
                {
                    hasNestedLambdaGraphs |= nestedLambda.Graph is not null;
                    CollectNestedLambdaOuterEffects(nestedLambda, addressTaken, lambdaMutatedLocals, ref hasRefinements);
                }
            }
        }

        // 非严格 SSA：有使用没被定义覆盖的局部、out/ref 写入、取地址局部与被内层闭包改写的捕获局部，不能仅按外层定义定型。
        var excluded = DefinitionCoverage.Uncovered(method);
        excluded.UnionWith(SemanticDefinitions.ByRefArguments(method));
        excluded.UnionWith(addressTaken);
        excluded.UnionWith(lambdaMutatedLocals);

        // C++ 异常包装：il2cpp 2020–6000 都是 throw Il2CppExceptionWrapper(ex)，__cxa_begin_catch 返回包装地址，
        // 包装只有一个成员 Il2CppException* ex（偏移 0）。只由它定义的局部是包装指针。
        var wrappers = definitions
            .Where(entry => !excluded.Contains(entry.Key) && entry.Value.Count > 0 && entry.Value.All(IsBeginCatch))
            .Select(entry => entry.Key)
            .ToHashSet();
        var solver = new Solver(lookup, returns, context) { Wrappers = wrappers, UseCatchFact = useCatchFact };
        solver.Exclude(excluded);
        var candidateUseIds = definitions.Keys.Where(id => !excluded.Contains(id)).ToHashSet();
        solver.IndexUseConstraints(method, candidateUseIds);
        var verified = false;
        for (var round = 0; round < MaxRounds; round++)
        {
            var changed = false;
            foreach (var (id, values) in definitions)
            {
                changed |= solver.Update(id, values);
            }

            if (!changed)
            {
                var retracted = false;
                while (solver.Verify(definitions))
                {
                    retracted = true;
                }

                if (!retracted)
                {
                    verified = true;
                    break;
                }
            }
        }

        if (!verified)
        {
            var retracted = false;
            while (solver.Verify(definitions))
            {
                retracted = true;
            }

            if (retracted)
            {
                return SolveNestedLambdaGraphsOnly(method, lookup, useCatchFact, hasNestedLambdaGraphs);
            }

            var postChanged = false;
            foreach (var (id, values) in definitions)
            {
                postChanged |= solver.Update(id, values);
            }

            if (postChanged || solver.Verify(definitions))
            {
                return SolveNestedLambdaGraphsOnly(method, lookup, useCatchFact, hasNestedLambdaGraphs);
            }
        }

        // 在定义不动点收敛后按最终 _solved 集刷新一次使用点与不透明使用索引。
        solver.IndexUseConstraints(method);
        var folded = new int[1];
        SemanticExpression RewriteNode(SemanticExpression expression)
        {
            if (expression is SemanticExpression.Lambda { Graph: { } graph } lambda)
            {
                var innerSolved = Apply(graph, lookup, useCatchFact);
                if (innerSolved.Folded > 0)
                {
                    folded[0] += innerSolved.Folded;
                    expression = lambda with { Graph = innerSolved.Method };
                }
            }

            return solver.Rewrite(
                expression is SemanticExpression.Local local ? local.WithoutRefinement() : expression,
                folded);
        }

        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement =>
                SemanticExpressionRewrite.Statement(statement, RewriteNode, descendIntoLambdas: true))]
        }).ToList();
        if (!hasRefinements && folded[0] == 0) return (method, 0);
        var result = ReplaceMethodBlocks(method, blocks);
        if (hasRefinements)
        {
            (long Table, long Depth)? hierarchy = lookup is IStaticFieldLookup
                { TypeHierarchyDisplacement: { } table, TypeHierarchyDepthDisplacement: { } depth }
                ? (table, depth) : null;
            result = VirtualDispatchFolding.ApplyTypeFlow(result, lookup, hierarchy, readsOnly: true);
            if (!UnifiedJointSolver.HasDirtyBlocks(method, result))
                return (method, 0);
        }
        return (result, Math.Max(1, folded[0]));
    }

    private static (SemanticMethod Method, int Folded) SolveNestedLambdaGraphsOnly(
        SemanticMethod method,
        IInstanceFieldLookup? lookup,
        bool useCatchFact,
        bool hasNestedLambdaGraphs)
    {
        if (!hasNestedLambdaGraphs)
        {
            return (method, 0);
        }

        var folded = new int[1];
        var blocks = method.Blocks.Select(block => block with
        {
            Statements = [.. block.Statements.Select(statement =>
                SemanticExpressionRewrite.Statement(
                    statement,
                    expression =>
                    {
                        if (expression is SemanticExpression.Lambda { Graph: { } graph } lambda)
                        {
                            var inner = Apply(graph, lookup, useCatchFact);
                            if (inner.Folded > 0)
                            {
                                folded[0] += inner.Folded;
                                return lambda with { Graph = inner.Method };
                            }
                        }

                        return expression;
                    },
                    descendIntoLambdas: false))]
        }).ToList();
        return folded[0] == 0
            ? (method, 0)
            : (ReplaceMethodBlocks(method, blocks), folded[0]);
    }

    private static void CollectNestedLambdaOuterEffects(
        SemanticExpression.Lambda lambda,
        HashSet<int> addressTaken,
        HashSet<int> lambdaMutatedLocals,
        ref bool hasRefinements)
    {
        foreach (var stmt in lambda.BodyStatements)
        {
            if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local written })
            {
                lambdaMutatedLocals.Add(written.Id);
            }

            foreach (var expr in SemanticExpressionWalk.All(stmt))
            {
                hasRefinements |= expr is SemanticExpression.Local { Refinement: not null };
                if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed })
                {
                    addressTaken.Add(addressed.Id);
                }
                else if (expr is SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                    && (unary.Operator.Contains("addr", StringComparison.OrdinalIgnoreCase)
                        || unary.Operator is "&" or "ref" or "out"))
                {
                    addressTaken.Add(operand.Id);
                }
                else if (expr is SemanticExpression.Call call)
                {
                    for (var i = 0; i < call.Arguments.Length; i++)
                    {
                        if (call.Arguments[i] is SemanticExpression.Local byRefArg
                            && !call.ParameterTypes.IsDefaultOrEmpty
                            && i < call.ParameterTypes.Length
                            && call.ParameterTypes[i] is TypeConstraint.ManagedByRef)
                        {
                            lambdaMutatedLocals.Add(byRefArg.Id);
                        }
                    }
                }
            }
        }
    }

    private static IEnumerable<(SemanticStatement Statement, TypeConstraint? ReturnType)> AllStatementsWithReturnType(SemanticMethod method)
    {
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            yield return (statement, method.ReturnType);
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is SemanticExpression.Lambda lambda)
                {
                    var lambdaReturn = lambda.Graph?.ReturnType;
                    foreach (var bodyStmt in lambda.Body)
                    {
                        yield return (bodyStmt, lambdaReturn);
                    }

                    if (lambda.Graph is { } graph)
                    {
                        foreach (var graphStmt in graph.Blocks.SelectMany(b => b.Statements))
                        {
                            yield return (graphStmt, graph.ReturnType);
                        }
                    }
                }
            }
        }
    }


    private enum FactKind
    {
        /// <summary>说明不了什么（Unknown 读、软 intrinsic、null）。</summary>
        None,

        /// <summary>硬托管引用类型。</summary>
        Strong,

        /// <summary>确定不是托管引用（整数算术、浮点、基元、内部指针、byref）。</summary>
        Blocking,

        /// <summary>硬的非基元值类型（结构体）。</summary>
        Value,

        /// <summary>强枚举类型（附带底层整数约束）。</summary>
        Enum,

        /// <summary>带指向类型的非托管指针（如 <c>byte*</c>、<c>int*</c>、<c>MyStruct*</c>）。</summary>
        Pointer
    }

    private readonly record struct Fact(
        FactKind Kind,
        TypeKey? Type = null,
        TypeConstraint? RawConstraint = null);

    private sealed partial class Solver(IInstanceFieldLookup? lookup, IMethodReturnTypeLookup? returns, TypeKey context)
    {
        private readonly Dictionary<int, TypeKey> _solved = [];
        private readonly Dictionary<int, TypeConstraint.Enum> _solvedEnums = [];
        private readonly Dictionary<int, TypeConstraint.NativePointer> _solvedPointers = [];
        private readonly HashSet<int> _conflicted = [];
        private readonly HashSet<int> _valueLocals = [];

        // 不动点每轮都对同一批定义重算事实，被调的 metadata 返回类型（逐个代换、并证据）与"是不是值类型"在一个方法里不变：
        // 按键记下来。以前至多 32 轮 × 每个调用各查一遍，这一趟占了导出四分之一的临时分配。
        private readonly Dictionary<MethodKey, TypeConstraint?> _returnTypes = [];
        private readonly Dictionary<TypeKey, bool> _valueTypes = [];

        private TypeConstraint? DeclaredReturn(MethodKey method)
        {
            if (!_returnTypes.TryGetValue(method, out var type))
            {
                type = returns?.MethodReturnType(method);
                _returnTypes[method] = type;
            }

            return type;
        }

        private bool IsValueType(TypeKey key)
        {
            if (!_valueTypes.TryGetValue(key, out var value))
            {
                value = lookup?.IsValueType(key, context) is true;
                _valueTypes[key] = value;
            }

            return value;
        }

        /// <summary>
        /// 是否使用 catch 异常事实。语义阶段早期的落地点识别（CxxLandingPadFolding 一系）按"异常是无类型局部"写成，
        /// 太早定型会让它收不掉 rethrow 的残渣；只在 Finish 末尾那次求解里用。
        /// </summary>
        public bool UseCatchFact { get; init; }

        /// <summary>只由 __cxa_begin_catch 定义的局部（Il2CppExceptionWrapper*）。</summary>
        public HashSet<int> Wrappers { get; init; } = [];

        /// <summary><c>load(wrapper, 0)</c> = wrapper-&gt;ex：被捕获的托管异常，至少是 System.Exception。</summary>
        private bool IsWrapperDeref(SemanticExpression.RuntimeIntrinsic load) =>
            load.Arguments.Length is 1 or 2
            && (load.Arguments.Length == 1 || AccessPathFacts.TryInteger(load.Arguments[1], out var offset) && offset == 0)
            && load.Arguments[0] switch
            {
                SemanticExpression.Local local => Wrappers.Contains(local.Id),
                var direct => IsBeginCatch(direct)
            };

        private bool IsNeutral(SemanticExpression value, FactKind? seenKind) => value switch
        {
            SemanticExpression.Constant { Value: null } => true,
            SemanticExpression.Constant constant => AccessPathFacts.TryInteger(constant, out var zero) && zero == 0,
            SemanticExpression.Local local => !_conflicted.Contains(local.Id),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] } =>
                IsNeutralSelectArm(a) && IsNeutralSelectArm(b),
            SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } when seenKind is null or FactKind.Pointer =>
                IsPendingPointerArithmetic(value is SemanticExpression.Binary { Operator: "+" }, l, r),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments: [var l, var r] } when seenKind is null or FactKind.Pointer =>
                IsPendingPointerArithmetic(
                    value is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" },
                    l,
                    r),
            _ => false
        };

        private bool IsNeutralSelectArm(SemanticExpression arm) => arm switch
        {
            SemanticExpression.Constant { Value: null } => true,
            SemanticExpression.Constant constant => AccessPathFacts.TryInteger(constant, out var zero) && zero == 0,
            SemanticExpression.Local local => !_conflicted.Contains(local.Id),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] } =>
                IsNeutralSelectArm(a) && IsNeutralSelectArm(b),
            _ => false
        };

        private bool IsPendingPointerArithmetic(bool commutative, SemanticExpression left, SemanticExpression right) =>
            (left is SemanticExpression.Local l && !_conflicted.Contains(l.Id) && IsPointerOffset(right))
            || (commutative && right is SemanticExpression.Local r && !_conflicted.Contains(r.Id) && IsPointerOffset(left));

        private bool HasUnsolvedSource(SemanticExpression value, int selfId) => value switch
        {
            SemanticExpression.Local source =>
                source.Id != selfId
                && (_conflicted.Contains(source.Id)
                    || (!_solved.ContainsKey(source.Id)
                        && !_solvedEnums.ContainsKey(source.Id)
                        && !_solvedPointers.ContainsKey(source.Id))),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] } =>
                HasUnsolvedSource(a, selfId) || HasUnsolvedSource(b, selfId),
            SemanticExpression.Binary { Operator: "+" or "-", Left: var l, Right: var r } =>
                !_solvedPointers.ContainsKey(selfId)
                || HasUnsolvedPointerOperand(value is SemanticExpression.Binary { Operator: "+" }, l, r),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments: [var l, var r] } =>
                !_solvedPointers.ContainsKey(selfId)
                || HasUnsolvedPointerOperand(
                    value is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" },
                    l,
                    r),
            _ => false
        };

        private bool HasUnsolvedPointerOperand(bool commutative, SemanticExpression left, SemanticExpression right)
        {
            var leftFact = FactOf(left);
            var rightFact = FactOf(right);
            if (leftFact is { Kind: FactKind.Pointer, RawConstraint: TypeConstraint.NativePointer { Pointee: not null } }
                && rightFact.Kind != FactKind.Pointer
                && IsPointerOffset(right))
            {
                return false;
            }

            if (commutative
                && rightFact is { Kind: FactKind.Pointer, RawConstraint: TypeConstraint.NativePointer { Pointee: not null } }
                && leftFact.Kind != FactKind.Pointer
                && IsPointerOffset(left))
            {
                return false;
            }

            return true;
        }

        /// <summary>
        /// 乐观假设的校验：已定型局部若有一次定义（含 <c>ssa.select</c>/<c>cselect</c> 臂与指针算术）依赖最终没解出（或冲突）的局部，撤销它。返回是否有变化。
        /// </summary>
        public bool Verify(Dictionary<int, List<SemanticExpression>> definitions)
        {
            var changed = false;
            foreach (var (id, values) in definitions)
            {
                var hasAny = _solved.ContainsKey(id) || _solvedEnums.ContainsKey(id) || _solvedPointers.ContainsKey(id);
                if (!hasAny)
                {
                    continue;
                }

                if (values.Any(value => HasUnsolvedSource(value, id)))
                {
                    _solved.Remove(id);
                    _solvedEnums.Remove(id);
                    _solvedPointers.Remove(id);
                    _valueLocals.Remove(id);
                    _conflicted.Add(id);
                    changed = true;
                }
            }

            return changed;
        }

        /// <summary>这些局部从一开始就不定型（有使用没被定义覆盖）。</summary>
        public void Exclude(IEnumerable<int> ids) => _conflicted.UnionWith(ids);

        public bool Update(int id, List<SemanticExpression> values)
        {
            if (_conflicted.Contains(id))
            {
                return false;
            }

            TypeKey? joined = null;
            TypeConstraint.Enum? joinedEnum = null;
            TypeConstraint.NativePointer? joinedPointer = null;
            FactKind? seenKind = null;
            foreach (var value in values)
            {
                var fact = FactOf(value);
                if (fact.Kind == FactKind.None)
                {
                    // 只有 null / 0、"拷贝/选择/指针步进一个还没解出的局部"（乐观，事后校验）算中性；
                    // 别的说不清的定义（没解开的读、没解析的调用、intrinsic）在非严格 SSA 下可能是另一个值。
                    if (IsNeutral(value, seenKind))
                    {
                        continue;
                    }

                    Invalidate(id);
                    return true;
                }

                var conflict = fact.Kind == FactKind.Blocking
                    || seenKind is { } existingKind && existingKind != fact.Kind;
                if (!conflict)
                {
                    switch (fact.Kind)
                    {
                        case FactKind.Value:
                            joined = joined is not { } seenVal
                                ? fact.Type
                                : AccessPathFacts.SameType(seenVal, fact.Type!.Value) ? seenVal : null;
                            conflict = joined is null;
                            break;
                        case FactKind.Strong:
                            joined = joined is not { } seenRef
                                ? fact.Type
                                : Join(seenRef, fact.Type!.Value, _requiredUseTypes.GetValueOrDefault(id));
                            conflict = joined is null;
                            break;
                        case FactKind.Enum when fact.RawConstraint is TypeConstraint.Enum enumFact:
                            joinedEnum = joinedEnum is null
                                ? enumFact
                                : AccessPathFacts.SameType(joinedEnum.Type, enumFact.Type) ? joinedEnum : null;
                            conflict = joinedEnum is null;
                            break;
                        case FactKind.Pointer when fact.RawConstraint is TypeConstraint.NativePointer ptrFact:
                            joinedPointer = joinedPointer is null
                                ? ptrFact
                                : TypeConstraintShape.Same(joinedPointer, ptrFact) ? joinedPointer : null;
                            conflict = joinedPointer is null;
                            break;
                        default:
                            conflict = true;
                            break;
                    }

                    seenKind = fact.Kind;
                }

                if (conflict)
                {
                    Invalidate(id);
                    return true;
                }
            }

            switch (seenKind)
            {
                case FactKind.Enum when joinedEnum is not null:
                    if (_solvedEnums.TryGetValue(id, out var oldEnum)
                        && AccessPathFacts.SameType(oldEnum.Type, joinedEnum.Type))
                    {
                        return false;
                    }

                    _solvedEnums[id] = joinedEnum;
                    return true;

                case FactKind.Pointer when joinedPointer is not null:
                    if (_solvedPointers.TryGetValue(id, out var oldPtr)
                        && TypeConstraintShape.Same(oldPtr, joinedPointer))
                    {
                        return false;
                    }

                    _solvedPointers[id] = joinedPointer;
                    return true;

                case FactKind.Value or FactKind.Strong when joined is { } result:
                    if (_solved.TryGetValue(id, out var old) && AccessPathFacts.SameType(old, result))
                    {
                        return false;
                    }

                    _solved[id] = result;
                    if (seenKind == FactKind.Value)
                    {
                        _valueLocals.Add(id);
                    }

                    return true;

                default:
                    return false;
            }
        }

        private void Invalidate(int id)
        {
            _conflicted.Add(id);
            _solved.Remove(id);
            _solvedEnums.Remove(id);
            _solvedPointers.Remove(id);
            _valueLocals.Remove(id);
        }

        private Fact FactOf(SemanticExpression expression) => expression switch
        {
            SemanticExpression.Local local => _conflicted.Contains(local.Id)
                ? new Fact(FactKind.Blocking)
                : _solved.TryGetValue(local.Id, out var solved)
                    ? new Fact(_valueLocals.Contains(local.Id) ? FactKind.Value : FactKind.Strong, solved)
                    : _solvedEnums.TryGetValue(local.Id, out var solvedEnum)
                        ? new Fact(FactKind.Enum, solvedEnum.Type, solvedEnum)
                        : _solvedPointers.TryGetValue(local.Id, out var solvedPtr)
                            ? new Fact(FactKind.Pointer, RawConstraint: solvedPtr)
                            : new Fact(FactKind.None),
            // 方法的 this（即便宿主是结构体，在 ARM64 与语义 IR 里始终是指向宿主的引用/指针而非值副本）：
            // 从溢出槽读回的 `x = this` 必须保持引用身份，绝不可降格成 ManagedValue 导致 DeadFrameStoreElimination 误删对 this 字段的写入。
            SemanticExpression.Parameter { Index: -1, Type: TypeConstraint.ManagedReference { Type: { } selfKey } } =>
                new Fact(FactKind.Strong, selfKey),
            SemanticExpression.Parameter parameter => OfDeclared(parameter.Type),
            SemanticExpression.Field field => OfDeclared(field.Type),
            SemanticExpression.ArrayElement element => OfDeclared(element.Type),
            SemanticExpression.NewObject created => IsValueType(created.ObjectType)
                ? IsPrimitiveKey(created.ObjectType) ? new Fact(FactKind.Blocking) : new Fact(FactKind.Value, created.ObjectType)
                : new Fact(FactKind.Strong, created.ObjectType),
            SemanticExpression.NewArray array => ArrayKey(array) is { } arrayKey
                ? new Fact(FactKind.Strong, arrayKey)
                : new Fact(FactKind.None),
            SemanticExpression.Call call => OfCall(call),
            SemanticExpression.Lambda { DelegateType: { } delegateType } => new Fact(FactKind.Strong, delegateType),
            SemanticExpression.Constant { Value: string, Type: TypeConstraint.ManagedReference { Type: { } stringKey } } =>
                new Fact(FactKind.Strong, stringKey),
            SemanticExpression.Constant { Value: null } => new Fact(FactKind.None),
            SemanticExpression.Constant constant when AccessPathFacts.TryInteger(constant, out var zero) && zero == 0 =>
                new Fact(FactKind.None),
            SemanticExpression.Constant => new Fact(FactKind.Blocking),
            SemanticExpression.Unary { Operator: "as", Type: TypeConstraint.ManagedReference { Type: { } cast } } =>
                new Fact(FactKind.Strong, cast),
            // 引用类型的显式转换 `(T)x`：成功就是 T（失败抛 InvalidCastException，到不了这里）。
            SemanticExpression.Unary { Operator: "cast", Type: TypeConstraint.ManagedReference { Type: { } converted } }
                when !IsValueKey(converted) => new Fact(FactKind.Strong, converted),
            SemanticExpression.Binary { Operator: "+" or "-", Left: var binLeft, Right: var binRight } bin =>
                OfPointerArithmetic(bin.Operator == "+", binLeft, binRight),
            SemanticExpression.Binary or SemanticExpression.Unary => new Fact(FactKind.Blocking),
            // 分支类型测试可能已经证明了更精确的异常类型，不能在下一轮退回 Exception。
            SemanticExpression.RuntimeIntrinsic
            {
                Name: StructuredCxxPersonality.CaughtExceptionName,
                Type: TypeConstraint.ManagedReference { Type: { } caught }
            } when caught == SystemException || lookup?.IsAssignableTo(caught, SystemException, context) == true =>
                new Fact(FactKind.Strong, caught),
            SemanticExpression.RuntimeIntrinsic { Name: StructuredCxxPersonality.CaughtExceptionName } =>
                new Fact(FactKind.Strong, SystemException),
            SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } wrapped when UseCatchFact && IsWrapperDeref(wrapped) =>
                new Fact(FactKind.Strong, SystemException),
            // csel 降层成 cselect（循环里「上次非空的那个」：`x = (y == null) ? x : y`），与 ssa.select 同理。
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var a, var b] } =>
                MergeSelectArms(a, b),
            // 指针算术：已定型非托管指针 T* +/- 整数仍是 T*；其他（托管对象或未知基址）仍是内部指针/阻塞。
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var addLeft, var addRight] } =>
                OfPointerArithmetic(commutative: true, addLeft, addRight),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "arm64.sub", Arguments: [var subLeft, var subRight] } =>
                OfPointerArithmetic(commutative: false, subLeft, subRight),
            SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" } =>
                new Fact(FactKind.Blocking),
            _ => new Fact(FactKind.None)
        };

        private Fact MergeSelectArms(SemanticExpression a, SemanticExpression b)
        {
            var left = FactOf(a);
            if (left.Kind == FactKind.None && !IsNeutralSelectArm(a))
            {
                left = new Fact(FactKind.Blocking);
            }

            var right = FactOf(b);
            if (right.Kind == FactKind.None && !IsNeutralSelectArm(b))
            {
                right = new Fact(FactKind.Blocking);
            }

            return Merge(left, right);
        }

        private Fact OfPointerArithmetic(bool commutative, SemanticExpression left, SemanticExpression right)
        {
            var leftFact = FactOf(left);
            var rightFact = FactOf(right);
            if (leftFact is { Kind: FactKind.Pointer, RawConstraint: TypeConstraint.NativePointer { Pointee: not null } }
                && rightFact.Kind != FactKind.Pointer
                && IsPointerOffset(right))
            {
                return leftFact;
            }

            if (commutative
                && rightFact is { Kind: FactKind.Pointer, RawConstraint: TypeConstraint.NativePointer { Pointee: not null } }
                && leftFact.Kind != FactKind.Pointer
                && IsPointerOffset(left))
            {
                return rightFact;
            }

            if ((leftFact.Kind == FactKind.None && left is SemanticExpression.Local l && !_conflicted.Contains(l.Id) && IsPointerOffset(right))
                || (commutative && rightFact.Kind == FactKind.None && right is SemanticExpression.Local r && !_conflicted.Contains(r.Id) && IsPointerOffset(left)))
            {
                return new Fact(FactKind.None);
            }

            return new Fact(FactKind.Blocking);
        }

        private static bool IsPointerOffset(SemanticExpression operand) =>
            operand.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum;

        private Fact OfDeclared(TypeConstraint type) => type switch
        {
            TypeConstraint.Enum enumeration => new Fact(FactKind.Enum, enumeration.Type, enumeration),
            TypeConstraint.NativePointer pointer => new Fact(FactKind.Pointer, RawConstraint: pointer),
            TypeConstraint.ManagedReference { Type: { } key } when !IsValueKey(key) => new Fact(FactKind.Strong, key),
            // metadata 说是值类型（元数据侧偶尔把结构体标成 ref）：按值类型事实。
            TypeConstraint.ManagedReference { Type: { } key } when !IsPrimitiveKey(key) => new Fact(FactKind.Value, key),
            TypeConstraint.ManagedValue { Type: var valueKey } when !IsPrimitiveKey(valueKey) && !ManagedArrayType.IsArray(valueKey) =>
                new Fact(FactKind.Value, valueKey),
            TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null } => new Fact(FactKind.None),
            _ => new Fact(FactKind.Blocking)
        };

        private Fact OfCall(SemanticExpression.Call call)
        {
            // Prefer a closed collection interface's substituted return over
            // the metadata declaration, which is often the open parameter T
            // after IL2CPP shared-generic lowering.
            if (GenericInterfaceReturn(call) is { } genericReturn)
            {
                return OfDeclared(genericReturn);
            }

            if (call.Method is { } method && DeclaredReturn(method) is { } declared)
            {
                return OfDeclared(declared);
            }

            // Generic interface calls often lose MethodInfo during IL2CPP's shared-generic
            // invoker lowering.  The receiver still carries the closed interface type,
            // which is enough to recover the managed return type without guessing a target.
            // This is deliberately limited to standard collection/awaiter contracts whose
            // member names have a unique ABI-independent return shape.
            return call.Type is TypeConstraint.ManagedReference { Type: { } key } && !IsValueKey(key)
                ? new Fact(FactKind.Strong, key)
                : new Fact(FactKind.None);
        }

        private TypeConstraint? GenericInterfaceReturn(SemanticExpression.Call call)
        {
            TypeKey? receiver = call.Receiver?.Type switch
            {
                TypeConstraint.ManagedReference { Type: { } key } => key,
                TypeConstraint.ManagedByRef { Type: { } key } => key,
                TypeConstraint.ManagedValue { Type: var valKey } => valKey,
                _ => null
            };
            if (receiver is not { Arguments.Length: >= 1 })
            {
                return null;
            }

            var stem = receiver.Value.Name;
            var tick = stem.IndexOf('`');
            if (tick >= 0)
            {
                stem = stem[..tick];
            }

            var evidence = call.Evidence;
            if (receiver.Value.Arguments.Length == 1 && call.Arguments.Length == 0)
            {
                var argument = receiver.Value.Arguments[0];
                if (stem is "IEnumerable" or "IReadOnlyCollection" or "IReadOnlyList"
                    && string.Equals(call.DisplayName, "GetEnumerator", StringComparison.Ordinal))
                {
                    return new TypeConstraint.ManagedReference(
                        new TypeKey(
                            receiver.Value.Assembly,
                            "System.Collections.Generic",
                            "IEnumerator`1",
                            [argument]),
                        evidence);
                }

                if ((stem is "IEnumerator" or "IAsyncEnumerator"
                        && (string.Equals(call.DisplayName, "get_Current", StringComparison.Ordinal)
                            || string.Equals(call.DisplayName, "Current", StringComparison.Ordinal)))
                    || (IsKnownAwaiter(receiver.Value, stem)
                        && string.Equals(call.DisplayName, "GetResult", StringComparison.Ordinal)))
                {
                    return ManagedArrayType.ConstraintOf(argument, evidence, key => lookup?.IsValueType(key, context));
                }
            }

            if (receiver.Value.Arguments.Length == 1
                && call.Arguments.Length == 1
                && stem is "IList" or "IReadOnlyList"
                && (string.Equals(call.DisplayName, "get_Item", StringComparison.Ordinal)
                    || string.Equals(call.DisplayName, "Item", StringComparison.Ordinal)))
            {
                return ManagedArrayType.ConstraintOf(receiver.Value.Arguments[0], evidence, key => lookup?.IsValueType(key, context));
            }

            if (receiver.Value.Arguments.Length == 2
                && call.Arguments.Length == 1
                && stem is "IDictionary" or "IReadOnlyDictionary"
                && (string.Equals(call.DisplayName, "get_Item", StringComparison.Ordinal)
                    || string.Equals(call.DisplayName, "Item", StringComparison.Ordinal)))
            {
                return ManagedArrayType.ConstraintOf(receiver.Value.Arguments[1], evidence, key => lookup?.IsValueType(key, context));
            }

            return null;
        }

        private Fact Merge(Fact left, Fact right)
        {
            if (left.Kind == FactKind.Blocking || right.Kind == FactKind.Blocking)
            {
                return new Fact(FactKind.Blocking);
            }

            if (left.Kind == FactKind.None)
            {
                return right;
            }

            if (right.Kind == FactKind.None)
            {
                return left;
            }

            if (left.Kind != right.Kind)
            {
                return new Fact(FactKind.Blocking);
            }

            return left.Kind switch
            {
                FactKind.Value => AccessPathFacts.SameType(left.Type, right.Type)
                    ? left
                    : new Fact(FactKind.Blocking),
                FactKind.Enum => AccessPathFacts.SameType(left.Type, right.Type)
                    ? left
                    : new Fact(FactKind.Blocking),
                FactKind.Pointer => TypeConstraintShape.Same(left.RawConstraint, right.RawConstraint)
                    ? left
                    : new Fact(FactKind.Blocking),
                FactKind.Strong => Join(left.Type!.Value, right.Type!.Value) is { } joined
                    ? new Fact(FactKind.Strong, joined)
                    : new Fact(FactKind.Blocking),
                _ => new Fact(FactKind.Blocking)
            };
        }

        /// <summary>
        /// 两种引用类型的最近公共类型：相同、一方是 object、数组遇到 System.Array、或沿继承链可赋值；
        /// 互不可赋（兄弟类）取最小公共超类型（带使用点上界约束时优先收敛到满足使用点的公共接口）。都不成立才冲突。
        /// </summary>
        private TypeKey? Join(TypeKey left, TypeKey right, IReadOnlyList<TypeKey>? requiredUpperBounds = null)
        {
            if (AccessPathFacts.SameType(left, right))
            {
                return left;
            }

            if (IsRoot(left, "System.Object") || IsRoot(right, "System.Object"))
            {
                return IsRoot(left, "System.Object") ? left : right;
            }

            if (IsRoot(left, "System.Array") && ManagedArrayType.IsArray(right)
                || IsRoot(right, "System.Array") && ManagedArrayType.IsArray(left))
            {
                return IsRoot(left, "System.Array") ? left : right;
            }

            if (lookup?.IsAssignableTo(left, right, context) is true)
            {
                return right;
            }

            if (lookup?.IsAssignableTo(right, left, context) is true)
            {
                return left;
            }

            return lookup?.CommonSupertype([left, right], context, requiredUpperBounds);
        }

        private bool IsValueKey(TypeKey key) =>
            !ManagedArrayType.IsArray(key) && IsValueType(key);

        private static bool IsRoot(TypeKey key, string fullName) => key.FullName == fullName && key.Arguments.Length == 0;

        private static bool IsKnownAwaiter(TypeKey receiver, string stem)
        {
            if (stem is "TaskAwaiter" or "ConfiguredTaskAwaiter" or "ValueTaskAwaiter" or "ConfiguredValueTaskAwaiter")
            {
                return receiver.Namespace == "System.Runtime.CompilerServices"
                    || receiver.Name.Contains("TaskAwaitable", StringComparison.Ordinal);
            }

            if (stem == "Awaiter")
            {
                return receiver.Namespace is "System.Runtime.CompilerServices" or "Cysharp.Threading.Tasks";
            }

            return false;
        }

        private static bool IsPrimitiveKey(TypeKey key) =>
            key.Namespace == "System"
            && key.Name is "Single" or "Double" or "Int32" or "Int64" or "UInt32" or "UInt64" or "Int16" or "UInt16"
                or "Byte" or "SByte" or "Boolean" or "Char";

        private static TypeKey? ArrayKey(SemanticExpression.NewArray array)
        {
            if (array.Type is TypeConstraint.ManagedReference { Type: { } key }
                && ManagedArrayType.IsArray(key)
                && ManagedArrayType.RankOf(key.Name) == array.Rank)
            {
                return key;
            }

            return ManagedArrayType.TryCreate(
                new TypeConstraint.ManagedReference(array.ElementType, array.Evidence),
                array.Rank,
                out var created)
                ? created
                : null;
        }
    }


    private sealed partial class Solver
    {
        private readonly Dictionary<int, List<TypeKey>> _requiredUseTypes = [];
        private readonly HashSet<int> _opaqueUseLocals = [];
        private readonly HashSet<int> _addressedValueLocals = [];

        /// <summary>
        /// 收集每个已解出局部在所有读出现处所需的托管引用类型（调用接收者、带形参表的调用实参、字段接收者、返回值）。
        /// 仅用于判定过期的旧节点类型（如接口 <c>IDictionary`2</c> 对定义解 <c>IEnumerable`1</c>）是否被任何使用点真正需要：
        /// 若全部使用点都能直接接受定义解 <c>solved</c>，则把与定义解不兼容的旧节点类型刷新为 <c>solved</c> 恒成立。
        /// </summary>
        public void IndexUseConstraints(SemanticMethod method, IReadOnlySet<int>? eligibleIds = null)
        {
            _requiredUseTypes.Clear();
            _opaqueUseLocals.Clear();
            _addressedValueLocals.Clear();
            foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
            {
                if (statement is SemanticStatement.StoreIntrinsic { Name: "store.unknown" or "store.compound", Arguments: var storeArgs }
                    && storeArgs.Length >= 2)
                {
                    var addrStart = storeArgs.Length >= 3 && SemanticConstants.TryInt64(storeArgs[^1], out _)
                        ? storeArgs.Length - 2
                        : storeArgs.Length - 1;
                    for (var i = addrStart; i < storeArgs.Length; i++)
                    {
                        foreach (var loc in SemanticExpressionWalk.All(storeArgs[i]).OfType<SemanticExpression.Local>())
                        {
                            _addressedValueLocals.Add(loc.Id);
                        }
                    }
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    switch (node)
                    {
                        case SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: [var loadBase, ..]
                        }:
                            foreach (var loc in SemanticExpressionWalk.All(loadBase).OfType<SemanticExpression.Local>())
                            {
                                _addressedValueLocals.Add(loc.Id);
                            }

                            break;
                        case SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "ptr.add" or "ptr.subtract" or "arm64.add" or "arm64.sub"
                                or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback,
                            Arguments: var ptrArgs
                        }:
                            foreach (var arg in ptrArgs)
                            {
                                foreach (var loc in SemanticExpressionWalk.All(arg).OfType<SemanticExpression.Local>())
                                {
                                    _addressedValueLocals.Add(loc.Id);
                                }
                            }

                            break;
                        case SemanticExpression.Dereference { Pointer: var ptr }:
                            foreach (var loc in SemanticExpressionWalk.All(ptr).OfType<SemanticExpression.Local>())
                            {
                                _addressedValueLocals.Add(loc.Id);
                            }

                            break;
                        case SemanticExpression.AddressOf { Target: var addrTarget }:
                            foreach (var loc in SemanticExpressionWalk.All(addrTarget).OfType<SemanticExpression.Local>())
                            {
                                _addressedValueLocals.Add(loc.Id);
                            }

                            break;
                    }
                }
            }

            bool IsTracked(int id) => eligibleIds?.Contains(id) ?? _solved.ContainsKey(id);

            void RecordUse(SemanticExpression expr, TypeKey? required)
            {
                if (expr is not SemanticExpression.Local local || !IsTracked(local.Id))
                {
                    return;
                }

                if (required is not { } req)
                {
                    return;
                }

                if (IsRoot(req, "System.Object"))
                {
                    return;
                }

                if (!_requiredUseTypes.TryGetValue(local.Id, out var list))
                {
                    _requiredUseTypes[local.Id] = list = [];
                }

                list.Add(req);
            }

            static SemanticExpression.Local? UnwrapDirectLocal(SemanticExpression candidate)
            {
                while (candidate is SemanticExpression.Unary { Operator: "cast" or "as", Operand: var inner })
                {
                    candidate = inner;
                }

                return candidate as SemanticExpression.Local;
            }

            void Walk(SemanticExpression expr, bool safeDirect)
            {
                switch (expr)
                {
                    case SemanticExpression.Local local when !safeDirect && IsTracked(local.Id):
                        _opaqueUseLocals.Add(local.Id);
                        return;
                    case SemanticExpression.Call call:
                        if (call.Receiver is { } rec)
                        {
                            if (UnwrapDirectLocal(rec) is { } recLocal
                                && call.Method is { DeclaringType: var decl }
                                && !(decl is { Namespace: "System", Name: "Single" or "Double" or "Half" }
                                    && _addressedValueLocals.Contains(recLocal.Id)))
                            {
                                RecordUse(recLocal, decl);
                            }
                            else
                            {
                                Walk(rec, safeDirect: false);
                            }
                        }

                        for (var i = 0; i < call.Arguments.Length; i++)
                        {
                            var arg = call.Arguments[i];
                            if (UnwrapDirectLocal(arg) is { } argLocal)
                            {
                                if (!call.ParameterTypes.IsDefaultOrEmpty && i < call.ParameterTypes.Length)
                                {
                                    if (call.ParameterTypes[i] is TypeConstraint.ManagedReference { Type: { } paramType })
                                    {
                                        RecordUse(argLocal, paramType);
                                    }
                                    else if (call.ParameterTypes[i] is not TypeConstraint.Unknown)
                                    {
                                        _opaqueUseLocals.Add(argLocal.Id);
                                    }
                                }
                                else if (IsTracked(argLocal.Id))
                                {
                                    _opaqueUseLocals.Add(argLocal.Id);
                                }
                            }
                            else
                            {
                                Walk(arg, safeDirect: false);
                            }
                        }

                        if (call.StructureReturn is { } sret)
                        {
                            Walk(sret, safeDirect: false);
                        }

                        if (call.HiddenMethodInfo is { } hm)
                        {
                            Walk(hm, safeDirect: false);
                        }

                        return;
                    case SemanticExpression.Field { IsStatic: false, Receiver: { } owner, Key.DeclaringType: var ownerType }:
                        if (owner is SemanticExpression.Local)
                        {
                            RecordUse(owner, ownerType);
                        }
                        else
                        {
                            Walk(owner, safeDirect: false);
                        }

                        return;
                    case SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right }:
                        Walk(left, safeDirect: left is SemanticExpression.Local);
                        Walk(right, safeDirect: right is SemanticExpression.Local);
                        return;
                    case SemanticExpression.Unary { Operator: "cast" or "as" or "is" or "!", Operand: var inner }:
                        Walk(inner, safeDirect: inner is SemanticExpression.Local);
                        return;
                    default:
                        foreach (var child in SemanticExpressionWalk.Children(expr))
                        {
                            Walk(child, safeDirect: false);
                        }

                        return;
                }
            }

            foreach (var (statement, activeReturnType) in AllStatementsWithReturnType(method))
            {
                switch (statement)
                {
                    case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: SemanticExpression.Local rhs }:
                        Walk(rhs, safeDirect: true);
                        break;
                    case SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }:
                        Walk(value, safeDirect: false);
                        break;
                    case SemanticStatement.Assign { Target: var target, Value: var value }:
                        Walk(target, safeDirect: false);
                        if (UnwrapDirectLocal(value) is { } dstValLocal && target.Type is TypeConstraint.ManagedReference { Type: { } dstType })
                        {
                            RecordUse(dstValLocal, dstType);
                        }
                        else
                        {
                            Walk(value, safeDirect: false);
                        }

                        break;
                    case SemanticStatement.Return { Value: { } returned }:
                        if (UnwrapDirectLocal(returned) is { } retValLocal && activeReturnType is TypeConstraint.ManagedReference { Type: { } retType })
                        {
                            RecordUse(retValLocal, retType);
                        }
                        else
                        {
                            Walk(returned, safeDirect: false);
                        }

                        break;
                    default:
                        foreach (var root in SemanticExpressionWalk.Roots(statement))
                        {
                            Walk(root, safeDirect: false);
                        }

                        break;
                }
            }
        }

        /// <summary>把弱的出现改成解；调用结果按 metadata 返回类型补上（引用、bool）。</summary>
        public SemanticExpression Rewrite(SemanticExpression expression, int[] count)
        {
            switch (expression)
            {
                // 值类型局部：Unknown / 无键 ref 直接定型；对于未曾作为访存/指针基址出现、体积 ≤ 8B 的单通用寄存器值类型（如 TimeSpan / IntPtr），
                // 无符号性的寄存器默认宽整数（i64:Unknown / i32:Unknown）同样是该值本身（如 `csel x0, x8, x9` 汇合两颗 TimeSpan），同步收拢为值类型。
                case SemanticExpression.Local local
                    when _valueLocals.Contains(local.Id)
                        && _solved.TryGetValue(local.Id, out var valueType)
                        && (local.Type is TypeConstraint.Unknown or TypeConstraint.ManagedReference { Type: null }
                            || (local.Type is TypeConstraint.Integer { Signedness: Signedness.Unknown, Width: 32 or 64 } rawGpr
                                && !_addressedValueLocals.Contains(local.Id)
                                && lookup?.UnboxedInstanceSize(valueType, context) is int valSize and > 0 and <= 8
                                && rawGpr.Width >= valSize * 8)):
                    count[0]++;
                    return local with { Type = new TypeConstraint.ManagedValue(valueType, local.Evidence) };
                case SemanticExpression.Local { Id: var valueId } when _valueLocals.Contains(valueId):
                    return expression;
                // 强枚举局部：将 Unknown 或同宽弱整数的出现收拢为具体枚举类型。
                case SemanticExpression.Local local
                    when _solvedEnums.TryGetValue(local.Id, out var solvedEnum)
                        && (local.Type is TypeConstraint.Unknown
                            || local.Type is TypeConstraint.Integer integer && integer.Width == solvedEnum.Underlying.Width):
                    count[0]++;
                    return local with { Type = solvedEnum with { Evidence = local.Evidence } };
                // 带指向类型的原生指针局部（含 void*）：将 Unknown、64 位整数或（当解出 T* 时）无类型指针的出现收拢为精确指针类型。
                case SemanticExpression.Local local
                    when _solvedPointers.TryGetValue(local.Id, out var solvedPtr)
                        && !TypeConstraintShape.Same(local.Type, solvedPtr)
                        && (local.Type is TypeConstraint.Unknown
                            or TypeConstraint.Integer { Width: 64 }
                            || (solvedPtr.Pointee is not null && local.Type is TypeConstraint.NativePointer { Pointee: null })):
                    count[0]++;
                    return local with { Type = solvedPtr with { Evidence = local.Evidence } };
                case SemanticExpression.Local local
                    when _solved.TryGetValue(local.Id, out var solved)
                        && !IsRoot(solved, "System.Object") && !IsRoot(solved, "System.Array")
                        && (IsWeak(local.Type) || IsStrictBaseOf(local.Type, solved) || IsStaleContradiction(local.Id, local.Type, solved)):
                    count[0]++;
                    return local with { Type = new TypeConstraint.ManagedReference(solved, local.Evidence) };
                case SemanticExpression.Call { Method: { } method } call
                    when IsWeak(call.Type)
                        && GenericInterfaceReturn(call) is { } genericReturn:
                    count[0]++;
                    return call with { Type = genericReturn };
                case SemanticExpression.Call { Method: { } method } call
                    when IsWeak(call.Type) && DeclaredReturn(method) is { } declared
                        && (declared is TypeConstraint.Integer { Width: 1 }
                            || declared is TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } }
                            || declared is TypeConstraint.ManagedReference { Type: { } key } && !IsValueKey(key)):
                    count[0]++;
                    return call with { Type = declared };
                // 条件选择两臂能合并出统一的托管引用、值类型、强枚举或原生指针时，同步修正 select 节点的弱类型（如 i64/Unknown），
                // 避免下游按 i64 包装返回值或生成 `(long)Il2CppIntrinsics.ToPointer(...)`。
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, _, _] } select
                    when IsWeak(select.Type):
                {
                    switch (FactOf(select))
                    {
                        case { Kind: FactKind.Strong, Type: { } selectType }:
                            count[0]++;
                            return select with { Type = new TypeConstraint.ManagedReference(selectType, select.Evidence) };
                        case { Kind: FactKind.Value, Type: { } valueSelectType }
                            when lookup?.UnboxedInstanceSize(valueSelectType, context) is int selectBytes and > 0 and <= 16:
                            count[0]++;
                            return select with { Type = new TypeConstraint.ManagedValue(valueSelectType, select.Evidence) };
                        case { Kind: FactKind.Enum, RawConstraint: TypeConstraint.Enum enumSelect }:
                            count[0]++;
                            return select with { Type = enumSelect with { Evidence = select.Evidence } };
                        case { Kind: FactKind.Pointer, RawConstraint: TypeConstraint.NativePointer ptrSelect }:
                            count[0]++;
                            return select with { Type = ptrSelect with { Evidence = select.Evidence } };
                        default:
                            return expression;
                    }
                }
                default:
                    return expression;
            }
        }

        /// <summary>
        /// 出现上的类型是定义解的严格基类（定义都是 <c>GetSoundData()</c> 返回的 SoundDataSO，出现却按某次
        /// <c>op_Equality(Object, Object)</c> 的形参定成了 UnityEngine.Object）：换成更派生的解。值确实是那个派生类型，
        /// 接受基类的每一处使用都接受它；只在 metadata 证明可赋值时才换。
        /// </summary>
        private bool IsStrictBaseOf(TypeConstraint current, TypeKey solved) =>
            current is TypeConstraint.ManagedReference { Type: { } key }
            && !AccessPathFacts.SameType(key, solved)
            && !IsValueKey(key)
            && lookup?.IsAssignableTo(solved, key, context) == true
            && lookup.IsAssignableTo(key, solved, context) != true;

        /// <summary>
        /// 所有定义共同证明局部是具体托管引用 <paramref name="solved"/>，但旧节点仍残留着与它互不可赋的引用类型
        /// （例如 φ 拆分 / 间接派发还原前的旧寄存器类型 <c>IDictionary</c> 对 <c>IEnumerable</c>）或已标量替换的值类型显示类：
        /// 该旧类型不可能合法承载任何定义值，必须刷新为定义解，避免发射出运行时必抛的 <c>(Stale)((object)expr)</c>。
        /// </summary>
        private bool IsStaleContradiction(int id, TypeConstraint current, TypeKey solved)
        {
            if (current is TypeConstraint.ManagedValue { Type: var valueKey }
                && !IsValueKey(solved)
                && DisplayClassLambdaFolding.IsDisplayClassName(valueKey.Name))
            {
                return true;
            }

            if (current is not TypeConstraint.ManagedReference { Type: { } key }
                || IsValueKey(key)
                || AccessPathFacts.SameType(key, solved))
            {
                return false;
            }

            var solvedToKey = lookup?.IsAssignableTo(solved, key, context);
            if (solvedToKey == true)
            {
                return false;
            }

            var hasRequired = _requiredUseTypes.TryGetValue(id, out var required) && required.Count > 0;
            var allUsesAcceptSolved = !hasRequired
                || required!.All(req => AccessPathFacts.SameType(solved, req)
                    || lookup?.IsAssignableTo(solved, req, context) == true);
            if (!allUsesAcceptSolved)
            {
                return false;
            }

            var keyToSolved = lookup?.IsAssignableTo(key, solved, context);
            if (solvedToKey == false && keyToSolved == false)
            {
                // 两个具体非接口类互相不可赋值（如 DescriptionAttribute 与 Enum）：
                // 即使存在尚未解开的动态使用点（load.unknown / call.indirect，处于 _opaqueUseLocals），
                // 旧类标注在 CLR 类型系统下绝无可能合法承载 solved，必须刷新为定义解，避免后续虚派发按错类查 vtable（静默错码）。
                if (!_opaqueUseLocals.Contains(id)
                    || (lookup?.IsInterface(key) != true && lookup?.IsInterface(solved) != true))
                {
                    return true;
                }

                return false;
            }

            if (_opaqueUseLocals.Contains(id))
            {
                return false;
            }

            // 接口或更派生的旧寄存器类型（如 IDictionary`2 对 IEnumerable`1、IReadOnlyDictionary`2 对 ICollection）：
            // 定义解 solved 无法赋给旧类型 key，且全部使用点都能直接接受 solved（没有任何使用点依赖 key 的专有成员），
            // 说明 key 是拆分/间接派发前的过期寄存器标注，应刷新为定义解 solved。
            return hasRequired;
        }

        private bool IsWeak(TypeConstraint type) => type switch
        {
            TypeConstraint.Unknown or TypeConstraint.NativePointer => true,
            TypeConstraint.Integer { Width: 64 } => true,
            TypeConstraint.Conflict conflict => IsRefinableConflict(conflict),
            TypeConstraint.ManagedReference { Type: null } => true,
            TypeConstraint.ManagedReference { Type: { } key } => IsRoot(key, "System.Object")
                || IsRoot(key, "System.Array")
                || key.Name is "T" or "T1" or "T2"
                || FactDbSemanticAdapters.IsBareTypeParameter(key)
                    && lookup?.IsValueType(key, context) is null
                    && lookup?.IsInterface(key) is null
                || key.Name.Contains('`', StringComparison.Ordinal) && key.Arguments.Length == 0,
            _ => false
        };

        /// <summary>
        /// 仅由弱/位宽模糊标量（<see cref="TypeConstraint.Unknown"/> / <see cref="TypeConstraint.Integer"/> /
        /// <see cref="TypeConstraint.Float"/> / <see cref="TypeConstraint.NativePointer"/>）构成的 <see cref="TypeConstraint.Conflict"/>
        /// 属于可精化的冲突（例如浮点常量经整数搬运或向量通道初始化产生的 Float/Integer 冲突），允许被强定义或强使用约束覆盖；
        /// 含具体托管引用/值类型/枚举的冲突仍保持不可覆盖。
        /// </summary>
        private static bool IsRefinableConflict(TypeConstraint type, int depth = 0) =>
            depth < 8 && type switch
            {
                TypeConstraint.Unknown or TypeConstraint.NativePointer or TypeConstraint.Integer or TypeConstraint.Float => true,
                TypeConstraint.Conflict conflict => IsRefinableConflict(conflict.Left, depth + 1)
                    && IsRefinableConflict(conflict.Right, depth + 1),
                _ => false
            };
    }

    }

    private static class CaughtExceptionSolver
    {
    public static (SemanticMethod Method, int Folded) Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var unsafeLocals = SemanticDefinitions.ByRefArguments(method);
        foreach (var expr in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            switch (expr)
            {
                case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed }:
                    unsafeLocals.Add(addressed.Id);
                    break;
                case SemanticExpression.Lambda lambda:
                    foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                    {
                        unsafeLocals.Add(captured.Id);
                    }

                    break;
            }
        }

        // 流敏感前向必达（MUST）数据流：
        // 仅当某局部在读取点处沿所有到达路径均必为 __cxa_begin_catch 包装指针（或经拷贝链传来的包装指针）时，
        // 才把 load.unknown(w, 0) 折成 caught.exception。
        // 这样既防止复用寄存器在 __cxa_begin_catch 之前的无关读被误改，也不因 catch 块复用了 x0 而错失折叠。
        var cfg = SemanticCfg.Build(method);
        var preds = new Dictionary<int, List<int>>(method.Blocks.Count);
        foreach (var block in method.Blocks)
        {
            foreach (var succ in cfg.SuccessorsOf(block.Id, includeExceptions: true))
            {
                if (!preds.TryGetValue(succ, out var list))
                {
                    preds[succ] = list = [];
                }

                list.Add(block.Id);
            }
        }

        var inWrappers = new Dictionary<int, HashSet<int>>(method.Blocks.Count);
        var outWrappers = new Dictionary<int, HashSet<int>>(method.Blocks.Count);
        var entryId = method.EntryBlockId;
        inWrappers[entryId] = [];

        var blocksById = method.Blocks.ToDictionary(block => block.Id);
        var rpo = cfg.ReversePostOrder(includeExceptions: true);
        var work = new Queue<int>(rpo.Count);
        var queued = new HashSet<int>(rpo.Count);
        foreach (var blockId in rpo)
        {
            work.Enqueue(blockId);
            queued.Add(blockId);
        }

        while (work.TryDequeue(out var blockId))
        {
            queued.Remove(blockId);
            if (!blocksById.TryGetValue(blockId, out var block))
            {
                continue;
            }

            HashSet<int> entrySet;
            if (block.Id == entryId || cfg.HasUnresolvedIndirectBranch && block.Id != entryId && !preds.ContainsKey(block.Id))
            {
                entrySet = [];
            }
            else if (preds.TryGetValue(block.Id, out var incoming) && incoming.Count > 0)
            {
                HashSet<int>? inter = null;
                foreach (var pred in incoming)
                {
                    if (!outWrappers.TryGetValue(pred, out var predOut))
                    {
                        continue;
                    }

                    if (inter is null)
                    {
                        inter = new HashSet<int>(predOut);
                    }
                    else
                    {
                        inter.IntersectWith(predOut);
                    }
                }

                entrySet = inter ?? [];
            }
            else
            {
                entrySet = [];
            }

            var inChanged = !inWrappers.TryGetValue(block.Id, out var prevIn) || !prevIn.SetEquals(entrySet);
            if (inChanged)
            {
                inWrappers[block.Id] = entrySet;
            }

            if (outWrappers.ContainsKey(block.Id) && !inChanged)
            {
                continue;
            }

            var current = new HashSet<int>(entrySet);
            foreach (var statement in block.Statements)
            {
                TransferStatement(statement, current, unsafeLocals);
            }

            if (!outWrappers.TryGetValue(block.Id, out var prevOut) || !prevOut.SetEquals(current))
            {
                outWrappers[block.Id] = current;
                foreach (var succ in cfg.SuccessorsOf(block.Id, includeExceptions: true))
                {
                    if (blocksById.ContainsKey(succ) && queued.Add(succ))
                    {
                        work.Enqueue(succ);
                    }
                }
            }
        }

        var folded = 0;
        var blocks = method.Blocks.Select(block =>
        {
            var current = new HashSet<int>(inWrappers.GetValueOrDefault(block.Id) ?? []);
            var nextStatements = new SemanticStatement[block.Statements.Length];
            var blockChanged = false;
            for (var i = 0; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                var rewritten = SemanticExpressionRewrite.Statement(statement, expression =>
                {
                    if (expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown" } load
                        && IsOffsetZero(load)
                        && (IsWrapperSource(load.Arguments[0])
                            || (load.Arguments[0] is SemanticExpression.Local { Id: var id } && current.Contains(id))))
                    {
                        folded++;
                        return StructuredCxxPersonality.CaughtException(load.Evidence);
                    }

                    return expression;
                });
                nextStatements[i] = rewritten;
                blockChanged |= !ReferenceEquals(rewritten, statement);
                TransferStatement(statement, current, unsafeLocals);
            }

            return blockChanged ? block with { Statements = [.. nextStatements] } : block;
        }).ToList();
        return folded == 0
            ? (method, 0)
            : (ReplaceMethodBlocks(method, blocks), folded);
    }

    private static void TransferStatement(
        SemanticStatement statement,
        HashSet<int> current,
        HashSet<int> unsafeLocals)
    {
        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            foreach (var byRefId in SemanticFlow.ByRefLocals(expr))
            {
                current.Remove(byRefId);
            }
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
        {
            if (unsafeLocals.Contains(target.Id))
            {
                current.Remove(target.Id);
            }
            else if (IsWrapperSource(value)
                || (value is SemanticExpression.Local src && current.Contains(src.Id)))
            {
                current.Add(target.Id);
            }
            else
            {
                current.Remove(target.Id);
            }
        }
    }

    private static bool IsWrapperSource(SemanticExpression expression) =>
        StructuredCxxPersonality.IsBeginCatch(expression) || StructuredCxxPersonality.IsCaughtWrapper(expression);

    private static bool IsOffsetZero(SemanticExpression.RuntimeIntrinsic load) =>
        load.Arguments.Length == 1
        || load.Arguments.Length == 2 && AccessPathFacts.TryInteger(load.Arguments[1], out var offset) && offset == 0;

    }

    private static class EnumPlaceholderSolver
    {
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return method;
        }

        var context = method.Method.DeclaringType;
        var localSlots = new Dictionary<int, (TypeKey Root, ImmutableArray<(int VarId, TypeKey Placeholder)> Leaves)>();
        var varPlaceholder = new List<TypeKey>();

        foreach (var node in method.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All))
        {
            if (node is not SemanticExpression.Local local
                || localSlots.ContainsKey(local.Id)
                || KeyOf(local.Type) is not { } rawRoot)
            {
                continue;
            }

            var root = PrintedGenericTypeKeys.Normalize(rawRoot);
            if (!ContainsEnumPlaceholder(root))
            {
                continue;
            }

            var leaves = ImmutableArray.CreateBuilder<(int VarId, TypeKey Placeholder)>();
            AllocateLeaves(root, varPlaceholder, leaves);
            if (leaves.Count > 0)
            {
                localSlots[local.Id] = (root, leaves.ToImmutable());
            }
        }

        if (localSlots.Count == 0)
        {
            return method;
        }

        var count = varPlaceholder.Count;
        var parent = Enumerable.Range(0, count).ToArray();
        int Find(int x)
        {
            while (parent[x] != x)
            {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            return x;
        }

        void Union(int a, int b)
        {
            var ra = Find(a);
            var rb = Find(b);
            if (ra != rb)
            {
                parent[ra] = rb;
            }
        }

        var evidence = new (TypeKey? Enum, bool Conflicted)[count];
        void Witness(int varId, TypeKey candidate)
        {
            candidate = PrintedGenericTypeKeys.Normalize(candidate);
            if (ContainsEnumPlaceholder(candidate))
            {
                return;
            }

            var placeholder = varPlaceholder[varId];
            if (!MatchesUnderlying(candidate, placeholder, lookup, context))
            {
                return;
            }

            ref var slot = ref evidence[varId];
            if (slot.Conflicted)
            {
                return;
            }

            if (slot.Enum is { } prior && !TypeKey.SameDefinition(prior, candidate))
            {
                slot = (null, true);
                return;
            }

            slot.Enum = candidate;
        }

        void UnifyLocalWithTypeTree(int localId, TypeKey witnessTree, bool allowNullableElementUnwrap = false)
        {
            if (!localSlots.TryGetValue(localId, out var info))
            {
                return;
            }

            witnessTree = PrintedGenericTypeKeys.Normalize(witnessTree);
            var cursor = 0;
            if (IsNullable(info.Root) && allowNullableElementUnwrap && !IsNullable(witnessTree))
            {
                UnifyTree(info.Root.Arguments[0], witnessTree, info.Leaves, ref cursor);
                return;
            }

            UnifyTree(info.Root, witnessTree, info.Leaves, ref cursor);
        }

        void UnifyTree(
            TypeKey pattern,
            TypeKey actual,
            ImmutableArray<(int VarId, TypeKey Placeholder)> leaves,
            ref int cursor)
        {
            if (IsSharedEnum(pattern))
            {
                if (cursor < leaves.Length)
                {
                    var leaf = leaves[cursor++];
                    Witness(leaf.VarId, actual);
                }
                return;
            }

            if (!pattern.IsConstructed)
            {
                return;
            }

            var leafSpanStart = cursor;
            var subLeafCount = CountEnumPlaceholders(pattern);
            if (!actual.IsConstructed
                || actual.Arguments.Length != pattern.Arguments.Length
                || !TypeKey.SameDefinition(pattern, actual))
            {
                cursor = leafSpanStart + subLeafCount;
                return;
            }

            for (var i = 0; i < pattern.Arguments.Length; i++)
            {
                UnifyTree(pattern.Arguments[i], actual.Arguments[i], leaves, ref cursor);
            }
        }

        void UnifyTwoLocals(int leftId, int rightId, bool unwrapRightNullable = false)
        {
            if (!localSlots.TryGetValue(leftId, out var left)
                || !localSlots.TryGetValue(rightId, out var right))
            {
                return;
            }

            if (unwrapRightNullable && IsNullable(right.Root) && !IsNullable(left.Root))
            {
                if (left.Leaves.Length == right.Leaves.Length)
                {
                    for (var i = 0; i < left.Leaves.Length; i++)
                    {
                        if (TypeKey.SameDefinition(left.Leaves[i].Placeholder, right.Leaves[i].Placeholder))
                        {
                            Union(left.Leaves[i].VarId, right.Leaves[i].VarId);
                        }
                    }
                }
                return;
            }

            if (left.Leaves.Length == right.Leaves.Length
                && SameTreeSkeleton(left.Root, right.Root))
            {
                for (var i = 0; i < left.Leaves.Length; i++)
                {
                    if (TypeKey.SameDefinition(left.Leaves[i].Placeholder, right.Leaves[i].Placeholder))
                    {
                        Union(left.Leaves[i].VarId, right.Leaves[i].VarId);
                    }
                }
            }
        }

        void ObserveValueIntoLocal(int localId, SemanticExpression value)
        {
            if (PeelLocal(value) is { } rhsLocal && localSlots.ContainsKey(rhsLocal.Id))
            {
                UnifyTwoLocals(localId, rhsLocal.Id);
            }

            if (NullableReadSource(value) is { } nullableLocal && localSlots.ContainsKey(nullableLocal))
            {
                UnifyTwoLocals(localId, nullableLocal, unwrapRightNullable: true);
            }

            if (value is SemanticExpression.NewObject { ObjectType: var created, Arguments: [var arg] }
                && IsNullable(PrintedGenericTypeKeys.Normalize(created))
                && EnumWitness(arg) is { } ctorEnum)
            {
                UnifyLocalWithTypeTree(localId, ctorEnum, allowNullableElementUnwrap: true);
                return;
            }

            if (EnumWitness(value) is { } directEnum)
            {
                UnifyLocalWithTypeTree(localId, directEnum, allowNullableElementUnwrap: true);
                return;
            }

            if (KeyOf(value.Type) is { } valueKey)
            {
                UnifyLocalWithTypeTree(localId, valueKey);
            }
        }

        void ObserveLocalIntoSlot(SemanticExpression expression, TypeConstraint slot)
        {
            if (KeyOf(slot) is not { } rawTargetKey)
            {
                return;
            }

            var targetKey = PrintedGenericTypeKeys.Normalize(rawTargetKey);
            if (PeelLocal(expression) is { } direct && localSlots.ContainsKey(direct.Id))
            {
                UnifyLocalWithTypeTree(direct.Id, targetKey, allowNullableElementUnwrap: false);
                if (localSlots.TryGetValue(direct.Id, out var info)
                    && IsSharedEnum(info.Root)
                    && IsNullable(targetKey))
                {
                    UnifyLocalWithTypeTree(direct.Id, targetKey.Arguments[0]);
                }
            }
            else if (NullableReadSource(expression) is { } nullableId && localSlots.ContainsKey(nullableId))
            {
                var unwrapped = IsNullable(targetKey) ? targetKey.Arguments[0] : targetKey;
                UnifyLocalWithTypeTree(nullableId, unwrapped, allowNullableElementUnwrap: true);
            }
        }

        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var rhs }
                    && localSlots.ContainsKey(target.Id))
                {
                    ObserveValueIntoLocal(target.Id, rhs);
                }

                if (statement is SemanticStatement.Assign { Target: var sink, Value: var stored }
                    && sink is not SemanticExpression.Local)
                {
                    ObserveLocalIntoSlot(stored, sink.Type);
                }

                if (statement is SemanticStatement.Return { Value: { } returned })
                {
                    ObserveLocalIntoSlot(returned, method.ReturnType);
                }

                foreach (var node in SemanticExpressionWalk.All(statement))
                {
                    switch (node)
                    {
                        case SemanticExpression.Call call when !call.ParameterTypes.IsDefaultOrEmpty:
                            for (var i = 0; i < call.Arguments.Length && i < call.ParameterTypes.Length; i++)
                                ObserveLocalIntoSlot(call.Arguments[i], call.ParameterTypes[i]);
                            break;
                        case SemanticExpression.NewObject creation when !creation.ParameterTypes.IsDefaultOrEmpty:
                            for (var i = 0; i < creation.Arguments.Length && i < creation.ParameterTypes.Length; i++)
                                ObserveLocalIntoSlot(creation.Arguments[i], creation.ParameterTypes[i]);
                            break;
                        case SemanticExpression.Binary { Operator: "==" or "!=", Left: var left, Right: var right }:
                            if (KeyOf(right.Type) is not null) ObserveLocalIntoSlot(left, right.Type);
                            else if (EnumWitness(right) is { } re) ObserveLocalIntoSlot(left, new TypeConstraint.ManagedValue(re, right.Evidence));
                            if (KeyOf(left.Type) is not null) ObserveLocalIntoSlot(right, left.Type);
                            else if (EnumWitness(left) is { } le) ObserveLocalIntoSlot(right, new TypeConstraint.ManagedValue(le, left.Evidence));
                            break;
                    }
                }
            }
        }

        var merged = new Dictionary<int, (TypeKey? Enum, bool Conflicted)>();
        for (var v = 0; v < count; v++)
        {
            var root = Find(v);
            var item = evidence[v];
            var group = merged.GetValueOrDefault(root);
            if (group.Conflicted || item.Conflicted)
            {
                merged[root] = (null, true);
            }
            else if (item.Enum is { } candidate)
            {
                merged[root] = group.Enum is { } prior && !TypeKey.SameDefinition(prior, candidate)
                    ? (null, true)
                    : (candidate, false);
            }
        }

        var resolvedLocals = new Dictionary<int, TypeKey>();
        var placeholderSubstitutions = new Dictionary<TypeKey, TypeKey>();
        var placeholderConflicts = new HashSet<TypeKey>();

        foreach (var (localId, info) in localSlots)
        {
            var cursor = 0;
            var changed = false;
            var closedRoot = SubstituteLeaves(info.Root, info.Leaves, ref cursor, ref changed);
            if (changed)
            {
                resolvedLocals[localId] = closedRoot;
            }
        }

        TypeKey SubstituteLeaves(
            TypeKey tree,
            ImmutableArray<(int VarId, TypeKey Placeholder)> leaves,
            ref int cursor,
            ref bool changed)
        {
            if (IsSharedEnum(tree))
            {
                if (cursor < leaves.Length)
                {
                    var leaf = leaves[cursor++];
                    var group = merged.GetValueOrDefault(Find(leaf.VarId));
                    if (!group.Conflicted && group.Enum is { } resolved)
                    {
                        changed = true;
                        RecordGlobalPlaceholder(leaf.Placeholder, resolved);
                        return resolved;
                    }
                }
                return tree;
            }

            if (!tree.IsConstructed)
            {
                return tree;
            }

            ImmutableArray<TypeKey>.Builder? args = null;
            for (var i = 0; i < tree.Arguments.Length; i++)
            {
                var subChanged = false;
                var next = SubstituteLeaves(tree.Arguments[i], leaves, ref cursor, ref subChanged);
                if (subChanged)
                {
                    changed = true;
                    args ??= tree.Arguments.ToBuilder();
                    args[i] = next;
                }
            }

            return args is null ? tree : tree with { GenericArguments = args.ToImmutable() };
        }

        void RecordGlobalPlaceholder(TypeKey placeholder, TypeKey resolved)
        {
            if (placeholderConflicts.Contains(placeholder))
            {
                return;
            }
            if (placeholderSubstitutions.TryGetValue(placeholder, out var prior)
                && !TypeKey.SameDefinition(prior, resolved))
            {
                placeholderSubstitutions.Remove(placeholder);
                placeholderConflicts.Add(placeholder);
                return;
            }
            placeholderSubstitutions[placeholder] = resolved;
        }

        if (resolvedLocals.Count == 0)
        {
            return method;
        }

        TypeKey RewriteUnambiguousPlaceholders(TypeKey rawType)
        {
            var type = PrintedGenericTypeKeys.Normalize(rawType);
            if (IsSharedEnum(type))
            {
                return placeholderSubstitutions.TryGetValue(type, out var resolved) ? resolved : rawType;
            }
            if (!type.IsConstructed)
            {
                return rawType;
            }
            ImmutableArray<TypeKey>.Builder? args = null;
            for (var i = 0; i < type.Arguments.Length; i++)
            {
                var next = RewriteUnambiguousPlaceholders(type.Arguments[i]);
                if (next != type.Arguments[i])
                {
                    args ??= type.Arguments.ToBuilder();
                    args[i] = next;
                }
            }
            return args is null ? rawType : type with { GenericArguments = args.ToImmutable() };
        }

        TypeConstraint RewriteConstraint(TypeConstraint constraint) => constraint switch
        {
            TypeConstraint.ManagedValue { Type: var vt } v when RewriteUnambiguousPlaceholders(vt) is var next && next != vt => v with { Type = next },
            TypeConstraint.ManagedReference { Type: { } rt } r when RewriteUnambiguousPlaceholders(rt) is var next && next != rt => r with { Type = next },
            TypeConstraint.ManagedByRef { Type: { } bt } b when RewriteUnambiguousPlaceholders(bt) is var next && next != bt => b with { Type = next },
            _ => constraint
        };

        TypeConstraint RetypeLocalConstraint(TypeConstraint original, TypeKey closed) => original switch
        {
            TypeConstraint.ManagedValue v => v with { Type = closed },
            TypeConstraint.ManagedReference r => r with { Type = closed },
            TypeConstraint.ManagedByRef b => b with { Type = closed },
            _ => lookup.IsValueType(closed) == true
                ? new TypeConstraint.ManagedValue(closed, original.Evidence)
                : new TypeConstraint.ManagedReference(closed, original.Evidence)
        };

        SemanticExpression RewriteNode(SemanticExpression node) => node switch
        {
            SemanticExpression.Local local when resolvedLocals.TryGetValue(local.Id, out var closed) =>
                local with { Type = RetypeLocalConstraint(local.Type, closed) },
            SemanticExpression.NewObject { ObjectType: var objType, Arguments: [var raw] } creation
                when IsNullable(PrintedGenericTypeKeys.Normalize(objType))
                    && RewriteUnambiguousPlaceholders(objType) is var closedNullable
                    && closedNullable != objType =>
                new SemanticExpression.NewObject(
                    closedNullable,
                    [UnwrapValueField(raw, closedNullable.Arguments[0])],
                    new TypeConstraint.ManagedValue(closedNullable, creation.Type.Evidence),
                    creation.Evidence,
                    [new TypeConstraint.ManagedValue(closedNullable.Arguments[0], raw.Evidence)]),
            SemanticExpression.NewObject creation
                when RewriteUnambiguousPlaceholders(creation.ObjectType) is var closedObj && closedObj != creation.ObjectType =>
                creation with
                {
                    ObjectType = closedObj,
                    Type = RewriteConstraint(creation.Type),
                    ParameterTypes = creation.ParameterTypes.IsDefaultOrEmpty
                        ? creation.ParameterTypes
                        : [.. creation.ParameterTypes.Select(RewriteConstraint)]
                },
            SemanticExpression.Call { Receiver: { } receiver, Method: { } key } call
                when ((receiver is SemanticExpression.Local recvLoc && resolvedLocals.TryGetValue(recvLoc.Id, out var resolvedRecv)
                        ? resolvedRecv
                        : KeyOf(receiver.Type)) is { } rawReceiverKey)
                    && PrintedGenericTypeKeys.Normalize(rawReceiverKey) is var receiverKey
                    && IsNullable(receiverKey)
                    && !ContainsEnumPlaceholder(receiverKey)
                    && IsNullable(PrintedGenericTypeKeys.Normalize(key.DeclaringType))
                    && ContainsEnumPlaceholder(PrintedGenericTypeKeys.Normalize(key.DeclaringType)) =>
                call with
                {
                    Method = key with { DeclaringType = receiverKey },
                    Type = key.Name is "GetValueOrDefault" or "get_Value" && call.Arguments.IsEmpty
                        ? new TypeConstraint.ManagedValue(receiverKey.Arguments[0], call.Type.Evidence)
                        : RewriteConstraint(call.Type),
                    ParameterTypes = call.ParameterTypes.IsDefaultOrEmpty
                        ? call.ParameterTypes
                        : [.. call.ParameterTypes.Select(RewriteConstraint)]
                },
            SemanticExpression.Call call when RewriteConstraint(call.Type) is var ct
                && (!ReferenceEquals(ct, call.Type)
                    || (!call.ParameterTypes.IsDefaultOrEmpty && call.ParameterTypes.Any(p => !ReferenceEquals(RewriteConstraint(p), p)))) =>
                call with
                {
                    Type = ct,
                    ParameterTypes = call.ParameterTypes.IsDefaultOrEmpty
                        ? call.ParameterTypes
                        : [.. call.ParameterTypes.Select(RewriteConstraint)]
                },
            _ => node
        };

        var rewrittenBlocks = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var changedBlock = false;
            var builder = block.Statements.ToBuilder();
            for (var index = 0; index < builder.Count; index++)
            {
                var statement = builder[index];
                SemanticStatement updated;
                if (statement is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: SemanticExpression.NewObject { ObjectType: var created, Arguments: [var arg] } creation
                    } assign
                    && resolvedLocals.TryGetValue(target.Id, out var closedTarget)
                    && IsNullable(closedTarget)
                    && IsNullable(PrintedGenericTypeKeys.Normalize(created))
                    && !ContainsEnumPlaceholder(closedTarget))
                {
                    var enumKey = closedTarget.Arguments[0];
                    var rewrittenArg = SemanticExpressionMap.Map(UnwrapValueField(arg, enumKey), RewriteNode);
                    var updatedTarget = (SemanticExpression.Local)RewriteNode(target);
                    updated = assign with
                    {
                        Target = updatedTarget,
                        Value = new SemanticExpression.NewObject(
                            closedTarget,
                            [rewrittenArg],
                            new TypeConstraint.ManagedValue(closedTarget, creation.Type.Evidence),
                            creation.Evidence,
                            [new TypeConstraint.ManagedValue(enumKey, rewrittenArg.Evidence)])
                    };
                }
                else
                {
                    updated = SemanticExpressionMap.Map(statement, RewriteNode);
                }

                if (!ReferenceEquals(updated, statement) && updated != statement)
                {
                    builder[index] = updated;
                    changedBlock = true;
                }
            }

            if (changedBlock)
            {
                rewrittenBlocks[block.Id] = block with { Statements = builder.ToImmutable() };
            }
        }

        return rewrittenBlocks.Count == 0 ? method : SemanticReachability.KeepReachable(method, rewrittenBlocks);
    }

    private static bool IsSharedEnum(TypeKey key) =>
        SharedGenericPlaceholders.EnumUnderlying(key) is not null;

    private static void AllocateLeaves(
        TypeKey tree,
        List<TypeKey> varPlaceholder,
        ImmutableArray<(int VarId, TypeKey Placeholder)>.Builder leaves)
    {
        if (IsSharedEnum(tree))
        {
            var id = varPlaceholder.Count;
            varPlaceholder.Add(tree);
            leaves.Add((id, tree));
            return;
        }

        if (!tree.IsConstructed)
        {
            return;
        }

        foreach (var arg in tree.Arguments)
        {
            AllocateLeaves(arg, varPlaceholder, leaves);
        }
    }

    private static bool ContainsEnumPlaceholder(TypeKey type)
    {
        type = PrintedGenericTypeKeys.Normalize(type);
        return IsSharedEnum(type)
            || (type.IsConstructed && type.Arguments.Any(ContainsEnumPlaceholder));
    }

    private static int CountEnumPlaceholders(TypeKey type)
    {
        type = PrintedGenericTypeKeys.Normalize(type);
        return IsSharedEnum(type)
            ? 1
            : type.IsConstructed
                ? type.Arguments.Sum(CountEnumPlaceholders)
                : 0;
    }

    private static bool SameTreeSkeleton(TypeKey left, TypeKey right)
    {
        left = PrintedGenericTypeKeys.Normalize(left);
        right = PrintedGenericTypeKeys.Normalize(right);
        if (IsSharedEnum(left) && IsSharedEnum(right))
        {
            return TypeKey.SameDefinition(left, right);
        }
        if (!left.IsConstructed || !right.IsConstructed
            || left.Arguments.Length != right.Arguments.Length
            || !TypeKey.SameDefinition(left, right))
        {
            return false;
        }
        for (var i = 0; i < left.Arguments.Length; i++)
        {
            if (!SameTreeSkeleton(left.Arguments[i], right.Arguments[i]))
            {
                return false;
            }
        }
        return true;
    }

    private static TypeKey? KeyOf(TypeConstraint constraint) => constraint switch
    {
        TypeConstraint.ManagedValue v => v.Type,
        TypeConstraint.ManagedReference r => r.Type,
        TypeConstraint.ManagedByRef { Type: { } b } => b,
        _ => null
    };

    private static bool IsNullable(TypeKey type) =>
        type is { Namespace: "System", Name: "Nullable`1" or "Nullable", Arguments.Length: 1 }
        && (string.IsNullOrEmpty(type.Assembly) || TypeKey.IsCoreLibAssembly(type.Assembly));

    private static SemanticExpression.Local? PeelLocal(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" or "as" } unary)
        {
            expression = unary.Operand;
        }
        return expression as SemanticExpression.Local;
    }

    private static int? NullableReadSource(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            Receiver: SemanticExpression.Local receiver,
            Method: { Name: "GetValueOrDefault" or "get_Value" } method,
            Arguments.IsEmpty: true
        } && IsNullable(PrintedGenericTypeKeys.Normalize(method.DeclaringType))
            ? receiver.Id
            : null;

    private static TypeKey? EnumWitness(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" } unary)
        {
            if (unary.Type is TypeConstraint.ManagedValue { Type: var castKey } && !ContainsEnumPlaceholder(castKey))
            {
                return castKey;
            }
            expression = unary.Operand;
        }

        if (expression is SemanticExpression.Field { IsStatic: false, Key: { Name: "value__", DeclaringType: var owner } }
            && !ContainsEnumPlaceholder(owner))
        {
            return owner;
        }

        return expression.Type is TypeConstraint.ManagedValue { Type: var direct } && !ContainsEnumPlaceholder(direct)
            ? direct
            : null;
    }

    private static SemanticExpression UnwrapValueField(SemanticExpression expression, TypeKey enumType)
    {
        var current = expression;
        while (current is SemanticExpression.Unary { Operator: "cast" } unary)
        {
            current = unary.Operand;
        }

        if (current is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver, Key: { Name: "value__", DeclaringType: var owner } }
            && TypeKey.SameDefinition(owner, enumType))
        {
            return receiver;
        }

        return expression;
    }

    private static bool MatchesUnderlying(
        TypeKey candidate,
        TypeKey placeholder,
        IInstanceFieldLookup lookup,
        TypeKey context)
    {
        if (SharedGenericPlaceholders.EnumUnderlying(placeholder) is not var (width, signedness))
        {
            return false;
        }

        TypeConstraint? underlying = lookup.FindInstanceFieldByName(candidate, "value__", context)?.Type;
        if (underlying is null && lookup.ValueTypeInstanceFields(candidate, context) is { } fields)
        {
            foreach (var field in fields)
            {
                if (field.Key.Name == "value__")
                {
                    underlying = field.Type;
                    break;
                }
            }
        }

        return underlying is TypeConstraint.Integer { Width: var actualWidth, Signedness: var actualSign }
            && actualWidth == width
            && actualSign == signedness;
    }

    }
}
