using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 非托管指针（ECMA-335 ELEMENT_TYPE_PTR，C# 的 <c>T*</c>）沿局部传开。metadata 只给形参、字段、返回值写了指针类型；
/// 机器码里指针就是 64 位整数：拷进寄存器、加减字节位移、在循环里一步步往前推（<c>pMe += 2</c>），装它的局部一律定成 i64，
/// 发射成 <c>long</c>，经它的读写写不成 <c>p[i]</c>，只能留成 <c>load.unknown</c> / <c>store.unknown</c>
/// （BCL 的 Uri / UriHelper / IPv6AddressHelper、Mono.Security、引擎模块里的 unsafe 代码成片如此）。
/// <para>
/// 只用语言事实（ECMA-334 §23.6.7）：指针加减整数还是同一种指针（字节位移不是元素宽的整数倍时发射成 <c>(T*)((byte*)p + k)</c>），
/// 拷贝、select 的两臂、加宽转换不改类型；null（常数 0）与任何指针相容。一个局部的每一次定义都是 T* 的值（至少一次不是 null）时
/// 它就是 T*：按乐观不动点求，环上的局部先当「还没定」，有一次定义不是指针、或两种元素类型冲突就退出。两个指针相减是元素距离、
/// 不是指针。只认元素能写成 C# 指针的：整数、字符、浮点、枚举、值类型、指针；<c>void*</c> 不能做算术与解引用，托管引用没有指针。
/// </para>
/// 局部定了型以后，经它的读写由 <see cref="ArrayAddressing"/> 按元素宽收成 <c>p[i]</c>（以前只认形参 / 字段上的指针），
/// 发射端按元素宽把字节位移换成元素个数。
/// </summary>
public static class UnmanagedPointerTyping
{
    public static SemanticMethod Apply(SemanticMethod method, IInstanceFieldLookup? lookup = null, IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        var pointerWidth = SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi) * 8;
        var addressTaken = AddressTaken(method);
        var knownNull = CollectKnownNullLocalsByBlock(method, addressTaken);
        var solver = SolveDefinitions(method, lookup, pointerWidth, addressTaken, knownNull);
        return Retype(method, solver, addressTaken, knownNull);
    }

    /// <summary>先联立候选地址、循环回边及其他定义，只有被证明是指针的局部才可提交改写。</summary>
    internal static void ValidateAddressSeeds(
        SemanticMethod method, IInstanceFieldLookup lookup, int pointerBytes,
        Dictionary<SemanticStatement.Assign, SemanticExpression> seeds)
    {
        if (seeds.Count == 0) return;
        var addressTaken = AddressTaken(method);
        var solver = SolveDefinitions(method, lookup, pointerBytes * 8, addressTaken,
            CollectKnownNullLocalsByBlock(method, addressTaken), seeds);
        foreach (var assignment in seeds.Keys)
            if (assignment.Target is not SemanticExpression.Local target || !solver.TryPointerPointee(target.Id, out _))
                seeds.Remove(assignment);
    }

    private static Solver SolveDefinitions(
        SemanticMethod method, IInstanceFieldLookup? lookup, int pointerWidth,
        HashSet<int> addressTaken, Dictionary<int, HashSet<int>> knownNull,
        Dictionary<SemanticStatement.Assign, SemanticExpression>? seeds = null)
    {
        var excluded = new HashSet<int>(addressTaken);
        excluded.UnionWith(DefinitionCoverage.Uncovered(method));
        var definitions = new Dictionary<int, List<(SemanticExpression Value, bool IsKnownNullRhs)>>();
        foreach (var block in method.Blocks)
        {
            var blockNull = knownNull.GetValueOrDefault(block.Id);
            var currentNull = blockNull is { Count: > 0 } ? new HashSet<int>(blockNull) : null;
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value } assign)
                {
                    if (seeds is not null && seeds.TryGetValue(assign, out var seed)) value = seed;
                    if (!definitions.TryGetValue(target.Id, out var values))
                    {
                        definitions[target.Id] = values = [];
                    }

                    var isKnownNullRhs = currentNull is { Count: > 0 }
                        && value is SemanticExpression.Local rhs
                        && currentNull.Contains(rhs.Id);
                    values.Add((value, isKnownNullRhs));
                }

                if (currentNull is { Count: > 0 })
                {
                    TrackIntraBlockNull(statement, currentNull, addressTaken);
                }
            }
        }

        var solver = new Solver(definitions, excluded, lookup, method.Method.DeclaringType, pointerWidth);
        solver.Solve();
        return solver;
    }

    private static SemanticMethod Retype(
        SemanticMethod method, Solver solver, HashSet<int> addressTaken, Dictionary<int, HashSet<int>> knownNull)
    {
        var changed = false;
        var blocks = method.Blocks.Select(block =>
        {
            var blockNull = knownNull.GetValueOrDefault(block.Id);
            var currentNull = blockNull is { Count: > 0 } ? new HashSet<int>(blockNull) : null;
            var statements = new List<SemanticStatement>(block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                SemanticStatement rewritten;
                if (currentNull is { Count: > 0 }
                    && statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local rhs } assign
                    && solver.TryPointerPointee(target.Id, out var targetPointee)
                    && currentNull.Contains(rhs.Id))
                {
                    rewritten = assign with
                    {
                        Target = target with { Type = new TypeConstraint.NativePointer(targetPointee, MemoryRegion.UnknownHeap, target.Evidence) },
                        Value = new SemanticExpression.Constant(null, new TypeConstraint.NativePointer(targetPointee, MemoryRegion.UnknownHeap, rhs.Evidence), rhs.Evidence)
                    };
                }
                else
                {
                    rewritten = SemanticExpressionRewrite.Statement(statement, solver.Retype);
                }

                statements.Add(rewritten);
                if (currentNull is { Count: > 0 })
                {
                    TrackIntraBlockNull(statement, currentNull, addressTaken);
                }
            }
            if (statements.Where((statement, index) => !ReferenceEquals(statement, block.Statements[index])).Any())
            {
                changed = true;
                return block with { Statements = [.. statements] };
            }

            return block;
        }).ToList();
        return changed ? SemanticReachability.WithBlocks(method, blocks) : method;
    }

    /// <summary>
    /// 块内顺序追踪：一旦局部被重赋值、取地址或经 ref/out 改写，立即从 <paramref name="currentNull"/> 中移除，
    /// 防止 <c>if (x == null) { x = GetPtr(); p = x; }</c> 错把 <c>p = x</c> 视为已知 null。
    /// </summary>
    private static void TrackIntraBlockNull(
        SemanticStatement statement,
        HashSet<int> currentNull,
        HashSet<int> addressTaken)
    {
        foreach (var expr in SemanticExpressionWalk.All(statement))
        {
            foreach (var byRefId in SemanticFlow.ByRefLocals(expr))
            {
                currentNull.Remove(byRefId);
            }

            if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed })
            {
                currentNull.Remove(addressed.Id);
            }
            else if (expr is SemanticExpression.Lambda lambda)
            {
                foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                {
                    currentNull.Remove(captured.Id);
                }
            }
        }

        if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local written })
        {
            if (!addressTaken.Contains(written.Id)
                && (statement is SemanticStatement.Assign { Value: SemanticExpression.Constant { Value: null or 0 or 0L or 0UL } }
                    || (statement is SemanticStatement.Assign { Value: SemanticExpression.Local src } && currentNull.Contains(src.Id))))
            {
                currentNull.Add(written.Id);
            }
            else
            {
                currentNull.Remove(written.Id);
            }
        }
    }

    /// <summary>
    /// 前向必空数据流分析（交集格）：在入口所有前驱边均被条件分支证明 <c>x == 0 / null</c> 且沿途未被重赋值的块中，
    /// 局部 <c>x</c> 必为空指针（如 Roslyn <c>fixed (char* p = str)</c> 零分支上 clang 发射的 <c>mov x8, x0</c>）。
    /// 使用统一 <see cref="SemanticCfg"/> 区分正常边与异常边，并保守处理未解析的间接跳转。
    /// </summary>
    private static Dictionary<int, HashSet<int>> CollectKnownNullLocalsByBlock(
        SemanticMethod method,
        HashSet<int> addressTaken)
    {
        var cfg = SemanticCfg.Build(method);
        if (cfg.HasUnresolvedIndirectBranch)
        {
            // 未解析间接跳转可能到达任意非入口块，前驱集合未知，保守不推断跨块必空。
            return [];
        }

        var normalPreds = new Dictionary<int, List<int>>();
        var exceptionPreds = new Dictionary<int, List<int>>();
        var edgeNulls = new Dictionary<(int From, int To), HashSet<int>>();
        var assignedInBlock = new Dictionary<int, HashSet<int>>();

        foreach (var block in method.Blocks)
        {
            var assigned = new HashSet<int>();
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local loc })
                {
                    assigned.Add(loc.Id);
                }

                foreach (var expr in SemanticExpressionWalk.All(stmt))
                {
                    foreach (var byRefId in SemanticFlow.ByRefLocals(expr))
                    {
                        assigned.Add(byRefId);
                    }

                    if (expr is SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed })
                    {
                        assigned.Add(addressed.Id);
                    }
                    else if (expr is SemanticExpression.Lambda lambda)
                    {
                        foreach (var captured in SemanticExpressionWalk.All(lambda).OfType<SemanticExpression.Local>())
                        {
                            assigned.Add(captured.Id);
                        }
                    }
                }
            }

            assignedInBlock[block.Id] = assigned;

            foreach (var succ in cfg.SuccessorsOf(block.Id, includeExceptions: false))
            {
                if (!normalPreds.TryGetValue(succ, out var list))
                {
                    normalPreds[succ] = list = [];
                }

                list.Add(block.Id);
            }

            foreach (var excSucc in block.ExceptionSuccessors.IsDefaultOrEmpty ? [] : block.ExceptionSuccessors)
            {
                if (!exceptionPreds.TryGetValue(excSucc, out var list))
                {
                    exceptionPreds[excSucc] = list = [];
                }

                list.Add(block.Id);
            }

            if (block.Statements.Length > 0
                && block.Statements[^1] is SemanticStatement.ConditionalBranch { Condition: SemanticExpression.Binary { Operator: "==" or "!=" } test } branch
                && branch.TrueBlock != branch.FalseBlock
                && TryNullTestedLocal(test, out var testedId)
                && !addressTaken.Contains(testedId))
            {
                var nullTarget = test.Operator == "==" ? branch.TrueBlock : branch.FalseBlock;
                if (!edgeNulls.TryGetValue((block.Id, nullTarget), out var set))
                {
                    edgeNulls[(block.Id, nullTarget)] = set = [];
                }

                set.Add(testedId);
            }
        }

        var known = new Dictionary<int, HashSet<int>>();
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in method.Blocks)
            {
                if (block.Id == method.EntryBlockId)
                {
                    continue;
                }

                var hasNormal = normalPreds.TryGetValue(block.Id, out var normIncoming) && normIncoming.Count > 0;
                var hasExc = exceptionPreds.TryGetValue(block.Id, out var excIncoming) && excIncoming.Count > 0;
                if (!hasNormal && !hasExc)
                {
                    continue;
                }

                HashSet<int>? intersection = null;
                if (hasNormal)
                {
                    foreach (var pred in normIncoming!)
                    {
                        var outSet = new HashSet<int>();
                        if (known.TryGetValue(pred, out var predIn))
                        {
                            outSet.UnionWith(predIn);
                            outSet.ExceptWith(assignedInBlock[pred]);
                        }

                        if (edgeNulls.TryGetValue((pred, block.Id), out var edge))
                        {
                            outSet.UnionWith(edge);
                        }

                        if (intersection is null)
                        {
                            intersection = outSet;
                        }
                        else
                        {
                            intersection.IntersectWith(outSet);
                        }
                    }
                }

                if (hasExc)
                {
                    foreach (var pred in excIncoming!)
                    {
                        // 异常边上不应用末尾条件分支的 edgeNulls，且保留块内赋值杀伤。
                        var outSet = new HashSet<int>();
                        if (known.TryGetValue(pred, out var predIn))
                        {
                            outSet.UnionWith(predIn);
                            outSet.ExceptWith(assignedInBlock[pred]);
                        }

                        if (intersection is null)
                        {
                            intersection = outSet;
                        }
                        else
                        {
                            intersection.IntersectWith(outSet);
                        }
                    }
                }

                if (intersection is not null)
                {
                    if (!known.TryGetValue(block.Id, out var prev) || !prev.SetEquals(intersection))
                    {
                        known[block.Id] = intersection;
                        changed = true;
                    }
                }
            }
        }

        return known;

        static bool TryNullTestedLocal(SemanticExpression.Binary test, out int localId)
        {
            if (test.Left is SemanticExpression.Local leftLoc && IsZeroOrNullConst(test.Right))
            {
                localId = leftLoc.Id;
                return true;
            }

            if (test.Right is SemanticExpression.Local rightLoc && IsZeroOrNullConst(test.Left))
            {
                localId = rightLoc.Id;
                return true;
            }

            localId = 0;
            return false;
        }

        static bool IsZeroOrNullConst(SemanticExpression expr) =>
            expr is SemanticExpression.Constant c && (c.Value is null || (SemanticConstants.TryInt64(c, out var v) && v == 0));
    }

    /// <summary>能写成 C# 指针元素的非托管类型（CS0208：禁止含托管引用字段的结构体）。</summary>
    public static bool IsElement(
        TypeConstraint? pointee,
        IInstanceFieldLookup? lookup = null,
        TypeKey? context = null) =>
        IsElementCore(pointee, lookup, context, depth: 0);

    private static bool IsElementCore(
        TypeConstraint? pointee,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        int depth)
    {
        if (depth > 8)
        {
            return false;
        }

        return pointee switch
        {
            TypeConstraint.Integer { Width: 1 or 8 or 16 or 32 or 64 } => true,
            TypeConstraint.Float { Width: 32 or 64 } => true,
            TypeConstraint.Enum => true,
            TypeConstraint.FunctionPointer => true,
            TypeConstraint.NativePointer { Pointee: null } => true,
            TypeConstraint.NativePointer { Pointee: var inner } => IsElementCore(inner, lookup, context, depth + 1),
            TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } } => false,
            TypeConstraint.ManagedValue { Type: var structKey } => IsUnmanagedStruct(structKey, lookup, context, depth + 1),
            _ => false
        };
    }

    private static bool IsUnmanagedStruct(
        TypeKey structKey,
        IInstanceFieldLookup? lookup,
        TypeKey? context,
        int depth)
    {
        if (lookup is null)
        {
            return true;
        }

        if (lookup.IsValueType(structKey, context) == false)
        {
            return false;
        }

        if (lookup.CompleteUnboxedInstanceFields(structKey, context) is { } complete)
        {
            foreach (var (_, field) in complete)
            {
                if (!IsElementCore(field.Type, lookup, context, depth))
                {
                    return false;
                }
            }

            return true;
        }

        if (lookup.ValueTypeInstanceFields(structKey, context) is { } fields)
        {
            foreach (var field in fields)
            {
                if (!IsElementCore(field.Type, lookup, context, depth))
                {
                    return false;
                }
            }

            return true;
        }

        return true;
    }

    /// <summary>元素能写成 C# 指针的那种指针类型（<c>char*</c>、<c>byte*</c>…）。</summary>
    public static bool IsTypedPointer(
        TypeConstraint? type,
        IInstanceFieldLookup? lookup = null,
        TypeKey? context = null) =>
        type is TypeConstraint.NativePointer { Pointee: var pointee } && IsElement(pointee, lookup, context);

    /// <summary>取地址、按引用交出去的局部：别处可能改它，不定型。</summary>
    private static HashSet<int> AddressTaken(SemanticMethod method)
    {
        var taken = new HashSet<int>(SemanticMethodWalk.CollectAddressTakenLocals(method));
        foreach (var node in SemanticMethodWalk.AllExpressions(method))
        {
            switch (node)
            {
                case SemanticExpression.Lambda lambda:
                    foreach (var lambdaStmt in lambda.BodyStatements)
                    {
                        taken.UnionWith(SemanticExpressionWalk.All(lambdaStmt).OfType<SemanticExpression.Local>().Select(local => local.Id));
                    }

                    break;
                case SemanticExpression.AddressOf { Target: SemanticExpression.Local addressed }:
                    taken.Add(addressed.Id);
                    break;
                case SemanticExpression.Unary { Operand: SemanticExpression.Local operand } unary
                    when unary.Operator.Contains("addr", StringComparison.OrdinalIgnoreCase) || unary.Operator is "&" or "ref" or "out":
                    taken.Add(operand.Id);
                    break;
                case SemanticExpression.Call call:
                    for (var index = 0; index < call.Arguments.Length; index++)
                    {
                        if (call.Arguments[index] is SemanticExpression.Local argument
                            && (!call.ParameterTypes.IsDefaultOrEmpty && index < call.ParameterTypes.Length
                                ? call.ParameterTypes[index] is TypeConstraint.ManagedByRef
                                : argument.Type is TypeConstraint.ManagedByRef))
                        {
                            taken.Add(argument.Id);
                        }
                    }

                    break;
            }
        }

        return taken;
    }

    private enum ShapeKind
    {
        /// <summary>不是指针（整数、对象、两种元素冲突）。</summary>
        Not,

        /// <summary>常数 0：与任何指针相容。</summary>
        Null,

        /// <summary>只依赖还没定下来的局部（乐观）。</summary>
        Pending,

        /// <summary>无类型 <c>void*</c> 指针（仅允许传递、比较与赋 null，不做指针算术）。</summary>
        VoidPointer,

        Pointer
    }

    private readonly record struct Shape(ShapeKind Kind, TypeConstraint? Pointee)
    {
        public static Shape Not { get; } = new(ShapeKind.Not, null);

        public static Shape Null { get; } = new(ShapeKind.Null, null);

        public static Shape Pending { get; } = new(ShapeKind.Pending, null);

        public static Shape VoidPtr { get; } = new(ShapeKind.VoidPointer, null);

        public static Shape Of(TypeConstraint pointee) => new(ShapeKind.Pointer, pointee);

        public bool IsPointerLike => Kind is ShapeKind.Pointer or ShapeKind.Pending;

        public Shape Join(Shape other) => (Kind, other.Kind) switch
        {
            (ShapeKind.Not, _) or (_, ShapeKind.Not) => Not,
            (ShapeKind.Null, _) => other,
            (_, ShapeKind.Null) => this,
            (ShapeKind.Pending, _) => other,
            (_, ShapeKind.Pending) => this,
            (ShapeKind.VoidPointer, ShapeKind.VoidPointer) => VoidPtr,
            (ShapeKind.VoidPointer, _) or (_, ShapeKind.VoidPointer) => Not,
            _ => TypeConstraintShape.Same(Pointee!, other.Pointee!) ? this : Not
        };
    }

    private sealed class Solver(
        Dictionary<int, List<(SemanticExpression Value, bool IsKnownNullRhs)>> definitions,
        HashSet<int> excluded,
        IInstanceFieldLookup? lookup,
        TypeKey context,
        int pointerWidth = 64)
    {
        private readonly Dictionary<int, TypeConstraint> _pointers = [];
        private readonly HashSet<int> _voidPointers = [];

        private readonly HashSet<int> _rejected = [.. excluded];

        public bool TryPointerPointee(int id, out TypeConstraint pointee) => _pointers.TryGetValue(id, out pointee!);

        private bool IsElementAllowed(TypeConstraint? pointee) => IsElement(pointee, lookup, context);

        private bool IsTypedPointerAllowed(TypeConstraint? type) => IsTypedPointer(type, lookup, context);

        /// <summary>
        /// 每个局部的定义都按当前的结论求一遍，直到不再变（只会从「没定」到「T* / void*」再到「不是」）；
        /// 不动点收敛后校验所有已定型局部是否仍依赖未解出的 <see cref="ShapeKind.Pending"/> 环，若有则撤销并重迭代。
        /// </summary>
        public bool Solve()
        {
            for (var outer = 0; outer < 64; outer++)
            {
                var changed = true;
                for (var round = 0; round < 64 && changed; round++)
                {
                    changed = false;
                    foreach (var (id, values) in definitions)
                    {
                        if (_rejected.Contains(id))
                        {
                            continue;
                        }

                        var shape = Shape.Null;
                        foreach (var (value, isKnownNullRhs) in values)
                        {
                            var itemShape = isKnownNullRhs ? Shape.Null : Evaluate(value);
                            shape = shape.Join(itemShape);
                            if (shape.Kind == ShapeKind.Not)
                            {
                                break;
                            }
                        }

                        if (shape.Kind == ShapeKind.Pointer)
                        {
                            if (_voidPointers.Contains(id))
                            {
                                Reject(id);
                                changed = true;
                            }
                            else if (!_pointers.TryGetValue(id, out var current))
                            {
                                _pointers[id] = shape.Pointee!;
                                changed = true;
                            }
                            else if (!TypeConstraintShape.Same(current, shape.Pointee!))
                            {
                                Reject(id);
                                changed = true;
                            }
                        }
                        else if (shape.Kind == ShapeKind.VoidPointer)
                        {
                            if (_pointers.ContainsKey(id))
                            {
                                Reject(id);
                                changed = true;
                            }
                            else if (_voidPointers.Add(id))
                            {
                                changed = true;
                            }
                        }
                        else if (shape.Kind == ShapeKind.Not)
                        {
                            Reject(id);
                            changed = true;
                        }
                    }
                }

                if (!Verify())
                {
                    break;
                }
            }

            return _pointers.Count > 0 || _voidPointers.Count > 0;
        }

        private bool Verify()
        {
            var rejectedAny = false;
            var candidates = _pointers.Keys.Concat(_voidPointers).ToArray();
            foreach (var id in candidates)
            {
                if (!definitions.TryGetValue(id, out var values))
                {
                    continue;
                }

                foreach (var (value, isKnownNullRhs) in values)
                {
                    if (isKnownNullRhs)
                    {
                        continue;
                    }

                    var itemShape = Evaluate(value);
                    if (itemShape.Kind is ShapeKind.Pending or ShapeKind.Not)
                    {
                        Reject(id);
                        rejectedAny = true;
                        break;
                    }
                }
            }

            return rejectedAny;
        }

        private void Reject(int id)
        {
            _rejected.Add(id);
            _pointers.Remove(id);
            _voidPointers.Remove(id);
        }

        private static bool IsVoidPointerType(TypeConstraint? type) =>
            type is TypeConstraint.NativePointer { Pointee: null }
            || type is TypeConstraint.NativePointer { Pointee: TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Void" } } };

        private Shape Evaluate(SemanticExpression value)
        {
            switch (value)
            {
                case SemanticExpression.Constant constant when constant.Value is null || (SemanticConstants.TryInt64(constant, out var number) && number == 0):
                    return Shape.Null;
                case SemanticExpression.AddressOf { Target: var addressed }:
                    return IsElementAllowed(addressed.Type) ? Shape.Of(addressed.Type) : Shape.Not;
                case SemanticExpression.StackAlloc stackAlloc:
                    return IsElementAllowed(stackAlloc.ElementType) ? Shape.Of(stackAlloc.ElementType) : Shape.Not;
                case SemanticExpression.Local local:
                    if (_rejected.Contains(local.Id))
                    {
                        return Shape.Not;
                    }

                    if (_pointers.TryGetValue(local.Id, out var pointee))
                    {
                        return Shape.Of(pointee);
                    }

                    if (_voidPointers.Contains(local.Id))
                    {
                        return Shape.VoidPtr;
                    }

                    if (definitions.ContainsKey(local.Id))
                    {
                        return Shape.Pending;
                    }

                    return IsTypedPointerAllowed(local.Type)
                        ? Shape.Of(((TypeConstraint.NativePointer)local.Type).Pointee!)
                        : IsVoidPointerType(local.Type)
                            ? Shape.VoidPtr
                            : Shape.Not;
                case SemanticExpression.Binary { Operator: "+" } sum:
                {
                    var left = Evaluate(sum.Left);
                    var right = Evaluate(sum.Right);
                    if (left.IsPointerLike && IsOffset(sum.Right, right))
                    {
                        return left;
                    }

                    return right.IsPointerLike && IsOffset(sum.Left, left) ? right : Shape.Not;
                }

                case SemanticExpression.Binary { Operator: "-" } difference:
                {
                    var left = Evaluate(difference.Left);
                    return left.IsPointerLike && IsOffset(difference.Right, Evaluate(difference.Right)) ? left : Shape.Not;
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback", Arguments: [var pLeft, var pRight] }:
                {
                    var left = Evaluate(pLeft);
                    var right = Evaluate(pRight);
                    if (left.IsPointerLike && IsOffset(pRight, right))
                    {
                        return left;
                    }

                    return right.IsPointerLike && IsOffset(pLeft, left) ? right : Shape.Not;
                }

                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.subtract" or "ptr.sub" or "arm64.sub", Arguments: [var sLeft, var sRight] }:
                {
                    var left = Evaluate(sLeft);
                    return left.IsPointerLike && IsOffset(sRight, Evaluate(sRight)) ? left : Shape.Not;
                }

                case SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "cast" or "copy" } conversion
                    when IsTypedPointerAllowed(conversion.Type):
                    return Shape.Of(((TypeConstraint.NativePointer)conversion.Type).Pointee!);
                case SemanticExpression.Unary { Operator: "zero_extend" or "sign_extend" or "cast" or "copy" } conversion
                    when (conversion.Type is TypeConstraint.Integer { Width: var w } && w == pointerWidth)
                        || conversion.Type is TypeConstraint.NativePointer or TypeConstraint.Unknown:
                    return Evaluate(conversion.Operand);
                case SemanticExpression.Unary { Operator: "copy", Type: TypeConstraint.ManagedReference } wrappedPtr
                    when Evaluate(wrappedPtr.Operand) is { IsPointerLike: true } innerPtr:
                    return innerPtr;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] }:
                    return Evaluate(whenTrue).Join(Evaluate(whenFalse));
                default:
                    return IsTypedPointerAllowed(value.Type)
                        ? Shape.Of(((TypeConstraint.NativePointer)value.Type).Pointee!)
                        : IsVoidPointerType(value.Type)
                            ? Shape.VoidPtr
                            : Shape.Not;
            }
        }

        /// <summary>加到指针上的那一侧是整数（不是另一枚指针，也不是对象）。</summary>
        private static bool IsOffset(SemanticExpression operand, Shape shape) =>
            shape.Kind is ShapeKind.Not or ShapeKind.Null
            && operand.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum;

        /// <summary>定了型的局部的每次出现写成 T*（或 void*）；指针加减整数、条件选择也写成 T*。子表达式先改，所以运算看到的是改过的操作数。</summary>
        public SemanticExpression Retype(SemanticExpression node)
        {
            switch (node)
            {
                case SemanticExpression.Local local when _pointers.TryGetValue(local.Id, out var pointee):
                    return local.Type is TypeConstraint.NativePointer { Pointee: { } existing } && TypeConstraintShape.Same(existing, pointee)
                        ? local
                        : local with { Type = Pointer(pointee, local.Evidence) };
                case SemanticExpression.Local local when _voidPointers.Contains(local.Id):
                    return IsVoidPointerType(local.Type)
                        ? local
                        : local with { Type = new TypeConstraint.NativePointer(null, MemoryRegion.UnknownHeap, local.Evidence) };
                case SemanticExpression.Binary { Operator: "+" or "-" } arithmetic
                    when !IsTypedPointerAllowed(arithmetic.Type)
                    && OffsetPointee(arithmetic.Operator, arithmetic.Left, arithmetic.Right) is { } offsetPointee:
                    return arithmetic with { Type = Pointer(offsetPointee, arithmetic.Evidence) };
                case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" or "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback", Arguments: [var left, var right] } ptrAdd
                    when OffsetPointee(ptrAdd.Name is "ptr.subtract" or "arm64.sub" ? "-" : "+", left, right) is { } ptrPointee:
                    return ptrAdd.Name is "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback"
                        ? ptrAdd with { Name = "ptr.add", Type = Pointer(ptrPointee, ptrAdd.Evidence) }
                        : !IsTypedPointerAllowed(ptrAdd.Type)
                            ? ptrAdd with { Type = Pointer(ptrPointee, ptrAdd.Evidence) }
                            : ptrAdd;
                case SemanticExpression.Unary { Operator: "copy", Type: TypeConstraint.ManagedReference, Operand: var inner }
                    when UnwrapTypedPointer(inner) is { } unwrappedPtr:
                    return unwrappedPtr;
                case SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] } select
                    when !IsTypedPointerAllowed(select.Type)
                    && SelectPointee(whenTrue, whenFalse) is { } selectPointee:
                    return select with { Type = Pointer(selectPointee, select.Evidence) };
                default:
                    return node;
            }
        }

        private SemanticExpression? UnwrapTypedPointer(SemanticExpression expr)
        {
            var cur = expr;
            for (var depth = 0; depth < 4; depth++)
            {
                if (IsTypedPointerAllowed(cur.Type))
                {
                    return cur;
                }

                if (cur is SemanticExpression.Unary { Operator: "cast" or "copy" or "zero_extend" or "sign_extend", Type: var unaryType, Operand: var inner }
                    && ((unaryType is TypeConstraint.Integer { Width: var w } && w == pointerWidth) || unaryType is TypeConstraint.Unknown))
                {
                    cur = inner;
                    continue;
                }

                break;
            }

            return null;
        }

        private TypeConstraint? SelectPointee(SemanticExpression whenTrue, SemanticExpression whenFalse)
        {
            var truePtr = IsTypedPointerAllowed(whenTrue.Type) ? ((TypeConstraint.NativePointer)whenTrue.Type).Pointee : null;
            var falsePtr = IsTypedPointerAllowed(whenFalse.Type) ? ((TypeConstraint.NativePointer)whenFalse.Type).Pointee : null;
            if (truePtr is not null && falsePtr is not null)
            {
                return TypeConstraintShape.Same(truePtr, falsePtr) ? truePtr : null;
            }

            if (truePtr is not null && IsNullConstant(whenFalse))
            {
                return truePtr;
            }

            if (falsePtr is not null && IsNullConstant(whenTrue))
            {
                return falsePtr;
            }

            return null;
        }

        private static bool IsNullConstant(SemanticExpression expression) =>
            expression is SemanticExpression.Constant constant
            && (constant.Value is null || (SemanticConstants.TryInt64(constant, out var n) && n == 0));

        private TypeConstraint? OffsetPointee(string op, SemanticExpression left, SemanticExpression right)
        {
            var leftPointer = IsTypedPointerAllowed(left.Type);
            var rightPointer = IsTypedPointerAllowed(right.Type);
            if (leftPointer && !rightPointer && right.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum)
            {
                return ((TypeConstraint.NativePointer)left.Type).Pointee;
            }

            return op == "+" && rightPointer && !leftPointer
                && left.Type is TypeConstraint.Integer or TypeConstraint.Unknown or TypeConstraint.Enum
                ? ((TypeConstraint.NativePointer)right.Type).Pointee
                : null;
        }

        private static TypeConstraint.NativePointer Pointer(TypeConstraint pointee, EvidenceSet evidence) =>
            new(pointee, MemoryRegion.UnknownHeap, evidence);
    }
}
