using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

/// <summary>
/// 一个方法里访问路径分析要用的局部事实：每个局部被写了几次、写一次的纯算术定义、
/// 哪些局部 / 形参被重新赋过值，以及哪些局部的定义来自运行时 intrinsic（其上的类型只是
/// 软约束，不能当托管对象基址）。
/// </summary>
internal sealed class AccessPathFacts
{
    private readonly Dictionary<int, int> _assignCounts = [];
    private readonly Dictionary<int, SemanticExpression> _single = [];
    internal IReadOnlyDictionary<int, SemanticExpression> SingleDefinitions => _single;
    private readonly Dictionary<int, SemanticExpression> _agreedPure = [];
    private readonly Dictionary<int, (SemanticExpression ArrayBase, long Offset)> _pinnedArrayBases = [];
    private readonly HashSet<int> _interiorArrayDataLocals = [];
    private readonly HashSet<int> _zeroLow32Locals = [];
    private readonly HashSet<int> _intrinsicDefined = [];
    private readonly HashSet<int> _assignedParameters = [];

    private readonly SemanticMethod _method;
    private readonly IReadOnlyDictionary<int, SemanticExpression>? _outerDefinitions;
    private Dictionary<int, int>? _arrayRankWitnesses;
    private ReachingDefinitions? _reaching;
    private SemanticValueStability? _stability;

    /// <summary>从 <c>GetLength/GetUpperBound/GetLowerBound</c> 与 <c>load(bounds, k*16)</c> 收集的多维数组维数证据。</summary>
    public IReadOnlyDictionary<int, int> ArrayRankWitnesses => _arrayRankWitnesses ??= CollectArrayRankWitnesses();

    public ReachingDefinitions Reaching => _reaching ??= new ReachingDefinitions(_method);

    /// <summary>
    /// 到达定义可交给地址求值的形状：只有常量、局部 / 形参和整数运算，没有访存与调用。
    /// 局部可以写多次——到达定义的透明性检查保证它们从定义到使用没被改过。
    /// </summary>
    public static bool IsLoosePure(SemanticExpression expression, int depth = 0) => depth <= 32 && expression switch
    {
        SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
        SemanticExpression.Binary { Operator: "+" or "-" or "<<" or ">>" or "*" or "|" or "or" } binary =>
            IsLoosePure(binary.Left, depth + 1) && IsLoosePure(binary.Right, depth + 1),
        SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } unary =>
            IsLoosePure(unary.Operand, depth + 1),
        SemanticExpression.RuntimeIntrinsic
        {
            Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments.Length: 2
        } pointer => pointer.Arguments.All(argument => IsLoosePure(argument, depth + 1)),
        SemanticExpression.Call { DisplayName: "GetLength", Receiver: { } receiver, Arguments: [SemanticExpression.Constant] }
            when ManagedArrayType.IsArray(receiver.Type) => IsLoosePure(receiver, depth + 1),
        _ => false
    };

    /// <summary>有使用没被定义覆盖的局部（非严格 SSA 下同号不同值）：它的定义不能当它的值。</summary>
    private readonly HashSet<int> _uncovered;

    public bool IsCovered(int local) => !_uncovered.Contains(local);

    private readonly IInstanceFieldLookup? _layout;
    private readonly int _pointerBytes;
    private readonly ManagedArrayType.ManagedArrayLayout _arrayLayout;

    internal int PointerBytes => _pointerBytes;
    internal ManagedArrayType.ManagedArrayLayout ArrayLayout => _arrayLayout;

    public AccessPathFacts(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression>? outerDefinitions = null)
        : this(method, null, outerDefinitions)
    {
    }

    public AccessPathFacts(
        SemanticMethod method,
        IInstanceFieldLookup? layout,
        IReadOnlyDictionary<int, SemanticExpression>? outerDefinitions = null,
        int? pointerSize = null)
    {
        _method = method;
        _layout = layout;
        _outerDefinitions = outerDefinitions;
        _pointerBytes = SemanticLayoutHelper.ResolvePointerSize(method, layout, pointerSize: pointerSize);
        _arrayLayout = ManagedArrayType.LayoutFor(_pointerBytes);
        _uncovered = DefinitionCoverage.Uncovered(method);
        foreach (var statement in SemanticMethodWalk.AllStatements(method))
        {
            if (statement is not SemanticStatement.Assign assign)
            {
                continue;
            }

            switch (assign.Target)
            {
                case SemanticExpression.Local local:
                    _assignCounts[local.Id] = _assignCounts.GetValueOrDefault(local.Id) + 1;
                    _single[local.Id] = assign.Value;
                    // caught.exception 与 object_new(T) 产出真正的托管对象实例（含对象头与字段布局），不是 klass 指针那种软标签。
                    if (assign.Value is SemanticExpression.RuntimeIntrinsic intrinsic
                        && !IsTrustedIntrinsicObject(intrinsic))
                    {
                        _intrinsicDefined.Add(local.Id);
                    }

                    break;
                case SemanticExpression.Parameter parameter:
                    _assignedParameters.Add(parameter.Index);
                    break;
            }
        }

        // 作 ref / out 实参交出去的局部，被调方会经引用改写它：`GetSamplingValues(p, out index, out lerp)` 之前那句 `index = 0`
        // 不是它在调用之后的值。按多写一次算——既不是写一次的纯定义，也不是稳定基址（以前按 0 展开，`arr[index]` 成了 `arr[0]`）。
        var byRefLocals = SemanticDefinitions.ByRefArguments(method);
        foreach (var written in byRefLocals)
        {
            _assignCounts[written] = _assignCounts.GetValueOrDefault(written) + 1;
        }

        foreach (var id in _single.Keys.ToArray())
        {
            if (_assignCounts.GetValueOrDefault(id) != 1 || _uncovered.Contains(id))
            {
                _single.Remove(id);
            }
        }

        var assignsByLocal = CollectAssignmentsByLocal(method);
        CollectPinnedArrayBases(assignsByLocal, byRefLocals);
        CollectInteriorArrayDataLocals(assignsByLocal, byRefLocals);
        CollectAgreedPureDefinitions(assignsByLocal, byRefLocals);
        CollectZeroLow32Locals(assignsByLocal, byRefLocals, _uncovered, _zeroLow32Locals);
    }

    /// <summary>
    /// 这个值类型按 AAPCS64 B.4 按引用传：大于 16 字节、不是 HFA 的复合类型由调用方拷进内存、传那份拷贝的地址，
    /// 形参寄存器里是地址（被调方按位移读字段）。布局说不清（体积查不到、类型还带类型形参）时不认。
    /// </summary>
    public bool PassedByReference(Model.TypeKey type) =>
        _layout is { } layout
        && AbiTypeKeys.IsFullyBound(type)
        && layout.IsValueType(type) == true
        && layout.UnboxedInstanceSize(type) is > 16
        && (layout as IAbiLayoutClassifier)?.Classify(new TypeConstraint.ManagedValue(type, Evidence.EvidenceSet.Empty)) is not { IsHomogeneousFloatingAggregate: true };

    /// <summary>值类型体积 ≤ 16 字节（或布局未知），AAPCS64 下可经通用寄存器按值传参；&gt;16B 的 HFA（如 double[3]/double[4]）走浮点寄存器，绝非内存基址。</summary>
    public bool IsSmallValueParam(Model.TypeKey type) =>
        !(_layout is { } layout
            && AbiTypeKeys.IsFullyBound(type)
            && layout.UnboxedInstanceSize(type) is > 16);

    /// <summary>按 metadata 字段图判断值类型布局是否随开放/完全共享泛型参数变化。</summary>
    public bool LayoutVariesWithShared(Model.TypeKey type) =>
        FullySharedGenericAbi.LayoutVariesWithShared(type, _layout, _method.Method.DeclaringType);

    public bool IsUncovered(int localId) => _uncovered.Contains(localId);

    /// <summary>表达式在所有运行路径上低 32 位恒为 0（如 Clang LSR 左移 32 位维护的 64 位归纳变量）。</summary>
    public bool HasZeroLow32(SemanticExpression expression) =>
        ExprHasZeroLow32(expression, _zeroLow32Locals);

    /// <summary>
    /// 最大不动点归纳收集全方法所有低 32 位恒为 0 的局部（已覆盖、非 byref、至少一条不引用自身的初值定义，
    /// 且全部定义都保持低 32 位为 0，如 <c>iv = (k &lt;&lt; 32) + (2L &lt;&lt; 32); iv += (1L &lt;&lt; 32)</c>）。
    /// </summary>
    internal static HashSet<int> CollectZeroLow32Locals(SemanticMethod method)
    {
        var result = new HashSet<int>();
        var assignsByLocal = CollectAssignmentsByLocal(method);
        var byRefLocals = SemanticDefinitions.ByRefArguments(method);
        var uncovered = DefinitionCoverage.Uncovered(method);
        CollectZeroLow32Locals(assignsByLocal, byRefLocals, uncovered, result);
        return result;
    }

    private static void CollectZeroLow32Locals(
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> assignsByLocal,
        IReadOnlySet<int> byRefLocals,
        IReadOnlySet<int> uncovered,
        HashSet<int> zeroLow32)
    {
        foreach (var (id, defs) in assignsByLocal)
        {
            if (defs.Count > 0
                && !uncovered.Contains(id)
                && !byRefLocals.Contains(id)
                && defs.Any(d => !ReadsLocal(d.Value, id)))
            {
                zeroLow32.Add(id);
            }
        }

        for (var changed = true; changed;)
        {
            changed = false;
            var removed = new List<int>();
            foreach (var id in zeroLow32)
            {
                if (!assignsByLocal[id].All(def => ExprHasZeroLow32(def.Value, zeroLow32)))
                {
                    removed.Add(id);
                }
            }

            foreach (var id in removed)
            {
                zeroLow32.Remove(id);
                changed = true;
            }
        }
    }

    internal static bool ExprHasZeroLow32(SemanticExpression expression, IReadOnlySet<int> zeroLow32, int depth = 0)
    {
        if (depth > 24)
        {
            return false;
        }

        if (TryInteger(expression, out var constant))
        {
            return (constant & 0xFFFFFFFFL) == 0;
        }

        return expression switch
        {
            SemanticExpression.Local local => zeroLow32.Contains(local.Id),
            SemanticExpression.Binary { Operator: "<<" } shift
                when shift.Type is not TypeConstraint.Integer { Width: <= 32 } =>
                TryInteger(shift.Right, out var amount) && amount >= 32,
            SemanticExpression.Binary { Operator: "+" or "-" or "|" or "^" } bin =>
                ExprHasZeroLow32(bin.Left, zeroLow32, depth + 1) && ExprHasZeroLow32(bin.Right, zeroLow32, depth + 1),
            SemanticExpression.Binary { Operator: "*" or "&" } bin =>
                ExprHasZeroLow32(bin.Left, zeroLow32, depth + 1) || ExprHasZeroLow32(bin.Right, zeroLow32, depth + 1),
            SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var whenTrue, var whenFalse] } =>
                ExprHasZeroLow32(whenTrue, zeroLow32, depth + 1) && ExprHasZeroLow32(whenFalse, zeroLow32, depth + 1),
            SemanticExpression.Unary { Operator: "int_convert" or "uint_convert" or "sign_extend" or "zero_extend" } widen
                when widen.Type is not TypeConstraint.Integer { Width: < 64 } =>
                ExprHasZeroLow32(widen.Operand, zeroLow32, depth + 1),
            _ => false
        };
    }

    private static bool ReadsLocal(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => local.Id == id);

    internal static Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> CollectAssignmentsByLocal(SemanticMethod method)
    {
        var assignsByLocal = new Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!assignsByLocal.TryGetValue(target.Id, out var list))
                    {
                        list = [];
                        assignsByLocal[target.Id] = list;
                    }

                    list.Add((block.Id, index, value));
                }
            }
        }

        // lambda / 局部函数体内的赋值也必须计入局部赋值集合（与构造器里的 _assignCounts 保持一致）。
        foreach (var statement in SemanticMethodWalk.AllStatements(method))
        {
            foreach (var expr in SemanticExpressionWalk.All(statement))
            {
                if (expr is not SemanticExpression.Lambda lambda)
                {
                    continue;
                }

                foreach (var inner in lambda.BodyStatements)
                {
                    if (inner is SemanticStatement.Assign { Target: SemanticExpression.Local captured, Value: var written })
                    {
                        if (!assignsByLocal.TryGetValue(captured.Id, out var list))
                        {
                            list = [];
                            assignsByLocal[captured.Id] = list;
                        }

                        list.Add((-1, -1, written));
                    }
                }
            }
        }

        return assignsByLocal;
    }

    /// <summary>
    /// 复制图强连通分量（SCC）等价折叠：多赋值的已覆盖非 byref 局部，若沿局部复制边（<c>a = b</c>）可达的
    /// 整个 φ-web 的所有外部非复制定义都是纯算术表达式且结构等价（如 <c>x22#376 ↔ x22#391</c> 的外部输入全是
    /// <c>this + 64</c>），则该分量里每个局部在全方法各点恒等于该纯表达式（Braun/Click trivial-φ 推广）。
    /// 分轮不动点保证新加入的项只依赖更早轮次或严格稳定操作数，绝不引入环。
    /// </summary>
    private void CollectAgreedPureDefinitions(
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> assignsByLocal,
        IReadOnlySet<int> byRefLocals)
    {
        bool IsExpandable(int id)
        {
            if (!IsCovered(id)
                || byRefLocals.Contains(id)
                || !assignsByLocal.TryGetValue(id, out var defs)
                || defs.Count == 0)
            {
                return false;
            }

            if (defs.Count == 1)
            {
                var rhs = defs[0].Value;
                return rhs is SemanticExpression.Local || IsPureArithmetic(rhs, 0);
            }

            return true;
        }

        for (var round = 0; round < 4; round++)
        {
            var added = new Dictionary<int, SemanticExpression>();
            foreach (var (startId, startDefs) in assignsByLocal)
            {
                if (startDefs.Count < 2
                    || _agreedPure.ContainsKey(startId)
                    || !IsCovered(startId)
                    || byRefLocals.Contains(startId))
                {
                    continue;
                }

                var visited = new HashSet<int> { startId };
                var queue = new Queue<int>();
                queue.Enqueue(startId);
                SemanticExpression? agreed = null;
                var valid = true;

                while (queue.Count > 0 && valid)
                {
                    var current = queue.Dequeue();
                    foreach (var (_, _, rhs) in assignsByLocal[current])
                    {
                        if (rhs is SemanticExpression.Local nextLocal && IsExpandable(nextLocal.Id))
                        {
                            if (visited.Add(nextLocal.Id))
                            {
                                queue.Enqueue(nextLocal.Id);
                            }

                            continue;
                        }

                        if (!IsPureArithmetic(rhs, 0))
                        {
                            valid = false;
                            break;
                        }

                        if (agreed is null)
                        {
                            agreed = rhs;
                        }
                        else if (!SamePureExpression(agreed, rhs, assignsByLocal, byRefLocals, 0))
                        {
                            valid = false;
                            break;
                        }
                    }
                }

                if (valid && agreed is not null)
                {
                    added[startId] = agreed;
                }
            }

            if (added.Count == 0)
            {
                break;
            }

            foreach (var (id, expr) in added)
            {
                _agreedPure[id] = expr;
            }
        }
    }

    private SemanticExpression UnwrapPureCopy(
        SemanticExpression expression,
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> assignsByLocal,
        IReadOnlySet<int> byRefLocals)
    {
        var current = expression;
        for (var hops = 0; hops < 16 && current is SemanticExpression.Local local; hops++)
        {
            if (_agreedPure.TryGetValue(local.Id, out var agreed))
            {
                current = agreed;
                continue;
            }

            if (IsCovered(local.Id)
                && !byRefLocals.Contains(local.Id)
                && assignsByLocal.TryGetValue(local.Id, out var defs)
                && defs.Count == 1
                && (defs[0].Value is SemanticExpression.Local or SemanticExpression.Parameter || IsPureArithmetic(defs[0].Value, 0)))
            {
                current = defs[0].Value;
                continue;
            }

            break;
        }

        return current;
    }

    private bool SamePureExpression(
        SemanticExpression left,
        SemanticExpression right,
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> assignsByLocal,
        IReadOnlySet<int> byRefLocals,
        int depth)
    {
        if (depth > 32)
        {
            return false;
        }

        left = UnwrapPureCopy(left, assignsByLocal, byRefLocals);
        right = UnwrapPureCopy(right, assignsByLocal, byRefLocals);

        if (TryInteger(left, out var lv) && TryInteger(right, out var rv))
        {
            return lv == rv;
        }

        switch (left, right)
        {
            case (SemanticExpression.Local a, SemanticExpression.Local b):
                return a.Id == b.Id;
            case (SemanticExpression.Parameter a, SemanticExpression.Parameter b):
                return a.Index == b.Index;
            case (SemanticExpression.Unary a, SemanticExpression.Unary b):
                return a.Operator == b.Operator
                    && SamePureExpression(a.Operand, b.Operand, assignsByLocal, byRefLocals, depth + 1);
            case (SemanticExpression.Binary a, SemanticExpression.Binary b) when a.Operator == b.Operator:
                if (SamePureExpression(a.Left, b.Left, assignsByLocal, byRefLocals, depth + 1)
                    && SamePureExpression(a.Right, b.Right, assignsByLocal, byRefLocals, depth + 1))
                {
                    return true;
                }

                return a.Operator is "+" or "*" or "&" or "|" or "^"
                    && SamePureExpression(a.Left, b.Right, assignsByLocal, byRefLocals, depth + 1)
                    && SamePureExpression(a.Right, b.Left, assignsByLocal, byRefLocals, depth + 1);
            case (SemanticExpression.RuntimeIntrinsic a, SemanticExpression.RuntimeIntrinsic b)
                when a.Name == b.Name && a.Arguments.Length == b.Arguments.Length:
                if (a.Name is "ptr.add" or "arm64.add" && a.Arguments.Length == 2
                    && SamePureExpression(a.Arguments[0], b.Arguments[1], assignsByLocal, byRefLocals, depth + 1)
                    && SamePureExpression(a.Arguments[1], b.Arguments[0], assignsByLocal, byRefLocals, depth + 1))
                {
                    return true;
                }

                for (var i = 0; i < a.Arguments.Length; i++)
                {
                    if (!SamePureExpression(a.Arguments[i], b.Arguments[i], assignsByLocal, byRefLocals, depth + 1))
                    {
                        return false;
                    }
                }

                return true;
            case (SemanticExpression.Call a, SemanticExpression.Call b)
                when a.DisplayName == b.DisplayName
                    && a.Receiver is not null
                    && b.Receiver is not null
                    && a.Arguments.Length == b.Arguments.Length:
                if (!SamePureExpression(a.Receiver, b.Receiver, assignsByLocal, byRefLocals, depth + 1))
                {
                    return false;
                }

                for (var i = 0; i < a.Arguments.Length; i++)
                {
                    if (!SamePureExpression(a.Arguments[i], b.Arguments[i], assignsByLocal, byRefLocals, depth + 1))
                    {
                        return false;
                    }
                }

                return true;
            default:
                return ReferenceEquals(left, right);
        }
    }

    /// <summary>
    /// 识别 C# <c>fixed (T* p = arr)</c> 编译出的可空数据指针局部：每次赋值要么是 0（空数组 / null），要么是同一个一维数组局部 / 形参
    /// 加数组数据区偏移（32），或两者的 <c>ssa.select</c> / <c>cselect</c>。解引用 null 必然触发段错误，因此任何有效访存点上
    /// 该指针的唯一合法来源就是 <c>arr + 32</c>。若 <c>arr</c> 是写多次的快照局部（见 <c>NameArrayBases</c>），要求每次写 <c>arr</c>
    /// 都紧贴在写 <c>p</c> 之前，保证 <c>p != null ⇒ p == arr + 32</c> 处处成立。
    /// </summary>
    private void CollectPinnedArrayBases(
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> assignsByLocal,
        IReadOnlySet<int> byRefLocals)
    {

        foreach (var (localId, defs) in assignsByLocal)
        {
            if (defs.Count == 0 || !IsCovered(localId) || byRefLocals.Contains(localId))
            {
                continue;
            }

            SemanticExpression? commonBase = null;
            var allValid = true;
            var hasNonNull = false;
            var hasNullOrSelect = false;
            foreach (var (_, _, value) in defs)
            {
                if (TryInteger(value, out var zero) && zero == 0)
                {
                    hasNullOrSelect = true;
                    continue;
                }

                if (TryPinnedArrayOffset(value, out var arrayBase, out var isSelect, _arrayLayout.VectorOffset)
                    && arrayBase is SemanticExpression.Local or SemanticExpression.Parameter)
                {
                    hasNonNull = true;
                    hasNullOrSelect |= isSelect;
                    if (commonBase is null)
                    {
                        commonBase = arrayBase;
                    }
                    else if (!SameValue(commonBase, arrayBase))
                    {
                        allValid = false;
                        break;
                    }

                    continue;
                }

                allValid = false;
                break;
            }

            if (!allValid || !hasNonNull || commonBase is null)
            {
                continue;
            }

            // 单赋值且无 null / select 的情形已由 TryPureDefinition / TryInteriorPointer 处理；
            // 这里涵盖所有多赋值可空固定指针与内联 select 固定指针。
            if (defs.Count == 1 && !hasNullOrSelect)
            {
                continue;
            }

            if (!IsStable(commonBase))
            {
                // 快照局部：必须不被按引用取走，且每次写快照之后紧接着就是写本指针局部（同一块 index + 1）。
                if (commonBase is not SemanticExpression.Local snapLocal
                    || byRefLocals.Contains(snapLocal.Id)
                    || !assignsByLocal.TryGetValue(snapLocal.Id, out var snapDefs))
                {
                    continue;
                }

                if (!IsPairedArraySnapshot(snapDefs, defs))
                {
                    continue;
                }
            }

            _pinnedArrayBases[localId] = (commonBase, _arrayLayout.VectorOffset);
        }
    }

    internal static bool IsPairedArraySnapshot(
        List<(int Block, int Index, SemanticExpression Value)> snapshots,
        List<(int Block, int Index, SemanticExpression Value)> pointers)
    {
        var pointerSites = pointers.Select(item => (item.Block, item.Index)).ToHashSet();
        return snapshots.All(snap => snap.Index >= 0 && pointerSites.Contains((snap.Block, snap.Index + 1)));
    }

    /// <summary>
    /// 收集所有只接收「数组内部数据指针（<c>arr + 32</c>、<c>select(c, 0, arr + 32)</c> 或同类局部的传递拷贝 / 0）」的局部。
    /// 这类局部指向 <c>arr[0]</c> 而非 <c>Il2CppArray</c> 对象头起点（位移 0）：若未能展开回原数组基址（例如两条分支上各自对
    /// 不同快照做 <c>fixed (byte* ptr = buffer)</c> 后汇合），绝不能让它作为 <c>ref T[]</c> 叶子基址进入 <c>ResolveArray</c>，
    /// 否则会再次减去 32 字节数组头，产生 <c>ptr[idx - 32]</c> 静默越界错码。
    /// </summary>
    private void CollectInteriorArrayDataLocals(
        Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>> assignsByLocal,
        IReadOnlySet<int> byRefLocals)
    {
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (localId, defs) in assignsByLocal)
            {
                if (defs.Count == 0
                    || _interiorArrayDataLocals.Contains(localId)
                    || !IsCovered(localId)
                    || byRefLocals.Contains(localId))
                {
                    continue;
                }

                var hasInterior = false;
                var allCompatible = true;
                foreach (var (_, _, value) in defs)
                {
                    if (IsInteriorOrZero(value, out var isInterior))
                    {
                        hasInterior |= isInterior;
                        continue;
                    }

                    allCompatible = false;
                    break;
                }

                if (allCompatible && hasInterior)
                {
                    _interiorArrayDataLocals.Add(localId);
                    changed = true;
                }
            }
        }

        bool IsInteriorOrZero(SemanticExpression expr, out bool isInterior)
        {
            isInterior = false;
            if (expr is SemanticExpression.Constant { Value: null }
                || (TryInteger(expr, out var zero) && zero == 0))
            {
                return true;
            }

            if (TryPinnedArrayOffset(expr, out _, out _, _arrayLayout.VectorOffset))
            {
                isInterior = true;
                return true;
            }

            if (expr is SemanticExpression.Local loc && _interiorArrayDataLocals.Contains(loc.Id))
            {
                isInterior = true;
                return true;
            }

            if (expr is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select" or "cselect",
                    Arguments: [_, var t, var f]
                }
                && IsInteriorOrZero(t, out var tInt)
                && IsInteriorOrZero(f, out var fInt))
            {
                isInterior = tInt || fInt;
                return true;
            }

            return false;
        }
    }

    internal static bool TryPinnedArrayOffset(
        SemanticExpression expression,
        out SemanticExpression arrayBase,
        out bool isSelect,
        int vectorOffset = ManagedArrayType.VectorOffset)
    {
        arrayBase = null!;
        isSelect = false;
        if (expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [_, var whenTrue, var whenFalse]
            })
        {
            isSelect = true;
            if (TryInteger(whenTrue, out var zeroTrue) && zeroTrue == 0
                && TryArrayDataPointer(whenFalse, out arrayBase, vectorOffset))
            {
                return true;
            }

            if (TryInteger(whenFalse, out var zeroFalse) && zeroFalse == 0
                && TryArrayDataPointer(whenTrue, out arrayBase, vectorOffset))
            {
                return true;
            }

            return false;
        }

        return TryArrayDataPointer(expression, out arrayBase, vectorOffset);
    }

    internal static bool TryArrayDataPointer(
        SemanticExpression expression,
        out SemanticExpression arrayBase,
        int vectorOffset = ManagedArrayType.VectorOffset)
    {
        arrayBase = null!;
        SemanticExpression? left;
        SemanticExpression? right;
        switch (expression)
        {
            case SemanticExpression.Binary { Operator: "+", Left: var l, Right: var r }:
                (left, right) = (l, r);
                break;
            case SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var l, var r] }:
                (left, right) = (l, r);
                break;
            default:
                return false;
        }

        if (TryInteger(right, out var rightOff) && rightOff == vectorOffset
            && ManagedArrayType.IsSingleDimensional(left.Type))
        {
            arrayBase = left;
            return true;
        }

        if (TryInteger(left, out var leftOff) && leftOff == vectorOffset
            && ManagedArrayType.IsSingleDimensional(right.Type))
        {
            arrayBase = right;
            return true;
        }

        return false;
    }

    public bool TryPinnedArrayBase(int localId, out SemanticExpression arrayBase, out long offset)
    {
        if (_pinnedArrayBases.TryGetValue(localId, out var entry))
        {
            arrayBase = entry.ArrayBase;
            offset = entry.Offset;
            return true;
        }

        arrayBase = null!;
        offset = 0;
        return false;
    }

    public int AssignCount(int local) => _assignCounts.GetValueOrDefault(local);

    /// <summary>值在整个方法里只有一个：没被赋值（入参 / 外部）或只写一次（SSA 定义支配所有使用）。</summary>
    public bool IsStable(SemanticExpression expression) => expression switch
    {
        SemanticExpression.Local local => AssignCount(local.Id) <= 1 && IsCovered(local.Id),
        SemanticExpression.Parameter parameter => !_assignedParameters.Contains(parameter.Index),
        _ => false
    };

    /// <summary>
    /// 写一次、且只由常量 / 稳定局部 / 整数运算组成的定义，可以在使用点原样展开——
    /// 不含访存与调用，展开不改变求值次数与顺序。
    /// </summary>
    /// <summary>写一次的局部的定义（不要求纯）；片段折叠时回退到外层到达定义。</summary>
    public SemanticExpression? SingleDefinition(int local) =>
        AssignCount(local) == 1 && IsCovered(local) && _single.TryGetValue(local, out var value)
            ? value
            : AssignCount(local) == 0 && _outerDefinitions?.TryGetValue(local, out var outer) == true
                ? outer
                : null;

    public bool TryPureDefinition(int local, out SemanticExpression definition)
    {
        if (_agreedPure.TryGetValue(local, out var agreed))
        {
            definition = agreed;
            return true;
        }

        definition = null!;
        if (AssignCount(local) == 1 && IsCovered(local) && _single.TryGetValue(local, out var value) && IsPureArithmetic(value, 0))
        {
            definition = value;
            return true;
        }

        if (AssignCount(local) == 0 && _outerDefinitions?.TryGetValue(local, out var outer) == true && IsPureArithmetic(outer, 0))
        {
            definition = outer;
            return true;
        }

        return false;
    }

    private Dictionary<int, int> CollectArrayRankWitnesses()
    {
        var ranks = new Dictionary<int, int>();
        foreach (var statement in SemanticMethodWalk.AllStatements(_method))
        {
            foreach (var expression in SemanticExpressionWalk.All(statement))
            {
                if (expression is SemanticExpression.Call
                    {
                        DisplayName: "GetLength" or "GetUpperBound" or "GetLowerBound",
                        Receiver: { } receiver,
                        Arguments: { Length: >= 1 } extentArguments
                    }
                    && TryInteger(extentArguments[0], out var dimension)
                    && dimension is >= 0 and < 32)
                {
                    WitnessArrayRank(ranks, receiver, (int)dimension + 1);
                }

                if (expression is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown" or "load.compound",
                        Arguments: [var boundsCandidate, var offsetExpr, ..]
                    }
                    && TryInteger(offsetExpr, out var offset)
                    && offset >= _arrayLayout.BoundsStride
                    && offset % _arrayLayout.BoundsStride == 0)
                {
                    var deref = boundsCandidate is SemanticExpression.Local l && SingleDefinition(l.Id) is { } d ? d : boundsCandidate;
                    if (deref is SemanticExpression.RuntimeIntrinsic
                        {
                            Name: "load.unknown" or "load.compound",
                            Arguments: [var array, var disp, ..]
                        }
                        && TryInteger(disp, out var boundsOffset)
                        && boundsOffset == _arrayLayout.BoundsOffset
                        && (ManagedArrayType.RankOf(array.Type) >= 1
                            || array is SemanticExpression.Local al && SingleDefinition(al.Id) is { } ad && ManagedArrayType.RankOf(ad.Type) >= 1))
                    {
                        WitnessArrayRank(ranks, array, (int)(offset / _arrayLayout.BoundsStride) + 1);
                    }
                }
            }
        }

        return ranks;
    }

    private void WitnessArrayRank(Dictionary<int, int> ranks, SemanticExpression array, int rank)
    {
        if (rank < 2)
        {
            return;
        }

        if (array is SemanticExpression.Local local)
        {
            ranks[local.Id] = Math.Max(ranks.GetValueOrDefault(local.Id), rank);
            if (SingleDefinition(local.Id) is SemanticExpression.Local inner)
            {
                ranks[inner.Id] = Math.Max(ranks.GetValueOrDefault(inner.Id), rank);
            }
        }
    }

    /// <summary>
    /// 写一次、只由常量 / 局部 / 整数运算组成，但用到了写多次的局部（循环里的 <c>p = base + i * 376</c>）的定义：只要从定义到这次使用之间
    /// 这些局部没被改过，在使用点展开还是同一个值。判法见 <see cref="SemanticValueStability.RegisterStableDefinitionsAt"/>。
    /// </summary>
    public bool TryRegisterStableDefinition(int local, (int Block, int Index) use, out SemanticExpression definition)
    {
        definition = null!;
        if (AssignCount(local) != 1
            || !IsCovered(local)
            || !_single.TryGetValue(local, out var value))
        {
            return false;
        }

        if (IsArithmeticOverRegisters(value, 0))
        {
            _stability ??= new SemanticValueStability(_method);
            var single = new Dictionary<int, SemanticExpression> { [local] = value };
            return _stability.RegisterStableDefinitionsAt(single, use.Block, use.Index).TryGetValue(local, out definition!);
        }

        // 定义里含字段读（例如 `p = ptr + this.bufferIndex`）：用完整内存稳定性分析核对从定义到使用点之间没有改写任何依赖。
        if (IsArithmeticWithFields(value, 0))
        {
            _stability ??= new SemanticValueStability(_method);
            if (_stability.CanInlineAt(local, value, use.Block, use.Index))
            {
                definition = value;
                return true;
            }
        }

        return false;
    }

    private static bool IsImmutableArrayQuery(SemanticExpression expression) =>
        expression is SemanticExpression.Call
        {
            DisplayName: "GetLength",
            Receiver: { } receiver,
            Arguments: [SemanticExpression.Constant]
        }
        && ManagedArrayType.IsArray(receiver.Type);

    private static bool IsArithmeticOverRegisters(SemanticExpression expression, int depth) => depth <= 32 && expression switch
    {
        SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
        SemanticExpression.Binary { Operator: "+" or "-" or "<<" or ">>" or "*" or "|" or "or" } binary =>
            IsArithmeticOverRegisters(binary.Left, depth + 1) && IsArithmeticOverRegisters(binary.Right, depth + 1),
        SemanticExpression.Binary { Operator: "&" } mask
            when TryInteger(mask.Left, out var leftMask) && leftMask == 0xFFFFFFFFL
                || TryInteger(mask.Right, out var rightMask) && rightMask == 0xFFFFFFFFL =>
            IsArithmeticOverRegisters(mask.Left, depth + 1) && IsArithmeticOverRegisters(mask.Right, depth + 1),
        SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } unary =>
            IsArithmeticOverRegisters(unary.Operand, depth + 1),
        SemanticExpression.RuntimeIntrinsic
        {
            Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments.Length: 2
        } pointer => pointer.Arguments.All(argument => IsArithmeticOverRegisters(argument, depth + 1)),
        SemanticExpression.Call call when IsImmutableArrayQuery(call) =>
            IsArithmeticOverRegisters(call.Receiver!, depth + 1),
        _ => false
    };

    private static bool IsArithmeticWithFields(SemanticExpression expression, int depth) => depth <= 32 && expression switch
    {
        SemanticExpression.Constant or SemanticExpression.Local or SemanticExpression.Parameter => true,
        SemanticExpression.Field field => field.Receiver is null || IsArithmeticWithFields(field.Receiver, depth + 1),
        SemanticExpression.Binary { Operator: "+" or "-" or "<<" or ">>" or "*" or "|" or "or" } binary =>
            IsArithmeticWithFields(binary.Left, depth + 1) && IsArithmeticWithFields(binary.Right, depth + 1),
        SemanticExpression.Binary { Operator: "&" } mask
            when TryInteger(mask.Left, out var leftMask) && leftMask == 0xFFFFFFFFL
                || TryInteger(mask.Right, out var rightMask) && rightMask == 0xFFFFFFFFL =>
            IsArithmeticWithFields(mask.Left, depth + 1) && IsArithmeticWithFields(mask.Right, depth + 1),
        SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } unary =>
            IsArithmeticWithFields(unary.Operand, depth + 1),
        SemanticExpression.RuntimeIntrinsic
        {
            Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub", Arguments.Length: 2
        } pointer => pointer.Arguments.All(argument => IsArithmeticWithFields(argument, depth + 1)),
        SemanticExpression.Call call when IsImmutableArrayQuery(call) =>
            IsArithmeticWithFields(call.Receiver!, depth + 1),
        _ => false
    };

    public bool IsPureArithmetic(SemanticExpression expression, int depth) => depth <= 32 && expression switch
    {
        SemanticExpression.Constant => true,
        SemanticExpression.Local local => IsStable(local) || _agreedPure.ContainsKey(local.Id),
        SemanticExpression.Parameter => IsStable(expression),
        SemanticExpression.Binary { Operator: "+" or "-" or "<<" or ">>" or "*" or "|" or "or" } binary =>
            IsPureArithmetic(binary.Left, depth + 1) && IsPureArithmetic(binary.Right, depth + 1),
        SemanticExpression.Binary { Operator: "&" } mask
            when TryInteger(mask.Left, out var leftMask) && leftMask == 0xFFFFFFFFL
                || TryInteger(mask.Right, out var rightMask) && rightMask == 0xFFFFFFFFL =>
            IsPureArithmetic(mask.Left, depth + 1) && IsPureArithmetic(mask.Right, depth + 1),
        SemanticExpression.Unary { Operator: "sign_extend" or "zero_extend" or "int_convert" or "uint_convert" } unary =>
            IsPureArithmetic(unary.Operand, depth + 1),
        SemanticExpression.RuntimeIntrinsic
        {
            Name: "ptr.add" or "arm64.add" or "ptr.subtract" or "arm64.sub" or WritebackFolding.AddressWriteback or WritebackFolding.StoreWriteback, Arguments.Length: 2
        } pointer => pointer.Arguments.All(argument => IsPureArithmetic(argument, depth + 1)),
        // 扩展后移位（int 下标乘元素宽）：纯位运算。
        SemanticExpression.RuntimeIntrinsic
        {
            Name: "arm64.sbfiz" or "arm64.ubfiz", Arguments.Length: 3
        } insert => insert.Arguments.All(argument => IsPureArithmetic(argument, depth + 1)),
        SemanticExpression.Call call when IsImmutableArrayQuery(call) =>
            IsPureArithmetic(call.Receiver!, depth + 1),
        _ => false
    };

    /// <summary>
    /// 基址必须是硬约束定型的托管对象：形参、metadata 定型的字段 / 元素 / 调用结果、
    /// 或这些值的写一次局部。intrinsic 结果上的 <c>ref T</c>（<c>metadata.type:T</c> 是 klass 指针）不算。
    /// </summary>
    public bool IsTrustedBase(SemanticExpression expression, out string reason)
    {
        reason = string.Empty;
        switch (expression)
        {
            case SemanticExpression.RuntimeIntrinsic intrinsic when IsTrustedIntrinsicObject(intrinsic):
                return true;
            case SemanticExpression.RuntimeIntrinsic:
                reason = "base:intrinsic";
                return false;
            case SemanticExpression.Local local when _intrinsicDefined.Contains(local.Id):
                reason = "base:intrinsic-local";
                return false;
            case SemanticExpression.Local local when _interiorArrayDataLocals.Contains(local.Id):
                reason = "base:interior-array-pointer";
                return false;
            case SemanticExpression.Local or SemanticExpression.Parameter when !IsStable(expression):
                // 写多次的基址局部（φ 汇合）在使用点的值仍然唯一，读字段本身没问题；
                // 只是不能把它的某个定义展开。
                return true;
            case SemanticExpression.Local or SemanticExpression.Parameter
                or SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call
                or SemanticExpression.Dereference:
                return true;
            // 类型测试成功边上收窄成的显式转换（VirtualDispatchFolding.TypeFlow：`if (operation is D) ((D)operation).f`）：
            // 被转的值可信，转换后的类型由测试证明。
            case SemanticExpression.Unary { Operator: "cast", Operand: var converted, Type: TypeConstraint.ManagedReference }:
                return IsTrustedBase(converted, out reason);
            default:
                reason = "base:" + expression.GetType().Name;
                return false;
        }
    }

    private static bool IsTrustedIntrinsicObject(SemanticExpression.RuntimeIntrinsic intrinsic) =>
        intrinsic.Name == Structuring.StructuredCxxPersonality.CaughtExceptionName
        || ((intrinsic.Operation == RuntimeOperation.ObjectNew || intrinsic.Name == "object_new")
            && intrinsic.Type is TypeConstraint.ManagedReference { Type: not null });

    public static bool IsBaseType(TypeConstraint type) => type switch
    {
        TypeConstraint.ManagedReference { Type: not null } => true,
        TypeConstraint.ManagedByRef { Type: not null } => true,
        _ => false
    };

    public static bool SameValue(SemanticExpression left, SemanticExpression right) => (left, right) switch
    {
        (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
        (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
        _ => ReferenceEquals(left, right)
    };

    /// <summary>
    /// 类型键按内容比较。<see cref="Model.TypeKey"/> 的默认相等对泛型实参
    /// （<c>ImmutableArray</c>）只比数组引用，分别构造的 <c>List&lt;int&gt;</c> 会判成不等。
    /// </summary>
    public static bool SameType(Model.TypeKey? left, Model.TypeKey? right)
    {
        if (left is not { } a || right is not { } b)
        {
            return left is null && right is null;
        }

        return Model.TypeKey.SameAssemblyOrCoreLib(a.Assembly, b.Assembly)
            && string.Equals(a.Namespace, b.Namespace, StringComparison.Ordinal)
            && string.Equals(a.Name, b.Name, StringComparison.Ordinal)
            && a.Arguments.Length == b.Arguments.Length
            && a.Arguments.Zip(b.Arguments).All(pair => SameType(pair.First, pair.Second));
    }

    public static bool TryInteger(SemanticExpression expression, out long value)
    {
        value = 0;
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        switch (raw)
        {
            case long l: value = l; return true;
            case ulong u: value = unchecked((long)u); return true;
            case int i: value = i; return true;
            case uint ui: value = ui; return true;
            case short s: value = s; return true;
            case ushort us: value = us; return true;
            case byte b: value = b; return true;
            case sbyte sb: value = sb; return true;
            default: return false;
        }
    }
}
