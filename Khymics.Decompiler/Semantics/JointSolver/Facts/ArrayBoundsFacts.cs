using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics.JointSolver;

/// <summary>
/// Fold a range check only when the first observable operation on every surviving
/// path performs that check on the same array, dimension and index.
/// </summary>
internal sealed class ArrayBoundsFacts(SemanticMethod method, IReadOnlyDictionary<int, SemanticBlock> blocks,
    ManagedArrayType.ManagedArrayLayout layout)
{
    private readonly record struct Extent(SemanticExpression Array, int Rank, int Dimension);
    private readonly record struct Bound(Extent Extent, SemanticExpression Index, bool InRangeWhenTrue,
        bool Strict = false);
    private ArrayIndexFacts? _indices;
    private ReachingDefinitions? _definitions;
    private ReachingDefinitions Definitions => _definitions ??= new ReachingDefinitions(method);
    private Dictionary<SemanticStatement.Assign, (int Block, int Index)>? _sites;
    private HashSet<int>? _unstable;
    private HashSet<int>? _assigned;
    private SemanticCfg? _graph;
    private HashSet<int>? _escaped;

    public int? Resolve(SemanticBlock block, SemanticExpression.Binary comparison, int whenTrue, int whenFalse,
        out SemanticBlock? protectedAccess, SemanticBlock? checkedStoreRegion = null)
    {
        protectedAccess = null;
        if (whenTrue == whenFalse || comparison.Operator is not (">=" or "<" or "<=" or ">"
            or ">=u" or "<u" or "<=u" or ">u" or "==" or "!=")) return null;

        var point = (block.Id, block.Statements.Length - 1);
        // Constant allocation extents are ordinary branch facts, independent of what either arm does.
        if (ConstantComparison(comparison, point) is { } truth)
            return truth ? whenTrue : whenFalse;

        const string name = "IndexOutOfRangeException";
        var failsWhenTrue = ExceptionPathFacts.TryProtectedThrow(whenTrue, blocks, name, out var region, out _);
        if (!failsWhenTrue && !ExceptionPathFacts.TryProtectedThrow(whenFalse, blocks, name, out region, out _)
            || Compare(comparison, point) is not { } bound || bound.InRangeWhenTrue == failsWhenTrue) return null;
        var success = bound.InRangeWhenTrue ? whenTrue : whenFalse;
        if (ExceptionPathFacts.SameHandlers(block, region, blocks) && AllPathsAccess(block, success, bound))
            return success;
        protectedAccess = ProtectedAccess(block, success, region, bound, checkedStoreRegion);
        return protectedAccess is null ? null : success;
    }

    // Native loads/stores can have no landing pad of their own. Move the
    // explicit throw's edge only to a private block containing just that
    // access. A reference store additionally requires the caller's covariance
    // proof, since an unchecked store can fault even at a valid index.
    private SemanticBlock? ProtectedAccess(SemanticBlock guard, int start, SemanticBlock region, Bound bound,
        SemanticBlock? checkedStoreRegion)
    {
        if (region.ExceptionSuccessors.IsDefaultOrEmpty
            || region.Statements is not [SemanticStatement.Throw { IsRethrow: false }]
            || !guard.ExceptionSuccessors.IsDefaultOrEmpty && !ExceptionPathFacts.SameHandlers(guard, region, blocks)
            || bound.Extent is not { Rank: 1, Array: SemanticExpression.Local array }
            || array.Type is not TypeConstraint.ManagedReference
            || (_escaped ??= ArrayCursorTiming.ExcludedLocals(method)).Contains(array.Id)) return null;
        var graph = _graph ??= SemanticCfg.Build(method);
        if (graph.HasUnresolvedIndirectBranch || !GuardedNonNull(graph, guard, array)) return null;
        var current = start;
        var from = guard.Id;
        var seen = new HashSet<int>();
        while (seen.Add(current) && current != method.EntryBlockId && blocks.TryGetValue(current, out var block)
            && graph.PredecessorsOf(current) is [var predecessor] && predecessor == from
            && block.ExceptionSuccessors.IsDefaultOrEmpty)
        {
            if (block.Statements is [SemanticStatement.Branch jump])
            {
                from = current;
                current = jump.TargetBlock;
                continue;
            }
            SemanticExpression.ArrayElement? element = block.Statements switch
            {
                [SemanticStatement.Return { Value: SemanticExpression.ArrayElement read }] => read,
                [SemanticStatement.Assign { Target: SemanticExpression.ArrayElement write, Value: var value },
                    SemanticStatement.Branch or SemanticStatement.Return { Value: null }]
                    when checkedStoreRegion is not null && ExceptionPathFacts.SameHandlers(region, checkedStoreRegion, blocks)
                        && ConditionEvaluation.Analyze(value) == ConditionEffects.Registers => write,
                _ => null
            };
            if (element is null || ArrayIndexFacts.Effects(element.Index) != ConditionEffects.Registers
                || !Matches(element, bound, (current, 0), guard.Id, start)) return null;
            return block with { ExceptionSuccessors = region.ExceptionSuccessors };
        }
        return null;
    }

    private bool GuardedNonNull(SemanticCfg graph, SemanticBlock block, SemanticExpression.Local array)
    {
        if (Definitions.TryResolve(array.Id, (block.Id, Math.Max(0, block.Statements.Length - 1)), out var def)
            && def is SemanticExpression.NewArray)
            return true;

        var seen = new HashSet<int>();
        while (seen.Add(block.Id) && block.Id != graph.EntryBlockId
            && graph.PredecessorsOf(block.Id) is [var parent])
        {
            foreach (var statement in block.Statements)
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local local } && local.Id == array.Id)
                    return false;
            var origin = graph.Blocks[parent];
            if (!origin.ExceptionSuccessors.IsDefaultOrEmpty && origin.ExceptionSuccessors.Contains(block.Id)) return false;
            if (origin.Statements.LastOrDefault() is SemanticStatement.ConditionalBranch branch
                && branch.TrueBlock != branch.FalseBlock
                && NullTestFacts.TryRead(branch.Condition, out var tested, out var nullTrue)
                && Same(tested, array))
                return block.Id == (nullTrue ? branch.FalseBlock : branch.TrueBlock);
            block = origin;
        }
        return false;
    }

    private Bound? Compare(SemanticExpression.Binary comparison, (int Block, int Index) point)
    {
        var op = comparison.Operator.TrimEnd('u');
        if (op is "==" or "!=")
        {
            if ((Masked(comparison.Left, comparison.Right, point)
                ?? Masked(comparison.Right, comparison.Left, point)) is { } masked)
                return masked with { InRangeWhenTrue = op == "!=" };
        }

        var left = Length(comparison.Left, point);
        var right = Length(comparison.Right, point);
        if (left.HasValue == right.HasValue) return null;
        var index = left.HasValue ? comparison.Right : comparison.Left;
        if (ArrayIndexFacts.Effects(index) != ConditionEffects.Registers) return null;

        // Normalize to index op length. Equality only asserts failure at i == length.
        if (left.HasValue)
            op = op switch { ">" => "<", "<" => ">", "<=" => ">=", ">=" => "<=", _ => op };
        if (op is ">" or "<=")
        {
            if (!SemanticConstants.TryInt64(index, out var n) || n is < 1 or > int.MaxValue) return null;
            index = new SemanticExpression.Constant(n - 1, index.Type, index.Evidence);
        }
        return new(left ?? right!.Value, index, op is "<" or "<=" or "!=", op is "<" or ">=");
    }

    // (length & -2^n) == 0 is exactly length <= 2^n - 1 on a 32-bit length.
    private Bound? Masked(SemanticExpression expression, SemanticExpression zero, (int Block, int Index) point)
    {
        if (!SemanticConstants.TryInt64(zero, out var z) || z != 0
            || expression is not SemanticExpression.Binary { Operator: "&" or "and" } mask)
            return null;
        var value = mask.Left;
        if (!SemanticConstants.TryInt64(mask.Right, out var bits))
        {
            if (!SemanticConstants.TryInt64(mask.Left, out bits)) return null;
            value = mask.Right;
        }
        var cleared = ~(uint)bits;
        if (cleared > int.MaxValue || (cleared & (cleared + 1)) != 0 || Length(value, point) is not { } extent)
            return null;
        return new(extent, new SemanticExpression.Constant((long)cleared, zero.Type, zero.Evidence), false);
    }

    private bool? ConstantComparison(SemanticExpression.Binary comparison, (int Block, int Index) point)
    {
        var expr = comparison.Left;
        var reverse = false;
        if (!SemanticConstants.TryInt64(comparison.Right, out var n))
        {
            if (!SemanticConstants.TryInt64(comparison.Left, out n)) return null;
            expr = comparison.Right;
            reverse = true;
        }
        long bits = uint.MaxValue;
        if (expr is SemanticExpression.Binary { Operator: "&" or "and" } mask)
        {
            if (SemanticConstants.TryInt64(mask.Right, out bits)) expr = mask.Left;
            else if (SemanticConstants.TryInt64(mask.Left, out bits)) expr = mask.Right;
            else return null;
        }
        if (n is < 0 or > int.MaxValue || Length(expr, point) is not { Dimension: 0, Array: SemanticExpression.Local array }
            || !Definitions.TryResolve(array.Id, point, out var source)
            || source is not SemanticExpression.NewArray allocation || !allocation.ExtraLengths.IsDefaultOrEmpty
            || !SemanticConstants.TryInt64(allocation.Length, out var length) || length is < 0 or > int.MaxValue)
            return null;
        length &= bits;
        var (a, b) = reverse ? (n, length) : (length, n);
        return comparison.Operator.TrimEnd('u') switch
        {
            "<" => a < b, "<=" => a <= b, ">" => a > b, ">=" => a >= b, "==" => a == b, "!=" => a != b,
            _ => null
        };
    }

    private static SemanticExpression Width(SemanticExpression expression)
        => Width(expression, out _);

    private static SemanticExpression Width(SemanticExpression expression, out int preserved)
    {
        preserved = expression.Type is TypeConstraint.Integer width ? width.Width : 0;
        while (expression is SemanticExpression.Unary
            {
                Operator: "uint_convert" or "int_convert" or "truncate" or "zero_extend" or "sign_extend" or "cast",
                Type: TypeConstraint.Integer { Width: >= 32 },
                Operand.Type: TypeConstraint.Integer { Width: >= 32 }
            } unary)
        {
            expression = unary.Operand;
            preserved = Math.Min(preserved, ((TypeConstraint.Integer)expression.Type).Width);
        }
        if (expression is SemanticExpression.Binary { Operator: "&" or "and" } and)
        {
            if (SemanticConstants.TryInt64(and.Right, out var mask) && mask == uint.MaxValue)
            {
                preserved = Math.Min(32, preserved);
                return and.Left;
            }
            if (SemanticConstants.TryInt64(and.Left, out mask) && mask == uint.MaxValue)
            {
                preserved = Math.Min(32, preserved);
                return and.Right;
            }
        }
        return expression;
    }

    private void IndexWrites()
    {
        if (_sites is not null) return;
        _sites = new(ReferenceEqualityComparer.Instance);
        _unstable = SemanticDefinitions.ByRefArguments(method);
        _assigned = [];
        foreach (var block in blocks.Values)
        for (int i = 0; i < block.Statements.Length; ++i)
        {
            if (block.Statements[i] is not SemanticStatement.Assign assignment) continue;
            if (assignment.Target is SemanticExpression.Local local)
            {
                _assigned.Add(local.Id);
                if (Definitions.AddressTaken(local.Id)) _unstable.Add(local.Id);
                if (!_sites.TryAdd(assignment, (block.Id, i))) _sites[assignment] = (block.Id, -1);
            }
        }
    }

    // Follow copies at the point of definition. A loop may carry the same extent
    // through several locals, but it must have a real seed on every entry path.
    private Extent? Length(SemanticExpression value, (int Block, int Index) point)
    {
        var root = Width(value);
        if (root is not SemanticExpression.Local) return Direct(root, point);
        IndexWrites();
        var pending = new Stack<(SemanticExpression Value, (int Block, int Index) Point)>();
        var visited = new HashSet<SemanticStatement.Assign>(ReferenceEqualityComparer.Instance);
        pending.Push((root, point));
        Extent? common = null;
        while (pending.TryPop(out var item))
        {
            if (Width(item.Value) is SemanticExpression.Local local)
            {
                if (!Definitions.TryGetAssignments(local.Id, item.Point, out var assignments)) return null;
                foreach (var assignment in assignments)
                {
                    if (!visited.Add(assignment)) continue;
                    if (!_sites!.TryGetValue(assignment, out var site) || site.Index < 0) return null;
                    pending.Push((assignment.Value, site));
                }
                continue;
            }
            if (Direct(Width(item.Value), item.Point) is not { } extent
                || !IsStableArrayPath(extent.Array, item.Point, point)
                || common is { } prior && (prior.Rank != extent.Rank || prior.Dimension != extent.Dimension
                    || !Same(prior.Array, extent.Array)))
                return null;
            common = extent;
        }
        return common;
    }

    private static bool PlainLoad(SemanticExpression.RuntimeIntrinsic load) =>
        load is { Kind: SemanticIntrinsicKind.LoadUnknown, Operation: null, CallsResolvedMethod: false,
            StructureReturn: null, MarksReference: false }
        && !FrameByteIntervals.IsVolatileOrAcquireLoad(load);

    private Extent? Direct(SemanticExpression value, (int Block, int Index) point)
    {
        SemanticExpression array;
        long? dimension = null;
        switch (value)
        {
            case SemanticExpression.Field { Key.Name: "Length", IsStatic: false, Receiver: { } receiver }:
                array = receiver;
                break;
            case SemanticExpression.Call { Method: { DeclaringType: { Namespace: "System", Name: "Array" } owner } methodKey,
                Receiver: { } receiver, StructureReturn: null, HiddenMethodInfo: null } call
                when TypeKey.IsCoreLibAssembly(owner.Assembly):
                if (methodKey.Name == "GetLength" && call.Arguments is [var arg] && SemanticConstants.TryInt64(arg, out var k))
                    dimension = k;
                else if (methodKey.Name != "get_Length" || !call.Arguments.IsEmpty) return null;
                array = receiver;
                break;
            case SemanticExpression.RuntimeIntrinsic load when PlainLoad(load) && load.Arguments.Length is 1 or 2:
                long offset = 0;
                if (load.Arguments.Length == 2 && !SemanticConstants.TryInt64(load.Arguments[1], out offset)) return null;
                array = load.Arguments[0];
                if (offset == layout.LengthOffset && ManagedArrayType.RankOf(array.Type) <= 1) break;
                var address = array;
                if (address is SemanticExpression.Local local && !Definitions.TryResolve(local.Id, point, out address)) return null;
                if (address is not SemanticExpression.RuntimeIntrinsic { Arguments: [var source, var displacement] } pointer
                    || !SemanticConstants.TryInt64(displacement, out var delta)) return null;
                if (PlainLoad(pointer) && delta == layout.BoundsOffset && offset >= 0 && offset % layout.BoundsStride == 0)
                {
                    dimension = offset / layout.BoundsStride;
                    if (ManagedArrayType.RankOf(source.Type) < 2) return null;
                }
                else if (pointer.Name != "arm64.store_writeback" || delta < layout.VectorOffset
                    || offset != layout.LengthOffset - delta || ReferenceEquals(address, array)) return null;
                array = source;
                break;
            default:
                return null;
        }
        if (!IsPath(array)) return null;
        var rank = ManagedArrayType.RankOf(array.Type);
        if (rank == 0 && array is SemanticExpression.Local candidate && Definitions.TryResolve(candidate.Id, point, out var definition)
            && definition is SemanticExpression.NewArray created)
            rank = 1 + (created.ExtraLengths.IsDefault ? 0 : created.ExtraLengths.Length);
        if (rank == 0 || dimension is null && rank != 1 || dimension < 0 || dimension >= rank) return null;
        return new Extent(array, rank, (int)(dimension ?? 0));
    }

    private bool IsStableArrayPath(SemanticExpression array, (int Block, int Index) definedAt, (int Block, int Index) usedAt)
    {
        var root = array;
        var hasField = false;
        while (root is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
        {
            hasField = true;
            root = receiver;
        }

        var rootStable = root switch
        {
            SemanticExpression.Local l => !_unstable!.Contains(l.Id) && (!_assigned!.Contains(l.Id)
                || Definitions.AssignmentAt(l.Id, definedAt) is { } source
                    && ReferenceEquals(source, Definitions.AssignmentAt(l.Id, usedAt))),
            SemanticExpression.Parameter p => Definitions.IsUnwritten(p),
            SemanticExpression.Field { IsStatic: true, Receiver: null } => true,
            _ => false
        };
        if (!rootStable) return false;
        if (!hasField && root is not SemanticExpression.Field) return true;
        if (definedAt.Block != usedAt.Block || definedAt.Index > usedAt.Index
            || !blocks.TryGetValue(usedAt.Block, out var block))
            return false;
        for (var i = definedAt.Index + 1; i < usedAt.Index && i < block.Statements.Length; ++i)
        {
            switch (block.Statements[i])
            {
                case SemanticStatement.StoreIntrinsic:
                case SemanticStatement.Assign { Target: SemanticExpression.Field or SemanticExpression.ArrayElement }:
                    return false;
                case SemanticStatement.Assign { Value: var rhs } when !ConditionEvaluation.CanDiscard(rhs):
                    return false;
                case SemanticStatement.Expression { Value: var expr } when !ConditionEvaluation.CanDiscard(expr):
                    return false;
            }
        }
        return true;
    }

    private static bool IsPath(SemanticExpression value)
    {
        while (value is SemanticExpression.Field { IsStatic: false, Receiver: { } receiver })
            value = receiver;
        return value is SemanticExpression.Field { IsStatic: true, Receiver: null }
            || value is SemanticExpression.Local or SemanticExpression.Parameter
                && value.Type is not TypeConstraint.ManagedByRef;
    }

    private static bool Same(SemanticExpression a, SemanticExpression b)
    {
        while (a is SemanticExpression.Field { IsStatic: false, Receiver: { } left } x
            && b is SemanticExpression.Field { IsStatic: false, Receiver: { } right } y)
        {
            if (!FieldKey.TokenCompatibleEquals(x.Key, y.Key)) return false;
            a = left;
            b = right;
        }
        return (a, b) switch
        {
            (SemanticExpression.Local l, SemanticExpression.Local r) => l.Id == r.Id,
            (SemanticExpression.Parameter l, SemanticExpression.Parameter r) => l.Index == r.Index,
            (SemanticExpression.Field { IsStatic: true, Receiver: null } l,
                SemanticExpression.Field { IsStatic: true, Receiver: null } r) => FieldKey.TokenCompatibleEquals(l.Key, r.Key),
            (SemanticExpression.Constant, SemanticExpression.Constant) =>
                SemanticConstants.TryInt64(a, out var n) && SemanticConstants.TryInt64(b, out var m) && n == m,
            _ => false
        };
    }

    private bool Matches(SemanticExpression.ArrayElement element, Bound bound, (int Block, int Index) point,
        int guard, int success, (int Block, int Index)? edgePoint = null)
    {
        if (element.Rank != bound.Extent.Rank || !Same(element.Array, bound.Extent.Array)) return false;
        var actual = element.Indices.ElementAt(bound.Extent.Dimension);
        if (ReferenceEquals(actual, bound.Index) || Same(actual, bound.Index)) return true;
        // It suffices that a valid access always passes the comparison. Truncating
        // the comparison to 32 bits preserves all valid indices. Truncating only
        // the access can turn an out-of-range value into an in-range index.
        var tested = Width(bound.Index, out var comparedBits);
        if (comparedBits < 32) return false;
        var queryPoint = edgePoint ?? point;
        var root = Width(actual, out var accessBits);
        if (accessBits >= comparedBits && (Same(root, tested)
            || IntegerValueFacts.Congruent(root, tested, comparedBits, Definitions, queryPoint))) return true;
        if (root is SemanticExpression.Binary && accessBits >= 32 && bound.Strict
            && tested is SemanticExpression.Local counter)
            return (_indices ??= new(method)).Equivalent(root, counter, guard, success);
        if (accessBits < comparedBits) return false;
        if (root is not SemanticExpression.Local local) return false;

        // Resolve each predecessor copy at its own assignment site (rather than at a shared
        // post-merge block where sibling switch arms may leave branch-local temporaries undefined),
        // and confirm that the tested root was not overwritten between its definition and the access.
        IndexWrites();
        var testedLocals = SemanticExpressionWalk.Evaluated(tested).OfType<SemanticExpression.Local>().ToArray();
        var pending = new Stack<(int LocalId, (int Block, int Index) At)>();
        var seen = new HashSet<(int LocalId, int Block, int Index)>();
        var seeded = false;
        pending.Push((local.Id, queryPoint));
        while (pending.TryPop(out var current))
        {
            if (!seen.Add((current.LocalId, current.At.Block, current.At.Index))) continue;
            if (!Definitions.TryGetAssignments(current.LocalId, current.At, out var assignments)) return false;
            foreach (var assignment in assignments)
            {
                if (!_sites!.TryGetValue(assignment, out var assignSite) || assignSite.Index < 0) return false;
                var source = Width(assignment.Value, out var bits);
                if (bits < comparedBits) return false;
                if (Same(source, tested)
                    || IntegerValueFacts.Congruent(source, tested, comparedBits, Definitions, assignSite))
                {
                    if (testedLocals.Any(tl => _unstable!.Contains(tl.Id)
                        || (_assigned!.Contains(tl.Id)
                            && !ReferenceEquals(Definitions.AssignmentAt(tl.Id, assignSite), Definitions.AssignmentAt(tl.Id, point)))))
                        return false;
                    seeded = true;
                    continue;
                }
                if (source is not SemanticExpression.Local copy) return false;
                pending.Push((copy.Id, assignSite));
            }
        }
        return seeded;
    }

    // A cycle before the access gives a path on which the eliminated check never runs.
    private bool AllPathsAccess(SemanticBlock origin, int start, Bound bound)
    {
        var dependencies = SemanticExpressionWalk.Evaluated(bound.Extent.Array)
            .Concat(SemanticExpressionWalk.Evaluated(bound.Index))
            .OfType<SemanticExpression.Local>().Select(l => l.Id).ToHashSet();
        var pending = new Stack<(int Id, int? FromPred, bool Exit)>();
        var active = new HashSet<int>();
        var done = new HashSet<(int Id, int Pred)>();
        pending.Push((start, origin.Id, false));
        while (pending.TryPop(out var item))
        {
            var predKey = item.FromPred ?? -1;
            if (item.Exit)
            {
                active.Remove(item.Id);
                done.Add((item.Id, predKey));
                continue;
            }
            if (done.Contains((item.Id, predKey))) continue;
            if (!active.Add(item.Id) || !blocks.TryGetValue(item.Id, out var block)
                || !ExceptionPathFacts.SameHandlers(origin, block, blocks)) return false;
            pending.Push((item.Id, item.FromPred, true));

            bool proved = false;
            var localWrittenInBlock = false;
            for (int i = 0; i < block.Statements.Length; i++)
            {
                var statement = block.Statements[i];
                var first = FirstEffect(statement);
                if (first is not null)
                {
                    (int Block, int Index)? edgePoint = !localWrittenInBlock
                        && item.FromPred is { } predId
                        && blocks.TryGetValue(predId, out var predBlk)
                        && predBlk.Statements.Length > 0
                            ? (predId, predBlk.Statements.Length - 1)
                            : null;
                    if (first is not SemanticExpression.ArrayElement element
                        || !Matches(element, bound, (block.Id, i), origin.Id, start, edgePoint)) return false;
                    proved = true;
                    break;
                }
                if (statement is SemanticStatement.Branch or SemanticStatement.ConditionalBranch)
                {
                    foreach (var next in SemanticReachability.StatementSuccessors(block))
                        pending.Push((next, block.Id, false));
                    proved = true;
                    break;
                }
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target })
                {
                    if (target.Type is TypeConstraint.ManagedByRef || dependencies.Contains(target.Id)
                        || Definitions.AddressTaken(target.Id)
                        || !block.ExceptionSuccessors.IsDefaultOrEmpty) return false;
                    localWrittenInBlock = true;
                }
                else if (statement is not SemanticStatement.Expression) return false;
            }
            if (!proved) return false;
        }
        return true;
    }

    private static SemanticExpression? FirstEffect(SemanticStatement statement)
    {
        if (statement is SemanticStatement.Assign { Target: SemanticExpression.ArrayElement element, Value: var stored })
        {
            // The assignment evaluates the receiver and indices, then the RHS, then performs the store.
            foreach (var index in element.Indices)
                if (!ConditionEvaluation.CanDiscard(ArrayIndexFacts.Effects(index))) return index;
            if (!IsPath(element.Array)) return element.Array;
            return FirstEffect(stored) ?? element;
        }
        if (statement is SemanticStatement.Assign { Target: not SemanticExpression.Local } assignment)
            return assignment.Target;
        if (statement is SemanticStatement.StoreIntrinsic or SemanticStatement.IndirectBranch) return null;
        foreach (var root in SemanticExpressionWalk.Roots(statement))
            if (FirstEffect(root) is { } effect) return effect;
        return null;
    }

    private static SemanticExpression? FirstEffect(SemanticExpression node)
    {
        if (ConditionEvaluation.CanDiscard(node)) return null;
        while (true)
        {
            // Only the first operand of a lazy operation is mandatory.
            if (node is SemanticExpression.Binary { Operator: "&&" or "||" or "??" } lazy)
            {
                node = lazy.Left;
                continue;
            }
            if (node is SemanticExpression.RuntimeIntrinsic { Arguments: [var test, ..] } conditional
                && SemanticSubstitution.IsSelect(conditional.Name))
            {
                node = test;
                continue;
            }
            if (node is SemanticExpression.ArrayElement element)
                return element.Indices.FirstOrDefault(index =>
                    !ConditionEvaluation.CanDiscard(ArrayIndexFacts.Effects(index))) ?? element;
            if (node is not (SemanticExpression.Call or SemanticExpression.Binary or SemanticExpression.Unary))
                return node;
            var child = SemanticExpressionWalk.Children(node).FirstOrDefault(value => !ConditionEvaluation.CanDiscard(value));
            if (child is null) return node;
            node = child;
        }
    }
}
