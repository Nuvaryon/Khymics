using System.Collections.Immutable;
using System.Globalization;
using System.Text;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record AvailableExpressionCseResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把已经算过的纯表达式代回后续使用点，并把反复出现的值类型加减提到一个局部。
///
/// il2cpp 把 <c>Vector2</c> 减法打进标量寄存器，源码写的是
/// <c>delta = localPoint - pressLocalPos</c>，后面的平方和、缩放都用 <c>delta</c>。
/// 已经赋给局部的 <c>sqr = dx*dx+dy*dy</c> 在 <c>Sqrt</c> 里又算一遍，源码是
/// <c>Mathf.Sqrt(sqrMagnitude)</c>。只在方法里已经出现整颗向量加减时才把分量差收成
/// <c>delta.x</c>——只有 <c>x,z</c> 两路的 hypot 不能发明一次 <c>pos - origin</c>。
/// 引用类型的 <c>new T()</c> 是 <c>object_new</c>，有对象身份，不能当纯表达式复用。
/// </summary>
public static class AvailableExpressionCse
{
    public static AvailableExpressionCseResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var hoisted = HoistValueTypeArithmetic(method);
        var reused = ReuseAvailable(hoisted.Method);
        return new AvailableExpressionCseResult(
            reused.Method,
            hoisted.Folded + reused.Folded);
    }

    private readonly record struct FamilyKey(string Op, string Left, string Right);

    private sealed class Family
    {
        public SemanticExpression? Left;
        public SemanticExpression? Right;
        public TypeConstraint? Type;
        public EvidenceSet? Evidence;
        public int Vectors;
        public int Lanes;
        public readonly List<(int Block, int Statement)> Sites = [];
    }

    private static AvailableExpressionCseResult HoistValueTypeArithmetic(SemanticMethod method, IReadOnlySet<FamilyKey>? excluded = null)
    {
        var families = CollectFamilies(method);
        var profitable = families
            .Where(entry =>
                excluded?.Contains(entry.Key) != true
                && entry.Value.Left is not null
                && entry.Value.Right is not null
                && (entry.Value.Vectors >= 2
                    || entry.Value.Vectors >= 1 && entry.Value.Lanes >= 1))
            .ToArray();
        if (profitable.Length == 0)
        {
            return new AvailableExpressionCseResult(method, 0);
        }

        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
        var order = ReversePostOrder(method, blocks);
        var dominators = Dominators(method, predecessors, order);
        var nextLocal = NextLocalId(method);
        var replacements = new Dictionary<FamilyKey, SemanticExpression.Local>();
        var inserts = new Dictionary<int, List<(int Index, SemanticStatement Statement)>>();
        var folded = 0;
        foreach (var (key, family) in profitable)
        {
            if (family.Left is null || family.Right is null || family.Type is null)
            {
                continue;
            }

            var insertBlock = NearestCommonDominator(
                family.Sites.Select(site => site.Block).Distinct().ToArray(),
                dominators);
            var insertIndex = InsertIndex(blocks, insertBlock, family.Sites);
            // 提出点若早于原始求值点，不能把可能触发 NullReferenceException / IndexOutOfRangeException 的访问
            // 提到空/越界守卫之上，也不能把操作数局部提到其定义点之前。
            if (!CanHoistTo(family.Left, family.Right, insertBlock, insertIndex, family.Sites, blocks, dominators))
            {
                continue;
            }

            var local = new SemanticExpression.Local(
                nextLocal++,
                null,
                family.Type,
                family.Evidence!);
            replacements[key] = local;
            if (!inserts.TryGetValue(insertBlock, out var list))
            {
                list = [];
                inserts[insertBlock] = list;
            }

            list.Add((
                insertIndex,
                new SemanticStatement.Assign(
                    local,
                    new SemanticExpression.Binary(
                        key.Op,
                        family.Left,
                        family.Right,
                        family.Type,
                        family.Evidence!),
                    family.Evidence!)));
            folded++;
        }

        if (replacements.Count == 0)
        {
            return new AvailableExpressionCseResult(method, 0);
        }

        foreach (var list in inserts.Values)
        {
            list.Sort((left, right) => left.Index.CompareTo(right.Index));
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>();
            var pending = inserts.GetValueOrDefault(block.Id);
            var slot = 0;
            var changed = pending is { Count: > 0 };
            for (var index = 0; index < block.Statements.Length; index++)
            {
                while (pending is not null
                    && slot < pending.Count
                    && pending[slot].Index == index)
                {
                    statements.Add(pending[slot].Statement);
                    slot++;
                    changed = true;
                }

                var next = RewriteFamily(block.Statements[index], replacements);
                changed |= !ReferenceEquals(next, block.Statements[index]);
                statements.Add(next);
            }

            while (pending is not null && slot < pending.Count)
            {
                statements.Add(pending[slot].Statement);
                slot++;
                changed = true;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        var hoisted = SemanticReachability.KeepReachable(method, rewritten);

        // 提出来的局部在每个使用点都得还是那颗值：提出点到使用点之间，定义式读的字段 / 局部被写过就不能换
        // （g3 ControlManagerGame.UpdateInput：开头 `deltaOffset = fingerCurPos - fingerDownPos`，末尾内联的 Lerp 又现算一次 fingerCurPos - fingerDownPos，
        // 中间一个分支里 `fingerDownPos += …`；两处并成一个局部之后，末尾用的是改写之前的差）。这样的族不提。
        if (excluded is null && UnstableFamilies(hoisted, replacements) is { Count: > 0 } unstable)
        {
            return HoistValueTypeArithmetic(method, unstable);
        }

        return new AvailableExpressionCseResult(hoisted, folded);
    }

    private static HashSet<FamilyKey> UnstableFamilies(
        SemanticMethod method,
        IReadOnlyDictionary<FamilyKey, SemanticExpression.Local> replacements)
    {
        var definitions = new Dictionary<int, SemanticExpression>();
        foreach (var assign in method.Blocks.SelectMany(block => block.Statements).OfType<SemanticStatement.Assign>())
        {
            if (assign.Target is SemanticExpression.Local target && replacements.Values.Any(local => local.Id == target.Id))
            {
                definitions[target.Id] = assign.Value;
            }
        }

        var stability = new SemanticValueStability(method);
        var unstable = new HashSet<FamilyKey>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var mentioned = SemanticExpressionWalk.Roots(statement)
                    .SelectMany(SemanticExpressionWalk.All)
                    .OfType<SemanticExpression.Local>()
                    .Select(local => local.Id)
                    .ToHashSet();
                foreach (var (key, local) in replacements)
                {
                    if (unstable.Contains(key)
                        || !mentioned.Contains(local.Id)
                        || statement is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defined } } && defined == local.Id
                        || !definitions.TryGetValue(local.Id, out var definition))
                    {
                        continue;
                    }

                    if (!stability.IsStableAt(local.Id, definition, block.Id, index))
                    {
                        unstable.Add(key);
                    }
                }
            }
        }

        return unstable;
    }

    private static Dictionary<FamilyKey, Family> CollectFamilies(SemanticMethod method)
    {
        var families = new Dictionary<FamilyKey, Family>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                foreach (var expression in SemanticExpressionWalk.All(block.Statements[index]))
                {
                    if (TryVectorForm(expression, out var op, out var left, out var right))
                    {
                        var family = GetFamily(families, op, left, right);
                        family.Vectors++;
                        family.Left ??= left;
                        family.Right ??= right;
                        family.Type ??= expression.Type is TypeConstraint.ManagedValue
                            ? expression.Type
                            : left.Type;
                        family.Evidence ??= expression.Evidence;
                        family.Sites.Add((block.Id, index));
                        continue;
                    }

                    if (TryLaneForm(expression, out op, out left, out right, out _))
                    {
                        var family = GetFamily(families, op, left, right);
                        family.Lanes++;
                        family.Sites.Add((block.Id, index));
                    }
                }
            }
        }

        return families;
    }

    private static Family GetFamily(
        Dictionary<FamilyKey, Family> families,
        string op,
        SemanticExpression left,
        SemanticExpression right)
    {
        var key = new FamilyKey(op, Fingerprint(left), Fingerprint(right));
        if (!families.TryGetValue(key, out var family))
        {
            family = new Family();
            families[key] = family;
        }

        return family;
    }

    private static SemanticStatement RewriteFamily(
        SemanticStatement statement,
        IReadOnlyDictionary<FamilyKey, SemanticExpression.Local> replacements) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = RewriteFamily(assign.Target, replacements),
                Value = RewriteFamily(assign.Value, replacements)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteFamily(expression.Value, replacements)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = RewriteFamily(value, replacements) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewriteFamily(thrown.Value, replacements)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteFamily(branch.Condition, replacements)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteFamily(store.Arguments, replacements)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> RewriteFamily(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<FamilyKey, SemanticExpression.Local> replacements)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteFamily(builder[index], replacements);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression RewriteFamily(
        SemanticExpression expression,
        IReadOnlyDictionary<FamilyKey, SemanticExpression.Local> replacements)
    {
        var current = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteFamily(receiver, replacements)
                    : null,
                Arguments = RewriteFamily(call.Arguments, replacements)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? RewriteFamily(receiver, replacements)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteFamily(binary.Left, replacements),
                Right = RewriteFamily(binary.Right, replacements)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteFamily(unary.Operand, replacements)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteFamily(created.Arguments, replacements)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteFamily(intrinsic.Arguments, replacements)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteFamily(element.Array, replacements),
                Index = RewriteFamily(element.Index, replacements),
                Second = element.Second is { } trailing ? RewriteFamily(trailing, replacements) : null
            },
            _ => expression
        };

        if (TryVectorForm(current, out var op, out var left, out var right)
            && replacements.TryGetValue(
                new FamilyKey(op, Fingerprint(left), Fingerprint(right)),
                out var vector))
        {
            return vector with
            {
                Type = current.Type,
                Evidence = current.Evidence.Union(vector.Evidence)
            };
        }

        if (TryLaneForm(current, out op, out left, out right, out var lane)
            && replacements.TryGetValue(
                new FamilyKey(op, Fingerprint(left), Fingerprint(right)),
                out var projected))
        {
            return lane with
            {
                Receiver = projected with
                {
                    Type = projected.Type,
                    Evidence = current.Evidence.Union(projected.Evidence)
                },
                Evidence = current.Evidence.Union(projected.Evidence)
            };
        }

        return current;
    }

    private static bool TryVectorForm(
        SemanticExpression expression,
        out string op,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        op = "";
        left = null!;
        right = null!;
        if (expression is SemanticExpression.Binary binary
            && IsLinearOperator(binary.Operator, out op)
            && (IsManagedValue(binary.Type)
                || IsManagedValue(binary.Left.Type) && IsManagedValue(binary.Right.Type)))
        {
            left = binary.Left;
            right = binary.Right;
            return true;
        }

        if (expression is SemanticExpression.Call
            {
                Receiver: null,
                Arguments: [var first, var second]
            } call
            && KnownPureCalls.IsPure(call)
            && OperatorName(call) is { } named
            && IsLinearOperator(named, out op)
            && (IsManagedValue(call.Type)
                || IsManagedValue(first.Type) && IsManagedValue(second.Type)))
        {
            left = first;
            right = second;
            return true;
        }

        return false;
    }

    private static bool TryLaneForm(
        SemanticExpression expression,
        out string op,
        out SemanticExpression left,
        out SemanticExpression right,
        out SemanticExpression.Field lane)
    {
        op = "";
        left = null!;
        right = null!;
        lane = null!;
        if (expression is not SemanticExpression.Binary binary
            || !IsLinearOperator(binary.Operator, out op)
            || binary.Left is not SemanticExpression.Field leftField
            || binary.Right is not SemanticExpression.Field rightField
            || leftField.Receiver is not { } leftReceiver
            || rightField.Receiver is not { } rightReceiver
            || leftField.Key.Name != rightField.Key.Name
            || leftField.Key.Name is not ("x" or "y" or "z"))
        {
            return false;
        }

        left = leftReceiver;
        right = rightReceiver;
        lane = leftField;
        return true;
    }

    private static int InsertIndex(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        int block,
        List<(int Block, int Statement)> sites)
    {
        var inBlock = sites
            .Where(site => site.Block == block)
            .Select(site => site.Statement)
            .DefaultIfEmpty(-1)
            .Min();
        if (inBlock >= 0)
        {
            return inBlock;
        }

        if (!blocks.TryGetValue(block, out var body) || body.Statements.Length == 0)
        {
            return 0;
        }

        return body.Statements[^1] is SemanticStatement.Branch
            or SemanticStatement.ConditionalBranch
            or SemanticStatement.IndirectBranch
            or SemanticStatement.Return
            or SemanticStatement.Throw
            ? body.Statements.Length - 1
            : body.Statements.Length;
    }

    private static AvailableExpressionCseResult ReuseAvailable(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = Predecessors(method);
        var order = ReversePostOrder(method, blocks);
        var availableAtExit = new Dictionary<int, Dictionary<string, Available>>();
        var rewritten = new Dictionary<int, SemanticBlock>();
        var copies = CopyClasses(method);
        var addressTaken = SemanticValueStability.CollectAddressTakenLocals(method);
        LocalLiveness? liveness = null;
        var folded = 0;
        foreach (var id in order)
        {
            if (!blocks.TryGetValue(id, out var block))
            {
                continue;
            }

            var available = Incoming(id, predecessors, availableAtExit);
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(block.Statements.Length);
            var changed = false;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var statement = block.Statements[index];
                var at = index;
                var next = RewriteAvailable(
                    statement,
                    available,
                    copies,
                    temporary => statement is SemanticStatement.Assign step
                        && Coalesces(temporary, step, method, blocks, block, at, copies, liveness ??= new LocalLiveness(method, blocks)),
                    ref folded);
                changed |= !ReferenceEquals(next, statement);
                Kill(next, available, addressTaken);
                Record(next, available);
                statements.Add(next);
            }

            availableAtExit[id] = available;
            if (changed)
            {
                rewritten[id] = new SemanticBlock(
                    id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return folded == 0
            ? new AvailableExpressionCseResult(method, 0)
            : new AvailableExpressionCseResult(
                SemanticReachability.KeepReachable(method, rewritten),
                folded);
    }

    private readonly record struct Available(
        SemanticExpression.Local Local,
        SemanticExpression Value);

    private static Dictionary<string, Available> Incoming(
        int block,
        IReadOnlyDictionary<int, ImmutableArray<(int Id, bool IsException)>> predecessors,
        IReadOnlyDictionary<int, Dictionary<string, Available>> exits)
    {
        if (!predecessors.TryGetValue(block, out var incoming) || incoming.Length == 0)
        {
            return [];
        }

        Dictionary<string, Available>? merged = null;
        foreach (var (predecessor, isException) in incoming)
        {
            // 绝不可把 try 块出口的可用表达式经异常边带入 catch/finally：异常可能在 try 块更早的语句抛出，
            // 此时出口处才计算的临时局部尚未初始化。
            if (isException || !exits.TryGetValue(predecessor, out var available))
            {
                return [];
            }

            if (merged is null)
            {
                merged = new Dictionary<string, Available>(available);
                continue;
            }

            foreach (var key in merged.Keys.ToArray())
            {
                if (!available.TryGetValue(key, out var other)
                    || other.Local.Id != merged[key].Local.Id)
                {
                    merged.Remove(key);
                }
            }
        }

        return merged ?? [];
    }

    /// <summary>
    /// 局部之间的拷贝（<c>a = b</c>，出 SSA 时 φ 留下的那些）把同一个源码变量的几段连成一类：每个局部到它那一类的代表。
    /// </summary>
    private static Dictionary<int, int> CopyClasses(SemanticMethod method)
    {
        var parent = new Dictionary<int, int>();
        int Find(int id)
        {
            while (parent.TryGetValue(id, out var above) && above != id)
            {
                id = above;
            }

            return id;
        }

        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: SemanticExpression.Local source })
            {
                var (left, right) = (Find(target.Id), Find(source.Id));
                if (left != right)
                {
                    parent[left] = right;
                }
            }
        }

        return parent.Keys.ToDictionary(id => id, Find);
    }

    /// <summary>
    /// 往前走一步的赋值 <paramref name="step"/> 拿临时量 <paramref name="temporary"/> 来顶之后，<c>v = t</c> 能不能并回同一个变量：
    /// t 在这一句之后不再被读，而且 t 活着的那一段里（从它唯一的定义起），这个变量的别的几段除了这一句自己之外不被读——
    /// 否则两者同时活着，t 拴进拷贝类之后几段就并不成一个变量（SimpleJSON.Parse 的 `t = i + 1`：另一条路上 i 还要用）。
    /// t 定义之后这个变量被改写过的情形不用管：那时同一个式子已经不在可用表里了。
    /// </summary>
    private static bool Coalesces(
        int temporary,
        SemanticStatement.Assign step,
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        SemanticBlock block,
        int index,
        Dictionary<int, int> copies,
        LocalLiveness liveness)
    {
        if (step.Target is not SemanticExpression.Local target || liveness.LiveAfter(temporary, block, index))
        {
            return false;
        }

        (SemanticBlock Block, int Index)? definition = null;
        foreach (var candidate in method.Blocks)
        {
            for (var at = 0; at < candidate.Statements.Length; at++)
            {
                if (candidate.Statements[at] is SemanticStatement.Assign { Target: SemanticExpression.Local { Id: var defined } } && defined == temporary)
                {
                    if (definition is not null)
                    {
                        return false;
                    }

                    definition = (candidate, at);
                }
            }
        }

        if (definition is not { } site)
        {
            return false;
        }

        var own = copies.GetValueOrDefault(target.Id, target.Id);
        var members = copies.Where(pair => pair.Value == own).Select(pair => pair.Key).Append(target.Id).Append(own)
            .Where(id => id != temporary)
            .ToHashSet();
        var withoutStep = new LocalLiveness(method, blocks, ignored: step);
        return !members.Any(member => withoutStep.LiveAfter(member, site.Block, site.Index));
    }

    /// <summary>
    /// 局部在块入口处活不活（向后的数据流）。读 = 语句里出现的局部，目标是局部的那一次赋值算写；异常后继也算后继。
    /// </summary>
    private sealed class LocalLiveness
    {
        private readonly IReadOnlyDictionary<int, SemanticBlock> _blocks;
        private readonly Dictionary<int, HashSet<int>> _liveIn = [];
        private readonly SemanticStatement? _ignored;

        /// <param name="ignored">这一句的读不算（问「去掉它的读之后还活不活」）。</param>
        public LocalLiveness(SemanticMethod method, IReadOnlyDictionary<int, SemanticBlock> blocks, SemanticStatement? ignored = null)
        {
            _blocks = blocks;
            _ignored = ignored;
            foreach (var block in method.Blocks)
            {
                _liveIn[block.Id] = [];
            }

            for (var changed = true; changed;)
            {
                changed = false;
                foreach (var block in method.Blocks.Reverse())
                {
                    var live = LiveOut(block);
                    var ehLive = EhLiveIn(block);
                    for (var index = block.Statements.Length - 1; index >= 0; index--)
                    {
                        var statement = block.Statements[index];
                        if (Written(statement) is { } written)
                        {
                            live.Remove(written);
                        }

                        live.UnionWith(Reads(statement));
                        if (ehLive is not null && DeadLocalElimination.MayThrowStatement(statement))
                        {
                            live.UnionWith(ehLive);
                        }
                    }

                    if (!live.SetEquals(_liveIn[block.Id]))
                    {
                        _liveIn[block.Id] = live;
                        changed = true;
                    }
                }
            }
        }

        /// <summary>局部 <paramref name="local"/> 在块里第 <paramref name="index"/> 句之后还会被读（含异常处理器）。</summary>
        public bool LiveAfter(int local, SemanticBlock block, int index)
        {
            var ehNeedsLocal = EhLiveIn(block)?.Contains(local) == true;
            for (var next = index + 1; next < block.Statements.Length; next++)
            {
                var statement = block.Statements[next];
                if (Reads(statement).Contains(local))
                {
                    return true;
                }

                if (ehNeedsLocal && DeadLocalElimination.MayThrowStatement(statement))
                {
                    return true;
                }

                if (Written(statement) == local)
                {
                    return false;
                }
            }

            return LiveOut(block).Contains(local);
        }

        private HashSet<int>? EhLiveIn(SemanticBlock block)
        {
            if (block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                return null;
            }

            HashSet<int>? eh = null;
            foreach (var handler in block.ExceptionSuccessors)
            {
                if (_liveIn.TryGetValue(handler, out var entry) && entry.Count > 0)
                {
                    eh ??= [];
                    eh.UnionWith(entry);
                }
            }

            return eh;
        }

        private HashSet<int> LiveOut(SemanticBlock block)
        {
            var live = new HashSet<int>();
            foreach (var successor in SemanticReachability.StatementSuccessors(block).Concat(block.ExceptionSuccessors))
            {
                if (_liveIn.TryGetValue(successor, out var entry))
                {
                    live.UnionWith(entry);
                }
            }

            return live;
        }

        private static int? Written(SemanticStatement statement) =>
            statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } ? target.Id : null;

        private IEnumerable<int> Reads(SemanticStatement statement) =>
            ReferenceEquals(statement, _ignored)
                ? []
                : (statement is SemanticStatement.Assign { Target: SemanticExpression.Local, Value: var value }
                ? SemanticExpressionWalk.All(value)
                : SemanticExpressionWalk.All(statement))
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id);
    }

    /// <summary>
    /// 这次赋值是「同一个变量往前走一步」：读到的局部里有目标自己，或者有和目标经拷贝连成一类的。
    /// <c>j = i + 1</c>（内层循环从 i 的下一格起，出来再拷回 i）几段并成一个变量之后就是 <c>i = i + 1</c>。
    /// 这样的值不拿别处算过同一个式子的局部来顶：顶了就是一次拷贝 <c>j = t</c>，t 被拴进这个变量的拷贝类；t 活着的时候 i 还在用，
    /// 这几段就再也并不成一个变量（SimpleJSON.Parse：<c>i + 1 &lt; len &amp;&amp; s[i + 1] == '/'</c> 之后 <c>while (++i &lt; len …)</c>，
    /// 内层的起点被顶成前面比较用的那颗临时量，外层的 <c>for</c> 收不回来、每个 case 末尾多一句 <c>index2 = index</c>）。
    /// 临时量在这一句之后就不再被读时（循环里 <c>t = j + 1</c> 用完、末尾 <c>j = j + 1</c>，或 <c>s2 = s + d</c> 之后 <c>s = s + d</c>）
    /// 顶了只是一次改名、并得回同一个变量，不顶反倒把同一个式子算两遍（TrackTerrain、MeshUtility.Area、ImageSliceWithUV）。
    /// </summary>
    private static bool Advances(SemanticStatement.Assign assign, Dictionary<int, int> copies)
    {
        if (assign.Target is not SemanticExpression.Local target)
        {
            return false;
        }

        var own = copies.GetValueOrDefault(target.Id, target.Id);
        return SemanticExpressionWalk.All(assign.Value)
            .OfType<SemanticExpression.Local>()
            .Any(read => copies.GetValueOrDefault(read.Id, read.Id) == own);
    }

    /// <param name="deadAfter">这个局部在这一句之后不再被读（见 <see cref="Advances"/>：往前走一步的赋值只在顶它的临时量就此死掉时才顶）。</param>
    private static SemanticStatement RewriteAvailable(
        SemanticStatement statement,
        IReadOnlyDictionary<string, Available> available,
        Dictionary<int, int> copies,
        Func<int, bool> deadAfter,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Target = RewriteWriteTarget(assign.Target, available, ref folded),
                Value = Advances(assign, copies)
                    ? RewriteAvailable(assign.Value, available, ref folded, whole: false, wholeIfDead: deadAfter)
                    : RewriteAvailable(assign.Value, available, ref folded)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = RewriteAvailable(expression.Value, available, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with { Value = RewriteAvailable(value, available, ref folded) },
            SemanticStatement.Throw thrown => thrown with
            {
                Value = RewriteAvailable(thrown.Value, available, ref folded)
            },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = RewriteAvailable(branch.Condition, available, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = RewriteAvailable(store.Arguments, available, ref folded)
            },
            _ => statement
        };

    private static SemanticExpression RewriteWriteTarget(
        SemanticExpression expression,
        IReadOnlyDictionary<string, Available> available,
        ref int folded) =>
        expression switch
        {
            SemanticExpression.Local => expression,
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? RewriteAvailable(receiver, available, ref folded)
                    : null
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteAvailable(element.Array, available, ref folded),
                Index = RewriteAvailable(element.Index, available, ref folded),
                Second = element.Second is { } trailing ? RewriteAvailable(trailing, available, ref folded) : null
            },
            _ => RewriteAvailable(expression, available, ref folded)
        };

    private static ImmutableArray<SemanticExpression> RewriteAvailable(
        ImmutableArray<SemanticExpression> expressions,
        IReadOnlyDictionary<string, Available> available,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = RewriteAvailable(builder[index], available, ref folded);
        }

        return builder.ToImmutable();
    }

    /// <param name="whole">false：只在它的操作数里找复用，整颗值不顶（见 <see cref="Advances"/>）。</param>
    /// <param name="wholeIfDead">whole 为 false 时：顶它的那个局部在这一句之后死掉的，仍可整颗顶。</param>
    private static SemanticExpression RewriteAvailable(
        SemanticExpression expression,
        IReadOnlyDictionary<string, Available> available,
        ref int folded,
        bool whole = true,
        Func<int, bool>? wholeIfDead = null)
    {
        var current = expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } receiver
                    ? RewriteAvailable(receiver, available, ref folded)
                    : null,
                Arguments = RewriteAvailable(call.Arguments, available, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } receiver
                    ? RewriteAvailable(receiver, available, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = RewriteAvailable(binary.Left, available, ref folded),
                Right = RewriteAvailable(binary.Right, available, ref folded)
            },
            SemanticExpression.Unary unary => unary with
            {
                Operand = RewriteAvailable(unary.Operand, available, ref folded)
            },
            SemanticExpression.NewObject created => created with
            {
                Arguments = RewriteAvailable(created.Arguments, available, ref folded)
            },
            SemanticExpression.RuntimeIntrinsic intrinsic => intrinsic with
            {
                Arguments = RewriteAvailable(intrinsic.Arguments, available, ref folded)
            },
            SemanticExpression.ArrayElement element => element with
            {
                Array = RewriteAvailable(element.Array, available, ref folded),
                Index = RewriteAvailable(element.Index, available, ref folded),
                Second = element.Second is { } trailing ? RewriteAvailable(trailing, available, ref folded) : null
            },
            _ => expression
        };

        if (!IsProfitable(current)
            || ReuseKey(current) is not { Length: > 0 } key
            || !available.TryGetValue(key, out var reused)
            || !whole && wholeIfDead?.Invoke(reused.Local.Id) != true)
        {
            return current;
        }

        folded++;
        return reused.Local with
        {
            Type = current.Type,
            Evidence = current.Evidence.Union(reused.Local.Evidence)
        };
    }

    private static void Record(
        SemanticStatement statement,
        Dictionary<string, Available> available)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: { } value
            }
            || !IsProfitable(value)
            || ReuseKey(value) is not { Length: > 0 } key
            || MentionsLocal(value, local.Id))
        {
            return;
        }

        available.TryAdd(key, new Available(local, value));
    }

    private static void Kill(
        SemanticStatement statement,
        Dictionary<string, Available> available,
        IReadOnlySet<int> addressTaken)
    {
        if (available.Count == 0)
        {
            return;
        }

        if (statement is SemanticStatement.StoreIntrinsic or SemanticStatement.MemoryFence)
        {
            available.Clear();
            return;
        }

        // 扫描语句中全部嵌套节点（不限于顶层 Assign.Value/Expression.Value）：
        // await / 内存屏障 / 原子指令清空；任意非纯调用或引用类型构造杀死全部堆/数组/指针读与传址/取址局部。
        var hasSideEffectingCall = false;
        foreach (var node in SemanticExpressionWalk.All(statement))
        {
            switch (node)
            {
                case SemanticExpression.Await:
                    available.Clear();
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: var name }
                    when name.StartsWith("atomic.", StringComparison.Ordinal)
                        || name is "memory.fence" or "arm64.dmb" or "arm64.dsb" or "arm64.isb"
                        || name.StartsWith("arm64.ldxr", StringComparison.Ordinal)
                        || name.StartsWith("arm64.stxr", StringComparison.Ordinal)
                        || name.StartsWith("arm64.ldaxr", StringComparison.Ordinal)
                        || name.StartsWith("arm64.stlxr", StringComparison.Ordinal):
                    available.Clear();
                    return;
                case SemanticExpression.RuntimeIntrinsic { Name: var callName } runtimeCall
                    when callName.StartsWith("call.", StringComparison.Ordinal):
                    hasSideEffectingCall = true;
                    foreach (var local in SemanticExpressionWalk.All(runtimeCall).OfType<SemanticExpression.Local>())
                    {
                        KillLocal(available, local.Id);
                    }

                    break;
                case SemanticExpression.Call call when !IsPureCall(call):
                    hasSideEffectingCall = true;
                    KillCall(available, call);
                    break;
                case SemanticExpression.NewObject created when !IsValueConstruction(created):
                    hasSideEffectingCall = true;
                    foreach (var local in SemanticExpressionWalk.All(created).OfType<SemanticExpression.Local>())
                    {
                        KillLocal(available, local.Id);
                    }

                    break;
            }
        }

        if (hasSideEffectingCall)
        {
            KillHeapAndAddressTaken(available, addressTaken);
        }

        if (statement is SemanticStatement.Assign assign)
        {
            switch (assign.Target)
            {
                case SemanticExpression.Local overwritten:
                    KillLocal(available, overwritten.Id);
                    break;
                case SemanticExpression.Parameter overwrittenParam:
                    KillParameter(available, overwrittenParam.Index);
                    break;
                case SemanticExpression.Field stored:
                    KillField(available, stored);
                    break;
                case SemanticExpression.ArrayElement:
                    KillMemoryKind(available, killFields: false, killArrays: true, killDerefs: true, addressTaken: null);
                    break;
                case SemanticExpression.Dereference:
                    KillMemoryKind(available, killFields: true, killArrays: true, killDerefs: true, addressTaken: addressTaken);
                    break;
            }
        }
    }

    private static void KillCall(
        Dictionary<string, Available> available,
        SemanticExpression.Call call)
    {
        foreach (var expression in SemanticExpressionWalk.All(call).OfType<SemanticExpression.Local>())
        {
            KillLocal(available, expression.Id);
        }

        foreach (var field in SemanticExpressionWalk.All(call).OfType<SemanticExpression.Field>())
        {
            KillField(available, field);
        }
    }

    private static void KillHeapAndAddressTaken(
        Dictionary<string, Available> available,
        IReadOnlySet<int> addressTaken) =>
        KillMemoryKind(available, killFields: true, killArrays: true, killDerefs: true, addressTaken: addressTaken);

    private static void KillMemoryKind(
        Dictionary<string, Available> available,
        bool killFields,
        bool killArrays,
        bool killDerefs,
        IReadOnlySet<int>? addressTaken)
    {
        foreach (var key in available.Keys.ToArray())
        {
            var entry = available[key];
            var kill = addressTaken is not null && addressTaken.Contains(entry.Local.Id);
            if (!kill)
            {
                foreach (var node in SemanticExpressionWalk.All(entry.Value))
                {
                    if ((killFields && node is SemanticExpression.Field)
                        || (killArrays && node is SemanticExpression.ArrayElement)
                        || (killDerefs && node is SemanticExpression.Dereference)
                        || (addressTaken is not null && node is SemanticExpression.Local local && addressTaken.Contains(local.Id)))
                    {
                        kill = true;
                        break;
                    }
                }
            }

            if (kill)
            {
                available.Remove(key);
            }
        }
    }

    private static void KillParameter(
        Dictionary<string, Available> available,
        int parameterIndex)
    {
        foreach (var key in available.Keys.ToArray())
        {
            if (SemanticExpressionWalk.All(available[key].Value)
                .OfType<SemanticExpression.Parameter>()
                .Any(p => p.Index == parameterIndex))
            {
                available.Remove(key);
            }
        }
    }

    private static void KillLocal(
        Dictionary<string, Available> available,
        int local)
    {
        foreach (var key in available.Keys.ToArray())
        {
            if (available[key].Local.Id == local
                || MentionsLocal(available[key].Value, local))
            {
                available.Remove(key);
            }
        }
    }

    private static void KillField(
        Dictionary<string, Available> available,
        SemanticExpression.Field stored)
    {
        // 若写入的是值类型局部/形参上的字段链（如 s.x = 5 或 s.inner.x = 5），整颗值类型局部/形参已变更！
        var root = stored.Receiver;
        while (root is SemanticExpression.Field { IsStatic: false, Receiver: { } inner } && root.Type is TypeConstraint.ManagedValue)
        {
            root = inner;
        }

        if (root is SemanticExpression.Local valueLocal && valueLocal.Type is TypeConstraint.ManagedValue)
        {
            KillLocal(available, valueLocal.Id);
        }
        else if (root is SemanticExpression.Parameter valueParam && valueParam.Type is TypeConstraint.ManagedValue)
        {
            KillParameter(available, valueParam.Index);
        }

        foreach (var key in available.Keys.ToArray())
        {
            if (MentionsField(available[key].Value, stored))
            {
                available.Remove(key);
            }
        }
    }

    private static bool MentionsField(
        SemanticExpression expression,
        SemanticExpression.Field stored) =>
        SemanticExpressionWalk.All(expression)
            .Any(node => node switch
            {
                // 同声明类型字段写（含不同别名引用 a.f / b.f 及 Explicit 联合体字段）与裸解引用均保守失效。
                SemanticExpression.Dereference => true,
                SemanticExpression.Field field =>
                    field.IsStatic == stored.IsStatic
                    && (field.Key == stored.Key
                        || TypeKey.SameDefinition(field.Key.DeclaringType, stored.Key.DeclaringType)),
                _ => false
            });

    /// <summary>
    /// 引用类型的 <c>new T()</c> 是 <c>object_new</c>，每次都是新对象。
    /// 指纹如果只写 <c>List`1</c>，还会把 <c>List&lt;Color&gt;</c> 和
    /// <c>List&lt;Material&gt;</c> 并成同一个局部。值类型构造没有身份，可以复用。
    /// </summary>
    private static bool IsProfitable(SemanticExpression expression) =>
        (expression is SemanticExpression.Binary or SemanticExpression.Unary
            || expression is SemanticExpression.NewObject created && IsValueConstruction(created)
            || expression is SemanticExpression.Call call && IsPureCall(call))
        && !ReadsThroughIntrinsic(expression);

    /// <summary>
    /// 经内存的读（<c>load.unknown</c> / <c>load.compound</c> / <c>field.get:</c> …）跨过一次写可能读到另一个值，而 <see cref="Kill"/>
    /// 只认得局部、字段与调用，认不出经指针的写：这样的表达式不复用。调用、写、arm64 的访存与系统寄存器读同理。
    /// 其余 intrinsic 只在寄存器里算（<c>ptr.add</c>、<c>cselect</c>、回写后的基址、寄存器 lane、arm64 的算术），算纯。
    /// </summary>
    private static bool ReadsThroughIntrinsic(SemanticExpression expression) =>
        SemanticExpressionWalk.All(expression).Any(item =>
            item is SemanticExpression.RuntimeIntrinsic intrinsic && !IsPureIntrinsic(intrinsic.Name));

    private static bool IsPureIntrinsic(string name) =>
        name is "load.compound_part" or RegisterLanes.Load
            or "arm64.store_writeback" or "arm64.load_writeback" or "arm64.address_writeback"
        || !(name.StartsWith("load.", StringComparison.Ordinal)
            || name.StartsWith("field.", StringComparison.Ordinal)
            || name.StartsWith("call.", StringComparison.Ordinal)
            || name.StartsWith("store.", StringComparison.Ordinal)
            || name.StartsWith("runtime.", StringComparison.Ordinal)
            || name.StartsWith("arm64.ld", StringComparison.Ordinal)
            || name.StartsWith("arm64.st", StringComparison.Ordinal)
            || name == "arm64.mrs");

    private static bool IsValueConstruction(SemanticExpression.NewObject created) =>
        created.Type is TypeConstraint.ManagedValue;

    /// <summary>
    /// 能当纯表达式复用的调用：契约上没有副作用、结果只取决于实参的框架数学函数与数学值类型的运算（<see cref="KnownPureCalls"/>，按声明类型全名认），
    /// 以及 getter——getter 不一定纯，但复用键要求它出自同一条机器指令（<see cref="ReuseKey"/>），那只是降层 / 传播把一次调用抄到了几处。
    /// 以前按名字（Sqrt / Min / op_Addition …）认，游戏代码里同名的方法有副作用时会被跨指令并掉一次调用。
    /// </summary>
    private static bool IsPureCall(SemanticExpression.Call call) =>
        KnownPureCalls.IsPure(call) || KnownPureCalls.IsPureValueGetter(call) || IsGetter(call);

    private static bool IsManagedValue(TypeConstraint type) =>
        type is TypeConstraint.ManagedValue;

    private static bool IsLinearOperator(string op, out string normalized)
    {
        normalized = NormalizeOperator(op);
        return normalized is "+" or "-";
    }

    private static string? OperatorName(SemanticExpression.Call call)
    {
        var name = call.Method?.Name ?? call.DisplayName;
        return name switch
        {
            "op_Addition" => "+",
            "op_Subtraction" => "-",
            _ => null
        };
    }

    private static string NormalizeOperator(string op) =>
        op switch
        {
            "add" or "fadd" or "+f" => "+",
            "sub" or "fsub" or "-f" => "-",
            "mul" or "fmul" or "*f" => "*",
            "div" or "fdiv" or "/f" => "/",
            _ => op
        };

    private static bool MentionsLocal(SemanticExpression expression, int id) =>
        SemanticExpressionWalk.All(expression).OfType<SemanticExpression.Local>().Any(local => local.Id == id);

    /// <summary>
    /// 复用用的键：<see cref="Fingerprint"/> 再带上其中每个读内存的节点（字段、数组元素、getter）出自哪几条机器指令。
    /// 同一条指令的值被降层 / 传播抄到多处，才是同一个值；出自不同指令的两次读，机器码里就读了两次（clang 只会合并，
    /// 不会凭空多读），源码也读了两次——并成一个局部既不忠实，隔着调用 / 写（另一个对象的 setter、数组元素写）也不可靠。
    /// 读内存的节点、调用没有指令证据时无从判断，不复用。纯寄存器算术不受影响。
    /// </summary>
    private static string? ReuseKey(SemanticExpression expression)
    {
        var sites = new List<string>();
        foreach (var item in SemanticExpressionWalk.All(expression))
        {
            // 未知值（未绑定 live-in / 被调用破坏的寄存器）、闭包、await、数组分配、stackalloc、裸指针解引用不可跨出现点并成同一个局部。
            if (item is SemanticExpression.Unknown
                or SemanticExpression.Lambda
                or SemanticExpression.Await
                or SemanticExpression.NewArray
                or SemanticExpression.StackAlloc
                or SemanticExpression.Dereference)
            {
                return null;
            }

            // 调用（纯的也一样）：出自不同 bl 的两次调用源码里就是两次（g2 GameCamera.HandleIntroSequence 两处内联的
            // `rotation.eulerAngles` 各有一次 Internal_ToEulerRad），并成一个局部既不忠实，也让后面认内联 getter 的趟看不到整棵式子。
            if (item is SemanticExpression.Field or SemanticExpression.ArrayElement or SemanticExpression.Call)
            {
                // 没有调用点的纯函数调用是从内联的算式认出来的（`fcmp; fcsel` 认成 Mathf.Min）：没有 bl，源码里就是一次计算，
                // 几份只是传播把它抄到了几处（g2 ModifyMesh 的 minX / maxX 循环，曾把四个 Min / Max 各算两遍、循环后改用抄出来的局部）。
                if ((SiteOf(item) ?? (item is SemanticExpression.Call synthesized && KnownPureCalls.IsPure(synthesized) ? "inline" : null)) is not { } site)
                {
                    return null;
                }

                sites.Add(site);
            }
        }

        var fingerprint = Fingerprint(expression);
        return sites.Count == 0 ? fingerprint : fingerprint + "@" + string.Join(";", sites);
    }

    private static bool IsGetter(SemanticExpression.Call call) =>
        (call.Method?.Name ?? call.DisplayName).StartsWith("get_", StringComparison.Ordinal);

    private static string? SiteOf(SemanticExpression expression)
    {
        var sites = expression.Evidence.Items
            .Where(item => item.SourceKind == EvidenceSourceKind.Instruction && item.AddressStart is not null)
            .Select(item => item.AddressStart!.Value)
            .Distinct()
            .Order()
            .ToArray();
        return sites.Length == 0 ? null : string.Join(",", sites);
    }

    private static string Fingerprint(SemanticExpression expression)
    {
        var builder = new StringBuilder();
        Append(builder, expression);
        return builder.ToString();
    }

    private static void Append(StringBuilder builder, SemanticExpression? expression)
    {
        if (expression is null)
        {
            builder.Append('n');
            return;
        }

        switch (expression)
        {
            case SemanticExpression.Local local:
                builder.Append("L:").Append(local.Id);
                break;
            case SemanticExpression.Parameter parameter:
                builder.Append("P:").Append(parameter.Index);
                break;
            case SemanticExpression.Constant constant:
                builder.Append("C:").Append(Format(constant.Value));
                break;
            case SemanticExpression.Field field:
                builder.Append("F:")
                    .Append(field.IsStatic ? 's' : 'i')
                    .Append(':')
                    .Append(field.Key.DeclaringType.Name)
                    .Append('.')
                    .Append(field.Key.Name)
                    .Append(':');
                Append(builder, field.Receiver);
                break;
            case SemanticExpression.Binary binary:
                builder.Append("B:").Append(NormalizeOperator(binary.Operator)).Append(':');
                Append(builder, binary.Left);
                builder.Append(':');
                Append(builder, binary.Right);
                break;
            case SemanticExpression.Unary unary:
                builder.Append("U:").Append(NormalizeOperator(unary.Operator)).Append(':');
                // 转换/截断/扩展/位转型/类型测试的结果类型是表达式语义的一部分（(byte)x != (short)x，(int)x != (uint)x，(float)x != (double)x）。
                if (unary.Operator is "as" or "cast" or "is" or "truncate" or "zero_extend" or "sign_extend"
                    or "int_convert" or "uint_convert" or "float_convert" or "bit_cast" or "reinterpret" or "unbox")
                {
                    AppendConstraint(builder, unary.Type);
                    builder.Append(':');
                }

                Append(builder, unary.Operand);
                break;
            case SemanticExpression.Call call:
                builder.Append("K:");
                if (call.Method is { } method)
                {
                    AppendType(builder, method.DeclaringType);
                    builder.Append("::");
                    foreach (var generic in method.Arguments)
                    {
                        builder.Append('<');
                        AppendType(builder, generic);
                        builder.Append('>');
                    }
                }

                builder.Append(call.DisplayName).Append(':');
                if (call.Type is TypeConstraint.ManagedReference { Type: { } result })
                {
                    AppendType(builder, result);
                    builder.Append(':');
                }

                Append(builder, call.Receiver);
                foreach (var argument in call.Arguments)
                {
                    builder.Append(':');
                    Append(builder, argument);
                }

                break;
            case SemanticExpression.NewObject created:
                builder.Append("N:");
                AppendType(builder, created.ObjectType);
                if (!created.Members.IsDefaultOrEmpty)
                {
                    builder.Append('{');
                    foreach (var member in created.Members)
                    {
                        builder.Append(member.Name).Append(',');
                    }

                    builder.Append('}');
                }

                if (!created.CollectionItems.IsDefaultOrEmpty)
                {
                    builder.Append('[');
                    foreach (var item in created.CollectionItems)
                    {
                        builder.Append(item.Method?.Name ?? "").Append('/').Append(item.Arity).Append(',');
                    }

                    builder.Append(']');
                }

                foreach (var argument in created.Arguments)
                {
                    builder.Append(':');
                    Append(builder, argument);
                }

                break;
            case SemanticExpression.NewArray array:
                builder.Append("NA:");
                AppendType(builder, array.ElementType);
                foreach (var operand in array.Operands)
                {
                    builder.Append(':');
                    Append(builder, operand);
                }

                break;
            case SemanticExpression.Await awaited:
                builder.Append("AW:");
                Append(builder, awaited.Expression);
                break;
            case SemanticExpression.ArrayElement element:
                builder.Append("A:");
                Append(builder, element.Array);
                builder.Append(':');
                Append(builder, element.Index);
                if (element.Second is { } trailing)
                {
                    builder.Append(',');
                    Append(builder, trailing);
                }

                if (!element.ExtraIndices.IsDefaultOrEmpty)
                {
                    foreach (var extra in element.ExtraIndices)
                    {
                        builder.Append(',');
                        Append(builder, extra);
                    }
                }

                break;
            case SemanticExpression.Dereference deref:
                builder.Append("D:");
                AppendConstraint(builder, deref.Type);
                builder.Append(':');
                Append(builder, deref.Pointer);
                break;
            case SemanticExpression.AddressOf addr:
                builder.Append("AO:");
                Append(builder, addr.Target);
                break;
            case SemanticExpression.StackAlloc stackAlloc:
                builder.Append("SA:");
                AppendConstraint(builder, stackAlloc.ElementType);
                builder.Append(':');
                Append(builder, stackAlloc.Count);
                break;
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                // 名字与实参都是这次计算的一部分：只写类型名时，
                // ptr.add(off, keys).get_inTangent() 与 ptr.add(off, lastKeys).get_inTangent() 会并成同一个局部。
                builder.Append("I:").Append(intrinsic.Name).Append(':').Append(intrinsic.AccessWidth);
                foreach (var argument in intrinsic.Arguments)
                {
                    builder.Append(':');
                    Append(builder, argument);
                }

                break;
            case SemanticExpression.Unknown unknown:
                builder.Append("?:")
                    .Append(unknown.Address?.ToString("X", CultureInfo.InvariantCulture) ?? "n")
                    .Append(':')
                    .Append(unknown.Reason);
                break;
            default:
                builder.Append('?').Append(expression.GetType().Name);
                break;
        }
    }

    private static void AppendConstraint(StringBuilder builder, TypeConstraint type)
    {
        switch (type)
        {
            case TypeConstraint.ManagedReference { Type: { } key }:
                builder.Append("ref:");
                AppendType(builder, key);
                break;
            case TypeConstraint.ManagedValue { Type: { } key }:
                builder.Append("val:");
                AppendType(builder, key);
                break;
            case TypeConstraint.Integer integer:
                builder.Append('i').Append(integer.Width)
                    .Append(':').Append(integer.Signedness)
                    .Append(integer.IsCharacter ? ":c" : "");
                break;
            case TypeConstraint.Enum enumeration:
                builder.Append("enum:");
                AppendType(builder, enumeration.Type);
                break;
            case TypeConstraint.Float real:
                builder.Append('f').Append(real.Width);
                break;
            default:
                builder.Append(type.GetType().Name);
                break;
        }
    }

    private static void AppendType(StringBuilder builder, TypeKey type)
    {
        builder.Append(type.FullName);
        if (type.Arguments.Length == 0)
        {
            return;
        }

        builder.Append('<');
        for (var i = 0; i < type.Arguments.Length; i++)
        {
            if (i != 0)
            {
                builder.Append(',');
            }

            AppendType(builder, type.Arguments[i]);
        }

        builder.Append('>');
    }

    private static string Format(object? value) =>
        value switch
        {
            null => "null",
            float real => real.ToString("R", CultureInfo.InvariantCulture),
            double real => real.ToString("R", CultureInfo.InvariantCulture),
            IFormattable formattable => formattable.ToString(null, CultureInfo.InvariantCulture),
            _ => value.ToString() ?? ""
        };

    private static int NextLocalId(SemanticMethod method)
    {
        var max = -1;
        foreach (var expression in method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All))
        {
            if (expression is SemanticExpression.Local local)
            {
                max = Math.Max(max, local.Id);
            }
        }

        return max + 1;
    }

    private static bool CanHoistTo(
        SemanticExpression left,
        SemanticExpression right,
        int insertBlock,
        int insertIndex,
        IReadOnlyList<(int Block, int Index)> sites,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, HashSet<int>> dominators)
    {
        var evaluatedAtInsertBlock = sites.Any(site => site.Block == insertBlock && site.Index == insertIndex);
        if (!evaluatedAtInsertBlock && (MayTrapOnHoist(left) || MayTrapOnHoist(right)))
        {
            return false;
        }

        // 所有被操作数读取的局部必须在提出点之前已由支配定义就绪。
        var neededLocals = SemanticExpressionWalk.All(left)
            .Concat(SemanticExpressionWalk.All(right))
            .OfType<SemanticExpression.Local>()
            .Select(l => l.Id)
            .Distinct()
            .ToArray();
        if (neededLocals.Length == 0)
        {
            return true;
        }

        var insertDoms = dominators.TryGetValue(insertBlock, out var domSet) ? domSet : null;
        if (insertDoms is null)
        {
            return false;
        }

        var definedInMethod = new HashSet<int>();
        foreach (var b in blocks.Values)
        {
            foreach (var s in b.Statements)
            {
                if (s is SemanticStatement.Assign { Target: SemanticExpression.Local assigned })
                {
                    definedInMethod.Add(assigned.Id);
                }
            }
        }

        foreach (var localId in neededLocals)
        {
            // 方法内没有赋值语句的局部（如外层段带入的活入局部）在入口即已就绪。
            if (!definedInMethod.Contains(localId))
            {
                continue;
            }

            var definedBefore = false;
            foreach (var domBlockId in insertDoms)
            {
                if (!blocks.TryGetValue(domBlockId, out var domBlock))
                {
                    continue;
                }

                var limit = domBlockId == insertBlock ? insertIndex : domBlock.Statements.Length;
                for (var i = 0; i < limit; i++)
                {
                    if (domBlock.Statements[i] is SemanticStatement.Assign { Target: SemanticExpression.Local assigned }
                        && assigned.Id == localId)
                    {
                        definedBefore = true;
                        break;
                    }
                }

                if (definedBefore)
                {
                    break;
                }
            }

            if (!definedBefore)
            {
                return false;
            }
        }

        return true;
    }

    private static bool MayTrapOnHoist(SemanticExpression expression)
    {
        foreach (var node in SemanticExpressionWalk.All(expression))
        {
            switch (node)
            {
                case SemanticExpression.ArrayElement:
                case SemanticExpression.Dereference:
                case SemanticExpression.Call:
                case SemanticExpression.NewObject:
                case SemanticExpression.NewArray:
                    return true;
                case SemanticExpression.Field { IsStatic: false, Receiver: { } recv }
                    when recv is not SemanticExpression.Parameter { Index: -1 }
                        && recv.Type is not TypeConstraint.ManagedValue:
                    return true;
            }
        }

        return false;
    }

    private static Dictionary<int, HashSet<int>> Dominators(
        SemanticMethod method,
        IReadOnlyDictionary<int, ImmutableArray<(int Id, bool IsException)>> predecessors,
        List<int> order)
    {
        var all = order.ToHashSet();
        var dominators = order.ToDictionary(id => id, _ => new HashSet<int>(all));
        if (dominators.ContainsKey(method.EntryBlockId))
        {
            dominators[method.EntryBlockId] = [method.EntryBlockId];
        }

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var id in order)
            {
                if (id == method.EntryBlockId
                    || !predecessors.TryGetValue(id, out var incoming)
                    || incoming.Length == 0)
                {
                    continue;
                }

                HashSet<int>? merged = null;
                foreach (var (predecessor, _) in incoming)
                {
                    if (!dominators.TryGetValue(predecessor, out var owned))
                    {
                        continue;
                    }

                    if (merged is null)
                    {
                        merged = [.. owned];
                        continue;
                    }

                    merged.IntersectWith(owned);
                }

                merged ??= [];
                merged.Add(id);
                if (!merged.SetEquals(dominators[id]))
                {
                    dominators[id] = merged;
                    changed = true;
                }
            }
        }

        return dominators;
    }

    private static int NearestCommonDominator(
        IReadOnlyList<int> blocks,
        IReadOnlyDictionary<int, HashSet<int>> dominators)
    {
        HashSet<int>? common = null;
        foreach (var block in blocks)
        {
            if (!dominators.TryGetValue(block, out var owned))
            {
                continue;
            }

            if (common is null)
            {
                common = [.. owned];
                continue;
            }

            common.IntersectWith(owned);
        }

        if (common is null || common.Count == 0)
        {
            return blocks[0];
        }

        return common.MaxBy(id => dominators[id].Count);
    }

    private static Dictionary<int, ImmutableArray<(int Id, bool IsException)>> Predecessors(SemanticMethod method)
    {
        var predecessors = method.Blocks.ToDictionary(
            block => block.Id,
            _ => ImmutableArray.CreateBuilder<(int Id, bool IsException)>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add((block.Id, false));
                }
            }

            foreach (var handler in block.ExceptionSuccessors)
            {
                if (predecessors.TryGetValue(handler, out var list))
                {
                    list.Add((block.Id, true));
                }
            }
        }

        return predecessors.ToDictionary(
            entry => entry.Key,
            entry => entry.Value.ToImmutable());
    }

    private static List<int> ReversePostOrder(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var seen = new HashSet<int>();
        var post = new List<int>();
        void Walk(int id)
        {
            if (!seen.Add(id) || !blocks.TryGetValue(id, out var block))
            {
                return;
            }

            foreach (var successor in SemanticReachability.Successors(block))
            {
                Walk(successor);
            }

            post.Add(id);
        }

        Walk(method.EntryBlockId);
        post.Reverse();
        foreach (var block in method.Blocks)
        {
            if (seen.Add(block.Id))
            {
                post.Add(block.Id);
            }
        }

        return post;
    }
}
