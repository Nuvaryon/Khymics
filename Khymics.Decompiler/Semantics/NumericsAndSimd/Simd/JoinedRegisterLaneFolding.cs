using System.Collections.Immutable;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record JoinedRegisterLaneFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 汇合点上两格寄存器的值类型：<c>insert.register_lane(insert.register_lane(Default(T), 0, a), 1, b)</c> 的 a、b 是各条来路上分别赋值的
/// 寄存器局部（两寄存器返回的公共尾声、汇合之后再交出的实参）。每条来路上 a、b 都是同一颗 T 值 V 的第 0、1 格（<c>ldp</c> 读出的两路、
/// 两寄存器调用结果与它偏移 8 的字段……，按 <see cref="RegisterValueConstructionFolding.WholeOfLanePair"/> 认）时，从那条来路来的就是 V：
/// 在每个赋值块里补一句 <c>w = V</c>，用处换成 w。g2 Extensions.ToBigInteger 的两个 return 汇到一处，一条来路是循环里的累加结果，
/// 另一条是栈上那颗 BigInteger 的 <c>ldp</c>；按「lane 链里唯一的 T 局部」收成 x0 只剩了第 0 格（<c>return bigInteger._sign</c>）。
/// a、b 得在同一组块里各赋值一次、两句之间不改 V，有一条来路对不上就整颗不动。
///
/// 一条来路上的两格也可以不是哪颗现成的值，而是就地按字段拼出来的一颗（<c>mov x0, obj; mov x1, 0</c>：<c>new T(obj, 0)</c>）：
/// 那条来路上补的是 <c>w = default; w.a = …; w.b = …</c>（和两寄存器 return 同一套拆法）。x0 那颗局部在别的来路上装着调用交回的整颗 T、
/// 类型跟着定成 T，在这条来路上却只是第 0 格里的那个对象——不按来路拼的话后面只能把它当整颗 T 读字段
/// （bd UniTask.FromException：<c>cond ? FromCanceled(…) : (UniTask)((object)new ExceptionResultSource(ex))</c>，第二格丢了）。
/// 两格的赋值也可以隔着直线段（调用在一块、<c>x1 = load.register_lane(x0, 1)</c> 在隔了空检查的下一块），这种只认「两格是同一颗值」。
/// </summary>
public static class JoinedRegisterLaneFolding
{
    public static JoinedRegisterLaneFoldingResult Apply(SemanticMethod method, IInstanceFieldLookup? lookup, IAbiLayoutClassifier? abi = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (lookup is null)
        {
            return new JoinedRegisterLaneFoldingResult(method, 0);
        }

        var pointerSize = method.Abi.PointerSize == 4
            ? 4
            : SemanticLayoutHelper.ResolvePointerSize(method, lookup, abi);
        var context = method.Method.DeclaringType;
        var assigned = new Dictionary<int, List<(int Block, int Index, SemanticExpression Value)>>();
        var uses = new Dictionary<(int Low, int High), List<(int Block, int Index)>>();
        foreach (var block in method.Blocks)
        {
            for (var index = 0; index < block.Statements.Length; index++)
            {
                if (block.Statements[index] is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!assigned.TryGetValue(target.Id, out var sites))
                    {
                        sites = [];
                        assigned[target.Id] = sites;
                    }

                    sites.Add((block.Id, index, value));
                }

                foreach (var expression in SemanticExpressionWalk.All(block.Statements[index]))
                {
                    if (Pair(expression) is var (low, high, _, _))
                    {
                        if (!uses.TryGetValue((low.Id, high.Id), out var read))
                        {
                            read = [];
                            uses[(low.Id, high.Id)] = read;
                        }

                        read.Add((block.Id, index));
                    }
                }
            }
        }

        var byRef = SemanticDefinitions.ByRefArguments(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        Dictionary<int, ImmutableArray<int>>? predecessors = null;
        IReadOnlyDictionary<int, SemanticExpression>? definitions = null;
        var joined = new Dictionary<(int Low, int High), SemanticExpression.Local?>();
        var additions = new Dictionary<int, List<(int After, SemanticStatement Statement)>>();
        var nextLocal = method.Blocks
            .SelectMany(block => block.Statements)
            .SelectMany(SemanticExpressionWalk.All)
            .OfType<SemanticExpression.Local>()
            .Select(local => local.Id)
            .DefaultIfEmpty(-1)
            .Max() + 1;
        var folded = 0;
        var rewritten = new Dictionary<int, ImmutableArray<SemanticStatement>.Builder>();
        foreach (var block in method.Blocks)
        {
            ImmutableArray<SemanticStatement>.Builder? statements = null;
            for (var index = 0; index < block.Statements.Length; index++)
            {
                var next = SemanticExpressionRewrite.Statement(block.Statements[index], expression =>
                    Join(expression) is { } whole ? Counted(whole, ref folded) : expression);
                if (!ReferenceEquals(next, block.Statements[index]))
                {
                    statements ??= block.Statements.ToBuilder();
                    statements[index] = next;
                }
            }

            if (statements is not null)
            {
                rewritten[block.Id] = statements;
            }
        }

        if (folded == 0)
        {
            return new JoinedRegisterLaneFoldingResult(method, 0);
        }

        var result = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            var statements = rewritten.TryGetValue(block.Id, out var changed) ? changed.ToImmutable() : block.Statements;
            if (!additions.TryGetValue(block.Id, out var added))
            {
                if (changed is not null)
                {
                    result[block.Id] = new SemanticBlock(block.Id, statements, block.ExceptionSuccessors);
                }

                continue;
            }

            var merged = ImmutableArray.CreateBuilder<SemanticStatement>(statements.Length + added.Count);
            for (var index = 0; index < statements.Length; index++)
            {
                merged.Add(statements[index]);
                merged.AddRange(added.Where(addition => addition.After == index).Select(addition => addition.Statement));
            }

            result[block.Id] = new SemanticBlock(block.Id, merged.ToImmutable(), block.ExceptionSuccessors);
        }

        return new JoinedRegisterLaneFoldingResult(SemanticReachability.KeepReachable(method, result), folded);

        SemanticExpression? Join(SemanticExpression expression)
        {
            if (Pair(expression) is not var (low, high, type, valueType))
            {
                return null;
            }

            if (!joined.TryGetValue((low.Id, high.Id), out var whole))
            {
                whole = Plan(low, high, type, valueType);
                joined[(low.Id, high.Id)] = whole;
            }

            return whole;
        }

        // `insert(insert(Default(T), 0, a), 1, b)`：a、b 是局部，T 是占两格的值类型。T 记在链上；链本身没定型时（交给构造的实参）看种子 Default(T)。
        (SemanticExpression.Local Low, SemanticExpression.Local High, TypeKey Type, TypeConstraint.ManagedValue ValueType)? Pair(SemanticExpression expression) =>
            expression is SemanticExpression.RuntimeIntrinsic
            {
                Name: RegisterLanes.Insert,
                Arguments:
                [
                    SemanticExpression.RuntimeIntrinsic
                    {
                        Name: RegisterLanes.Insert,
                        Arguments: [SemanticExpression.RuntimeIntrinsic { Name: "Default", Arguments.Length: 0 } seed, var lowLane, SemanticExpression.Local low]
                    },
                    var highLane,
                    SemanticExpression.Local high
                ]
            } chain
            && (chain.Type as TypeConstraint.ManagedValue ?? seed.Type as TypeConstraint.ManagedValue) is { Type: var type } valueType
            && SemanticConstants.TryInt64(lowLane, out var first) && first == 0
            && SemanticConstants.TryInt64(highLane, out var second) && second == 1
            && lookup.IsValueType(type, context) == true
            && lookup.UnboxedInstanceSize(type, context) is int pairSize
            && pairSize > pointerSize
            && pairSize <= 2 * pointerSize
                ? (low, high, type, valueType)
                : null;

        SemanticExpression.Local? Plan(SemanticExpression.Local low, SemanticExpression.Local high, TypeKey type, TypeConstraint.ManagedValue valueType)
        {
            if (byRef.Contains(low.Id) || byRef.Contains(high.Id)
                || !assigned.TryGetValue(low.Id, out var lows) || lows.Count < 2
                || !assigned.TryGetValue(high.Id, out var highs) || highs.Count != lows.Count)
            {
                return null;
            }

            var whole = new SemanticExpression.Local(nextLocal, null, valueType, valueType.Evidence);
            var sources = new List<(int Block, int After, ImmutableArray<SemanticStatement> Statements)>();
            var paired = new HashSet<int>();
            foreach (var site in lows)
            {
                // 这条来路上另一格在哪里赋的：同一块里，或者顺着直线段（无条件跳、下一块只有这一个前驱）往下 / 往上的那一块——
                // 调用交回两格时 x0 在调用那一块、x1（`load.register_lane(x0, 1)`）常落在隔了空检查的下一块。
                var partners = highs.Where(other => other.Block == site.Block || StraightTo(site.Block, other.Block) || StraightTo(other.Block, site.Block)).ToList();
                if (partners is not [var partner] || !paired.Add(partner.Block))
                {
                    return null;
                }

                ImmutableArray<SemanticStatement>? built;
                int block;
                int after;
                if (partner.Block == site.Block)
                {
                    (block, after) = (site.Block, Math.Max(site.Index, partner.Index));
                    var from = Math.Min(site.Index, partner.Index);
                    built = RegisterValueConstructionFolding.WholeOfLanePair(site.Value, partner.Value, type, lookup, context, pointerSize) is { } value
                        ? QuietBetween(blocks[block], from, after, value) ? [new SemanticStatement.Assign(whole, value, value.Evidence)] : null
                        // 这条来路上两格不是哪颗现成的值：就是在这里按字段拼出来的一颗（`mov x0, obj; mov x1, 0`）。
                        : abi is not null
                          && !SemanticLoweringSession.IsSpanLike(type)
                          && QuietBetween(blocks[block], from, after, site.Index < partner.Index ? site.Value : partner.Value)
                            ? JointSolver.UnifiedMemoryFacts.ConstructFromLanes(site.Value, partner.Value, whole, valueType, context, definitions ??= SemanticDefinitions.Collect(method), lookup, abi, valueType.Evidence, pointerSize)
                            : null;
                }
                else
                {
                    // 隔着块：先赋的那一格到后一格那里还是它那颗局部——直线段中间再给这两格赋值的话，那次赋值也会来认同一个搭档，
                    // 上面「每个搭档只配一次」就拦下了。只认「两格是同一颗值」，先赋的值不能抄过去重算（可能是调用）。
                    var lowFirst = StraightTo(site.Block, partner.Block);
                    (block, after) = lowFirst ? (partner.Block, partner.Index) : (site.Block, site.Index);
                    built = RegisterValueConstructionFolding.WholeOfLanePair(lowFirst ? low : site.Value, lowFirst ? partner.Value : high, type, lookup, context, pointerSize) is { } value
                        ? [new SemanticStatement.Assign(whole, value, value.Evidence)]
                        : null;
                }

                if (built is not { } statements
                    || UsedBetween(low.Id, high.Id, site, partner))
                {
                    return null;
                }

                sources.Add((block, after, statements));
            }

            nextLocal++;
            foreach (var (block, after, statements) in sources)
            {
                if (!additions.TryGetValue(block, out var added))
                {
                    added = [];
                    additions[block] = added;
                }

                added.AddRange(statements.Select(statement => (after, statement)));
            }

            return whole;
        }

        // from 顺着直线段走得到 to：每一步都是无条件跳、落点只有这一个前驱（路上不会从别处并进来，也不会岔出去）。
        bool StraightTo(int from, int to)
        {
            predecessors ??= HfaReturnUseFolding.Predecessors(method);
            var current = from;
            for (var steps = 0; steps < 8; steps++)
            {
                if (blocks[current].Statements is not [.., SemanticStatement.Branch { TargetBlock: var next }]
                    || !blocks.ContainsKey(next)
                    || predecessors.GetValueOrDefault(next) is not [_]
                    || next == from)
                {
                    return false;
                }

                if (next == to)
                {
                    return true;
                }

                current = next;
            }

            return false;
        }

        // 两格赋值之间（同一块里两句之间，或者隔着块时先赋的那句之后、后赋的那句之前）有读这对格的地方：那里读到的是新旧各一半，
        // 换成读 w 就错了。
        bool UsedBetween(int lowId, int highId, (int Block, int Index, SemanticExpression Value) left, (int Block, int Index, SemanticExpression Value) right)
        {
            if (!uses.TryGetValue((lowId, highId), out var sites))
            {
                return false;
            }

            if (left.Block == right.Block)
            {
                var (from, to) = (Math.Min(left.Index, right.Index), Math.Max(left.Index, right.Index));
                return sites.Any(use => use.Block == left.Block && use.Index > from && use.Index <= to);
            }

            var (first, second) = StraightTo(left.Block, right.Block) ? (left, right) : (right, left);
            if (sites.Any(use => use.Block == first.Block && use.Index > first.Index || use.Block == second.Block && use.Index <= second.Index))
            {
                return true;
            }

            for (var current = ((SemanticStatement.Branch)blocks[first.Block].Statements[^1]).TargetBlock;
                 current != second.Block;
                 current = ((SemanticStatement.Branch)blocks[current].Statements[^1]).TargetBlock)
            {
                if (sites.Any(use => use.Block == current))
                {
                    return true;
                }
            }

            return false;
        }
    }

    /// <summary>两次赋值之间只有给别的局部的纯赋值（不调用、不写内存、不改 V 的根局部）：两格读的是同一颗 V。</summary>
    private static bool QuietBetween(SemanticBlock block, int from, int to, SemanticExpression value)
    {
        var roots = SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Select(local => local.Id).ToHashSet();
        for (var index = from + 1; index < to; index++)
        {
            if (block.Statements[index] is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var assigned }
                || roots.Contains(target.Id)
                || SemanticExpressionWalk.All(assigned).Any(item => item is SemanticExpression.Call
                    or SemanticExpression.NewObject
                    or SemanticExpression.NewArray
                    or SemanticExpression.Await))
            {
                return false;
            }
        }

        return true;
    }

    private static SemanticExpression Counted(SemanticExpression whole, ref int folded)
    {
        folded++;
        return whole;
    }
}
