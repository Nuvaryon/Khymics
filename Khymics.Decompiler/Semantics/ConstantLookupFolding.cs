using System.Buffers.Binary;
using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record ConstantLookupFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 C# 编译器生成的「小整数/枚举下标 + 只读常量表」收成 <c>const.lookup</c>。
///
/// 稠密 <c>switch</c> 返回常数时，ARM64 上常见
/// <c>if (e &gt; N) return default; return table[e];</c>，表在 rodata，
/// 取值是 <c>ldr wt, [page, index, sxtw #2]</c>。控制流跳转表（<c>br</c>）
/// 另有解法；这里读 <c>int</c> 值表，也读**usage 槽指针表**：switch 各臂返回字串 / typeof 时，
/// clang 把各臂的 metadata usage 槽地址排成 8 字节一格的表（<c>ldr x8, [table, index, lsl #3]</c>），
/// 随后 <c>ldr x, [x8]</c> 读槽。每格按本镜像的 usage 表解成字面量，整张表就是
/// <c>e switch { 0 =&gt; "en", 1 =&gt; "fr", … }</c>。对不上就原样保留。
///
/// 表的长度来自下标的越界检查。两条路各自查一张表、再汇合到同一条 <c>ldr</c>（if/else 各有一个
/// 小 switch）时，表基址是两个常量的 φ，检查也各在一条路上：先把那条共享的 <c>ldr</c> 下沉到
/// 各前驱（那里基址是常量），再按"哪一条越界检查支配这条读"挑长度。
/// </summary>
public static class ConstantLookupFolding
{
    private const int MinLength = 2;
    private const int MaxLength = 64;
    private const int MaxMagnitude = 10_000_000;

    public static ConstantLookupFoldingResult Apply(
        SemanticMethod method,
        IConstantMemoryReader? memory,
        IUsageAddressLookup? usages = null,
        JumpTableRegistry? jumpTables = null)
    {
        ArgumentNullException.ThrowIfNull(method);
        if (memory is null)
        {
            return new ConstantLookupFoldingResult(method, 0);
        }

        var sunk = SinkSharedTableLoads(method);
        var working = sunk.Method;
        var definitions = SemanticDefinitions.Collect(working);
        var bounds = CollectBounds(working, definitions);
        // 没有越界检查时只有「下标是真假值」的两格表可折（TryBooleanIndexedFloat），以及越界检查是一次选择、读经选出来的地址的（TrySelectGuardedLoad）。
        if (bounds.Count == 0
            && !working.Blocks.SelectMany(block => block.Statements).SelectMany(SemanticExpressionWalk.All).Any(expression =>
                TryTableAccess(expression, definitions, out _, out var index, out _) && IsBooleanValued(index, definitions)
                || expression is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var address] }
                    && SemanticDefinitions.Deref(address, definitions) is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, _, _] }
                    && TryBound(condition, definitions, out _, out _, out _)
                || expression is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var selCond, _, _] }
                    && TryBound(selCond, definitions, out _, out _, out _)))
        {
            return sunk.Folded == 0
                ? new ConstantLookupFoldingResult(method, 0)
                : new ConstantLookupFoldingResult(working, sunk.Folded);
        }

        // 越界检查与查表常在 switch 的 case 体里（`case Many: … if ((uint)i < 3U) return table[i];`）：
        // case 块只经跳转表可达，支配关系要把那几条边算进去。
        // 块内到达定义叠加在单赋值表之上：sibling 块复用同一寄存器存不同表基址（如 B32 `x9 = table1`、B33 `x9 = table2`）时，
        // 全局单赋值表不包含该寄存器，但块内紧前赋值已是精确常量。
        var blockDefs = new Dictionary<int, SemanticExpression>();
        var overlay = new OverlayDefinitions(definitions, blockDefs);
        var context = new Context(memory, usages, overlay, bounds, SemanticDominators.Compute(working, jumpTables)) { ReturnType = method.ReturnType };
        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = sunk.Folded;
        foreach (var block in working.Blocks)
        {
            blockDefs.Clear();
            context.CurrentBlock = block.Id;
            var statements = block.Statements.ToBuilder();
            var changed = false;
            for (var index = 0; index < statements.Count; index++)
            {
                var next = Rewrite(statements[index], context, ref folded);
                if (!ReferenceEquals(next, statements[index]))
                {
                    statements[index] = next;
                    changed = true;
                }

                UpdateBlockDefs(blockDefs, statements[index]);
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        if (rewritten.Count == 0)
        {
            return sunk.Folded == 0
                ? new ConstantLookupFoldingResult(method, 0)
                : new ConstantLookupFoldingResult(working, sunk.Folded);
        }

        return new ConstantLookupFoldingResult(
            ReadsThroughMethodLookup(SemanticReachability.KeepReachable(working, rewritten)),
            folded);
    }

    private static void UpdateBlockDefs(Dictionary<int, SemanticExpression> blockDefs, SemanticStatement statement)
    {
        if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
        {
            return;
        }

        // 先失效依赖 target 的旧块内映射，避免寄存器原地覆写后把旧值串到新定义里。
        if (blockDefs.Count > 0)
        {
            List<int>? stale = null;
            foreach (var (key, rhs) in blockDefs)
            {
                if (key == target.Id
                    || SemanticExpressionWalk.All(rhs).OfType<SemanticExpression.Local>().Any(loc => loc.Id == target.Id))
                {
                    stale ??= [];
                    stale.Add(key);
                }
            }

            if (stale is not null)
            {
                foreach (var key in stale)
                {
                    blockDefs.Remove(key);
                }
            }
        }

        if (!SemanticExpressionWalk.All(value).OfType<SemanticExpression.Local>().Any(loc => loc.Id == target.Id))
        {
            blockDefs[target.Id] = value;
        }
    }

    private sealed class OverlayDefinitions(
        IReadOnlyDictionary<int, SemanticExpression> fallback,
        IReadOnlyDictionary<int, SemanticExpression> overlay) : IReadOnlyDictionary<int, SemanticExpression>
    {
        public SemanticExpression this[int key] => overlay.TryGetValue(key, out var value) ? value : fallback[key];

        public IEnumerable<int> Keys => overlay.Keys.Concat(fallback.Keys).Distinct();

        public IEnumerable<SemanticExpression> Values => Keys.Select(key => this[key]);

        public int Count => Keys.Count();

        public bool ContainsKey(int key) => overlay.ContainsKey(key) || fallback.ContainsKey(key);

        public bool TryGetValue(int key, out SemanticExpression value) =>
            overlay.TryGetValue(key, out value!) || fallback.TryGetValue(key, out value!);

        public IEnumerator<KeyValuePair<int, SemanticExpression>> GetEnumerator()
        {
            foreach (var key in Keys)
            {
                yield return new KeyValuePair<int, SemanticExpression>(key, this[key]);
            }
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    /// <summary>
    /// 查表取出的是 usage 表项，再读一次才是字串 / 方法（<c>ldr x19, [表, w0, uxtw #3]; ldr x2, [x19]</c>，EasingFunction.GetEasingFunction 按枚举选委托，UIUtils.PlaySound 按枚举选音效名）。
    /// 表里已经解成了字面量：下标选哪格，读到的就是哪格的值，这颗值就是查表本身。
    /// 同样支持多分支 φ 局部（如 B25 赋 <c>"en"</c>、B32 赋 <c>const.lookup(...)</c>、B33 赋 <c>const.lookup(...)</c>，汇合后 <c>load.unknown(x)</c>）：
    /// 只要该局部的全部定义都是已解出的 usage 值（且至少一臂来自 <c>const.lookup</c>），汇合处的二次解引用就是该局部本身。
    /// </summary>
    private static SemanticMethod ReadsThroughMethodLookup(SemanticMethod method)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var resolvedUsagePhis = CollectResolvedUsagePhis(method, definitions);
        var changed = false;
        var mapped = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.RuntimeIntrinsic { Name: var name, Arguments: [var table] }
                && name.StartsWith("load.", StringComparison.Ordinal)
                && (IsUsageLookup(table is SemanticExpression.Local ? SemanticDefinitions.Deref(table, definitions) : table)
                    || table is SemanticExpression.Local phiLocal && resolvedUsagePhis.Contains(phiLocal.Id)))
            {
                changed = true;
                return table;
            }

            return expression;
        });
        return changed ? mapped : method;
    }

    private static HashSet<int> CollectResolvedUsagePhis(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var allDefs = new Dictionary<int, List<SemanticExpression>>();
        foreach (var block in method.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
                {
                    if (!allDefs.TryGetValue(target.Id, out var list))
                    {
                        list = [];
                        allDefs[target.Id] = list;
                    }

                    list.Add(value);
                }
            }
        }

        // 候选局部：至少有一处赋值，且非单赋值表里已唯一定义的局部也可参与多臂 φ 闭包。
        var resolved = new HashSet<int>();
        var hasLookup = new HashSet<int>();
        var progress = true;
        while (progress)
        {
            progress = false;
            foreach (var (id, values) in allDefs)
            {
                if (resolved.Contains(id) || values.Count == 0)
                {
                    continue;
                }

                var allValid = true;
                var anyLookup = false;
                foreach (var raw in values)
                {
                    var peeled = PeelUsageDef(raw, definitions);
                    if (IsUsageLookup(peeled))
                    {
                        anyLookup = true;
                    }
                    else if (IsResolvedUsageLeaf(peeled))
                    {
                        // 已经是解好的字符串字面量或 metadata.*，等待至少一臂为 const.lookup。
                    }
                    else if (peeled is SemanticExpression.Local other && resolved.Contains(other.Id))
                    {
                        anyLookup |= hasLookup.Contains(other.Id);
                    }
                    else
                    {
                        allValid = false;
                        break;
                    }
                }

                if (allValid && anyLookup)
                {
                    resolved.Add(id);
                    hasLookup.Add(id);
                    progress = true;
                }
            }
        }

        return resolved;

        static SemanticExpression PeelUsageDef(SemanticExpression expr, IReadOnlyDictionary<int, SemanticExpression> defs)
        {
            var current = expr;
            for (var depth = 0; depth < 8; depth++)
            {
                if (current is SemanticExpression.Unary { Operator: "copy" or "cast", Operand: var inner })
                {
                    current = inner;
                    continue;
                }

                if (current is SemanticExpression.Local local && defs.TryGetValue(local.Id, out var def))
                {
                    current = def;
                    continue;
                }

                break;
            }

            return current;
        }

        static bool IsResolvedUsageLeaf(SemanticExpression expr) =>
            expr is SemanticExpression.Constant { Value: string }
            || expr is SemanticExpression.RuntimeIntrinsic { Arguments.Length: 0, Name: var name }
                && name.StartsWith("metadata.", StringComparison.Ordinal);
    }

    private static bool IsUsageLookup(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "const.lookup", Arguments: { Length: > 1 } entries }
        && entries.Skip(1).All(entry => entry is SemanticExpression.Constant { Value: string }
            || entry is SemanticExpression.RuntimeIntrinsic { Arguments.Length: 0 } usage && usage.Name.StartsWith("metadata.", StringComparison.Ordinal));

    private static bool IsMethodLookup(SemanticExpression expression) =>
        expression is SemanticExpression.RuntimeIntrinsic { Name: "const.lookup", Arguments: { Length: > 1 } entries }
        && entries.Skip(1).All(entry => entry is SemanticExpression.RuntimeIntrinsic { Arguments.Length: 0 } method
            && method.Name.StartsWith("metadata.method:", StringComparison.Ordinal));

    /// <summary><c>new T(null, 查表选的方法)</c>：委托构造的实参是几个方法之一，源码是按下标选方法组，委托类型就是这颗 switch 的目标类型。</summary>
    private static SemanticExpression DelegateOverLookup(SemanticExpression.NewObject created, Context context) =>
        created is { Arguments: [SemanticExpression.Constant { Value: null or 0 or 0L or 0UL }, var method], Type: TypeConstraint.ManagedReference }
        && SemanticDefinitions.Deref(method, context.Definitions) is { } chosen
        && IsMethodLookup(chosen)
            ? chosen with { Type = created.Type }
            : created;

    private sealed class Context(
        IConstantMemoryReader memory,
        IUsageAddressLookup? usages,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        IReadOnlyDictionary<IndexKey, List<BoundCheck>> bounds,
        SemanticDominators dominators)
    {
        public IConstantMemoryReader Memory => memory;

        public IUsageAddressLookup? Usages => usages;

        public IReadOnlyDictionary<int, SemanticExpression> Definitions => definitions;

        public IReadOnlyDictionary<IndexKey, List<BoundCheck>> Bounds => bounds;

        public SemanticDominators Dominators => dominators;

        public int CurrentBlock { get; set; }

        /// <summary>方法的返回类型：直接被 return 的表读按它定元素是 float 还是 int。</summary>
        public TypeConstraint? ReturnType { get; init; }
    }

    /// <summary>一次越界检查：下标的长度上界，以及"没越界"那条边落到的块。</summary>
    private readonly record struct BoundCheck(int Length, int InBoundsBlock);

    // ------------------------------------------------------------------ 共享读下沉

    /// <summary>
    /// <c>x = load.unknown(base, idx &lt;&lt; k)</c> 是块首、<c>base</c> 的每个定义都是常量且各在一个直落到本块的
    /// 前驱里：把这条读复制到每个前驱（基址换成那里的常量），本块只剩后面的语句。读没有副作用，
    /// 下标在前驱末尾与块首之间不会变。
    /// </summary>
    private static (SemanticMethod Method, int Folded) SinkSharedTableLoads(SemanticMethod method)
    {
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = blocks.Keys.ToDictionary(id => id, _ => new List<int>());
        foreach (var block in method.Blocks)
        {
            foreach (var successor in SemanticReachability.Successors(block))
            {
                if (predecessors.TryGetValue(successor, out var list))
                {
                    list.Add(block.Id);
                }
            }
        }

        var assignments = new Dictionary<int, List<(int Block, SemanticExpression Value)>>();
        foreach (var block in method.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target } assign)
                {
                    if (!assignments.TryGetValue(target.Id, out var list))
                    {
                        list = [];
                        assignments[target.Id] = list;
                    }

                    list.Add((block.Id, assign.Value));
                }
            }
        }

        var rewritten = new Dictionary<int, SemanticBlock>();
        var folded = 0;
        foreach (var block in method.Blocks)
        {
            if (block.Statements.Length == 0
                || block.Statements[0] is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local,
                    Value: SemanticExpression.RuntimeIntrinsic
                    {
                        Name: "load.unknown",
                        Arguments: [SemanticExpression.Local baseLocal, var offset]
                    } load
                } first
                || !TryShiftScale(offset, out _, out _)
                || !assignments.TryGetValue(baseLocal.Id, out var baseDefinitions)
                || baseDefinitions.Count < 2
                || predecessors[block.Id].Count != baseDefinitions.Count
                || rewritten.ContainsKey(block.Id))
            {
                continue;
            }

            // 每个前驱恰好给基址赋一个常量，且以 goto 本块收尾。
            var perPredecessor = new Dictionary<int, SemanticExpression>();
            var ok = true;
            foreach (var (definingBlock, value) in baseDefinitions)
            {
                if (TryInteger(value) is null
                    || !predecessors[block.Id].Contains(definingBlock)
                    || perPredecessor.ContainsKey(definingBlock)
                    || blocks[definingBlock].Statements.LastOrDefault() is not SemanticStatement.Branch { TargetBlock: var target }
                    || target != block.Id
                    || rewritten.ContainsKey(definingBlock))
                {
                    ok = false;
                    break;
                }

                perPredecessor[definingBlock] = value;
            }

            if (!ok || perPredecessor.Count != predecessors[block.Id].Count)
            {
                continue;
            }

            foreach (var (predecessor, constant) in perPredecessor)
            {
                var source = blocks[predecessor];
                var copy = first with
                {
                    Value = load with { Arguments = [constant, offset] }
                };
                rewritten[predecessor] = new SemanticBlock(
                    source.Id,
                    source.Statements.Insert(source.Statements.Length - 1, copy),
                    source.ExceptionSuccessors);
            }

            rewritten[block.Id] = new SemanticBlock(
                block.Id,
                block.Statements.RemoveAt(0),
                block.ExceptionSuccessors);
            folded++;
        }

        if (rewritten.Count == 0)
        {
            return (method, 0);
        }

        return (SemanticReachability.KeepReachable(method, rewritten), folded);
    }

    // ------------------------------------------------------------------ 改写

    private static SemanticStatement Rewrite(
        SemanticStatement statement,
        Context context,
        ref int folded) =>
        statement switch
        {
            SemanticStatement.Assign assign => assign with
            {
                Value = Rewrite(assign.Value, context, ref folded, assign.Target.Type)
            },
            SemanticStatement.Expression expression => expression with
            {
                Value = Rewrite(expression.Value, context, ref folded)
            },
            SemanticStatement.Return { Value: { } value } returned =>
                returned with
                {
                    Value = Rewrite(value, context, ref folded, context.ReturnType)
                },
            SemanticStatement.Throw thrown =>
                thrown with
                {
                    Value = Rewrite(thrown.Value, context, ref folded)
                },
            SemanticStatement.ConditionalBranch branch => branch with
            {
                Condition = Rewrite(branch.Condition, context, ref folded)
            },
            SemanticStatement.StoreIntrinsic store => store with
            {
                Arguments = Rewrite(store.Arguments, context, ref folded)
            },
            _ => statement
        };

    private static ImmutableArray<SemanticExpression> Rewrite(
        ImmutableArray<SemanticExpression> expressions,
        Context context,
        ref int folded)
    {
        if (expressions.IsDefaultOrEmpty)
        {
            return expressions;
        }

        var builder = expressions.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], context, ref folded);
        }

        return builder.ToImmutable();
    }

    private static SemanticExpression Rewrite(
        SemanticExpression expression,
        Context context,
        ref int folded,
        TypeConstraint? expected = null)
    {
        if (TryFoldLoad(expression, context, expected) is { } lookup)
        {
            folded++;
            return lookup;
        }

        if (TrySelectGuardedLoad(expression, context, expected) is { } guarded)
        {
            folded++;
            return guarded;
        }

        return expression switch
        {
            SemanticExpression.Call call => call with
            {
                Receiver = call.Receiver is { } nested
                    ? Rewrite(nested, context, ref folded)
                    : null,
                Arguments = Rewrite(call.Arguments, context, ref folded)
            },
            SemanticExpression.Field field => field with
            {
                Receiver = field.Receiver is { } nested
                    ? Rewrite(nested, context, ref folded)
                    : null
            },
            SemanticExpression.Binary binary => binary with
            {
                Left = Rewrite(binary.Left, context, ref folded),
                Right = Rewrite(binary.Right, context, ref folded)
            },
            SemanticExpression.Unary unary =>
                unary with
                {
                    Operand = Rewrite(unary.Operand, context, ref folded)
                },
            SemanticExpression.NewObject created =>
                DelegateOverLookup(
                    created with
                    {
                        Arguments = Rewrite(created.Arguments, context, ref folded)
                    },
                    context),
            SemanticExpression.RuntimeIntrinsic { Name: "abi.return_cast", Arguments: [var returnedValue] } returnCast =>
                returnCast with
                {
                    Arguments = [Rewrite(returnedValue, context, ref folded, expected)]
                },
            SemanticExpression.RuntimeIntrinsic intrinsic =>
                intrinsic with
                {
                    Arguments = Rewrite(intrinsic.Arguments, context, ref folded)
                },
            SemanticExpression.ArrayElement element => element with
            {
                Array = Rewrite(element.Array, context, ref folded),
                Index = Rewrite(element.Index, context, ref folded),
                Second = element.Second is { } trailing ? Rewrite(trailing, context, ref folded) : null
            },
            SemanticExpression.Lambda lambda => lambda with
            {
                Body = RewriteLambda(lambda.Body, context, ref folded)
            },
            _ => expression
        };
    }

    private static ImmutableArray<SemanticStatement> RewriteLambda(
        ImmutableArray<SemanticStatement> body,
        Context context,
        ref int folded)
    {
        if (body.IsDefaultOrEmpty)
        {
            return body;
        }

        var builder = body.ToBuilder();
        for (var index = 0; index < builder.Count; index++)
        {
            builder[index] = Rewrite(builder[index], context, ref folded);
        }

        return builder.ToImmutable();
    }

    /// <summary>
    /// 越界检查也可以是一次选择（csel），不一定是分支：<c>load(load(i &lt;u 9 ? 表 + (i &lt;&lt; 3) : &amp;String.static_fields))</c>——clang 把
    /// 「在表内就按下标取字面量、否则读 string.Empty」写成先选地址、汇合后读两次（game_10 NamePolicy.GetTipKey）。选择的条件就是表内那一臂的
    /// 越界检查：几次读搬进两臂（C# 三元只求值选中的那一臂，与先选地址再读等价），表内那一臂按条件给的长度查表，另一臂原样读。
    /// 选择可以内联在读里，也可以是单次赋值的局部。
    /// </summary>
    private static SemanticExpression? TrySelectGuardedLoad(SemanticExpression expression, Context context, TypeConstraint? expected)
    {
        // 越界检查直接套在三元选择上：`((uint)i < N) ? load.unknown(table, i << k) : fallback`（或相反分支）。
        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var directCond, var directTrue, var directFalse] } directSelect
            && TryBound(directCond, context.Definitions, out var directKey, out var directLength, out var directInBoundsOnTrue)
            && directLength is >= MinLength and <= MaxLength)
        {
            var (directIn, directOut) = directInBoundsOnTrue ? (directTrue, directFalse) : (directFalse, directTrue);
            var unwrappedIn = SemanticDefinitions.Deref(directIn, context.Definitions);
            if (TryTableAccess(unwrappedIn, context.Definitions, out _, out var directIdx, out _)
                && TryKey(directIdx, context.Definitions, out var directReadKey)
                && directReadKey.Equals(directKey)
                && TryFoldLoad(unwrappedIn, context, expected ?? directSelect.Type, directLength) is { } directTable)
            {
                return new SemanticExpression.RuntimeIntrinsic(
                    directSelect.Name,
                    directInBoundsOnTrue ? [directCond, directTable, directOut] : [directCond, directOut, directTable],
                    directSelect.Type,
                    directSelect.Evidence);
            }
        }

        var loads = new List<SemanticExpression.RuntimeIntrinsic>();
        var current = expression;
        while (current is SemanticExpression.RuntimeIntrinsic { Name: "load.unknown", Arguments: [var inner] } load && loads.Count < 3)
        {
            loads.Add(load);
            current = SemanticDefinitions.Deref(inner, context.Definitions);
        }

        if (loads.Count == 0
            || current is not SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [var condition, var whenTrue, var whenFalse] } select
            || !TryBound(condition, context.Definitions, out var key, out var length, out var inBoundsOnTrue)
            || length is < MinLength or > MaxLength)
        {
            return null;
        }

        var (inBounds, outOfBounds) = inBoundsOnTrue ? (whenTrue, whenFalse) : (whenFalse, whenTrue);
        // 最里面那次读是查表；按选择给的长度折。
        var innermost = loads[^1] with { Arguments = [inBounds] };
        if (!TryTableAccess(innermost, context.Definitions, out _, out var index, out _)
            || !TryKey(index, context.Definitions, out var readKey)
            || !readKey.Equals(key)
            || TryFoldLoad(innermost, context, loads.Count == 1 ? expected : null, length) is not { } table)
        {
            return null;
        }

        SemanticExpression Rebuild(SemanticExpression address, SemanticExpression? first)
        {
            var built = first ?? loads[^1] with { Arguments = [address] };
            for (var depth = loads.Count - 2; depth >= 0; depth--)
            {
                built = loads[depth] with { Arguments = [built] };
            }

            return built;
        }

        var tableArm = Rebuild(inBounds, table);
        var otherArm = Rebuild(outOfBounds, null);
        return new SemanticExpression.RuntimeIntrinsic(
            select.Name,
            inBoundsOnTrue ? [condition, tableArm, otherArm] : [condition, otherArm, tableArm],
            expression.Type,
            select.Evidence);
    }

    private static SemanticExpression? TryFoldLoad(SemanticExpression expression, Context context, TypeConstraint? expected = null, int? guardedLength = null)
    {
        if (!TryTableAccess(expression, context.Definitions, out var address, out var index, out var stride)
            || !TryKey(index, context.Definitions, out var key))
        {
            return null;
        }

        if (TryBooleanIndexedFloat(expression, expected, address, index, stride, context) is { } selected)
        {
            return selected;
        }

        if (stride is < 1 or > 8
            || guardedLength is null && !context.Bounds.ContainsKey(key))
        {
            return null;
        }

        // 多条越界检查时，取支配这条读的那一条；都支配（嵌套）取最紧的；一条也不支配就不猜。选择守着的那一臂用选择给的长度。
        int? length = guardedLength;
        foreach (var check in context.Bounds.GetValueOrDefault(key) ?? [])
        {
            if (!context.Dominators.Dominates(check.InBoundsBlock, context.CurrentBlock))
            {
                continue;
            }

            length = length is { } current ? Math.Min(current, check.Length) : check.Length;
        }

        if (length is not { } count || count is < MinLength or > MaxLength)
        {
            return null;
        }

        var bytesNeeded = checked(count * stride);
        if (!context.Memory.TryRead(address, bytesNeeded, out var bytes)
            || bytes.Length < bytesNeeded)
        {
            return null;
        }

        if (TryUsageTable(expression, index, address, count, stride, context) is { } usageTable)
        {
            return usageTable;
        }

        // 8 字节格里有重定位项的是指针表（文件里一片 0）：认不出各格指向什么就不要当成整数表折成一串 0。
        if (stride == 8 && HasRelocatedEntry(address, count, bytes, context.Memory))
        {
            return null;
        }

        // 表项是浮点：读本身定成 float / double，或它直接是 float 方法的返回值、赋给 float 局部
        // （`return table[(int)skill]`，`ldr s0, [x8, w1, sxtw #2]`）。位型按 IEEE 解，每格都得是有限值。
        if ((expression.Type is TypeConstraint.Float ? expression.Type : expected) is TypeConstraint.Float { Width: var bits }
            && bits == stride * 8)
        {
            return TryFloatTable(expression, index, bytes, count, stride, new TypeConstraint.Float(bits, expression.Evidence));
        }

        return TryIntegerTable(expression, index, bytes, count, stride);
    }

    private static bool IsBooleanValued(SemanticExpression index, IReadOnlyDictionary<int, SemanticExpression> definitions) =>
        SemanticDefinitions.Deref(index, definitions) is SemanticExpression.Binary { Operator: "<" or "<=" or ">" or ">=" or "==" or "!=" }
            or SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" };

    /// <summary>
    /// 下标是一个真假值（<c>cset w8, lo; ldr s0, [表, w8, uxtw #2]</c>，clang 把 <c>a &lt; 9 ? 1.5f : 1f</c> 编成两格的常量表）：
    /// 下标只可能是 0 / 1，不需要越界检查说明表有多长，就是 <c>cond ? 表[1] : 表[0]</c>。
    /// </summary>
    private static SemanticExpression? TryBooleanIndexedFloat(
        SemanticExpression expression,
        TypeConstraint? expected,
        ulong address,
        SemanticExpression index,
        int stride,
        Context context)
    {
        if ((expression.Type is TypeConstraint.Float ? expression.Type : expected) is not TypeConstraint.Float { Width: var bits }
            || bits != stride * 8
            || !IsBooleanValued(index, context.Definitions)
            || !context.Memory.TryRead(address, 2 * stride, out var bytes)
            || bytes.Length < 2 * stride
            || TryFloatTable(expression, index, bytes, 2, stride, new TypeConstraint.Float(bits, expression.Evidence))
                is not SemanticExpression.RuntimeIntrinsic { Arguments: [_, var whenFalse, var whenTrue], Type: var type })
        {
            return null;
        }

        return new SemanticExpression.RuntimeIntrinsic("cselect", [index, whenTrue, whenFalse], type, expression.Evidence);
    }

    private static SemanticExpression? TryFloatTable(
        SemanticExpression expression,
        SemanticExpression index,
        byte[] bytes,
        int length,
        int stride,
        TypeConstraint type)
    {
        var values = ImmutableArray.CreateBuilder<SemanticExpression>(length + 1);
        values.Add(index);
        for (var slot = 0; slot < length; slot++)
        {
            // 分开装箱：条件表达式会把 float 那一支提升成 double。
            object entry = stride == 4
                ? (object)BitConverter.Int32BitsToSingle(BinaryPrimitives.ReadInt32LittleEndian(bytes.AsSpan(slot * 4, 4)))
                : BitConverter.Int64BitsToDouble(BinaryPrimitives.ReadInt64LittleEndian(bytes.AsSpan(slot * 8, 8)));
            if (entry is float single && !float.IsFinite(single) || entry is double wide && !double.IsFinite(wide))
            {
                return null;
            }

            values.Add(new SemanticExpression.Constant(entry, type, expression.Evidence));
        }

        return new SemanticExpression.RuntimeIntrinsic("const.lookup", values.ToImmutable(), type, expression.Evidence);
    }

    private static bool HasRelocatedEntry(ulong address, int length, byte[] raw, IConstantMemoryReader memory)
    {
        for (var slot = 0; slot < length; slot++)
        {
            if (memory.TryReadPointer(address + (ulong)(slot * 8), out var pointer)
                && pointer != BinaryPrimitives.ReadUInt64LittleEndian(raw.AsSpan(slot * 8, 8)))
            {
                return true;
            }
        }

        return false;
    }

    /// <summary>
    /// 8 字节一格、每格都是本镜像 usage 槽地址的表：各格解成字面量 / typeof / 方法组。
    /// 格里的指针按重定位读（PIE 镜像文件里是 0）。
    /// </summary>
    private static SemanticExpression? TryUsageTable(
        SemanticExpression expression,
        SemanticExpression index,
        ulong address,
        int length,
        int stride,
        Context context)
    {
        if (stride != 8 || context.Usages is null)
        {
            return null;
        }

        var values = ImmutableArray.CreateBuilder<SemanticExpression>(length + 1);
        values.Add(index);
        TypeConstraint? type = null;
        for (var slot = 0; slot < length; slot++)
        {
            if (!context.Memory.TryReadPointer(address + (ulong)(slot * 8), out var entry)
                || entry == 0
                || context.Usages.FindUsageAt(entry) is not { } binding
                || RuntimeStructureQueries.UsageExpression(binding, expression.Evidence) is not { } value)
            {
                return null;
            }

            type ??= value.Type;
            values.Add(value);
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "const.lookup",
            values.ToImmutable(),
            type ?? expression.Type,
            expression.Evidence);
    }

    private static SemanticExpression? TryIntegerTable(
        SemanticExpression expression,
        SemanticExpression index,
        byte[] bytes,
        int length,
        int stride)
    {
        var values = ImmutableArray.CreateBuilder<SemanticExpression>(length + 1);
        values.Add(index);
        for (var slot = 0; slot < length; slot++)
        {
            if (TryTableEntry(bytes.AsSpan(slot * stride, stride)) is not { } entry)
            {
                return null;
            }

            values.Add(new SemanticExpression.Constant(
                entry,
                new TypeConstraint.Integer(32, Signedness.Signed, expression.Evidence),
                expression.Evidence));
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "const.lookup",
            values.ToImmutable(),
            expression.Type,
            expression.Evidence);
    }

    private static bool TryTableAccess(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out ulong address,
        out SemanticExpression index,
        out int stride)
    {
        address = 0;
        index = expression;
        stride = 4;
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "load.unknown" or "arm64.ldr",
                Arguments: { Length: 1 or 2 } arguments
            })
        {
            return false;
        }

        var @base = SemanticDefinitions.Deref(arguments[0], definitions);
        var offset = arguments.Length == 2 ? SemanticDefinitions.Deref(arguments[1], definitions) : @base;
        // 地址已经算成一颗：`ldr s0, [x9]`，x9 = 表基址 + (i << 2) 或 (页 + 偏移) + (i << 2)。
        if (arguments.Length == 1)
        {
            if (TryLinearTableAddress(@base, definitions, out var linearBase, out var linearOffset))
            {
                address = linearBase;
                offset = linearOffset;
            }
            else
            {
                return false;
            }
        }
        else
        {
            if (TryInteger(offset) is not null || TryConstantSum(@base, definitions) is not { } page)
            {
                return false;
            }

            address = page;
        }

        if (TryShiftScale(PeelIntegerConversions(offset), out var scaled, out stride))
        {
            index = scaled;
            return true;
        }

        if (expression is SemanticExpression.RuntimeIntrinsic { Name: "arm64.ldr" })
        {
            stride = 4;
            index = offset;
            return true;
        }

        return false;
    }

    private static ulong? TryConstantSum(SemanticExpression expression, IReadOnlyDictionary<int, SemanticExpression> definitions, int depth = 0)
    {
        if (depth > 8)
        {
            return null;
        }

        var current = SemanticDefinitions.Deref(expression, definitions);
        if (TryInteger(current) is { } literal)
        {
            return literal;
        }

        if (current is SemanticExpression.Binary { Operator: "+", Left: var l1, Right: var r1 })
        {
            return TryConstantSum(l1, definitions, depth + 1) is { } a && TryConstantSum(r1, definitions, depth + 1) is { } b
                ? unchecked(a + b)
                : null;
        }

        if (current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var l2, var r2] })
        {
            return TryConstantSum(l2, definitions, depth + 1) is { } a && TryConstantSum(r2, definitions, depth + 1) is { } b
                ? unchecked(a + b)
                : null;
        }

        return null;
    }

    private static bool TryLinearTableAddress(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out ulong constantSum,
        out SemanticExpression variableTerm)
    {
        constantSum = 0;
        variableTerm = null!;
        ulong sum = 0;
        SemanticExpression? nonConst = null;
        var work = new Stack<SemanticExpression>();
        work.Push(expression);
        var steps = 0;
        while (work.Count > 0 && steps++ < 16)
        {
            var current = SemanticDefinitions.Deref(work.Pop(), definitions);
            if (TryInteger(current) is { } literal)
            {
                sum = unchecked(sum + literal);
                continue;
            }

            if (current is SemanticExpression.Binary { Operator: "+", Left: var l1, Right: var r1 })
            {
                work.Push(l1);
                work.Push(r1);
                continue;
            }

            if (current is SemanticExpression.RuntimeIntrinsic { Name: "ptr.add" or "arm64.add", Arguments: [var l2, var r2] })
            {
                work.Push(l2);
                work.Push(r2);
                continue;
            }

            if (nonConst is not null)
            {
                return false;
            }

            nonConst = current;
        }

        if (nonConst is null || sum == 0)
        {
            return false;
        }

        constantSum = sum;
        variableTerm = nonConst;
        return true;
    }

    private static bool TryShiftScale(
        SemanticExpression expression,
        out SemanticExpression index,
        out int stride)
    {
        index = expression;
        stride = 1;
        if (expression is SemanticExpression.Binary
            {
                Operator: "<<",
                Right: SemanticExpression.Constant { Value: { } amount }
            } shifted
            && TryInteger(new SemanticExpression.Constant(
                amount,
                shifted.Right.Type,
                shifted.Right.Evidence)) is { } bits
            && bits is >= 0 and <= 3)
        {
            index = shifted.Left;
            stride = 1 << (int)bits;
            return true;
        }

        if (expression is SemanticExpression.Binary
            {
                Operator: "*" or "*u",
                Right: SemanticExpression.Constant { Value: { } factor }
            } scaled
            && TryInteger(new SemanticExpression.Constant(
                factor,
                scaled.Right.Type,
                scaled.Right.Evidence)) is { } width
            && width is 1 or 2 or 4 or 8)
        {
            index = scaled.Left;
            stride = (int)width;
            return true;
        }

        return false;
    }

    /// <summary>每个下标键的所有越界检查（同一个寄存器局部可能在两条路上各查一张表，各有各的上界）。</summary>
    private static Dictionary<IndexKey, List<BoundCheck>> CollectBounds(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticExpression> definitions)
    {
        var found = new Dictionary<IndexKey, List<BoundCheck>>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
                || !TryBound(
                    branch.Condition,
                    definitions,
                    out var key,
                    out var length,
                    out var inBoundsOnTrue))
            {
                continue;
            }

            if (!found.TryGetValue(key, out var checks))
            {
                checks = [];
                found[key] = checks;
            }

            checks.Add(new BoundCheck(
                length,
                inBoundsOnTrue ? branch.TrueBlock : branch.FalseBlock));
        }

        return found;
    }

    private static bool TryBound(
        SemanticExpression condition,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out IndexKey key,
        out int length,
        out bool inBoundsOnTrue)
    {
        key = default;
        length = 0;
        inBoundsOnTrue = false;
        condition = SemanticDefinitions.Deref(condition, definitions);
        if (condition is not SemanticExpression.Binary
            {
                Operator: ">" or ">=" or "<" or "<="
            } binary)
        {
            return false;
        }

        // 常数在右边：index ? bound。`>` / `>=` 成立是越界；`<` / `<=` 成立是表内。
        // 常数在左边是同一组关系换了边。长度按表内下标个数算：`>` 2 与 `<=` 2 都是 3 格。
        SemanticExpression index;
        ulong bound;
        bool trueIsOutOfBounds;
        bool exclusive;
        if (TryInteger(SemanticDefinitions.Deref(binary.Right, definitions)) is { } right)
        {
            index = binary.Left;
            bound = right;
            trueIsOutOfBounds = binary.Operator is ">" or ">=";
            exclusive = binary.Operator is ">" or "<=";
        }
        else if (TryInteger(SemanticDefinitions.Deref(binary.Left, definitions)) is { } left)
        {
            index = binary.Right;
            bound = left;
            trueIsOutOfBounds = binary.Operator is "<" or "<=";
            exclusive = binary.Operator is "<" or ">=";
        }
        else
        {
            return false;
        }

        if (!TryKey(index, definitions, out key) || bound is 0 or > MaxLength)
        {
            return false;
        }

        length = exclusive ? (int)bound + 1 : (int)bound;
        if (length is < MinLength or > MaxLength)
        {
            return false;
        }

        inBoundsOnTrue = !trueIsOutOfBounds;
        return true;
    }

    private static bool TryKey(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out IndexKey key)
    {
        key = default;
        // `(uint)e < 3U` 的越界检查与 `e << 2` 的下标是同一个 e：整数转换不改变下标本身。
        var current = PeelIntegerConversions(expression);
        if (TryShiftScale(current, out var scaled, out _))
        {
            current = PeelIntegerConversions(scaled);
        }

        // 展开定义之前先记住表面的局部。`num = settings - 1` 这种运算展开之后不再是
        // 局部/字段，越界检查和 `num << 2` 仍是同一个 num，要用局部号对上。
        IndexKey? surface = current switch
        {
            SemanticExpression.Parameter parameter => new IndexKey(IndexKind.Parameter, parameter.Index, 0, null),
            SemanticExpression.Local local => new IndexKey(IndexKind.Local, local.Id, 0, null),
            _ => null
        };

        var inner = SemanticDefinitions.Deref(current, definitions);
        if (TryShiftScale(inner, out var scaledAgain, out _))
        {
            inner = SemanticDefinitions.Deref(scaledAgain, definitions);
        }

        switch (inner)
        {
            case SemanticExpression.Parameter parameter:
                key = new IndexKey(IndexKind.Parameter, parameter.Index, 0, null);
                return true;
            case SemanticExpression.Local local:
                key = new IndexKey(IndexKind.Local, local.Id, 0, null);
                return true;
            case SemanticExpression.Field field when TryFieldKey(field, definitions, out key):
                return true;
            // 寄存器高半上的值（Nullable<枚举> 的 value 在 x8 的高 32 位）：检查用 `lsr x9, x8, #32; cmp w9, #5`，下标用 `asr x8, x8, #32`，
            // 过了检查两种移位的结果相等。
            case SemanticExpression.Binary { Operator: ">>" or ">>u", Right: var amount } shifted
                when SemanticConstants.TryInt64(amount, out var bits) && PeelIntegerConversions(shifted.Left) is SemanticExpression.Local shiftedLocal:
                key = new IndexKey(IndexKind.Shifted, shiftedLocal.Id, (int)bits, null);
                return true;
            default:
                if (surface is not { } fallback)
                {
                    return false;
                }

                key = fallback;
                return true;
        }
    }

    /// <summary>
    /// 下标经常是 <c>tmp = this.mode</c> 再拿 <c>tmp</c> 去比、去移位。
    /// <see cref="SemanticDefinitions.Deref"/> 会把临时局部展开成字段，
    /// 越界检查和表读必须认同一颗字段，不能只认局部号。
    /// </summary>
    private static bool TryFieldKey(
        SemanticExpression.Field field,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        out IndexKey key)
    {
        var receiver = field.Receiver is null
            ? null
            : SemanticDefinitions.Deref(field.Receiver, definitions);
        int receiverKind;
        int receiverId;
        switch (receiver)
        {
            case null:
                receiverKind = 0;
                receiverId = 0;
                break;
            case SemanticExpression.Parameter parameter:
                receiverKind = 1;
                receiverId = parameter.Index;
                break;
            case SemanticExpression.Local local:
                receiverKind = 2;
                receiverId = local.Id;
                break;
            default:
                key = default;
                return false;
        }

        var owner = field.Key.DeclaringType;
        key = new IndexKey(
            IndexKind.Field,
            receiverId,
            receiverKind,
            $"{owner.Assembly}\u001f{owner.Namespace}\u001f{owner.Name}\u001f{field.Key.Name}");
        return true;
    }

    private static SemanticExpression PeelIntegerConversions(SemanticExpression expression)
    {
        for (var depth = 0; depth < 4 && expression is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "int_convert" or "uint_convert",
                Type: TypeConstraint.Integer or TypeConstraint.Enum
            } conversion; depth++)
        {
            expression = conversion.Operand;
        }

        return expression;
    }

    private static int? TryTableEntry(ReadOnlySpan<byte> bytes)
    {
        if (bytes.Length < 4)
        {
            return null;
        }

        var value = BinaryPrimitives.ReadInt32LittleEndian(bytes);
        // int.MinValue 的绝对值溢出，查表里的哨兵不能把整方法打崩。
        return value is >= -MaxMagnitude and <= MaxMagnitude ? value : null;
    }

    private static ulong? TryInteger(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Constant { Value: { } value })
        {
            return null;
        }

        try
        {
            return value switch
            {
                ulong unsigned => unsigned,
                long signed when signed >= 0 => (ulong)signed,
                uint unsigned => unsigned,
                int signed when signed >= 0 => (ulong)signed,
                _ => Convert.ToUInt64(value, System.Globalization.CultureInfo.InvariantCulture)
            };
        }
        catch (Exception exception) when (
            exception is FormatException or InvalidCastException or OverflowException)
        {
            return null;
        }
    }

    private enum IndexKind : byte
    {
        Local,
        Parameter,
        Field,
        Shifted
    }

    private readonly record struct IndexKey(IndexKind Kind, int Id, int Extra, string? Name);
}
