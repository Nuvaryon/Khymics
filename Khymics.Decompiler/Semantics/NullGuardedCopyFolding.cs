using System.Collections.Immutable;
using Khymics.Decompiler.Ir;

namespace Khymics.Decompiler.Semantics;

public sealed record NullGuardedCopyFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// <c>if (v == null) T = null; else T = v;</c> 就是 <c>T = v</c>：null 那一臂里 v 本来就是 null。
///
/// il2cpp 把 sealed 类型的强转（<c>(Action)Delegate.Combine(a, b)</c>）展开成「为空则存空、否则存转换后的值」两臂，
/// 订阅 <c>obj.onClick += h</c> 因此带着一个钻石。两臂只是给同一个存储位置赋值、值只差一个常量 null，
/// 合成一次赋值，后面的订阅折叠和单次使用代入才认得出 <c>x = (D)Combine(x, h)</c>。
/// 写屏障让 il2cpp 把那次转换再求一遍，值臂里于是还有只在本臂用的临时（<c>t = (D)v; T = t</c>）和 φ 记账的
/// 第二个存储（<c>w = (D)v</c>，空臂对应 <c>w = null</c>）：临时顺着代入，其余存储与空臂逐一配对。
/// 只收：两臂沿单前驱链走到同一个汇合点、链上只有赋值；空臂每句都是给纯存储位置赋 null；
/// 值臂每句的值（代入临时、剥掉转换）都是被测对象，非临时的那几句与空臂同序同位置；测试对象是局部或形参。
/// </summary>
public static class NullGuardedCopyFolding
{
    public static NullGuardedCopyFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var blocks = method.Blocks.ToDictionary(block => block.Id);
        var predecessors = SemanticFlow.Predecessors(method);
        var statements = method.Blocks.SelectMany(block => block.Statements).ToList();
        var reads = LocalReads(statements);
        var writes = statements
            .OfType<SemanticStatement.Assign>()
            .Select(assign => assign.Target)
            .OfType<SemanticExpression.Local>()
            .GroupBy(local => local.Id)
            .ToDictionary(group => group.Key, group => group.Count());
        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in method.Blocks)
        {
            if (!TryFold(block, blocks, predecessors, reads, writes, out var replacement))
            {
                continue;
            }

            rewritten[block.Id] = replacement;
        }

        return rewritten.Count == 0
            ? new NullGuardedCopyFoldingResult(method, 0)
            : new NullGuardedCopyFoldingResult(SemanticReachability.KeepReachable(method, rewritten), rewritten.Count);
    }

    private static bool TryFold(
        SemanticBlock block,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        IReadOnlyDictionary<int, int> reads,
        IReadOnlyDictionary<int, int> writes,
        out SemanticBlock replacement)
    {
        replacement = block;
        if (block.Statements.LastOrDefault() is not SemanticStatement.ConditionalBranch branch
            || !TryNullTest(branch.Condition, out var tested, out var trueWhenNull))
        {
            return false;
        }

        var nullArm = trueWhenNull ? branch.TrueBlock : branch.FalseBlock;
        var valueArm = trueWhenNull ? branch.FalseBlock : branch.TrueBlock;
        if (!TryArm(blocks, predecessors, nullArm, allowExceptions: false, out var nullAssigns, out var nullJoin, out _)
            || !TryArm(blocks, predecessors, valueArm, allowExceptions: true, out var valueAssigns, out var valueJoin, out var valueExceptions)
            || nullJoin != valueJoin
            || !Paired(nullAssigns, valueAssigns, tested, reads, writes))
        {
            return false;
        }

        // 值臂带异常边且与当前块不同（如 try 内的 CastClass：空臂纯赋值不抛，故不在 LSDA try 表里）：
        // 直接把分支改为无条件跳进值臂，保留原块的异常边不变，空臂随之不可达被删。
        if (!valueExceptions.IsDefaultOrEmpty && !SameExceptions(block.ExceptionSuccessors, valueExceptions))
        {
            replacement = block with
            {
                Statements =
                [
                    .. block.Statements[..^1],
                    new SemanticStatement.Branch(valueArm, branch.Evidence)
                ]
            };
            return true;
        }

        replacement = block with
        {
            Statements =
            [
                .. block.Statements[..^1],
                .. valueAssigns,
                new SemanticStatement.Branch(valueJoin, branch.Evidence)
            ]
        };
        return true;
    }

    private static bool SameExceptions(ImmutableArray<int> left, ImmutableArray<int> right) =>
        (left.IsDefaultOrEmpty && right.IsDefaultOrEmpty)
        || (!left.IsDefaultOrEmpty && !right.IsDefaultOrEmpty && left.SequenceEqual(right));

    /// <summary>
    /// 一臂：从入口沿「只有一个前驱、以无条件跳转收尾、其余都是赋值」的块走下去（至多八块），
    /// 收集赋值，停在第一个不止一个前驱的块（汇合点）。φ 记账块里的拷贝就这样各归各臂，一条不丢。
    /// </summary>
    private static bool TryArm(
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        IReadOnlyDictionary<int, List<int>> predecessors,
        int id,
        bool allowExceptions,
        out List<SemanticStatement.Assign> assigns,
        out int join,
        out ImmutableArray<int> exceptions)
    {
        assigns = [];
        join = -1;
        exceptions = ImmutableArray<int>.Empty;
        for (var hop = 0; hop < 8; hop++)
        {
            if (predecessors.GetValueOrDefault(id)?.Count != 1)
            {
                join = id;
                return true;
            }

            if (!blocks.TryGetValue(id, out var block)
                || (!allowExceptions && !block.ExceptionSuccessors.IsDefaultOrEmpty)
                || block.Statements.LastOrDefault() is not SemanticStatement.Branch jump
                || block.Statements[..^1].Any(statement => statement is not SemanticStatement.Assign))
            {
                return false;
            }

            if (!block.ExceptionSuccessors.IsDefaultOrEmpty)
            {
                if (!exceptions.IsDefaultOrEmpty && !SameExceptions(exceptions, block.ExceptionSuccessors))
                {
                    return false;
                }

                exceptions = block.ExceptionSuccessors;
            }

            assigns.AddRange(block.Statements[..^1].Cast<SemanticStatement.Assign>());
            id = jump.TargetBlock;
        }

        return false;
    }

    /// <summary>
    /// 空臂至少一句、每句都给纯存储位置赋 null。值臂里只赋值一次、读全在本臂之内的局部是临时；每句的值代入临时、
    /// 剥掉转换之后都必须就是被测对象（转换作用在 null 上还是 null，不抛）；非临时的那几句与空臂同序、同一个位置。
    /// </summary>
    private static bool Paired(
        List<SemanticStatement.Assign> nullAssigns,
        List<SemanticStatement.Assign> valueAssigns,
        SemanticExpression tested,
        IReadOnlyDictionary<int, int> reads,
        IReadOnlyDictionary<int, int> writes)
    {
        if (nullAssigns.Count == 0
            || nullAssigns.Any(assign => !IsNullConstant(assign.Value) || !IsPureStorage(assign.Target)))
        {
            return false;
        }

        var armReads = LocalReads(valueAssigns);
        var temporaries = new HashSet<int>();
        var stores = new List<SemanticStatement.Assign>();
        foreach (var assign in valueAssigns)
        {
            // 每句的值都是被测对象（经临时、经转换）；臂里改写被测对象本身就不是这个形状。
            var root = UncastValue(assign.Value);
            if (SameValue(assign.Target, tested)
                || !(SameValue(root, tested) || root is SemanticExpression.Local { Id: var id } && temporaries.Contains(id)))
            {
                return false;
            }

            if (assign.Target is SemanticExpression.Local local
                && writes.GetValueOrDefault(local.Id) == 1
                && reads.GetValueOrDefault(local.Id) == armReads.GetValueOrDefault(local.Id))
            {
                temporaries.Add(local.Id);
                continue;
            }

            stores.Add(assign);
        }

        return stores.Count == nullAssigns.Count
            && stores.Zip(nullAssigns).All(pair => SameStorage(pair.First.Target, pair.Second.Target));
    }

    /// <summary>各局部被读的次数（赋值目标本身不算读；字段 / 元素目标里的接收者、下标算）。</summary>
    private static Dictionary<int, int> LocalReads(IEnumerable<SemanticStatement> statements)
    {
        var reads = new Dictionary<int, int>();
        foreach (var statement in statements)
        {
            var read = statement is SemanticStatement.Assign { Target: SemanticExpression.Local } assign
                ? SemanticExpressionWalk.All(assign.Value)
                : SemanticExpressionWalk.All(statement);
            foreach (var local in read.OfType<SemanticExpression.Local>())
            {
                reads[local.Id] = reads.GetValueOrDefault(local.Id) + 1;
            }
        }

        return reads;
    }

    private static bool TryNullTest(SemanticExpression condition, out SemanticExpression tested, out bool trueWhenNull)
    {
        tested = condition;
        trueWhenNull = false;
        if (condition is not SemanticExpression.Binary { Operator: "==" or "!=" } binary)
        {
            return false;
        }

        if (IsNullConstant(binary.Right))
        {
            tested = binary.Left;
        }
        else if (IsNullConstant(binary.Left))
        {
            tested = binary.Right;
        }
        else
        {
            return false;
        }

        trueWhenNull = binary.Operator == "==";
        return tested is SemanticExpression.Local or SemanticExpression.Parameter;
    }

    private static bool IsNullConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || SemanticConstants.TryInt64(expression, out var value) && value == 0;

    /// <summary>强转（引用转换，非拆箱值类型）不改变「是不是 null」（ECMA-335 III.4.3 castclass）。</summary>
    private static SemanticExpression UncastValue(SemanticExpression expression)
    {
        while (expression is SemanticExpression.Unary { Operator: "cast" or "as", Type: not TypeConstraint.ManagedValue } unary)
        {
            expression = unary.Operand;
        }

        return expression;
    }

    private static bool SameValue(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            _ => false
        };

    private static bool IsPureStorage(SemanticExpression target) =>
        target switch
        {
            SemanticExpression.Local => true,
            SemanticExpression.Field { Receiver: null } => true,
            SemanticExpression.Field { Receiver: { } receiver } => IsPureStorage(receiver) || receiver is SemanticExpression.Parameter,
            SemanticExpression.Parameter => true,
            _ => false
        };

    private static bool SameStorage(SemanticExpression left, SemanticExpression right) =>
        (left, right) switch
        {
            (SemanticExpression.Local a, SemanticExpression.Local b) => a.Id == b.Id,
            (SemanticExpression.Parameter a, SemanticExpression.Parameter b) => a.Index == b.Index,
            (SemanticExpression.Field a, SemanticExpression.Field b) =>
                a.Key == b.Key
                && a.IsStatic == b.IsStatic
                && (a.Receiver is null && b.Receiver is null
                    || a.Receiver is { } ra && b.Receiver is { } rb && SameStorage(ra, rb)),
            _ => false
        };
}
