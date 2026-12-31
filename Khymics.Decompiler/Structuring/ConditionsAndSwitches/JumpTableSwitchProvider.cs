using System.Collections.Immutable;
using Khymics.Decompiler.Disassembly;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Semantics;

namespace Khymics.Decompiler.Structuring;

/// <summary>
/// 把机器层解出的紧凑跳转表接给结构化层。
///
/// 机器层建图时已把 <c>br</c> 的字节表整个读出并验证（每个目标都在方法体内），
/// 按分支指令地址登记进 <see cref="JumpTableRegistry"/>；语义层的
/// <c>IndirectBranch</c> 证据里带着同一个地址。这里补上剩下两件事：
///
/// 1. selector：clang 的稠密 switch 在 <c>br</c> 前必有无符号上界守卫
///    （<c>cmp idx, #count-1; b.hi default</c>）。折叠后是「唯一前驱块尾
///    <c>if (idx &gt; N)</c>」；折叠没发生时同一块里仍是
///    <c>nzcv = compare(idx, N); if (arm64.condition.hi(nzcv))</c>。
///    两种形状的比较左式都是索引。判据是 ARM64/clang 的机器形状，
///    不依赖 Unity 或 metadata 版本。
/// 2. default：守卫越界那一侧的目标。
///
/// 上界 N 必须与表的 case 数对得上，守卫必须是 <c>br</c> 块唯一的语句前驱。
/// 对不上任何一条就返回 null，保持显式的「间接分支未解析」——宁可退化也不发一个
/// 猜出来的 switch。判据全是结构性的，不依赖 Unity 版本。
/// </summary>
public sealed class JumpTableSwitchProvider(JumpTableRegistry registry) : ISwitchStructureProvider
{
    internal JumpTableRegistry Registry { get; } =
        registry ?? throw new ArgumentNullException(nameof(registry));

    private sealed record MethodIndex(
        Dictionary<int, SemanticExpression> Definitions,
        Dictionary<int, List<(SemanticBlock Block, SemanticStatement.ConditionalBranch Branch)>> GuardsByTarget);

    private readonly System.Runtime.CompilerServices.ConditionalWeakTable<SemanticMethod, MethodIndex> _indexes = new();
    private readonly AsyncLocal<string?> _lastRejectReason = new();

    /// <summary>最近一次 <see cref="GetSwitch"/> 拒绝的原因，供诊断拼进 STR_CFG_INDIRECT_UNRESOLVED。</summary>
    public string? LastRejectReason
    {
        get => _lastRejectReason.Value;
        private set => _lastRejectReason.Value = value;
    }

    public SwitchStructure? GetSwitch(SemanticMethod method, SemanticBlock block) =>
        GetSwitch(method, block, out _);

    internal SwitchStructure? GetSwitch(SemanticMethod method, SemanticBlock block, out string? rejectReason)
    {
        ArgumentNullException.ThrowIfNull(method);
        ArgumentNullException.ThrowIfNull(block);
        if (block.Statements.LastOrDefault()
            is not SemanticStatement.IndirectBranch branch)
        {
            rejectReason = null;
            return null;
        }

        LastRejectReason = null;
        if (FindTable(branch) is not { } table)
        {
            rejectReason = LastRejectReason = "证据地址对不上已登记的跳转表";
            return null;
        }

        var blocks = method.Blocks.ToDictionary(item => item.Id);
        var missing = table.Cases
            .Select(item => item.Target.Id)
            .Concat(table.SparseLabel is not null ? [table.Default.Id] : [])
            .Where(id => !blocks.ContainsKey(id))
            .Distinct()
            .ToArray();
        if (missing.Length > 0)
        {
            rejectReason = LastRejectReason = "跳转表有 case 目标块不在方法里（"
                + string.Join(",", missing.Select(id => $"B{id}"))
                + "）";
            return null;
        }

        // 从比较树收出来的分发：值、default 都在表里，选择子就是分支语句带着的那颗表达式，没有守卫要找。
        if (table.SparseLabel is { } label)
        {
            rejectReason = null;
            return new SwitchStructure(
                branch.Target,
                [.. table.Cases.Select(item => new SwitchCaseStructure(SparseMatch(label, item.Case, branch.Evidence), item.Target.Id, branch.Evidence))],
                table.Default.Id,
                branch.Evidence);
        }

        var index = GetOrBuildIndexes(method, blocks);
        if (FindGuard(block.Id, method.EntryBlockId, blocks, index) is not { } guard)
        {
            rejectReason = LastRejectReason = "间接分支没有唯一的上界守卫前驱";
            return null;
        }

        if (!TryMatchGuard(guard, block.Id, blocks, out var selector, out var bound, out var defaultBlock))
        {
            rejectReason = LastRejectReason = "上界守卫不是 cmp/b.hi 或已折叠的 idx > N";
            return null;
        }

        if (bound != table.Cases.Length)
        {
            rejectReason = LastRejectReason = $"守卫上界 {bound} 与表长 {table.Cases.Length} 不一致";
            return null;
        }

        if (!blocks.ContainsKey(defaultBlock))
        {
            rejectReason = LastRejectReason = $"default 块 B{defaultBlock} 不存在";
            return null;
        }

        var evidence = branch.Evidence.Union(guard.Branch.Evidence);
        var (matchSelector, rebased) = RebaseSelector(selector, table, index);
        var matchType = matchSelector.Type is TypeConstraint.Integer { Width: 64 } wideInt
            ? wideInt
            : new TypeConstraint.Integer(32, Signedness.Signed, evidence);
        var cases = ImmutableArray.CreateBuilder<SwitchCaseStructure>(table.Cases.Length);
        var bias = table.Cases.Min(item => item.Case);
        foreach (var (value, target) in table.Cases)
        {
            var caseVal = rebased ? value : value - bias;
            object boxedCase = caseVal is >= int.MinValue and <= int.MaxValue
                ? unchecked((int)caseVal)
                : matchType is TypeConstraint.Integer { Width: 64, Signedness: Signedness.Unsigned }
                    ? unchecked((ulong)caseVal)
                    : caseVal;
            cases.Add(new SwitchCaseStructure(
                new SemanticExpression.Constant(
                    boxedCase,
                    caseVal is >= int.MinValue and <= int.MaxValue
                        ? new TypeConstraint.Integer(32, Signedness.Signed, evidence)
                        : matchType,
                    evidence),
                target.Id,
                evidence));
        }

        rejectReason = null;
        return new SwitchStructure(
            matchSelector,
            cases.ToImmutable(),
            defaultBlock,
            evidence)
        {
            GuardBlock = guard.Block.Id
        };
    }

    /// <summary>case 标签：照样板常量（比较里的那一颗）的类型写这个值，字符 / 枚举选择子的标签才写得成字面量 / 成员名。</summary>
    private static SemanticExpression SparseMatch(SemanticExpression label, long value, EvidenceSet evidence) =>
        IntegerWidthMasks.PeelWidening(label) is SemanticExpression.Constant template
            ? template with { Value = RetypedValue(template.Value, value), Evidence = evidence }
            : new SemanticExpression.Constant(value, label.Type, evidence);

    private static object RetypedValue(object? sample, long value) =>
        sample switch
        {
            int => unchecked((int)value),
            uint => unchecked((uint)value),
            short => unchecked((short)value),
            ushort => unchecked((ushort)value),
            byte => unchecked((byte)value),
            sbyte => unchecked((sbyte)value),
            char => unchecked((char)value),
            ulong => unchecked((ulong)value),
            _ => value
        };

    /// <summary>
    /// 表是按 <c>br</c> 指令地址登记的，所以只认这条分支语句自己的证据地址。
    ///
    /// 目标表达式的证据是整条数据流的来源，一个方法里两处 switch 的取表算式形状相同，
    /// 合并后彼此的地址会串进对方的证据链；照着它查表就会把第一处的 case 目标安到
    /// 第二处头上，凭空给那批 case 体多出一批前驱，外层的 try 再也收不成单入口段。
    /// 查出多于一个表同样说明证据不干净，宁可退回未解析的间接分支。
    /// </summary>
    private ResolvedJumpTable? FindTable(SemanticStatement.IndirectBranch branch) => TableOf(Registry, branch);

    /// <summary>语义层间接分支证据里的指令地址对应的那张表；对不上或对上两张时为 null。</summary>
    internal static ResolvedJumpTable? TableOf(JumpTableRegistry registry, SemanticStatement.IndirectBranch branch)
    {
        ResolvedJumpTable? found = null;
        foreach (var item in branch.Evidence.Items)
        {
            if (item.AddressStart is not { } address
                || !registry.TryGet(address, out var table))
            {
                continue;
            }

            if (found is not null && !ReferenceEquals(found, table))
            {
                return null;
            }

            found = table;
        }

        return found;
    }

    private MethodIndex GetOrBuildIndexes(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks) =>
        _indexes.GetValue(method, m => BuildIndexes(m, blocks));

    private static MethodIndex BuildIndexes(
        SemanticMethod method,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var definitions = SemanticDefinitions.Collect(method);
        var guardsByTarget = new Dictionary<int, List<(SemanticBlock Block, SemanticStatement.ConditionalBranch Branch)>>();
        foreach (var block in method.Blocks)
        {
            if (block.Statements.LastOrDefault()
                is not SemanticStatement.ConditionalBranch conditional)
            {
                continue;
            }

            foreach (var target in new[]
            {
                ResolveThrough(conditional.TrueBlock, blocks),
                ResolveThrough(conditional.FalseBlock, blocks)
            }.Distinct())
            {
                if (!guardsByTarget.TryGetValue(target, out var list))
                {
                    list = [];
                    guardsByTarget[target] = list;
                }

                list.Add((block, conditional));
            }
        }

        return new MethodIndex(definitions, guardsByTarget);
    }

    /// <summary>唯一指向 <paramref name="blockId"/> 的条件守卫；不唯一就不认。</summary>
    private static (SemanticBlock Block, SemanticStatement.ConditionalBranch Branch)? FindGuard(
        int blockId,
        int entryBlockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        MethodIndex index)
    {
        if (blockId == entryBlockId
            || !index.GuardsByTarget.TryGetValue(blockId, out var guards)
            || guards.Count != 1)
        {
            return null;
        }

        var hasIncoming = new HashSet<int> { entryBlockId };
        foreach (var block in blocks.Values)
        {
            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                hasIncoming.Add(successor);
            }
        }

        static bool IsForwarder(SemanticBlock block) =>
            block.Statements.Length == 1 && block.Statements[0] is SemanticStatement.Branch;

        // br 块不能有第二个语句前驱：selector 的值必须由这条守卫决定。
        // 已被前驱直达并穿透的纯转发块自身不重复计数，避免 G -> F -> br 双重计数；无前驱的孤立转发块仍计数。
        var predecessors = 0;
        foreach (var block in blocks.Values)
        {
            if (IsForwarder(block) && block.Id != entryBlockId && hasIncoming.Contains(block.Id))
            {
                continue;
            }

            foreach (var successor in SemanticReachability.StatementSuccessors(block))
            {
                if (ResolveThrough(successor, blocks) == blockId
                    || successor == blockId)
                {
                    predecessors++;
                }
            }
        }

        return predecessors == 1 ? guards[0] : null;
    }

    /// <summary>
    /// 匹配上界守卫的四种极性。返回索引表达式、上界（等于 case 数）与 default 块。
    ///
    /// 条件码折叠之后是 <c>idx &gt; N</c>。折叠没发生时（NZCV 局部被后面的
    /// <c>fcmp</c> 复用，全局「只赋一次」认不出），守卫仍是同块里的
    /// <c>nzcv = compare(idx, N); if (arm64.condition.hi(nzcv))</c>——这是 clang
    /// 稠密 switch 的机器形状，和 Unity / metadata 版本无关。
    /// </summary>
    private static bool TryMatchGuard(
        (SemanticBlock Block, SemanticStatement.ConditionalBranch Branch) guard,
        int branchBlock,
        IReadOnlyDictionary<int, SemanticBlock> blocks,
        out SemanticExpression selector,
        out long bound,
        out int defaultBlock)
    {
        selector = null!;
        bound = 0;
        defaultBlock = -1;
        if (!TryBoundRelation(guard.Block, guard.Branch.Condition, out var @operator, out selector, out var threshold, out var isExplicitSignedArmCondition))
        {
            return false;
        }

        var trueTarget = ResolveThrough(guard.Branch.TrueBlock, blocks);
        var falseTarget = ResolveThrough(guard.Branch.FalseBlock, blocks);
        var trueIsTable = trueTarget == branchBlock || guard.Branch.TrueBlock == branchBlock;
        var falseIsTable = falseTarget == branchBlock || guard.Branch.FalseBlock == branchBlock;
        if (trueIsTable == falseIsTable)
        {
            return false;
        }

        // 明确的有符号 ARM64 条件码（gt/le/lt/ge/mi/pl）不覆盖负数越界，不可当作无符号稠密跳转表守卫；
        // 已折叠的 Binary 比较（如 ConditionCodeFolding 把 b.hi 折成的 idx > N，其中 idx 常被定型为 int/枚举）要求阈值非负。
        if (isExplicitSignedArmCondition)
        {
            return false;
        }

        // cmp idx, #count-1 的四种折叠极性；表侧走「不越界」，另一侧是 default。
        (bound, defaultBlock) = (@operator, falseIsTable) switch
        {
            (">" or ">u" or "hi", true) when threshold >= 0 => (threshold + 1, trueTarget),
            ("<=" or "<=u" or "ls", false) when threshold >= 0 => (threshold + 1, falseTarget),
            ("<" or "<u" or "lo" or "cc", false) when threshold > 0 => (threshold, falseTarget),
            (">=" or ">=u" or "hs" or "cs", true) when threshold > 0 => (threshold, trueTarget),
            _ => (0L, -1)
        };
        return defaultBlock >= 0;
    }

    /// <summary>
    /// 从已折叠的关系运算，或尚未折叠的 <c>arm64.condition.*</c> + 同块 <c>cmp</c>，
    /// 取出比较符、选择子和立即数上界。
    /// </summary>
    private static bool TryBoundRelation(
        SemanticBlock guardBlock,
        SemanticExpression condition,
        out string @operator,
        out SemanticExpression selector,
        out long threshold,
        out bool isExplicitSignedArmCondition)
    {
        @operator = "";
        selector = null!;
        threshold = 0;
        isExplicitSignedArmCondition = false;
        if (condition is SemanticExpression.Binary comparison)
        {
            if (ReadConstant(comparison.Right) is { } binaryBound)
            {
                @operator = comparison.Operator;
                selector = comparison.Left;
                threshold = binaryBound;
                return true;
            }

            if (ReadConstant(comparison.Left) is { } leftBound
                && FlipOperator(comparison.Operator) is { } flipped)
            {
                @operator = flipped;
                selector = comparison.Right;
                threshold = leftBound;
                return true;
            }
        }

        if (condition is not SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments: [var flags]
            }
            || !name.StartsWith("arm64.condition.", StringComparison.Ordinal)
            || !TryConditionOperator(name["arm64.condition.".Length..], out @operator, out isExplicitSignedArmCondition)
            || !TryCompareOperands(flags, guardBlock, out var left, out var right)
            || ReadConstant(right) is not { } flagBound)
        {
            return false;
        }

        selector = left;
        threshold = flagBound;
        return true;
    }

    private static string? FlipOperator(string op) =>
        op switch
        {
            "<" => ">",
            ">" => "<",
            "<=" => ">=",
            ">=" => "<=",
            "<u" => ">u",
            ">u" => "<u",
            "<=u" => ">=u",
            ">=u" => "<=u",
            "hi" => "lo",
            "lo" => "hi",
            "hs" => "ls",
            "ls" => "hs",
            _ => null
        };

    private static bool TryConditionOperator(string condition, out string @operator, out bool isSigned)
    {
        isSigned = condition is "lt" or "mi" or "le" or "gt" or "ge" or "pl";
        @operator = condition switch
        {
            "eq" => "==",
            "ne" => "!=",
            "lt" or "mi" => "<",
            "le" => "<=",
            "gt" => ">",
            "ge" or "pl" => ">=",
            "lo" or "cc" => "<",
            "ls" => "<=",
            "hi" => ">",
            "hs" or "cs" => ">=",
            _ => ""
        };
        return @operator.Length > 0;
    }

    /// <summary>
    /// 条件码读的可能是嵌套的 <c>compare(idx, N)</c>，或同块里刚写入的 NZCV 局部。
    /// </summary>
    private static bool TryCompareOperands(
        SemanticExpression flags,
        SemanticBlock guardBlock,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        if (TryCompareOperands(flags, out left, out right))
        {
            return true;
        }

        if (flags is not SemanticExpression.Local local)
        {
            return false;
        }

        for (var index = guardBlock.Statements.Length - 1; index >= 0; index--)
        {
            if (guardBlock.Statements[index] is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local target,
                    Value: var value
                }
                && target.Id == local.Id
                && TryCompareOperands(value, out left, out right))
            {
                return true;
            }
        }

        left = null!;
        right = null!;
        return false;
    }

    private static bool TryCompareOperands(
        SemanticExpression expression,
        out SemanticExpression left,
        out SemanticExpression right)
    {
        switch (expression)
        {
            case SemanticExpression.Binary
            {
                Operator: "compare" or "compare.f" or "arm64.cmp" or "arm64.fcmp"
                    or "arm64.nzcv.compare" or "arm64.nzcv.subtract",
                Left: var binaryLeft,
                Right: var binaryRight
            }:
                left = binaryLeft;
                right = binaryRight;
                return true;
            case SemanticExpression.RuntimeIntrinsic
            {
                Name: "compare" or "compare.f" or "ssa.floatcompare"
                    or "arm64.cmp" or "arm64.fcmp"
                    or "arm64.nzcv.compare" or "arm64.nzcv.subtract",
                Arguments: [var first, var second]
            }:
                left = first;
                right = second;
                return true;
            default:
                left = null!;
                right = null!;
                return false;
        }
    }

    /// <summary>
    /// 表带非零起点（<c>switch (v)</c> 的 case 从 lo 开始）时，索引是 <c>v - lo</c>。
    /// 左式剥开正好是这次减法就把 selector 升回 <c>v</c>，case 用原值；否则保持索引。
    /// </summary>
    private static (SemanticExpression Selector, bool Rebased) RebaseSelector(
        SemanticExpression selector,
        ResolvedJumpTable table,
        MethodIndex index)
    {
        var bias = table.Cases.Min(item => item.Case);
        if (bias == 0)
        {
            return (selector, true);
        }

        var current = PeelIntegerCast(selector);
        if (current is SemanticExpression.Local local
            && index.Definitions.TryGetValue(local.Id, out var defined))
        {
            current = PeelIntegerCast(defined);
        }

        if (current is SemanticExpression.Binary
            {
                Operator: "-" or "sub"
            } subtraction
            && ReadConstant(subtraction.Right) == bias)
        {
            return (subtraction.Left, true);
        }

        if (bias != long.MinValue
            && current is SemanticExpression.Binary
            {
                Operator: "+" or "add"
            } addition)
        {
            if (ReadConstant(addition.Right) == -bias)
            {
                return (addition.Left, true);
            }

            if (ReadConstant(addition.Left) == -bias)
            {
                return (addition.Right, true);
            }
        }

        return (selector, false);
    }

    private static SemanticExpression PeelIntegerCast(SemanticExpression expression)
    {
        var current = expression;
        while (current is SemanticExpression.Unary
            {
                Operator: "cast" or "zero_extend" or "sign_extend" or "truncate" or "copy" or "int_convert" or "uint_convert",
                Type: TypeConstraint.Integer,
                Operand: var inner
            })
        {
            current = inner;
        }

        return current;
    }

    /// <summary>沿只含一条 <c>goto</c> 的空块解析到最终目标。</summary>
    private static int ResolveThrough(
        int blockId,
        IReadOnlyDictionary<int, SemanticBlock> blocks)
    {
        var current = blockId;
        var visited = new HashSet<int>();
        while (visited.Add(current)
            && blocks.TryGetValue(current, out var block)
            && block.Statements.Length == 1
            && block.Statements[0] is SemanticStatement.Branch jump)
        {
            current = jump.TargetBlock;
        }

        return current;
    }

    private static long? ReadConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant constant
            ? constant.Value switch
            {
                long number => number,
                int number => number,
                ulong number when number <= long.MaxValue => (long)number,
                uint number => number,
                short number => number,
                byte number => number,
                sbyte number => number,
                _ => null
            }
            : null;
}
