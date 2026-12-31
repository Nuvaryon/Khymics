using System.Collections.Immutable;
using Khymics.Decompiler.Evidence;
using Khymics.Decompiler.Ir;
using Khymics.Decompiler.Model;

namespace Khymics.Decompiler.Semantics;

public sealed record ConditionCodeFoldingResult(SemanticMethod Method, int Folded);

/// <summary>
/// 把 ARM64 的"比较写 NZCV、分支读 NZCV"两步合回一个比较表达式。
///
/// 机器层面 <c>cmp x0, x1</c> + <c>b.ge</c> 是两条指令，直译出来就是
/// <c>arm64.condition.ge(compare(x0, x1))</c>：既读不懂，也没法参与后面的类型推断。
/// 源码里它本来只是 <c>x0 &gt;= x1</c>。Ghidra 在 p-code 层就没有条件码这一层
/// （<c>INT_SLESS</c> 之类直接产出布尔），我们的机器 IR 保留了 NZCV 以便照实记录，
/// 于是折叠这件事必须显式做一次。
///
/// 有符号/无符号由条件码本身给出（<c>lt/ge</c> 有符号、<c>lo/hs</c> 无符号），这是比
/// 寄存器宽度更硬的类型证据，顺手把它记在比较运算符上。溢出类条件码（vs/vc）没有对应的
/// 比较语义，保持原样。
/// </summary>
public static class ConditionCodeFolding
{
    private sealed class Counter
    {
        public int Value { get; set; }

        /// <summary>
        /// 只赋过一次值、且赋的就是一次比较的局部。ARM64 常把 <c>cmp</c> 的结果放进一个
        /// NZCV 值再由分支读走，中间隔着别的语句时表达式代入不会发生，折叠就看不到那次比较。
        /// 顺着定义查一层，条件才折得出来。
        /// </summary>
        public Dictionary<int, SemanticExpression> Comparisons { get; init; } = [];

        /// <summary>
        /// 单赋值局部的定义。Unity 的 <c>op_Inequality</c> 结果是 0/1，常常先写进
        /// 一个整数局部再 <c>&amp; 1</c>；类型还不是 bool 时要顺着定义才能认出。
        /// </summary>
        public Dictionary<int, SemanticExpression> Definitions { get; init; } = [];

        /// <summary>
        /// 每次赋值都是 0/1 的多赋值局部（φ 汇合的 <c>flag = count &gt; 0</c> 与 <c>flag = 0</c>）：值只有 0 / 1。
        /// </summary>
        public HashSet<int> BooleanLocals { get; set; } = [];

        /// <summary>CoreLib assembly name for this method (mscorlib.dll or System.Private.CoreLib.dll).</summary>
        public string CoreLib { get; init; } = "mscorlib.dll";

        /// <summary>
        /// 当前块里走到这一句为止、最近一次「赋成比较」的局部。
        ///
        /// NZCV 在机器层是同一个标志寄存器，SSA 若没给每次 <c>cmp</c> 换号，
        /// 一个方法里会看到同一个局部被赋两次（稠密 switch 的上界比较，和后面
        /// 毫不相干的 <c>fcmp</c>）。全局「只赋一次」就认不出任何一次。
        /// 同块里 <c>cmp; b.cond</c> 的到达定义是唯一的，按块内顺序记下来就能折。
        /// </summary>
        public Dictionary<int, SemanticExpression> Reaching { get; } = [];

        /// <summary>
        /// 本块里 <c>v = v - k</c>（步长与那一句的证据）。<c>subs v, v, #k</c> 的标志描述的是改写前的 v 与 k 之差，
        /// 但 φ 合并后标志操作数和结果共用一个局部，照读就成了新的 v 与 k 比。
        /// </summary>
        public Dictionary<int, (long Step, EvidenceSet Evidence)> SelfSubtract { get; } = [];

        /// <summary>
        /// 本块里 <c>v = v + other</c>（另一加数与那一句的证据）。<c>adds v, v, other</c> 后，
        /// v 已经是回绕后的和，无符号进位就是 <c>(uW)v &lt; (uW)other</c>，而不是再加一次 other。
        /// </summary>
        public Dictionary<int, (SemanticExpression Other, EvidenceSet Evidence)> SelfAdd { get; } = [];

        /// <summary>
        /// 本块里比较之后、读标志之前操作数被改写、又说不清改写前的值的标志局部：标志是比较那一刻的快照，
        /// 读点上再写一遍比较读到的是新值。这些读点不折（也不退回全局的唯一比较 / 单赋值定义）。
        /// </summary>
        public HashSet<int> Stale { get; } = [];

        /// <summary>由 <see cref="NoteOperandRewrite"/> 逆算过改写前值的标志局部：其合成的 <c>(x ± k)</c> 允许向常数侧归并。</summary>
        public HashSet<int> RebasedFlags { get; } = [];
    }

    private static readonly Dictionary<string, string> SignedOperators = new()
    {
        ["eq"] = "==",
        ["ne"] = "!=",
        ["lt"] = "<",
        ["le"] = "<=",
        ["gt"] = ">",
        ["ge"] = ">="
    };

    /// <summary>
    /// 无符号条件码折出的仍是普通比较运算符：符号性属于操作数的类型（
    /// <see cref="TypeConstraint.Integer.Signedness"/>），不属于运算符。把它编进运算符名
    /// 只会让发射端退回 <c>Il2CppIntrinsics.Binary</c>，读起来反而更远离源码。
    /// </summary>
    private static readonly Dictionary<string, string> UnsignedOperators = new()
    {
        ["eq"] = "==",
        ["ne"] = "!=",
        ["lo"] = "<",
        ["cc"] = "<",
        ["ls"] = "<=",
        ["hi"] = ">",
        ["hs"] = ">=",
        ["cs"] = ">="
    };

    /// <summary>
    /// 会把 NZCV 写成"两个数之差"的那些名字。<c>cmp</c> 本身就是丢掉结果的减法，
    /// <c>subs</c> 除了写标志还留下差值——读标志的一侧两者完全一样，条件码的含义也一样。
    /// </summary>
    private static readonly string[] CompareNames =
    [
        "compare",
        "compare.f",
        "ssa.floatcompare",
        "arm64.cmp",
        "arm64.fcmp",
        "arm64.nzcv.subtract",
        "arm64.nzcv.compare"
    ];

    public static ConditionCodeFoldingResult Apply(SemanticMethod method)
    {
        ArgumentNullException.ThrowIfNull(method);
        var original = method;
        var joined = new Counter();
        method = FoldJoinedFlagLocals(method, joined);
        var result = new SemanticMethod(
            method.Method,
            method.IsStatic,
            method.ReturnType,
            method.Parameters)
        {
            EntryBlockId = method.EntryBlockId
        };
        var folded = new Counter
        {
            CoreLib = SemanticLayoutHelper.CoreLibAssembly(method),
            Comparisons = Comparisons(method),
            Definitions = SemanticDefinitions.Collect(method)
        };
        folded.BooleanLocals = BooleanLocals(method, folded);
        folded.Value = joined.Value;
        foreach (var block in method.Blocks)
        {
            folded.Reaching.Clear();
            folded.SelfSubtract.Clear();
            folded.SelfAdd.Clear();
            folded.Stale.Clear();
            folded.RebasedFlags.Clear();
            var statements = ImmutableArray.CreateBuilder<SemanticStatement>(
                block.Statements.Length);
            foreach (var statement in block.Statements)
            {
                var rewritten = Rewrite(statement, folded);
                NoteOperandRewrite(rewritten, folded);
                NoteReachingCompare(rewritten, folded);
                NoteSelfSubtract(rewritten, folded);
                NoteSelfAdd(rewritten, folded);
                statements.Add(rewritten);
            }

            result.AddBlock(new SemanticBlock(
                block.Id,
                statements.MoveToImmutable(),
                block.ExceptionSuccessors));
        }

        result.CopyMetadataFrom(method);
        // 主循环里判成过期的标志（比较之后、读标志之前操作数被改写，LanguageSourceData.GetLanguageIndex 的
        // `cmp w0, w20; csel w20, w0, w20, gt; b.gt`）读点上折不得；标志本来就是比较那一刻的快照，在比较那一句收成布尔局部：
        // `flag = num3 > num; num = Math.Max(num, num3); if (flag) …`。读点各用同一个条件码、局部别无他用时才收。
        var materialized = FoldJoinedFlagLocals(result, folded, minimumDefinitions: 1);
        if (folded.Value == 0)
        {
            return new ConditionCodeFoldingResult(original, 0);
        }

        foreach (var diagnostic in method.Diagnostics.Items)
        {
            materialized.Diagnostics.Add(diagnostic);
        }

        return new ConditionCodeFoldingResult(materialized, folded.Value);
    }

    /// <summary>
    /// 同一个 NZCV 局部在两个前驱里各 <c>cmp</c> 一次，汇合后才读条件码。
    /// 单赋值表看不到它。两条定义都是比较、每个读点又是同一个条件码时，
    /// 把各定义收成比较，读点直接用这个布尔局部。
    /// <paramref name="minimumDefinitions"/> 为 1 时只有一处定义的也收（主循环折不了的过期标志，见 Apply）。
    /// </summary>
    private static SemanticMethod FoldJoinedFlagLocals(SemanticMethod method, Counter folded, int minimumDefinitions = 2)
    {
        var definitions = new Dictionary<int, List<SemanticExpression>>();
        var rejected = new HashSet<int>();
        var codes = new Dictionary<int, (string Code, TypeConstraint Type)>();
        // 标志局部之间的拷贝（汇合前一臂把另一颗标志原样搬过来：`nzcv' = nzcv`，juice LevelManager.GetIngredients）：
        // 不算非比较的定义、也不算别的读，按拷贝连成一组再整组判。
        var copies = new List<(int Target, int Source)>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                if (!definitions.TryGetValue(local.Id, out var values))
                {
                    values = [];
                    definitions[local.Id] = values;
                }

                if (assign.Value is SemanticExpression.Local { Id: var source } && source != local.Id)
                {
                    copies.Add((local.Id, source));
                    values.Add(assign.Value);
                    continue;
                }

                if (Operands(assign.Value) is ({ } left, { } right) && left is not null && right is not null
                    || IsResultFlags(assign.Value)
                    || IsConditionalCompare(assign.Value))
                {
                    values.Add(assign.Value);
                }
                else
                {
                    rejected.Add(local.Id);
                }
            }

            NoteFlagUses(statement, codes, rejected);
        }

        // 经拷贝连起来的一组：一颗被拒整组拒，读点的条件码要一致，一致就给组里每一颗。没有拷贝的局部各自一组，照旧。
        var groups = new List<List<int>>();
        if (copies.Count > 0)
        {
            var group = new Dictionary<int, int>();
            int Find(int id)
            {
                while (group.TryGetValue(id, out var up) && up != id)
                {
                    id = up;
                }

                return id;
            }

            foreach (var (target, source) in copies)
            {
                var (a, b) = (Find(target), Find(source));
                group.TryAdd(a, a);
                group.TryAdd(b, b);
                if (a != b)
                {
                    group[a] = b;
                }
            }

            foreach (var members in group.Keys.ToList().GroupBy(Find))
            {
                var ids = members.ToList();
                var groupCodes = ids.Where(codes.ContainsKey).Select(id => codes[id]).ToList();
                if (ids.Any(rejected.Contains)
                    || ids.Any(id => !definitions.ContainsKey(id))
                    || groupCodes.Count == 0
                    || groupCodes.Any(code => code.Code != groupCodes[0].Code))
                {
                    rejected.UnionWith(ids);
                    continue;
                }

                foreach (var id in ids)
                {
                    codes[id] = groupCodes[0];
                }

                groups.Add(ids);
            }
        }

        var groupOf = groups.SelectMany(ids => ids.Select(id => (id, ids))).ToDictionary(entry => entry.id, entry => entry.ids);
        var chosen = definitions
            .Where(entry => (groupOf.TryGetValue(entry.Key, out var ids) ? ids.Sum(id => definitions[id].Count) : entry.Value.Count) >= minimumDefinitions
                && !rejected.Contains(entry.Key)
                && codes.ContainsKey(entry.Key)
                && (RelationOperator(codes[entry.Key].Code) is not null || codes[entry.Key].Code is "mi" or "pl" or "vs" or "vc")
                && entry.Value.All(value => !IsResultFlags(value)
                    || ResultFlagsTruth(codes[entry.Key].Code, codes[entry.Key].Type, value, value.Evidence) is not null))
            .Select(entry => entry.Key)
            .ToHashSet();
        // 一组要么整组改成布尔，要么都不动：拷贝两头一个布尔一个标志就错了。
        foreach (var ids in groups.Where(ids => !ids.All(chosen.Contains)))
        {
            chosen.ExceptWith(ids);
        }

        if (chosen.Count == 0)
        {
            return method;
        }

        var replaced = SemanticExpressionMap.Map(method, expression =>
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: var carryName,
                    Arguments: [var lhs, var rhs, SemanticExpression.Local carryFlag]
                } carryIntrinsic
                && CarryFlagCode(carryName) is { } carryCode
                && chosen.Contains(carryFlag.Id)
                && codes[carryFlag.Id].Code == carryCode)
            {
                folded.Value++;
                return BuildCarryArithmetic(
                    carryCode == "cs",
                    lhs,
                    rhs,
                    carryFlag with { Type = codes[carryFlag.Id].Type },
                    carryIntrinsic.Type,
                    carryIntrinsic.Evidence);
            }

            if (expression is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: var name,
                    Arguments: [SemanticExpression.Local flag]
                } intrinsic
                || !name.StartsWith("arm64.condition.", StringComparison.Ordinal)
                || !chosen.Contains(flag.Id)
                || name["arm64.condition.".Length..] != codes[flag.Id].Code)
            {
                return expression;
            }

            folded.Value++;
            return flag with { Type = intrinsic.Type };
        });

        var rewritten = new Dictionary<int, SemanticBlock>();
        foreach (var block in replaced.Blocks)
        {
            var changed = false;
            var statements = block.Statements.ToBuilder();
            for (var index = 0; index < statements.Count; index++)
            {
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local flagTarget,
                        Value: var produced
                    } resultAssign
                    && chosen.Contains(flagTarget.Id)
                    && IsResultFlags(produced)
                    && ResultFlagsTruth(codes[flagTarget.Id].Code, codes[flagTarget.Id].Type, produced, resultAssign.Evidence) is { } truth)
                {
                    statements[index] = resultAssign with { Value = truth };
                    changed = true;
                    folded.Value++;
                    continue;
                }

                // 组里的拷贝照拷，拷的已经是布尔。
                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local copyTarget,
                        Value: SemanticExpression.Local copySource
                    } copy
                    && chosen.Contains(copyTarget.Id)
                    && chosen.Contains(copySource.Id))
                {
                    var boolean = codes[copyTarget.Id].Type;
                    statements[index] = copy with { Target = copyTarget with { Type = boolean }, Value = copySource with { Type = boolean } };
                    changed = true;
                    continue;
                }

                if (statements[index] is SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local conditionalTarget,
                        Value: var conditionalFlags
                    } conditionalAssign
                    && chosen.Contains(conditionalTarget.Id)
                    && IsConditionalCompare(conditionalFlags)
                    && TryFoldConditionCode(
                        new SemanticExpression.RuntimeIntrinsic(
                            "arm64.condition." + codes[conditionalTarget.Id].Code,
                            [conditionalFlags],
                            codes[conditionalTarget.Id].Type,
                            conditionalAssign.Evidence),
                        folded) is { } distributedFlags)
                {
                    statements[index] = conditionalAssign with { Value = distributedFlags };
                    changed = true;
                    continue;
                }

                if (statements[index] is not SemanticStatement.Assign
                    {
                        Target: SemanticExpression.Local target,
                        Value: var value
                    } assign
                    || !chosen.Contains(target.Id)
                    || Operands(value) is not ({ } left, { } right))
                {
                    continue;
                }

                var targetCode = codes[target.Id].Code;
                if (IsFloatCompare(value, left, right))
                {
                    // fcmp 的无序结果要按 NZCV 精确译（见 FloatRelation），译不了的不折。
                    if (FloatRelation(targetCode, left, right, codes[target.Id].Type, assign.Evidence, folded.CoreLib) is not { } relation)
                    {
                        continue;
                    }

                    statements[index] = assign with { Value = relation };
                    changed = true;
                    folded.Value++;
                    continue;
                }

                if (targetCode is "mi" or "pl")
                {
                    statements[index] = assign with
                    {
                        Value = SignBitRelation(targetCode, left, right, rebased: false, codes[target.Id].Type, assign.Evidence)
                    };
                    changed = true;
                    folded.Value++;
                    continue;
                }

                if (RelationOperator(targetCode) is not { } op)
                {
                    continue;
                }

                // 降层把 hs / lo 规范成了 cs / cc（同一个条件码）：别名也是无符号比较，与嵌套条件那条路一致。
                var (typedLeft, typedRight) = IsUnsignedRelation(codes[target.Id].Code)
                    ? (WithUnsignedType(left, UnsignedCompareWidth(left, right)),
                        WithUnsignedType(right, UnsignedCompareWidth(left, right)))
                    : IsSignedRelation(codes[target.Id].Code)
                        ? (WithSignedConstant(left, right), WithSignedConstant(right, left))
                        : IsEquality(codes[target.Id].Code)
                            ? (WithSignedConstantBeside(left, right), WithSignedConstantBeside(right, left))
                            : (left, right);
                statements[index] = assign with
                {
                    Value = new SemanticExpression.Binary(
                        op,
                        typedLeft,
                        typedRight,
                        codes[target.Id].Type,
                        assign.Evidence)
                };
                changed = true;
                folded.Value++;
            }

            if (changed)
            {
                rewritten[block.Id] = new SemanticBlock(
                    block.Id,
                    statements.ToImmutable(),
                    block.ExceptionSuccessors);
            }
        }

        return rewritten.Count == 0
            ? replaced
            : SemanticReachability.KeepReachable(replaced, rewritten);
    }

    private static void NoteFlagUses(
        SemanticStatement statement,
        Dictionary<int, (string Code, TypeConstraint Type)> codes,
        HashSet<int> rejected)
    {
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: var name,
                    Arguments: [SemanticExpression.Local flag]
                }
                && name.StartsWith("arm64.condition.", StringComparison.Ordinal))
            {
                var code = name["arm64.condition.".Length..];
                if (codes.TryGetValue(flag.Id, out var previous) && previous.Code != code)
                {
                    rejected.Add(flag.Id);
                }
                else
                {
                    codes[flag.Id] = (code, expression.Type);
                }

                continue;
            }

            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: var carryName,
                    Arguments: [_, _, SemanticExpression.Local carryFlag]
                }
                && CarryFlagCode(carryName) is { } carryCode)
            {
                var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, expression.Evidence);
                if (codes.TryGetValue(carryFlag.Id, out var previous) && previous.Code != carryCode)
                {
                    rejected.Add(carryFlag.Id);
                }
                else
                {
                    codes[carryFlag.Id] = (carryCode, boolType);
                }

                continue;
            }
        }

        // 裸局部出现在条件码实参和赋值目标之外，就是别的读，不能改定义。
        foreach (var expression in SemanticExpressionWalk.All(statement))
        {
            if (expression is SemanticExpression.RuntimeIntrinsic
                {
                    Name: var name,
                    Arguments: [SemanticExpression.Local]
                }
                && name.StartsWith("arm64.condition.", StringComparison.Ordinal))
            {
                continue;
            }

            if (expression is not SemanticExpression.Local local)
            {
                continue;
            }

            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target }
                && target.Id == local.Id
                && ReferenceEquals(expression, target))
            {
                continue;
            }

            // 局部到局部的拷贝：两头按拷贝连成一组另判（FoldJoinedFlagLocals），不算别的读。
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local copyTarget, Value: SemanticExpression.Local copied }
                && copyTarget.Id != copied.Id
                && ReferenceEquals(expression, copied))
            {
                continue;
            }

            // 条件码实参和赋值目标都跳过了。剩下的是别的读。
            var usedAsFlag = false;
            foreach (var parent in SemanticExpressionWalk.All(statement))
            {
                if (parent is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: var parentName,
                        Arguments: [SemanticExpression.Local flag]
                    }
                    && parentName.StartsWith("arm64.condition.", StringComparison.Ordinal)
                    && flag.Id == local.Id
                    && ReferenceEquals(flag, local))
                {
                    usedAsFlag = true;
                }
                else if (parent is SemanticExpression.RuntimeIntrinsic
                    {
                        Name: var parentCarryName,
                        Arguments: [_, _, SemanticExpression.Local parentCarryFlag]
                    }
                    && CarryFlagCode(parentCarryName) is not null
                    && parentCarryFlag.Id == local.Id
                    && ReferenceEquals(parentCarryFlag, local))
                {
                    usedAsFlag = true;
                }
            }

            if (!usedAsFlag
                && !(statement is SemanticStatement.Assign { Target: SemanticExpression.Local assigned }
                    && assigned.Id == local.Id))
            {
                rejected.Add(local.Id);
            }
        }
    }

    private static string? RelationOperator(string condition) =>
        SignedOperators.TryGetValue(condition, out var signed)
            ? signed
            : UnsignedOperators.GetValueOrDefault(condition);

    /// <summary>
    /// 可以顺着查的比较定义。多处赋值的局部不算——那时定义点是哪一条要看控制流。
    /// 比较的两个操作数会被复制到每个读标志的地方，所以被读多次时只接受简单操作数：
    /// 局部、参数、常量的组合复制多份没有代价也没有副作用。
    /// </summary>
    private static Dictionary<int, SemanticExpression> Comparisons(SemanticMethod method)
    {
        var uses = new Dictionary<int, int>();
        var assignments = new Dictionary<int, int>();
        var candidates = new Dictionary<int, SemanticExpression>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            SemanticSubstitution.CountUses(statement, uses);
            if (statement is not SemanticStatement.Assign
                {
                    Target: SemanticExpression.Local local
                } assign)
            {
                continue;
            }

            assignments[local.Id] = assignments.GetValueOrDefault(local.Id) + 1;
            if (Operands(assign.Value) is { Left: not null, Right: not null } || IsConditionalCompare(assign.Value))
            {
                candidates[local.Id] = assign.Value;
            }
        }

        return candidates
            .Where(entry => assignments[entry.Key] == 1
                && (uses.GetValueOrDefault(entry.Key) <= 1
                    || !IsConditionalCompare(entry.Value)
                    && IsSimple(Operands(entry.Value).Left!)
                    && IsSimple(Operands(entry.Value).Right!)))
            .ToDictionary(entry => entry.Key, entry => entry.Value);
    }

    /// <summary><c>ccmp</c>：条件成立就比较，否则把 NZCV 立即数写进标志。读标志的一侧把条件码分配进两臂（<see cref="TryFoldConditionCode"/>）。</summary>
    private static bool IsConditionalCompare(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" or "cselect", Arguments: [_, var compared, var otherwise] }
        && Operands(compared) is { Left: not null, Right: not null }
        && IsLiteral(otherwise, out var nzcv)
        && nzcv is >= 0 and <= 15;

    /// <summary>
    /// 记下本块里最近一次比较赋值；赋成别的东西就把到达定义清掉，避免读到过期标志。
    /// </summary>
    private static void NoteReachingCompare(SemanticStatement statement, Counter folded)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local
            } assign)
        {
            return;
        }

        if (Operands(assign.Value) is { Left: not null, Right: not null } || IsResultFlags(assign.Value) || IsConditionalCompare(assign.Value))
        {
            folded.Reaching[local.Id] = assign.Value;
            folded.Stale.Remove(local.Id);
            folded.RebasedFlags.Remove(local.Id);
            return;
        }

        folded.Reaching.Remove(local.Id);
        folded.RebasedFlags.Remove(local.Id);
    }

    /// <summary>
    /// 比较之后、读标志之前改写了比较读到的东西（Car.UpdateUpgrades 的 <c>cmp x24, #0; sub x24, x24, #1; b.gt</c>：φ 合并后比较与自减共用一个局部名，
    /// 照搬比较就成了测自减之后的值，<c>for (i = n - 1; i &gt;= 0; i--)</c> 少走 i = 0 那一圈）。标志是比较那一刻的快照：
    /// <list type="bullet">
    /// <item>局部被 <c>v = v ± k</c> 改写：比较里的 v 换成 <c>v ∓ k</c>，就是改写前的值（按位宽取模也相等）；</item>
    /// <item>局部被别的写法改写：说不清旧值，这次比较作废；</item>
    /// <item>写了比较里读到的字段（同名）/ 数组元素，或一次未知存储而比较里有读内存：同样作废。</item>
    /// </list>
    /// 调用会冲掉 NZCV，比较与读标志之间不会有调用。
    /// </summary>
    private static void NoteOperandRewrite(SemanticStatement statement, Counter folded)
    {
        if (folded.Reaching.Count == 0)
        {
            return;
        }

        foreach (var (flags, compare) in folded.Reaching.ToList())
        {
            var nodes = SemanticExpressionWalk.All(compare).ToList();
            switch (statement)
            {
                case SemanticStatement.Assign { Target: SemanticExpression.Local written, Value: var value }
                    when written.Id != flags
                        && nodes.Any(node => node is SemanticExpression.Local { Id: var id } && id == written.Id):
                    if (Inverse(written, value) is { } before)
                    {
                        folded.Reaching[flags] = SemanticExpressionMap.Map(
                            compare,
                            node => node is SemanticExpression.Local { Id: var id } && id == written.Id ? before : node);
                        folded.RebasedFlags.Add(flags);
                    }
                    else
                    {
                        folded.Reaching.Remove(flags);
                        folded.Stale.Add(flags);
                    }

                    break;
                case SemanticStatement.Assign { Target: SemanticExpression.Field field }
                    when nodes.Any(node => node is SemanticExpression.Field read && read.Key.Name == field.Key.Name):
                case SemanticStatement.Assign { Target: SemanticExpression.ArrayElement }
                    when nodes.Any(node => node is SemanticExpression.ArrayElement):
                case SemanticStatement.StoreIntrinsic
                    when nodes.Any(node => node is SemanticExpression.Field or SemanticExpression.ArrayElement
                        || node is SemanticExpression.RuntimeIntrinsic { Name: var load } && load.StartsWith("load.", StringComparison.Ordinal)):
                    folded.Reaching.Remove(flags);
                    folded.Stale.Add(flags);
                    break;
            }
        }
    }

    /// <summary><c>v = v - k</c> / <c>v = v + k</c>（k 是常量）：改写前的 v 是 <c>v + k</c> / <c>v - k</c>。别的改写返回 null。</summary>
    private static SemanticExpression? Inverse(SemanticExpression.Local written, SemanticExpression value)
    {
        if (value is not SemanticExpression.Binary { Operator: "-" or "subtract" or "+" or "add" } step
            || !SemanticConstants.TryInt64(step.Right, out _) && !SemanticConstants.TryInt64(step.Left, out _))
        {
            return null;
        }

        var (operand, constant) = step.Left is SemanticExpression.Local { Id: var left } && left == written.Id
            ? (step.Left, step.Right)
            : step.Operator is "+" or "add" && step.Right is SemanticExpression.Local { Id: var right } && right == written.Id
                ? (step.Right, step.Left)
                : (null, null);
        if (operand is null || constant is null || !SemanticConstants.TryInt64(constant, out _))
        {
            return null;
        }

        return new SemanticExpression.Binary(
            step.Operator is "-" or "subtract" ? "+" : "-",
            written,
            constant,
            written.Type,
            step.Evidence);
    }

    /// <summary>
    /// <c>subs x, x, #k</c> 降成 <c>x = x - k; nzcv = subtract(x, k)</c>：机器层两个输出读的都是改写前的 x，web 合并之后标志那句读到的是新值
    /// （RFCustom.GetCustomBoundPoints 的 <c>subs w21, w21, #1; b.pl</c> 原来读成 <c>x21 &gt;= 1</c>，<c>for (i = n - 1; i &gt;= 0; i--)</c> 少走 i = 0）。
    /// 标志那句与前面那句自减出自同一条指令（证据地址相同）时，比较里的 x 换回改写前的 <c>x + k</c>：所有条件码都按差值（新的 x）相对 0 读
    /// （常数归并之后是 <c>x &gt;= 0</c>、<c>x != 0</c>），无符号码按模运算也精确。分开的 <c>sub</c> 与 <c>cmp x, #k</c> 地址不同，读的确实是新值，不动。
    /// </summary>
    private static SemanticExpression? RebasedSubtract(SemanticExpression flags, SemanticExpression left, SemanticExpression right, Counter folded) =>
        flags is SemanticExpression.RuntimeIntrinsic { Name: "arm64.nzcv.subtract" } subtract
        && left is SemanticExpression.Local operand
        && folded.SelfSubtract.TryGetValue(operand.Id, out var update)
        && SemanticConstants.TryInt64(right, out var step)
        && step == update.Step
        && SameInstruction(update.Evidence, subtract.Evidence)
            ? new SemanticExpression.Binary("+", operand, right, operand.Type, operand.Evidence)
            : null;

    private static bool SameInstruction(EvidenceSet left, EvidenceSet right)
    {
        var addresses = left.Items.Select(item => item.AddressStart).OfType<ulong>().ToHashSet();
        return addresses.Count > 0 && right.Items.Any(item => item.AddressStart is { } address && addresses.Contains(address));
    }

    /// <summary>
    /// <c>subs x, x, #k</c> 先写成 <c>x = x - k</c>，标志仍引用合并后的同一个 x（见 <see cref="RebasedSubtract"/>）。
    /// </summary>
    private static void NoteSelfSubtract(SemanticStatement statement, Counter folded)
    {
        if (statement is not SemanticStatement.Assign
            {
                Target: SemanticExpression.Local local,
                Value: SemanticExpression.Binary { Operator: "-" or "subtract" } binary
            }
            || binary.Left is not SemanticExpression.Local source
            || source.Id != local.Id
            || !SemanticConstants.TryInt64(binary.Right, out var step)
            || step == 0)
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local overwritten })
            {
                folded.SelfSubtract.Remove(overwritten.Id);
            }

            return;
        }

        folded.SelfSubtract[local.Id] = (step, statement.Evidence);
    }

    private static void NoteSelfAdd(SemanticStatement statement, Counter folded)
    {
        if (statement is not SemanticStatement.Assign { Target: SemanticExpression.Local local } assign)
        {
            return;
        }

        if (assign.Value is SemanticExpression.Binary { Operator: "+" or "add" } binary)
        {
            if (binary.Left is SemanticExpression.Local left && left.Id == local.Id
                && !(binary.Right is SemanticExpression.Local sameRight && sameRight.Id == local.Id))
            {
                folded.SelfAdd[local.Id] = (binary.Right, statement.Evidence);
                return;
            }

            if (binary.Right is SemanticExpression.Local right && right.Id == local.Id
                && !(binary.Left is SemanticExpression.Local sameLeft && sameLeft.Id == local.Id))
            {
                folded.SelfAdd[local.Id] = (binary.Left, statement.Evidence);
                return;
            }
        }

        folded.SelfAdd.Remove(local.Id);
    }

    /// <summary>
    /// 条件码读的若是局部，先看本块到达定义，再退回全局唯一比较。
    /// 标志寄存器复用时只有到达定义靠得住。
    /// </summary>
    private static SemanticExpression ResolveFlags(
        SemanticExpression flags,
        Counter folded) =>
        flags is SemanticExpression.Local local
            && !folded.Stale.Contains(local.Id)
            && (folded.Reaching.TryGetValue(local.Id, out var reaching)
                || folded.Comparisons.TryGetValue(local.Id, out reaching))
            ? reaching
            : flags;

    private static bool IsSimple(SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Local
                or SemanticExpression.Parameter
                or SemanticExpression.Constant => true,
            SemanticExpression.Unary unary => IsSimple(unary.Operand),
            SemanticExpression.Binary binary =>
                IsSimple(binary.Left) && IsSimple(binary.Right),
            // 字段读和数组元素是 load，复制到两个读标志点与先读进局部再比较等价。
            SemanticExpression.Field field =>
                field.Receiver is null || IsSimple(field.Receiver),
            SemanticExpression.ArrayElement element =>
                IsSimple(element.Array) && IsSimple(element.Index) && (element.Second is null || IsSimple(element.Second)),
            // C# 属性 getter 被内联前是 get_Xxx()；List.Count 就是这个。
            // 有用户实参的调用不复制——可能有副作用。
            SemanticExpression.Call
            {
                Arguments.Length: 0,
                Receiver: var receiver
            } call
                when (call.Method?.Name ?? call.DisplayName)
                    .StartsWith("get_", StringComparison.Ordinal) =>
                receiver is null || IsSimple(receiver),
            // 数组 Length 在没折成字段前是 load.unknown(arr, 24)。两次读同一 cmp
            // 时要把操作数复制到每个条件上，纯 load 没有副作用。
            SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments: var arguments
            } when name.StartsWith("load.", StringComparison.Ordinal)
                && arguments.All(IsSimple) => true,
            _ => false
        };

    private static SemanticStatement Rewrite(SemanticStatement statement, Counter folded)
    {
        switch (statement)
        {
            case SemanticStatement.Assign assign:
            {
                var value = Rewrite(assign.Value, folded);
                // 引用型 select 定下来了，接住它的寄存器局部也跟着定型，否则声明仍是 long。
                var target = assign.Target is SemanticExpression.Local local
                    && local.Type is TypeConstraint.Integer or TypeConstraint.Unknown
                    && value is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select", Type: TypeConstraint.ManagedReference reference }
                    && assign.Value.Type is not TypeConstraint.ManagedReference
                        ? local with { Type = reference }
                        : assign.Target;
                return assign with { Target = target, Value = value };
            }

            case SemanticStatement.Expression expression:
                return expression with { Value = Rewrite(expression.Value, folded) };
            case SemanticStatement.Return { Value: { } value } @return:
                return @return with { Value = Rewrite(value, folded) };
            case SemanticStatement.Throw thrown:
                return thrown with { Value = Rewrite(thrown.Value, folded) };
            case SemanticStatement.ConditionalBranch branch:
                return branch with { Condition = Rewrite(branch.Condition, folded) };
            case SemanticStatement.StoreIntrinsic store:
                return store with
                {
                    Arguments = [.. store.Arguments.Select(argument =>
                        Rewrite(argument, folded))]
                };
            default:
                return statement;
        }
    }

    private static SemanticExpression Rewrite(SemanticExpression expression, Counter folded)
    {
        var rewritten = RewriteChildren(expression, folded);
        // 位测试收成的 `(v & 1) == 0` 是新造的一棵：v 是 0/1 的位运算树（`tbz (a | ~b), #0`）、bool（`tbz flag, #0`）时
        // 还得按真值收一次。小方法走提前返回那条路，后面不会再有一趟条件折叠。
        if (NormalizeBitTest(rewritten) is { } test)
        {
            folded.Value++;
            return Rewrite(test, folded);
        }

        if (TryFoldBooleanBits(rewritten, folded) is { } boolean)
        {
            folded.Value++;
            return boolean;
        }

        if (TryFoldBooleanCompare(rewritten, folded) is { } compared)
        {
            folded.Value++;
            return compared;
        }

        if (TryFoldSelectTruth(rewritten) is { } selected)
        {
            folded.Value++;
            return selected;
        }

        if (TryFoldSelectCondition(rewritten, folded) is { } selectedCondition)
        {
            folded.Value++;
            return selectedCondition;
        }

        if (TryFoldSelectBoolean(rewritten, folded) is { } selectedBoolean)
        {
            folded.Value++;
            return selectedBoolean;
        }

        if (TryTypeReferenceSelect(rewritten, lookup: null, context: default) is { } typedSelect)
        {
            folded.Value++;
            return typedSelect;
        }

        if (TryFoldWidthMask(rewritten, folded) is { } masked)
        {
            folded.Value++;
            return masked;
        }

        if (TryFoldSignReinterpretedEquality(rewritten) is { } reinterpretedEq)
        {
            folded.Value++;
            return reinterpretedEq;
        }

        if (TryFoldConditionCode(rewritten, folded) is { } distributed)
        {
            return distributed;
        }

        if (TryFoldCarryArithmetic(rewritten, folded) is { } carried)
        {
            folded.Value++;
            return carried;
        }

        if (rewritten is SemanticExpression.Binary
            {
                Operator: ("<" or ">=" or "==" or "!=") and var nzcvCmpOp,
                Left: var nzcvLeft,
                Right: var nzcvRight
            } nzcvBin
            && SemanticConstants.TryInt64(nzcvRight, out var nzcvZero) && nzcvZero == 0)
        {
            var resolvedNzcv = ResolveFlags(nzcvLeft, folded);
            if (resolvedNzcv is SemanticExpression.Local nzcvLoc
                && !folded.Stale.Contains(nzcvLoc.Id)
                && folded.Definitions.TryGetValue(nzcvLoc.Id, out var nzcvDef))
            {
                resolvedNzcv = nzcvDef;
            }

            if (resolvedNzcv is SemanticExpression.RuntimeIntrinsic
                {
                    Name: "arm64.nzcv.and",
                    Arguments: [var andL, var andR]
                } nzcvAnd)
            {
                var andWidth = nzcvLeft.Type is TypeConstraint.Integer { Width: <= 32 }
                    || andL.Type is TypeConstraint.Integer { Width: <= 32 }
                    || andR.Type is TypeConstraint.Integer { Width: <= 32 }
                    ? 32
                    : 64;
                var signedAndType = new TypeConstraint.Integer(andWidth, Signedness.Signed, nzcvBin.Evidence);
                SemanticExpression bitAnd = new SemanticExpression.Binary("&", andL, andR, signedAndType, nzcvAnd.Evidence);
                if (nzcvCmpOp is "<" or ">=")
                {
                    bitAnd = new SemanticExpression.Unary("cast", bitAnd, signedAndType, nzcvBin.Evidence);
                }

                folded.Value++;
                return new SemanticExpression.Binary(
                    nzcvCmpOp,
                    bitAnd,
                    new SemanticExpression.Constant(andWidth == 32 ? 0 : 0L, signedAndType, nzcvBin.Evidence),
                    nzcvBin.Type,
                    nzcvBin.Evidence);
            }
        }

        if (rewritten is not SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments.Length: 1
            } intrinsic
            || !name.StartsWith("arm64.condition.", StringComparison.Ordinal))
        {
            return rewritten;
        }

        var condition = name["arm64.condition.".Length..];
        var flags = ResolveFlags(intrinsic.Arguments[0], folded);
        if (flags is SemanticExpression.Local flagLocal
            && !folded.Stale.Contains(flagLocal.Id)
            && folded.Definitions.TryGetValue(flagLocal.Id, out var defined))
        {
            flags = defined;
        }

        if (TryFoldBitTest(condition, flags, intrinsic) is { } tested)
        {
            folded.Value++;
            return tested;
        }

        if (TryFoldResultFlags(condition, flags, intrinsic, folded) is { } fromResult)
        {
            folded.Value++;
            return fromResult;
        }

        var (left, right) = Operands(flags);
        if (left is null || right is null)
        {
            return rewritten;
        }

        var floating = IsFloatCompare(flags, left, right);
        if (floating && FloatRelation(condition, left, right, intrinsic, folded.CoreLib) is var floatRelation)
        {
            if (floatRelation is null)
            {
                return rewritten;
            }

            folded.Value++;
            return floatRelation;
        }

        // subs x, x, #k：标志与前面那句自减出自同一条指令时，比较里的 x 是改写前的 x + k（见 RebasedSubtract）。
        var rebased = false;
        if (RebasedSubtract(flags, left, right, folded) is { } before)
        {
            left = before;
            rebased = true;
        }

        // ARM64 的 mi (N==1) / pl (N==0) 仅测模差 (left - right) 的符号位（忽略 V 溢出），
        // 只有 right == 0 或 RebasedSubtract 的 (x + k) - k 化简为 x 时才等价于直接 < / >= 比较；
        // 一般情形（b != 0）必须保留 (left - right) < 0 / (left - right) >= 0 以保证有符号回绕语义。
        if (condition is "mi" or "pl")
        {
            folded.Value++;
            var ev = intrinsic.Evidence.Union(intrinsic.Arguments[0].Evidence);
            return SignBitRelation(condition, left, right, rebased, intrinsic.Type, ev);
        }

        var @operator = SignedOperators.TryGetValue(condition, out var signed)
            ? signed
            : UnsignedOperators.GetValueOrDefault(condition);
        if (@operator is null)
        {
            if (condition is "vs" or "vc"
                && TryFoldSignedOverflow(condition == "vs", left, right, flags, intrinsic) is { } overflowCheck)
            {
                folded.Value++;
                return overflowCheck;
            }

            return rewritten;
        }

        folded.Value++;
        // lo/hi/ls/hs 是无符号。C# 关系运算默认有符号，不记下这一点
        // 就会把 `(uint)(x - lo) > span` 写成 `x - lo > span`，小于 lo 的 x 语义反了。
        // eq/ne 两边都有，不改操作数。
        if (IsUnsignedRelation(condition))
        {
            var width = UnsignedCompareWidth(left, right);
            left = WithUnsignedType(left, width);
            right = WithUnsignedType(right, width);
        }
        else if (IsSignedRelation(condition))
        {
            (left, right) = (WithSignedConstant(left, right), WithSignedConstant(right, left));
        }
        else if (IsEquality(condition))
        {
            (left, right) = (WithSignedConstantBeside(left, right), WithSignedConstantBeside(right, left));
        }

        var relation = new SemanticExpression.Binary(
            @operator,
            left,
            right,
            intrinsic.Type,
            intrinsic.Evidence.Union(intrinsic.Arguments[0].Evidence));
        var allowOrderingFold = rebased
            || intrinsic.Arguments[0] is SemanticExpression.Local flagIdLocal && folded.RebasedFlags.Contains(flagIdLocal.Id);
        return FoldConstantCompare(relation)
            ?? (IsUnsignedRelation(condition) ? relation : FoldOffsetCompare(relation, allowOrderingFold));
    }

    /// <summary>
    /// ARM64 溢出标志 <c>vs</c>（V == 1）/ <c>vc</c>（V == 0）：
    /// 来自 <c>cmn/adds a, b</c>（同指令降层成 <c>compare(a, -b)</c>）时按有符号加法 <c>a + b</c> 精确判定溢出（含 <c>b == int.MinValue</c>），
    /// 来自 <c>cmp/subs a, b</c>（含不同指令求负的 <c>cmp a, (-b)</c>）时按有符号减法 <c>a - b</c> 精确判定溢出。
    /// 操作数显式按目标宽度转为有符号整数，避免 uint / long 混入 32 位有符号溢出比较。
    /// </summary>
    private static SemanticExpression? TryFoldSignedOverflow(
        bool overflowSet,
        SemanticExpression left,
        SemanticExpression right,
        SemanticExpression flags,
        SemanticExpression.RuntimeIntrinsic intrinsic,
        bool forceAddition = false)
    {
        var isAddition = forceAddition;
        var a = left;
        var b = right;
        if (!isAddition
            && right is SemanticExpression.Unary { Operator: "-", Operand: var negated }
            && (!HasInstructionAddress(flags.Evidence)
                || !HasInstructionAddress(right.Evidence)
                || SameInstruction(flags.Evidence, right.Evidence)))
        {
            isAddition = true;
            b = negated;
        }

        var width = InferOverflowWidth(a, b);
        if (width is not (32 or 64))
        {
            return null;
        }

        var ev = intrinsic.Evidence.Union(intrinsic.Arguments[0].Evidence);
        var boolType = intrinsic.Type;
        var intType = new TypeConstraint.Integer(width, Signedness.Signed, ev);
        a = EnsureSigned(a, intType);
        b = EnsureSigned(b, intType);
        var zero = new SemanticExpression.Constant(0L, intType, ev);
        var max = new SemanticExpression.Constant(width == 32 ? (long)int.MaxValue : long.MaxValue, intType, ev);
        var min = new SemanticExpression.Constant(width == 32 ? (long)int.MinValue : long.MinValue, intType, ev);
        SemanticExpression highCheck;
        SemanticExpression lowCheck;
        if (isAddition)
        {
            highCheck = new SemanticExpression.Binary(
                "&&",
                new SemanticExpression.Binary(">", b, zero, boolType, ev),
                new SemanticExpression.Binary(">", a, new SemanticExpression.Binary("-", max, b, intType, ev), boolType, ev),
                boolType,
                ev);
            lowCheck = new SemanticExpression.Binary(
                "&&",
                new SemanticExpression.Binary("<", b, zero, boolType, ev),
                new SemanticExpression.Binary("<", a, new SemanticExpression.Binary("-", min, b, intType, ev), boolType, ev),
                boolType,
                ev);
        }
        else
        {
            highCheck = new SemanticExpression.Binary(
                "&&",
                new SemanticExpression.Binary("<", b, zero, boolType, ev),
                new SemanticExpression.Binary(">", a, new SemanticExpression.Binary("+", max, b, intType, ev), boolType, ev),
                boolType,
                ev);
            lowCheck = new SemanticExpression.Binary(
                "&&",
                new SemanticExpression.Binary(">", b, zero, boolType, ev),
                new SemanticExpression.Binary("<", a, new SemanticExpression.Binary("+", min, b, intType, ev), boolType, ev),
                boolType,
                ev);
        }

        var overflow = new SemanticExpression.Binary("||", highCheck, lowCheck, boolType, ev);
        return overflowSet ? overflow : new SemanticExpression.Unary("!", overflow, boolType, ev);
    }

    private static bool HasInstructionAddress(EvidenceSet evidence) =>
        evidence.Items.Any(item => item.AddressStart.HasValue);

    private static SemanticExpression EnsureSigned(SemanticExpression operand, TypeConstraint.Integer signedType)
    {
        if (operand is SemanticExpression.Constant constant && SemanticConstants.TryInt64(constant.Value, out var raw))
        {
            var signedValue = signedType.Width == 32 ? (long)unchecked((int)raw) : raw;
            return constant with { Value = signedValue, Type = signedType };
        }

        if (operand.Type is TypeConstraint.Integer { Signedness: Signedness.Signed } existing
            && existing.Width == signedType.Width)
        {
            return operand;
        }

        if (operand.Type is TypeConstraint.Unknown
            || operand.Type is TypeConstraint.Integer { Signedness: Signedness.Unknown } unknownType
                && unknownType.Width == signedType.Width)
        {
            return operand;
        }

        return new SemanticExpression.Unary("cast", operand, signedType, operand.Evidence);
    }

    private static int InferOverflowWidth(SemanticExpression a, SemanticExpression b)
    {
        var wa = a.Type is TypeConstraint.Integer { Width: > 0 and var w1 } ? w1 : 0;
        var wb = b.Type is TypeConstraint.Integer { Width: > 0 and var w2 } ? w2 : 0;
        if (wa == 32 || wb == 32)
        {
            return 32;
        }

        if (wa == 64 || wb == 64)
        {
            return 64;
        }

        return 0;
    }

    /// <summary>
    /// <c>tst</c> / <c>ands</c> 再 <c>b.eq</c> / <c>b.ne</c>：结果是否为零。
    /// 掩码盖满操作数宽度时就是 <c>v == 0</c>（<c>ands x, x, #0xffffffff</c>
    /// 对 32 位长度就是这样）。1 位布尔配掩码 1 就是这个布尔本身。
    /// 其余掩码写成 <c>(v &amp; mask) == 0</c>。
    /// </summary>
    private static SemanticExpression? TryFoldBitTest(
        string condition,
        SemanticExpression flags,
        SemanticExpression.RuntimeIntrinsic intrinsic)
    {
        if (condition is not ("ne" or "eq")
            || flags is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.nzcv.and",
                Arguments: [var left, var right]
            }
            || !TryMaskAndValue(left, right, out var mask, out var value))
        {
            return null;
        }

        var positive = condition == "ne";
        if (value.Type is TypeConstraint.Integer { Width: 1 } && mask == 1)
        {
            return positive ? value : Negate(value, intrinsic.Evidence);
        }

        var evidence = intrinsic.Evidence;
        var zero = new SemanticExpression.Constant(0L, value.Type, evidence);
        if (IsFullWidthMask(mask, value.Type))
        {
            return new SemanticExpression.Binary(
                positive ? "!=" : "==",
                value,
                zero,
                intrinsic.Type,
                evidence);
        }

        var bits = mask is >= int.MinValue and <= int.MaxValue ? 32 : 64;
        var maskType = new TypeConstraint.Integer(bits, Signedness.Unsigned, evidence);
        var masked = new SemanticExpression.Binary(
            "&",
            value,
            new SemanticExpression.Constant(mask, maskType, evidence),
            maskType,
            evidence);
        return new SemanticExpression.Binary(
            positive ? "!=" : "==",
            masked,
            new SemanticExpression.Constant(0L, maskType, evidence),
            intrinsic.Type,
            evidence);
    }

    /// <summary>
    /// 标志来自一次运算的结果而不是比较：<c>tst a, b</c>（<c>ands</c>）写的是 <c>a &amp; b</c> 的 N、Z，C = V = 0；
    /// <c>cmn a, #k</c>（<c>adds</c>）就是 <c>cmp a, #-k</c>。按 ARM64 条件码的定义改写成比较：
    /// tst 的 eq/ne 是结果对 0（掩码是字面量的那种由 <see cref="TryFoldBitTest(string, SemanticExpression, SemanticExpression.RuntimeIntrinsic)"/> 先收），
    /// mi/pl/lt/ge/gt/le 是结果对 0 的有符号比较，hs/hi 恒假、lo/ls 恒真；
    /// cmn 的 eq/ne/lt/ge/gt/le 是 <c>a ⋚ -k</c>（N == V 就是无穷精度下 a + k ≥ 0），mi/pl 是按操作数宽度回绕后的
    /// <c>a + k</c> 的符号，进位 hs/lo 是 a + k 在该宽度上无符号溢出与否，即 <c>(uN)a ≥ (uN)(-k)</c>。
    /// 宽度取操作数的整数宽度（w / x 寄存器），说不清就不动；溢出类（vs/vc）与 cmn 的 hi/ls 不动。
    /// </summary>
    private static string? CarryFlagCode(string intrinsicName) => intrinsicName switch
    {
        "arm64.adc" or "arm64.adcs" => "cs",
        "arm64.sbc" or "arm64.sbcs" or "arm64.ngc" or "arm64.ngcs" => "cc",
        _ => null
    };

    /// <summary>
    /// ARM64 带进位加减：<c>adc x, y, flags</c> = <c>x + y + C</c>（C 为 <c>cs</c>），
    /// <c>sbc x, y, flags</c> / <c>ngc 0, y, flags</c> = <c>x - y - (1 - C)</c>（借位为 <c>cc</c>）。
    /// 复用同一套条件码求解把 <c>flags</c> 折成布尔进位 / 借位表达式，再写成普通算术 + 条件选择。
    /// </summary>
    private static SemanticExpression? TryFoldCarryArithmetic(SemanticExpression expression, Counter folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments: [var left, var right, var flagArg]
            } intrinsic
            || CarryFlagCode(name) is not { } code)
        {
            return null;
        }

        var isAdd = code == "cs";
        var boolType = new TypeConstraint.Integer(1, Signedness.Unsigned, intrinsic.Evidence);
        SemanticExpression carry;
        if (flagArg.Type is TypeConstraint.Integer { Width: 1 }
            && flagArg is not SemanticExpression.RuntimeIntrinsic { Name: var fn }
            || flagArg is SemanticExpression.Binary { Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "&&" or "||" })
        {
            carry = flagArg;
        }
        else
        {
            var probe = new SemanticExpression.RuntimeIntrinsic(
                $"arm64.condition.{code}",
                [flagArg],
                boolType,
                intrinsic.Evidence);
            carry = Rewrite(probe, folded);
            if (carry is SemanticExpression.RuntimeIntrinsic { Name: var unresolved }
                && unresolved.StartsWith("arm64.condition.", StringComparison.Ordinal))
            {
                return null;
            }
        }

        return BuildCarryArithmetic(isAdd, left, right, carry, intrinsic.Type, intrinsic.Evidence);
    }

    private static SemanticExpression BuildCarryArithmetic(
        bool isAdd,
        SemanticExpression left,
        SemanticExpression right,
        SemanticExpression carryOrBorrow,
        TypeConstraint targetType,
        EvidenceSet evidence)
    {
        var resultType = targetType is TypeConstraint.Integer
            ? targetType
            : left.Type is TypeConstraint.Integer
                ? left.Type
                : new TypeConstraint.Integer(64, Signedness.Signed, evidence);
        var op = isAdd ? "+" : "-";
        SemanticExpression sumOrDiff = isAdd && IsLiteral(right, out var rz) && rz == 0
            ? left
            : isAdd && IsLiteral(left, out var lz) && lz == 0
                ? right
                : new SemanticExpression.Binary(op, left, right, resultType, evidence);
        if (IsLiteral(carryOrBorrow, out var bit))
        {
            return bit == 0
                ? sumOrDiff
                : new SemanticExpression.Binary(op, sumOrDiff, new SemanticExpression.Constant(1L, resultType, evidence), resultType, evidence);
        }

        var carryDelta = new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [
                carryOrBorrow,
                new SemanticExpression.Constant(1L, resultType, evidence),
                new SemanticExpression.Constant(0L, resultType, evidence)
            ],
            resultType,
            evidence);
        return new SemanticExpression.Binary(op, sumOrDiff, carryDelta, resultType, evidence);
    }

    private static SemanticExpression? TryFoldResultFlags(
        string condition,
        SemanticExpression flags,
        SemanticExpression.RuntimeIntrinsic intrinsic,
        Counter? folded = null)
    {
        if (flags is SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.nzcv.result",
                Arguments: [var resultVal]
            } resultProducer)
        {
            var resEv = intrinsic.Evidence.Union(resultProducer.Evidence);
            var resWidth = IntegerWidth(resultVal.Type);
            SemanticExpression ResRel(string op, SemanticExpression a, SemanticExpression b) =>
                new SemanticExpression.Binary(op, a, b, intrinsic.Type, resEv);
            SemanticExpression ResTruth(bool v) =>
                new SemanticExpression.Constant(v ? 1L : 0L, intrinsic.Type, resEv);
            if (condition is "hs" or "cs" or "hi" or "vs")
            {
                return ResTruth(false);
            }

            if (condition is "lo" or "cc" or "ls" or "vc")
            {
                return ResTruth(true);
            }

            var signedResType = resWidth is 32 or 64
                ? new TypeConstraint.Integer(resWidth, Signedness.Signed, resEv)
                : resultVal.Type;
            var zeroRes = new SemanticExpression.Constant(0L, signedResType, resEv);
            return condition switch
            {
                "eq" => ResRel("==", resultVal, zeroRes),
                "ne" => ResRel("!=", resultVal, zeroRes),
                "mi" or "lt" when resWidth is 32 or 64 => ResRel("<", resultVal, zeroRes),
                "pl" or "ge" when resWidth is 32 or 64 => ResRel(">=", resultVal, zeroRes),
                "gt" when resWidth is 32 or 64 => ResRel(">", resultVal, zeroRes),
                "le" when resWidth is 32 or 64 => ResRel("<=", resultVal, zeroRes),
                _ => null
            };
        }

        if (flags is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.nzcv.and" or "arm64.nzcv.add",
                Arguments: [var left, var right]
            } producer)
        {
            return null;
        }

        var evidence = intrinsic.Evidence.Union(producer.Evidence);
        var width = Math.Max(IntegerWidth(left.Type), IntegerWidth(right.Type));
        SemanticExpression Relation(string @operator, SemanticExpression a, SemanticExpression b) =>
            new SemanticExpression.Binary(@operator, a, b, intrinsic.Type, evidence);
        SemanticExpression Truth(bool value) =>
            new SemanticExpression.Constant(value ? 1L : 0L, intrinsic.Type, evidence);

        if (producer.Name == "arm64.nzcv.and")
        {
            if (condition is "hs" or "cs" or "hi" or "vs")
            {
                return Truth(false);
            }

            if (condition is "lo" or "cc" or "ls" or "vc")
            {
                return Truth(true);
            }

            var resultType = width is 32 or 64
                ? new TypeConstraint.Integer(width, Signedness.Signed, evidence)
                : left.Type;
            var masked = new SemanticExpression.Binary("&", left, right, resultType, evidence);
            var zero = new SemanticExpression.Constant(0L, resultType, evidence);
            return condition switch
            {
                "eq" => Relation("==", masked, zero),
                "ne" => Relation("!=", masked, zero),
                "mi" or "lt" when width is 32 or 64 => Relation("<", masked, zero),
                "pl" or "ge" when width is 32 or 64 => Relation(">=", masked, zero),
                "gt" when width is 32 or 64 => Relation(">", masked, zero),
                "le" when width is 32 or 64 => Relation("<=", masked, zero),
                _ => null
            };
        }

        if (width is not (32 or 64))
        {
            return null;
        }

        // `adds` + `b.vs`/`b.vc`（C# `checked(a + b)` 溢出检测）：无论常数还是变量操作数都由有符号加法溢出公式精确判定。
        if (condition is "vs" or "vc")
        {
            return TryFoldSignedOverflow(condition == "vs", left, right, producer, intrinsic, forceAddition: true);
        }

        // 先检查同指令原地加法 SelfAdd（包括 `adds w0, w0, #k` 的常数情形！此前进入 IsLiteral 分支跳过 SelfAdd 导致偏移 k）。
        SemanticExpression? alreadySum = null;
        SemanticExpression? otherAddend = null;
        if (folded is not null)
        {
            if (left is SemanticExpression.Local leftLocal
                && folded.SelfAdd.TryGetValue(leftLocal.Id, out var leftUpdate)
                && SameInstruction(leftUpdate.Evidence, producer.Evidence)
                && leftUpdate.Other.Equals(right))
            {
                alreadySum = left;
                otherAddend = right;
            }
            else if (right is SemanticExpression.Local rightLocal
                && folded.SelfAdd.TryGetValue(rightLocal.Id, out var rightUpdate)
                && SameInstruction(rightUpdate.Evidence, producer.Evidence)
                && rightUpdate.Other.Equals(left))
            {
                alreadySum = right;
                otherAddend = left;
            }
        }

        if (alreadySum is not null && otherAddend is not null)
        {
            var signedSelf = new TypeConstraint.Integer(width, Signedness.Signed, evidence);
            var zeroSelf = new SemanticExpression.Constant(0L, signedSelf, evidence);
            if (condition is "hs" or "cs" or "lo" or "cc")
            {
                return Relation(
                    condition is "hs" or "cs" ? "<" : ">=",
                    WithUnsignedType(alreadySum, width),
                    WithUnsignedType(otherAddend, width));
            }

            if (condition is "eq" or "ne" or "mi" or "pl")
            {
                return condition switch
                {
                    "eq" => Relation("==", alreadySum, zeroSelf),
                    "ne" => Relation("!=", alreadySum, zeroSelf),
                    "mi" => Relation("<", alreadySum, zeroSelf),
                    _ => Relation(">=", alreadySum, zeroSelf)
                };
            }

            if (condition is "hi" or "ls")
            {
                var carry = Relation("<", WithUnsignedType(alreadySum, width), WithUnsignedType(otherAddend, width));
                var nonZero = Relation("!=", alreadySum, zeroSelf);
                return condition == "hi"
                    ? new SemanticExpression.Binary("&&", carry, nonZero, intrinsic.Type, evidence)
                    : new SemanticExpression.Binary("||", new SemanticExpression.Unary("!", carry, intrinsic.Type, evidence), Relation("==", alreadySum, zeroSelf), intrinsic.Type, evidence);
            }

            // lt/ge/gt/le 需结合 V 标志，不能只看已改写后的 alreadySum；回落到下面按非 SelfAdd 或留待快照处理。
            return null;
        }

        SemanticExpression value;
        long addend;
        if (IsLiteral(right, out addend))
        {
            value = left;
        }
        else if (IsLiteral(left, out addend))
        {
            value = right;
        }
        else
        {
            // `adds dst, a, b`（a、b 均为非原地改写的变量操作数）
            var signed = new TypeConstraint.Integer(width, Signedness.Signed, evidence);
            var unsigned = new TypeConstraint.Integer(width, Signedness.Unsigned, evidence);
            var uLeft = WithUnsignedType(left, width);
            var uRight = WithUnsignedType(right, width);
            var uSum = new SemanticExpression.Binary("+", uLeft, uRight, unsigned, evidence);
            var sum = new SemanticExpression.Binary("+", left, right, signed, evidence);
            var none = new SemanticExpression.Constant(0L, signed, evidence);
            if (condition is "hs" or "cs" or "lo" or "cc")
            {
                return Relation(condition is "hs" or "cs" ? "<" : ">=", uSum, uLeft);
            }

            if (condition is "hi" or "ls")
            {
                var carry = Relation("<", uSum, uLeft);
                var nonZero = Relation("!=", sum, none);
                return condition == "hi"
                    ? new SemanticExpression.Binary("&&", carry, nonZero, intrinsic.Type, evidence)
                    : new SemanticExpression.Binary("||", Relation(">=", uSum, uLeft), Relation("==", sum, none), intrinsic.Type, evidence);
            }

            if (condition is "lt" or "ge" or "gt" or "le")
            {
                if (width == 32)
                {
                    var wideType = new TypeConstraint.Integer(64, Signedness.Signed, evidence);
                    var wideLeft = new SemanticExpression.Unary("sign_extend", EnsureSigned(left, signed), wideType, evidence);
                    var wideRight = new SemanticExpression.Unary("sign_extend", EnsureSigned(right, signed), wideType, evidence);
                    var wideSum = new SemanticExpression.Binary("+", wideLeft, wideRight, wideType, evidence);
                    var wideZero = new SemanticExpression.Constant(0L, wideType, evidence);
                    return condition switch
                    {
                        "lt" => Relation("<", wideSum, wideZero),
                        "ge" => Relation(">=", wideSum, wideZero),
                        "gt" => Relation(">", wideSum, wideZero),
                        _ => Relation("<=", wideSum, wideZero)
                    };
                }

                // 64 位精确关系：N != V 等价于 (a + b < 0) != overflow(a, b)
                if (TryFoldSignedOverflow(true, left, right, producer, intrinsic, forceAddition: true) is { } ovf)
                {
                    var neg = Relation("<", sum, none);
                    var ltExpr = new SemanticExpression.Binary("!=", neg, ovf, intrinsic.Type, evidence);
                    var geExpr = new SemanticExpression.Binary("==", neg, ovf, intrinsic.Type, evidence);
                    return condition switch
                    {
                        "lt" => ltExpr,
                        "ge" => geExpr,
                        "gt" => new SemanticExpression.Binary("&&", Relation("!=", sum, none), geExpr, intrinsic.Type, evidence),
                        _ => new SemanticExpression.Binary("||", Relation("==", sum, none), ltExpr, intrinsic.Type, evidence)
                    };
                }
            }

            return condition switch
            {
                "eq" => Relation("==", sum, none),
                "ne" => Relation("!=", sum, none),
                "mi" => Relation("<", sum, none),
                "pl" => Relation(">=", sum, none),
                _ => null
            };
        }

        if (width == 32)
        {
            addend = unchecked((int)addend);
        }

        if (addend == 0 || width == 32 && addend == int.MinValue || addend == long.MinValue)
        {
            return null;
        }

        var signedType = new TypeConstraint.Integer(width, Signedness.Signed, evidence);
        var negated = new SemanticExpression.Constant(-addend, signedType, evidence);
        switch (condition)
        {
            case "eq":
                return Relation("==", value, negated);
            case "ne":
                return Relation("!=", value, negated);
            case "lt":
                return Relation("<", value, negated);
            case "ge":
                return Relation(">=", value, negated);
            case "gt":
                return Relation(">", value, negated);
            case "le":
                return Relation("<=", value, negated);
            case "mi" or "pl":
            {
                var sum = new SemanticExpression.Binary(
                    "+",
                    value,
                    new SemanticExpression.Constant(addend, signedType, evidence),
                    signedType,
                    evidence);
                return Relation(condition == "mi" ? "<" : ">=", sum, new SemanticExpression.Constant(0L, signedType, evidence));
            }

            case "hs" or "cs" or "lo" or "cc":
            {
                var unsignedType = new TypeConstraint.Integer(width, Signedness.Unsigned, evidence);
                var threshold = width == 32
                    ? (ulong)unchecked((uint)(int)-addend)
                    : unchecked((ulong)-addend);
                // cmn a, #1 的进位：a 在该宽度上全 1，也就是 a == -1。
                if (threshold == (width == 32 ? uint.MaxValue : ulong.MaxValue))
                {
                    return Relation(condition is "hs" or "cs" ? "==" : "!=", value, new SemanticExpression.Constant(-1L, signedType, evidence));
                }

                return Relation(
                    condition is "hs" or "cs" ? ">=" : "<",
                    WithUnsignedType(value, width),
                    new SemanticExpression.Constant(threshold, unsignedType, evidence));
            }

            default:
                return null;
        }
    }

    private static bool TryMaskAndValue(
        SemanticExpression left,
        SemanticExpression right,
        out long mask,
        out SemanticExpression value)
    {
        if (IsLiteral(left, out mask))
        {
            value = right;
            return true;
        }

        if (IsLiteral(right, out mask))
        {
            value = left;
            return true;
        }

        value = left;
        return false;
    }

    /// <summary>
    /// 掩码在这个整数宽度上是全 1。<c>-1</c> 是 64 位全 1。
    /// 宽度不明时不把 <c>0xffffffff</c> 当成整颗 64 位寄存器。
    /// </summary>
    private static bool IsFullWidthMask(long mask, TypeConstraint type)
    {
        if (type is not TypeConstraint.Integer { Width: > 0 and <= 64 } integer)
        {
            return false;
        }

        if (integer.Width == 64)
        {
            return mask == -1;
        }

        var full = (1L << integer.Width) - 1;
        return mask == full;
    }

    /// <summary>
    /// <c>cmp wzr, wzr; cset ne</c> 就是永不成立的比较，源码写 <c>return false</c>。
    /// 两臂都是字面量时当场求值，不必等下一趟强度削弱。
    /// </summary>
    /// <summary>
    /// 有符号比较里一侧是 <c>v ± c</c>、另一侧是常数 k：常数并到一边，<c>v op (k ∓ c)</c>（比较之后自减的 <c>(i + 1) &gt; 0</c> 就是 <c>i &gt; -1</c>），
    /// 符号测试写回源码的 <c>i &gt;= 0</c> / <c>i &lt; 0</c>。与 clang 生成这些比较时一样不考虑有符号溢出（il2cpp 的 C++ 有符号运算越界是未定义行为，
    /// clang 按不越界编：机器码里这次比较测的就是不越界时的那个值）；<c>==</c> / <c>!=</c> 在模运算下本来就精确。无符号比较不动。
    /// </summary>
    private static SemanticExpression FoldOffsetCompare(SemanticExpression.Binary relation, bool allowOrderingFold = false)
    {
        if (relation.Operator is not ("<" or "<=" or ">" or ">=" or "==" or "!=")
            || (!allowOrderingFold && relation.Operator is not ("==" or "!="))
            || relation.Left is not SemanticExpression.Binary { Operator: "+" or "-", Right: var step } offset
            || offset.Left is not (SemanticExpression.Local or SemanticExpression.Parameter)
            || !IsLiteral(step, out var c)
            || !IsLiteral(relation.Right, out var k)
            || relation.Right.Type is TypeConstraint.Float)
        {
            return relation;
        }

        // 无符号判等在模算术下必须按目标宽度回绕（例如 uint: (i + 1) == 0 -> i == 0xFFFFFFFFu，绝不能写成 i == -1）。
        if (relation.Operator is "==" or "!="
            && (offset.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: var uw }
                || relation.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned, Width: var uw2 } && (uw = uw2) > 0))
        {
            var rawBound = offset.Operator == "+" ? unchecked(k - c) : unchecked(k + c);
            var unsignedType = new TypeConstraint.Integer(uw is 32 or 64 ? uw : 32, Signedness.Unsigned, relation.Right.Evidence);
            object wrapped = unsignedType.Width <= 32 ? unchecked((uint)rawBound) : unchecked((ulong)rawBound);
            return relation with
            {
                Left = offset.Left,
                Right = new SemanticExpression.Constant(wrapped, unsignedType, relation.Right.Evidence)
            };
        }

        long bound;
        try
        {
            bound = offset.Operator == "+" ? checked(k - c) : checked(k + c);
        }
        catch (OverflowException)
        {
            return relation;
        }

        if (relation.Right.Type is TypeConstraint.Integer { Width: <= 32 } && bound is < int.MinValue or > int.MaxValue)
        {
            return relation;
        }

        var (op, value) = (relation.Operator, bound) switch
        {
            (">", -1) => (">=", 0L),
            ("<=", -1) => ("<", 0L),
            _ => (relation.Operator, bound)
        };
        return relation with { Operator = op, Left = offset.Left, Right = new SemanticExpression.Constant(value, relation.Right.Type, relation.Right.Evidence) };
    }

    private static SemanticExpression? FoldConstantCompare(SemanticExpression.Binary binary)
    {
        if (!IsLiteral(binary.Left, out var left) || !IsLiteral(binary.Right, out var right))
        {
            return null;
        }

        var unsigned = binary.Left.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned }
            || binary.Right.Type is TypeConstraint.Integer { Signedness: Signedness.Unsigned };
        var width = UnsignedCompareWidth(binary.Left, binary.Right);
        var uLeft = width == 32 ? (ulong)(uint)left : unchecked((ulong)left);
        var uRight = width == 32 ? (ulong)(uint)right : unchecked((ulong)right);
        var passed = binary.Operator switch
        {
            "==" => unsigned ? uLeft == uRight : left == right,
            "!=" => unsigned ? uLeft != uRight : left != right,
            "<" => unsigned ? uLeft < uRight : left < right,
            ">" => unsigned ? uLeft > uRight : left > right,
            "<=" => unsigned ? uLeft <= uRight : left <= right,
            ">=" => unsigned ? uLeft >= uRight : left >= right,
            _ => (bool?)null
        };
        return passed is { } value
            ? new SemanticExpression.Constant(
                value ? 1L : 0L,
                binary.Type,
                binary.Evidence)
            : null;
    }

    /// <summary>
    /// bool 的位运算写法。IL2CPP 把 <c>!b</c> 编译成 <c>eor w0, w0, #1</c> 或
    /// <c>bic dest, #1, b</c>（也就是 <c>1 &amp; ~b</c>），把"规范化成 0/1"
    /// 编译成 <c>and w0, w0, #1</c>——对已经只有 0/1 的值来说，前两种就是取反，后一种什么也没做。
    /// 留着 <c>b ^ 1</c> / <c>1 &amp; ~b</c> 的形态不仅难读，还会因为类型是整数而在 bool
    /// 形参上编不过。
    ///
    /// 只在能确定操作数只有 0/1 时折：bool 类型、比较结果、以及它们的取反。别的整数上
    /// <c>&amp; 1</c> 是真的取最低位；<c>b &amp; ~1</c> 对 0/1 恒为 0，不是 <c>!b</c>。
    /// </summary>
    private static SemanticExpression? TryFoldBooleanBits(
        SemanticExpression expression,
        Counter folded)
    {
        if (expression is not SemanticExpression.Binary { Operator: "^" or "&" or "|" } binary)
        {
            return null;
        }

        // 只读第 0 位（`& 1`，或与一颗 0/1 的值相与）时，带 `~` 的 0/1 位运算树按位就是逻辑式：
        // `(a | (b | ~c)) & 1` 是 `a || b || !c`（Debugger.TryOpen），`flag & ~consent`（bic）是 `flag && !consent`，
        // `x = ~b; … 1 & x` 是 `!b`（DailyRewardsManager 的计数）。别处的 `~b` 是 -1 / -2，不碰。
        if (binary.Operator == "&" && TryLowBitAnd(binary, folded) is { } lowBit)
        {
            return lowBit;
        }

        // 先认 `bic #1, b`。`~b` 若带着 bool 定型，后面 `1 & x → x` 会把它当成
        // 已经是 0/1，只留下 `~b`；对 0/1 来说 `~` 是 -1/-2，不是 `!`。
        if (binary.Operator == "&"
            && TryBitwiseNotOfBoolean(binary.Right, folded, out var inverted)
            && IsConstantOne(binary.Left))
        {
            return Negate(inverted, binary.Evidence);
        }

        if (binary.Operator == "&"
            && TryBitwiseNotOfBoolean(binary.Left, folded, out inverted)
            && IsConstantOne(binary.Right))
        {
            return Negate(inverted, binary.Evidence);
        }

        // `(a | ~b) & 1`：两侧都是 0/1 时，低位是 `a || !b`。
        // 先剥 `& 1` 会把 `~b` 留成非法的 bool 取反。
        if (binary.Operator == "&"
            && (IsConstantOne(binary.Left) || IsConstantOne(binary.Right))
            && TryOrOfBooleanAndNot(
                IsConstantOne(binary.Left) ? binary.Right : binary.Left,
                folded) is { } maskedOr)
        {
            return maskedOr;
        }

        if (binary.Operator is "&" or "^"
            && IsConstantOne(binary.Right)
            && IsBooleanValued(binary.Left, folded))
        {
            return binary.Operator == "&"
                ? binary.Left
                : Negate(binary.Left, binary.Evidence);
        }

        if (binary.Operator is "&" or "^"
            && IsConstantOne(binary.Left)
            && IsBooleanValued(binary.Right, folded))
        {
            return binary.Operator == "&"
                ? binary.Right
                : Negate(binary.Right, binary.Evidence);
        }

        // IL2CPP 把 `a && b` 编成两个 0/1 的按位与（`flag & (x == y)`）。
        // 两侧都已经是布尔值时，源码写的是短路逻辑运算，不是整数位运算。
        // `flag & 1` 上面已经剥掉，不会变成 `flag && true`。有副作用的一侧放左边（见 ShortCircuit）。
        if (binary.Operator is "&" or "|"
            && IsBooleanValued(binary.Left, folded)
            && IsBooleanValued(binary.Right, folded)
            && ShortCircuit(binary.Operator == "&" ? "&&" : "||", binary.Left, binary.Right, binary.Evidence, folded) is { } logical)
        {
            return logical;
        }

        return null;
    }

    private static SemanticExpression? TryOrOfBooleanAndNot(
        SemanticExpression expression,
        Counter folded)
    {
        if (expression is not SemanticExpression.Binary { Operator: "|" } disjunction)
        {
            return null;
        }

        if (TryBitwiseNotOfBoolean(disjunction.Right, folded, out var rightNot)
            && IsBooleanValued(disjunction.Left, folded))
        {
            return ShortCircuit(
                "||",
                disjunction.Left,
                Negate(rightNot, disjunction.Evidence),
                disjunction.Evidence,
                folded);
        }

        if (TryBitwiseNotOfBoolean(disjunction.Left, folded, out var leftNot)
            && IsBooleanValued(disjunction.Right, folded))
        {
            return ShortCircuit(
                "||",
                Negate(leftNot, disjunction.Evidence),
                disjunction.Right,
                disjunction.Evidence,
                folded);
        }

        return null;
    }

    private static SemanticExpression LogicOr(
        SemanticExpression left,
        SemanticExpression right,
        EvidenceSet evidence) =>
        new SemanticExpression.Binary(
            "||",
            left,
            right,
            new TypeConstraint.Integer(1, Signedness.Unsigned, evidence),
            evidence);

    /// <summary>
    /// 两颗已经算好的 0/1 值的按位与 / 或写成短路的 <c>&amp;&amp;</c> / <c>||</c>。写成短路之后右边只在左边定不下结果时才求值；
    /// 按位与 / 或可交换，有副作用（真调用）的一侧放左边才总会求值。g2 TrackSection.UpdateTrackMeshes 的源码是
    /// <c>endPrefab == null &amp;&amp; !hasCentral</c>：clang 先调 op_Equality、再把纯的 <c>!hasCentral</c> 推测求值，并成 <c>orn</c> 加一次位测试，
    /// IR 里调用结果在右边；g4 ViewMain.CheckTaskDot 先调 CanReceive() 再 <c>orr w8, w20, w0</c>。照 IR 的次序写成短路，
    /// 调用就成了「有时不调」（后面的代入还会把调用挪进右边）。两侧都有副作用时只能留成按位运算（返回 null）。
    /// </summary>
    private static SemanticExpression? ShortCircuit(
        string logical,
        SemanticExpression left,
        SemanticExpression right,
        EvidenceSet evidence,
        Counter folded)
    {
        var type = new TypeConstraint.Integer(1, Signedness.Unsigned, evidence);
        if (MayShortCircuit(right, folded))
        {
            return new SemanticExpression.Binary(logical, left, right, type, evidence);
        }

        // 换到右边的一侧挪到了另一侧之后求值：它只在寄存器里、或另一侧是已经算好的值时，读到的还是同一个值，且不能把可能陷阱的内存读挪到副作用后。
        return MayShortCircuit(left, folded)
            && !MayTrapOrReadMemory(left, folded.Definitions, [])
            && (IsRegisterValue(left, folded.Definitions, []) || IsRegisterValue(right, folded.Definitions, []))
            ? new SemanticExpression.Binary(logical, right, left, type, evidence)
            : null;
    }

    /// <summary>右边本身、或它读的只赋值一次的局部所取的值没有副作用：放在短路的右边、有时不求值也看不出来。</summary>
    private static bool MayShortCircuit(SemanticExpression right, Counter folded) =>
        !SemanticSubstitution.HasSideEffects(right)
        && SemanticExpressionWalk.All(right)
            .OfType<SemanticExpression.Local>()
            .All(local => !folded.Definitions.TryGetValue(local.Id, out var definition)
                || !SemanticSubstitution.HasSideEffects(definition));

    private static bool MayTrapOrReadMemory(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visited) =>
        SemanticExpressionWalk.All(expression).Any(node => node switch
        {
            SemanticExpression.Field { IsStatic: false } or SemanticExpression.ArrayElement or SemanticExpression.Dereference => true,
            SemanticExpression.RuntimeIntrinsic { Name: ['l', 'o', 'a', 'd', '.', ..] } => true,
            SemanticExpression.Binary { Operator: "/" or "%" or "/u" or "%u" } => true,
            SemanticExpression.Local local when visited.Add(local.Id) && definitions.TryGetValue(local.Id, out var def) =>
                MayTrapOrReadMemory(def, definitions, visited),
            _ => false
        });

    /// <summary>只在寄存器里的值：局部、形参、常数及其上的纯寄存器运算（顺单赋值定义验证）。</summary>
    private static bool IsRegisterValue(
        SemanticExpression expression,
        IReadOnlyDictionary<int, SemanticExpression> definitions,
        HashSet<int> visited) =>
        SemanticExpressionWalk.All(expression).All(node => node switch
        {
            SemanticExpression.Local local => !visited.Contains(local.Id)
                && (!definitions.TryGetValue(local.Id, out var def)
                    || (visited.Add(local.Id) && IsRegisterValue(def, definitions, visited))),
            SemanticExpression.Parameter or SemanticExpression.Constant or SemanticExpression.Unary or SemanticExpression.Binary => true,
            _ => false
        });

    private static bool TryBitwiseNotOfBoolean(
        SemanticExpression expression,
        Counter folded,
        out SemanticExpression flag)
    {
        flag = default!;
        if (expression is not SemanticExpression.Unary { Operator: "~", Operand: var inner }
            || !IsBooleanValued(inner, folded))
        {
            return false;
        }

        flag = inner;
        return true;
    }

    private static bool IsConstantOne(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: { } value } && IsOne(value);

    /// <summary>
    /// bool 跟 0/1 比就是真值本身。<c>!b</c> 编译成 <c>(b &amp; 1) == 0</c> 之后，
    /// 位运算先收成 <c>b == 0</c>，这里再收成 <c>!b</c>。
    /// </summary>
    private static SemanticExpression? TryFoldBooleanCompare(
        SemanticExpression expression,
        Counter folded)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: "==" or "!=",
                Right: SemanticExpression.Constant { Value: { } constant }
            } binary
            || !IsBooleanValued(binary.Left, folded)
            || !IsZero(constant) && !IsOne(constant))
        {
            return null;
        }

        var negate = binary.Operator == "==" ? IsZero(constant) : IsOne(constant);
        return negate ? Negate(binary.Left, binary.Evidence) : binary.Left;
    }

    /// <summary>
    /// <c>cset</c> 留下 <c>(cond ? 1 : 0) != 0</c>。条件本身已经是 bool，再包一层
    /// 0/1 选择只是 ARM 的写法，源码里就是 <c>cond</c>。
    /// </summary>
    private static SemanticExpression? TryFoldSelectTruth(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary
            {
                Operator: "==" or "!=",
                Right: SemanticExpression.Constant { Value: { } constant }
            } binary
            || !IsZero(constant) && !IsOne(constant)
            || !TrySelectBits(binary.Left, out var condition, out var whenTrueIsOne))
        {
            return null;
        }

        var negate = binary.Operator == "==" ? IsZero(constant) : IsOne(constant);
        if (!whenTrueIsOne)
        {
            negate = !negate;
        }

        return negate ? Negate(condition, binary.Evidence) : condition;
    }

    private static bool TrySelectBits(
        SemanticExpression expression,
        out SemanticExpression condition,
        out bool whenTrueIsOne)
    {
        condition = default!;
        whenTrueIsOne = true;
        // `fcsel` 选 1f / 0f 是 `c ? 1f : 0f` 这个浮点值，不是 cset 写出的 0/1：整值的浮点常数也能按整数读出 1 和 0，
        // 收成条件本身就把 float 换成了 bool（g2 UniverseDialog.SetUnlocked 的 `new Color(c, c, c, 1f)` 成了 `value.r, value.g, value.b`）。
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var test, var whenTrue, var whenFalse]
            } select
            || select.Type is TypeConstraint.Float
            || IsFloatConstant(whenTrue)
            || IsFloatConstant(whenFalse)
            || !IsLiteral(whenTrue, out var trueValue)
            || !IsLiteral(whenFalse, out var falseValue)
            || trueValue == falseValue
            || trueValue is not (0 or 1)
            || falseValue is not (0 or 1))
        {
            return false;
        }

        condition = test;
        whenTrueIsOne = trueValue == 1;
        return true;
    }

    /// <summary>
    /// <c>cset</c> 就是「比较结果写成 0/1」。条件已经是关系运算时，选择本身可以丢掉。
    /// </summary>
    private static SemanticExpression? TryFoldSelectCondition(
        SemanticExpression expression,
        Counter folded) =>
        TrySelectBits(expression, out var condition, out var whenTrueIsOne)
        && IsBooleanValued(condition, folded)
            ? whenTrueIsOne ? condition : Negate(condition, expression.Evidence)
            : null;

    /// <summary>
    /// <c>fccmp</c> 落成 <c>select(prev, compare.f, nzcv立即数)</c> 之后，外层
    /// <c>cset</c> 再读一次条件码。把条件码分配进两臂：立即数按 NZCV 位求值，
    /// 比较臂收成关系运算，最后 <c>select(c, rel, 0)</c> 就是 <c>c &amp;&amp; rel</c>。
    /// </summary>
    private static SemanticExpression? TryFoldConditionCode(
        SemanticExpression expression,
        Counter folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: var name,
                Arguments.Length: 1
            } intrinsic
            || !name.StartsWith("arm64.condition.", StringComparison.Ordinal))
        {
            return null;
        }

        var condition = name["arm64.condition.".Length..];
        var inner = ResolveFlags(intrinsic.Arguments[0], folded);
        if (IsLiteral(inner, out var nzcv)
            && nzcv is >= 0 and <= 15
            && TryEvaluateNzcv(condition, (int)nzcv, out var passed))
        {
            folded.Value++;
            return new SemanticExpression.Constant(
                passed ? 1L : 0L,
                intrinsic.Type,
                intrinsic.Evidence);
        }

        if (inner is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [var test, var whenTrue, var whenFalse]
            })
        {
            return null;
        }

        folded.Value++;
        var distributed = intrinsic with
        {
            Arguments = [whenTrue]
        };
        var other = intrinsic with
        {
            Arguments = [whenFalse]
        };
        return Rewrite(
            new SemanticExpression.RuntimeIntrinsic(
                "ssa.select",
                [test, Rewrite(distributed, folded), Rewrite(other, folded)],
                intrinsic.Type,
                intrinsic.Evidence),
            folded);
    }

    /// <summary>
    /// <c>csel</c> 两臂都是同一个引用类型（或一臂是 null）时，结果就是那个引用类型，不是寄存器宽整数：
    /// <c>text ?? ""</c> 编成 <c>csel x, x_text, x_empty</c>，按 i64 收下去传给 string 形参就要
    /// <c>FromPointer&lt;string&gt;((long)ToPointer(…))</c> 绕一圈。
    /// </summary>
    /// <summary>折回闭包、定型都做完之后再收一次：臂上的 <c>this.&lt;&gt;4__this</c> 这时才换成宿主的 <c>this</c>。</summary>
    public static SemanticMethod TypeReferenceSelects(SemanticMethod method, IInstanceFieldLookup? lookup = null) =>
        SemanticExpressionMap.Map(method, expression => TryTypeReferenceSelect(expression, lookup, method.Method.DeclaringType) ?? expression);

    private static SemanticExpression? TryTypeReferenceSelect(SemanticExpression expression, IInstanceFieldLookup? lookup, TypeKey context)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select" or "cselect",
                Arguments: [_, var whenTrue, var whenFalse]
            } select)
        {
            return null;
        }

        if (select.Type is TypeConstraint.Conflict or TypeConstraint.Unknown)
        {
            if (whenTrue.Type is TypeConstraint.Float { Width: var fw1 }
                && whenFalse.Type is TypeConstraint.Float { Width: var fw2 }
                && fw1 == fw2)
            {
                return select with { Type = new TypeConstraint.Float(fw1, select.Evidence) };
            }

            if (whenTrue.Type is TypeConstraint.Integer { Width: var iw1, Signedness: var s1, IsCharacter: var c1 }
                && whenFalse.Type is TypeConstraint.Integer { Width: var iw2, Signedness: var s2, IsCharacter: var c2 }
                && iw1 == iw2
                && c1 == c2)
            {
                var signedness = s1 == s2 ? s1 : s1 == Signedness.Unknown ? s2 : s2 == Signedness.Unknown ? s1 : Signedness.Unknown;
                return select with { Type = new TypeConstraint.Integer(iw1, signedness, select.Evidence, c1) };
            }
        }

        // 已经定成引用的：两臂是不同的引用、节点类型又不是两臂的上界（造它时按第一臂给的）时改成上界——C# 条件表达式的类型。
        // 不然发射端照节点类型去接另一臂：`c ? property.TargetComponent : (Component)((object)property.TargetScriptableObject)`，运行时必抛。
        if (select.Type is TypeConstraint.ManagedReference { Type: { } declared })
        {
            return whenTrue.Type is TypeConstraint.ManagedReference { Type: { } trueKey }
                && whenFalse.Type is TypeConstraint.ManagedReference { Type: { } falseKey }
                && lookup is not null
                && !ManagedArrayType.IsArray(trueKey)
                && !ManagedArrayType.IsArray(falseKey)
                && (lookup.IsAssignableTo(trueKey, declared, context) == false || lookup.IsAssignableTo(falseKey, declared, context) == false)
                && Upper(trueKey, falseKey, lookup, context) is { } upper
                    ? select with { Type = new TypeConstraint.ManagedReference(upper, select.Evidence) }
                    : null;
        }

        var trueReference = whenTrue.Type as TypeConstraint.ManagedReference;
        var falseReference = whenFalse.Type as TypeConstraint.ManagedReference;
        TypeConstraint.ManagedReference? picked = null;
        // 程序集名可能一边来自字面量、一边来自方法签名（mscorlib / netstandard），只比命名空间与类型名。
        if (trueReference is { Type: { } left }
            && falseReference is { Type: { } right }
            && string.Equals(left.Namespace, right.Namespace, StringComparison.Ordinal)
            && string.Equals(left.Name, right.Name, StringComparison.Ordinal))
        {
            picked = trueReference;
        }
        else if (trueReference is { Type: { } derivedLeft }
            && falseReference is { Type: { } derivedRight }
            && lookup is not null
            && !ManagedArrayType.IsArray(derivedLeft)
            && !ManagedArrayType.IsArray(derivedRight)
            && (lookup.IsAssignableTo(derivedLeft, derivedRight, context) == true
                || lookup.IsAssignableTo(derivedRight, derivedLeft, context) == true))
        {
            picked = new TypeConstraint.ManagedReference(Upper(derivedLeft, derivedRight, lookup, context), select.Evidence);
        }
        else if (trueReference is { Type: not null } && IsNullLike(whenFalse))
        {
            picked = trueReference;
        }
        else if (falseReference is { Type: not null } && IsNullLike(whenTrue))
        {
            picked = falseReference;
        }

        return picked is null ? null : select with { Type = picked };
    }

    /// <summary>两个引用的上界：一个能当另一个用就是上面那个，否则最小公共超类型，都说不清就是 object。</summary>
    private static TypeKey Upper(TypeKey left, TypeKey right, IInstanceFieldLookup lookup, TypeKey context) =>
        lookup.IsAssignableTo(right, left, context) == true ? left
        : lookup.IsAssignableTo(left, right, context) == true ? right
        : lookup.CommonSupertype([left, right], context) ?? new TypeKey(left.Assembly, "System", "Object");

    private static bool IsNullLike(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: null }
        || IsLiteral(expression, out var value) && value == 0;

    /// <summary>
    /// <c>select(c, rel, 0)</c> 是 <c>c &amp;&amp; rel</c>；<c>select(c, rel, 1)</c> 是
    /// <c>!c || rel</c>。只收布尔臂，避免把整数 <c>csel</c> 收成逻辑运算。
    /// </summary>
    private static SemanticExpression? TryFoldSelectBoolean(
        SemanticExpression expression,
        Counter folded)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "ssa.select",
                Arguments: [var test, var whenTrue, var whenFalse]
            }
            || !IsBooleanValued(test, folded))
        {
            return null;
        }

        var trueZero = IsLiteral(whenTrue, out var trueValue) && trueValue == 0;
        var trueOne = IsLiteral(whenTrue, out trueValue) && trueValue == 1;
        var falseZero = IsLiteral(whenFalse, out var falseValue) && falseValue == 0;
        var falseOne = IsLiteral(whenFalse, out falseValue) && falseValue == 1;
        if (trueZero && IsBooleanValued(whenFalse, folded))
        {
            return new SemanticExpression.Binary(
                "&&",
                Negate(test, expression.Evidence),
                whenFalse,
                expression.Type,
                expression.Evidence);
        }

        if (trueOne && IsBooleanValued(whenFalse, folded))
        {
            return new SemanticExpression.Binary(
                "||",
                test,
                whenFalse,
                expression.Type,
                expression.Evidence);
        }

        if (falseZero && IsBooleanValued(whenTrue, folded))
        {
            return new SemanticExpression.Binary(
                "&&",
                test,
                whenTrue,
                expression.Type,
                expression.Evidence);
        }

        if (falseOne && IsBooleanValued(whenTrue, folded))
        {
            return new SemanticExpression.Binary(
                "||",
                Negate(test, expression.Evidence),
                whenTrue,
                expression.Type,
                expression.Evidence);
        }

        return null;
    }

    /// <summary>
    /// 按 ARM NZCV 位（N=bit3, Z=bit2, C=bit1, V=bit0）求条件码。
    /// <c>fccmp</c> 的立即数就是这样编码的。
    /// </summary>
    private static bool TryEvaluateNzcv(string condition, int nzcv, out bool passed)
    {
        var n = (nzcv & 8) != 0;
        var z = (nzcv & 4) != 0;
        var c = (nzcv & 2) != 0;
        var v = (nzcv & 1) != 0;
        passed = condition switch
        {
            "eq" => z,
            "ne" => !z,
            "cs" or "hs" => c,
            "cc" or "lo" => !c,
            "mi" => n,
            "pl" => !n,
            "vs" => v,
            "vc" => !v,
            "hi" => c && !z,
            "ls" => !c || z,
            "ge" => n == v,
            "lt" => n != v,
            "gt" => !z && n == v,
            "le" => z || n != v,
            "al" or "nv" => true,
            _ => false
        };
        return condition is "eq" or "ne" or "cs" or "hs" or "cc" or "lo"
            or "mi" or "pl" or "vs" or "vc" or "hi" or "ls"
            or "ge" or "lt" or "gt" or "le" or "al" or "nv";
    }

    /// <summary>
    /// 只在无符号关系条件码上成立。<c>eq</c>/<c>ne</c> 两张表都有，不能当无符号证据。
    /// </summary>
    private static SemanticExpression SignBitRelation(
        string condition,
        SemanticExpression left,
        SemanticExpression right,
        bool rebased,
        TypeConstraint resultType,
        EvidenceSet ev)
    {
        var signOp = condition == "mi" ? "<" : ">=";
        var diffWidth = IntegerWidth(left.Type) is var lw && lw is 32 or 64
            ? lw
            : IntegerWidth(right.Type) is var rw && rw is 32 or 64 ? rw : 32;
        var signedType = new TypeConstraint.Integer(diffWidth, Signedness.Signed, ev);
        var zero = new SemanticExpression.Constant(0L, signedType, ev);
        SemanticExpression subject;
        if (IsLiteral(right, out var rightLit) && rightLit == 0)
        {
            subject = EnsureSigned(left, signedType);
        }
        else if (rebased
            && left is SemanticExpression.Binary { Operator: "+", Left: var baseVar, Right: var step }
            && IsLiteral(step, out var stepLit)
            && IsLiteral(right, out var cmpLit)
            && stepLit == cmpLit)
        {
            subject = EnsureSigned(baseVar, signedType);
        }
        else
        {
            subject = new SemanticExpression.Binary("-", EnsureSigned(left, signedType), EnsureSigned(right, signedType), signedType, ev);
        }

        var signRelation = new SemanticExpression.Binary(signOp, subject, zero, resultType, ev);
        return FoldConstantCompare(signRelation) ?? signRelation;
    }

    /// <summary>标志来自浮点比较（<c>fcmp</c>）：比较名是浮点的（Binary 或 RuntimeIntrinsic），或任一操作数是浮点。</summary>
    private static bool IsFloatCompare(SemanticExpression flags, SemanticExpression left, SemanticExpression right) =>
        flags is SemanticExpression.Binary { Operator: "compare.f" or "arm64.fcmp" or "ssa.floatcompare" }
        || flags is SemanticExpression.RuntimeIntrinsic { Name: "compare.f" or "arm64.fcmp" or "ssa.floatcompare" }
        || left.Type is TypeConstraint.Float
        || right.Type is TypeConstraint.Float;

    private static SemanticExpression? FloatRelation(
        string condition,
        SemanticExpression left,
        SemanticExpression right,
        SemanticExpression.RuntimeIntrinsic intrinsic,
        string coreLib = "mscorlib.dll") =>
        FloatRelation(condition, left, right, intrinsic.Type, intrinsic.Evidence.Union(intrinsic.Arguments[0].Evidence), coreLib);

    /// <summary>
    /// AArch64 <c>fcmp</c> 的 NZCV：小于 1000、等于 0110、大于 0010、无序（NaN）0011。
    /// 只在有序结果上成立的条件码译成同名比较；把无序也算进去的（lt / le / hi / hs / cs / pl）
    /// 是互补比较的否定：<c>b.le</c> 是 <c>!(a &gt; b)</c>，不是 <c>a &lt;= b</c>——后者对 NaN 为假，
    /// 而 <c>b.le</c> 对 NaN 跳转。clang 把 <c>if (x &gt; 0) { … }</c> 编成「不满足就跳」的 <c>b.le</c>，
    /// 精确译出 <c>!(x &gt; 0)</c> 之后结构化取反正好还原源码条件。浮点比较不是无符号整数比较，
    /// lo / hi / ls / hs 也不改操作数类型。vs / vc（是否无序）没有对应的比较运算符，译成 <c>float.IsNaN</c>（见 <see cref="Unordered"/>）。
    /// </summary>
    private static SemanticExpression? FloatRelation(
        string condition,
        SemanticExpression left,
        SemanticExpression right,
        TypeConstraint type,
        EvidenceSet evidence,
        string coreLib = "mscorlib.dll")
    {
        if (condition is "vs" or "vc")
        {
            return Unordered(left, right, type, evidence, coreLib) is { } unordered
                ? condition == "vs" ? unordered : Negate(unordered, evidence)
                : null;
        }

        var (@operator, negated) = condition switch
        {
            "eq" => ("==", false),
            "ne" => ("!=", false),
            "mi" or "lo" or "cc" => ("<", false),
            "ls" => ("<=", false),
            "gt" => (">", false),
            "ge" => (">=", false),
            "lt" => (">=", true),
            "le" => (">", true),
            "hi" => ("<=", true),
            "hs" or "cs" or "pl" => ("<", true),
            _ => (null, false)
        };
        if (@operator is null)
        {
            return null;
        }

        var relation = new SemanticExpression.Binary(@operator, left, right, type, evidence);
        return negated ? Negate(relation, evidence) : relation;
    }

    /// <summary>
    /// <c>fcmp a, b</c> 之后的 <c>vs</c>：比较无序，即有一边是 NaN——<c>float.IsNaN(a) || float.IsNaN(b)</c>。常数那边不是 NaN 就不用测，
    /// 两边是同一颗值（<c>fcmp s0, s0</c>）测一次。clang 把 <c>x != 0f</c> 一类的有序判断拆成 <c>b.eq</c> + <c>b.vs</c> 两跳
    /// （advanced-platformer-2d APCharacterController.Jump，x-racer VignetteAndChromaticAberration.OnRenderImage），以前 vs 那一跳留成残留。
    /// 量不出浮点宽度时不折。
    /// </summary>
    private static SemanticExpression? Unordered(
        SemanticExpression left,
        SemanticExpression right,
        TypeConstraint type,
        EvidenceSet evidence,
        string coreLib = "mscorlib.dll")
    {
        var width = (left.Type as TypeConstraint.Float)?.Width ?? (right.Type as TypeConstraint.Float)?.Width;
        if (width is not (32 or 64))
        {
            return null;
        }

        var floating = new TypeConstraint.Float(width.Value, evidence);
        var alwaysTrue = new SemanticExpression.Constant(1L, type, evidence);
        SemanticExpression? IsNaN(SemanticExpression operand)
        {
            if (operand is SemanticExpression.Constant { Value: float single })
            {
                return float.IsNaN(single) ? alwaysTrue : null;
            }

            if (operand is SemanticExpression.Constant { Value: double wide })
            {
                return double.IsNaN(wide) ? alwaysTrue : null;
            }

            // 原始位型整数常量（如 0x7FC00000 尚未被 FloatContextConstantTyping 转换）：
            // 按 IEEE-754 位模式检查是否为 NaN，绝不能盲目当作非 NaN！
            if (operand is SemanticExpression.Constant { Value: long or int or uint or ulong } rawConstant
                && SemanticConstants.TryInt64(rawConstant.Value, out var bits))
            {
                var isRawNaN = width.Value == 64
                    ? double.IsNaN(BitConverter.Int64BitsToDouble(bits))
                    : float.IsNaN(BitConverter.UInt32BitsToSingle(unchecked((uint)bits)));
                return isRawNaN ? alwaysTrue : null;
            }

            return new SemanticExpression.Call(
                new Model.MethodKey(new Model.TypeKey(coreLib, "System", width == 64 ? "Double" : "Single"), "IsNaN"),
                "IsNaN",
                null,
                [operand],
                CallDispatch.Direct,
                type,
                evidence)
            {
                ParameterTypes = [floating]
            };
        }

        var first = IsNaN(left);
        if (ReferenceEquals(first, alwaysTrue))
        {
            return alwaysTrue;
        }

        var second = SemanticDefinitions.StructurallyEqual(left, right) ? null : IsNaN(right);
        if (ReferenceEquals(second, alwaysTrue))
        {
            return alwaysTrue;
        }

        if (first is null || second is null)
        {
            return first ?? second ?? new SemanticExpression.Constant(0L, type, evidence);
        }

        return new SemanticExpression.Binary("||", first, second, type, evidence);
    }

    private static bool IsUnsignedRelation(string condition) =>
        condition is "lo" or "cc" or "ls" or "hi" or "hs" or "cs";

    private static bool IsSignedRelation(string condition) =>
        condition is "lt" or "le" or "gt" or "ge";

    private static bool IsEquality(string condition) => condition is "eq" or "ne";

    /// <summary>
    /// 判等不分有无符号，常量的读法跟另一侧：另一侧是 32 位带符号整数（或底层带符号的枚举）时按二补数读。
    /// `int == 4022033640` 在 C# 里恒假（提升成 long 比）；按值域求判定树时这个 case 与已改成负数的大小比较对不上，被当不可达删掉
    /// （ValidateHtmlTag 的 AddSpriteAsset / SearchForSpriteByHashCode 等几支）。另一侧无符号或说不清时不动。
    /// </summary>
    private static SemanticExpression WithSignedConstantBeside(SemanticExpression expression, SemanticExpression other) =>
        other.Type is TypeConstraint.Integer { Width: 32, Signedness: Signedness.Signed }
            or TypeConstraint.Enum { Underlying: { Width: 32, Signedness: Signedness.Signed } }
            ? WithSignedConstant(expression, other)
            : expression;

    /// <summary>
    /// 带符号比较（lt / le / gt / ge）里的整数常量按比较宽度作二补数解释：32 位比较的立即数位型 0xEFBB9D28 是 -272933656，
    /// 降层按无符号读成 4022033640。照原样写出来，<c>int &lt;= 4022033640</c> 在 C# 里恒真（提升成 long 比），整片 else 成了死代码；
    /// 结构化按值域求判定树时更把这些分支当不可达删掉（TextCore TextGenerator.ValidateHtmlTag：clang 把标签 hash 的 switch
    /// 编成带符号二分查找，删除线 / 下划线颜色等整段 case 消失）。无符号比较照旧由 <see cref="WithUnsignedType"/> 标型。
    /// </summary>
    private static SemanticExpression WithSignedConstant(SemanticExpression expression, SemanticExpression other)
    {
        // 只在比较本身确是 32 位时改读：另一侧确知是 32 位整数 / 枚举，常量也是 32 位（或没定宽）。
        // 常量寄存器由 `mov w9, #0x80000000` 写入、却拿去和 64 位值比（`cmp x8, x9`，零扩展成正数）时不能改成负数
        // （System.Numerics BigInteger 的 `num6 + num5 >= 2147483648L` 曾被改成 `>= int.MinValue`）。另一侧宽度说不清也不动。
        if (expression is not SemanticExpression.Constant { Type: TypeConstraint.Integer or TypeConstraint.Unknown } constant
            || !SemanticConstants.TryInt64(constant.Value, out var raw)
            || constant.Type is TypeConstraint.Integer { Width: not 32 }
            || other.Type is not (TypeConstraint.Integer { Width: 32 } or TypeConstraint.Enum { Underlying.Width: 32 }))
        {
            return expression;
        }

        var signed = (long)(int)(uint)(raw & 0xFFFFFFFF);
        return signed == raw && constant.Type is TypeConstraint.Integer { Signedness: Signedness.Signed }
            ? expression
            : new SemanticExpression.Constant(signed, new TypeConstraint.Integer(32, Signedness.Signed, constant.Evidence), constant.Evidence);
    }

    private static int UnsignedCompareWidth(
        SemanticExpression left,
        SemanticExpression right)
    {
        var leftWidth = IntegerWidth(left.Type);
        var rightWidth = IntegerWidth(right.Type);
        // 32 位比较与 64 位编码的立即数常量配对（Arm64LiftContext 默认将立即数定为 64 位）时，
        // 若常量本身落在 32 位范围内，不得将 32 位无符号比较错误提升成 64 位（否则 (ulong)(int)(-3) 变成 0xFFFF_FFFF_FFFF_FFFDUL）。
        if (leftWidth == 32 && right is SemanticExpression.Constant && FitsIn32BitUnsignedOrSigned(right))
        {
            return 32;
        }

        if (rightWidth == 32 && left is SemanticExpression.Constant && FitsIn32BitUnsignedOrSigned(left))
        {
            return 32;
        }

        // 若任一侧显式带 32 位截断（来自 32 位 cmp w 指令降层），比较宽度就是 32 位。
        if ((left is SemanticExpression.Unary { Operator: "truncate", Type: TypeConstraint.Integer { Width: 32 } }
                || right is SemanticExpression.Unary { Operator: "truncate", Type: TypeConstraint.Integer { Width: 32 } })
            && leftWidth != 64
            && rightWidth != 64)
        {
            return 32;
        }

        return leftWidth == 64 || rightWidth == 64 ? 64 : 32;
    }

    private static bool FitsIn32BitUnsignedOrSigned(SemanticExpression constant) =>
        SemanticConstants.TryInt64(constant, out var value)
        && value is >= int.MinValue and <= uint.MaxValue;

    private static int IntegerWidth(TypeConstraint type) => type switch
    {
        TypeConstraint.Integer { Width: var width and > 1 } => width,
        TypeConstraint.Enum { Underlying: var underlying } => underlying is not null ? IntegerWidth(underlying) : 32,
        _ => 0
    };

    private static SemanticExpression WithUnsignedType(
        SemanticExpression expression,
        int width)
    {
        if (expression.Type is TypeConstraint.Float
            || expression.Type is TypeConstraint.Integer
            {
                Signedness: Signedness.Unsigned,
                Width: var existing
            } && existing == width)
        {
            return expression;
        }

        var type = new TypeConstraint.Integer(width, Signedness.Unsigned, expression.Evidence);
        // 常量直接改写字面量类型；局部 / 形参必须包显式 Unary("cast")，防止发射层按声明类型擦除 .Type 导致无符号比较退化为有符号比较！
        if (expression is SemanticExpression.Constant)
        {
            return expression with { Type = type };
        }

        return new SemanticExpression.Unary("cast", expression, type, expression.Evidence);
    }

    private static bool IsFloatConstant(SemanticExpression expression) =>
        expression is SemanticExpression.Constant { Value: float or double }
            or SemanticExpression.Constant { Type: TypeConstraint.Float };

    private static bool IsLiteral(SemanticExpression expression, out long value)
    {
        value = 0;
        if (expression is not SemanticExpression.Constant { Value: { } raw })
        {
            return false;
        }

        if (raw is bool flag)
        {
            value = flag ? 1 : 0;
            return true;
        }

        return SemanticConstants.TryInt64(raw, out value);
    }

    /// <summary>
    /// <c>X &amp; 1</c> / <c>X &amp; c</c>（c 是 0/1）：结果只剩 X 的第 0 位（与 c 相与时 c 为 0 得 0、为 1 得第 0 位）。
    /// X 是一棵带 <c>~</c> 的 0/1 位运算树时收成逻辑式；没有 <c>~</c> 的交给下面已有的规则。
    /// </summary>
    private static SemanticExpression? TryLowBitAnd(SemanticExpression.Binary and, Counter folded)
    {
        foreach (var treeOnLeft in new[] { true, false })
        {
            var (tree, mask) = treeOnLeft ? (and.Left, and.Right) : (and.Right, and.Left);
            var inverted = false;
            if (LowBit(tree, folded, [], inlined: false, ref inverted) is not { } bit || !inverted)
            {
                continue;
            }

            if (IsConstantOne(mask))
            {
                return bit;
            }

            if (IsBooleanValued(mask, folded))
            {
                return new SemanticExpression.Binary(
                    "&&",
                    treeOnLeft ? bit : mask,
                    treeOnLeft ? mask : bit,
                    new TypeConstraint.Integer(1, Signedness.Unsigned, and.Evidence),
                    and.Evidence);
            }
        }

        return null;
    }

    /// <summary>
    /// 0/1 位运算树的第 0 位：0/1 的值是它自己，<c>~b</c>（b 是 0/1）是 <c>!b</c>，<c>|</c> / <c>&amp;</c> / <c>^</c> 逐位，
    /// 是 <c>||</c> / <c>&amp;&amp;</c> / <c>!=</c>。单赋值局部顺着定义看进去（定义写进局部、用处才 <c>&amp; 1</c>）；
    /// 看进去的定义里，叶子得是单赋值局部、形参或常量，挪到用处才还是同一个值。<paramref name="inverted"/> 记下有没有 <c>~</c>。
    /// </summary>
    private static SemanticExpression? LowBit(
        SemanticExpression expression,
        Counter folded,
        HashSet<int> seen,
        bool inlined,
        ref bool inverted)
    {
        switch (expression)
        {
            case SemanticExpression.Unary
                {
                    Operator: "cast" or "zero_extend" or "sign_extend" or "truncate",
                    Type: TypeConstraint.Integer,
                    Operand: var inner
                }:
                return LowBit(inner, folded, seen, inlined, ref inverted);
            case SemanticExpression.Unary { Operator: "~", Operand: var inner }
                when IsBooleanValued(inner, folded) && (!inlined || IsStableLeaf(inner, folded)):
                inverted = true;
                return Negate(inner, expression.Evidence);
            case SemanticExpression.Binary { Operator: "|" or "&" or "^" } bits:
                return LowBit(bits.Left, folded, seen, inlined, ref inverted) is { } left
                    && LowBit(bits.Right, folded, seen, inlined, ref inverted) is { } right
                        ? bits.Operator == "^"
                            ? new SemanticExpression.Binary("!=", left, right, new TypeConstraint.Integer(1, Signedness.Unsigned, bits.Evidence), bits.Evidence)
                            : ShortCircuit(bits.Operator == "|" ? "||" : "&&", left, right, bits.Evidence, folded)
                                ?? new SemanticExpression.Binary(bits.Operator, left, right, new TypeConstraint.Integer(1, Signedness.Unsigned, bits.Evidence), bits.Evidence)
                        : null;
            case SemanticExpression.Local local
                when seen.Add(local.Id)
                    && folded.Definitions.TryGetValue(local.Id, out var definition)
                    && definition is SemanticExpression.Unary { Operator: "~" } or SemanticExpression.Binary { Operator: "|" or "&" or "^" }:
            {
                var introduced = false;
                if (LowBit(definition, folded, seen, inlined: true, ref introduced) is { } bit && introduced)
                {
                    inverted = true;
                    return bit;
                }

                return IsBooleanValued(local, folded) && (!inlined || IsStableLeaf(local, folded)) ? local : null;
            }
            default:
                return IsBooleanValued(expression, folded) && (!inlined || IsStableLeaf(expression, folded)) ? expression : null;
        }
    }

    private static bool IsStableLeaf(SemanticExpression expression, Counter folded) =>
        expression is SemanticExpression.Parameter or SemanticExpression.Constant
        || expression is SemanticExpression.Local { Id: var id } && folded.Definitions.ContainsKey(id);

    private static SemanticExpression Negate(SemanticExpression operand, EvidenceSet evidence) =>
        new SemanticExpression.Unary(
            "!",
            operand,
            operand.Type,
            evidence.Union(operand.Evidence));

    private static bool IsZero(object value) => value switch
    {
        byte number => number == 0,
        sbyte number => number == 0,
        short number => number == 0,
        ushort number => number == 0,
        int number => number == 0,
        uint number => number == 0,
        long number => number == 0,
        ulong number => number == 0,
        bool flag => !flag,
        _ => false
    };

    /// <summary>
    /// 与"整个宽度"相与是空操作。立即数可在左侧（<c>and w8, wzr, w0</c> 形状）。
    /// 字符还顺着单赋值定义认 <c>get_Chars</c>，不要求当前类型已经是 <c>char</c>。
    /// </summary>
    private static SemanticExpression? TryFoldWidthMask(
        SemanticExpression expression,
        Counter folded) =>
        IntegerWidthMasks.TryPeel(
            expression,
            operand => IntegerWidthMasks.IsCharacterLike(operand, folded.Definitions));

    private static SemanticExpression? TryFoldSignReinterpretedEquality(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Binary { Operator: "==" or "!=" } eq)
        {
            return null;
        }

        if (eq.Left is SemanticExpression.Unary leftCast
            && eq.Right is SemanticExpression.Unary rightCast
            && IntegerWidthMasks.IsSignReinterpretation(leftCast)
            && IntegerWidthMasks.IsSignReinterpretation(rightCast)
            && leftCast.Operand.Type is TypeConstraint.Integer { Width: var lw, Signedness: var ls }
            && rightCast.Operand.Type is TypeConstraint.Integer { Width: var rw, Signedness: var rs }
            && lw == rw && ls == rs)
        {
            return eq with { Left = leftCast.Operand, Right = rightCast.Operand };
        }

        if (eq.Left is SemanticExpression.Unary lUnary
            && IntegerWidthMasks.IsSignReinterpretation(lUnary)
            && TryReinterpretConstantForSignedNarrow(eq.Right, lUnary.Operand.Type) is { } rSignedConst)
        {
            return eq with { Left = lUnary.Operand, Right = rSignedConst };
        }

        if (eq.Right is SemanticExpression.Unary rUnary
            && IntegerWidthMasks.IsSignReinterpretation(rUnary)
            && TryReinterpretConstantForSignedNarrow(eq.Left, rUnary.Operand.Type) is { } lSignedConst)
        {
            return eq with { Left = lSignedConst, Right = rUnary.Operand };
        }

        return null;

        static SemanticExpression? TryReinterpretConstantForSignedNarrow(
            SemanticExpression constSide,
            TypeConstraint narrowOperandType)
        {
            if (narrowOperandType is not TypeConstraint.Integer { Width: (8 or 16) and var w, Signedness: Signedness.Signed }
                || constSide is not SemanticExpression.Constant c
                || !SemanticConstants.TryInt64(c, out var raw)
                || raw < 0
                || raw > (1L << w) - 1)
            {
                return null;
            }

            long signedVal = w == 8 ? (sbyte)(byte)raw : (short)(ushort)raw;
            return new SemanticExpression.Constant(signedVal, narrowOperandType, c.Evidence);
        }
    }

    private static bool IsOne(object value) => value switch
    {
        byte number => number == 1,
        sbyte number => number == 1,
        short number => number == 1,
        ushort number => number == 1,
        int number => number == 1,
        uint number => number == 1,
        long number => number == 1,
        ulong number => number == 1,
        bool flag => flag,
        _ => false
    };

    /// <summary>只可能取 0 或 1 的表达式。</summary>
    private static bool IsBooleanValued(SemanticExpression expression, Counter folded) =>
        IsBooleanValued(expression, folded, []);

    /// <summary>
    /// 每次赋值都是 0/1（比较、bool、常数 0 / 1，或另一个这样的局部）的多赋值局部。入口处可能未定义的（非严格 SSA）不算。
    /// </summary>
    private static HashSet<int> BooleanLocals(SemanticMethod method, Counter folded)
    {
        var assigned = new Dictionary<int, List<SemanticExpression>>();
        foreach (var statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is SemanticStatement.Assign { Target: SemanticExpression.Local target, Value: var value })
            {
                if (!assigned.TryGetValue(target.Id, out var values))
                {
                    assigned[target.Id] = values = [];
                }

                values.Add(value);
            }
        }

        foreach (var lambda in method.Blocks.SelectMany(b => b.Statements).SelectMany(SemanticExpressionWalk.All).OfType<SemanticExpression.Lambda>())
        {
            foreach (var stmt in lambda.BodyStatements)
            {
                if (stmt is SemanticStatement.Assign { Target: SemanticExpression.Local lTarget, Value: var lValue })
                {
                    if (!assigned.TryGetValue(lTarget.Id, out var values))
                    {
                        assigned[lTarget.Id] = values = [];
                    }

                    values.Add(lValue);
                }
            }
        }

        var uncovered = DefinitionCoverage.Uncovered(method);
        var result = assigned
            .Where(pair => pair.Value.Count > 1 && !uncovered.Contains(pair.Key))
            .Select(pair => pair.Key)
            .ToHashSet();
        bool changed;
        do
        {
            changed = false;
            foreach (var id in result.ToList())
            {
                if (!assigned[id].All(value =>
                        value is SemanticExpression.Constant { Value: { } constant } && (IsZero(constant) || IsOne(constant))
                        || value is SemanticExpression.Local { Id: var other } && result.Contains(other)
                        || IsBooleanValued(value, folded)))
                {
                    result.Remove(id);
                    changed = true;
                }
            }
        }
        while (changed);
        return result;
    }

    private static bool IsBooleanValued(
        SemanticExpression expression,
        Counter folded,
        HashSet<int> seen)
    {
        if (expression is SemanticExpression.Local { Id: var boolean } && folded.BooleanLocals.Contains(boolean))
        {
            return true;
        }

        var current = expression;
        while (current is SemanticExpression.Local local
            && seen.Add(local.Id)
            && folded.Definitions.TryGetValue(local.Id, out var definition))
        {
            if (IsBooleanValuedCore(current))
            {
                return true;
            }

            current = definition;
        }

        // 两个 0/1 的 `&` / `|` 本身就是布尔值。定义还没改写成 `&&` 时，
        // 后面的 `(num & 1) != 0` 也要认得出 num 是真值。
        return current is SemanticExpression.Binary { Operator: "&" or "|" } logic
            ? IsBooleanValued(logic.Left, folded, seen)
                && IsBooleanValued(logic.Right, folded, seen)
            : IsBooleanValuedCore(current);
    }

    private static bool IsBooleanValuedCore(SemanticExpression expression) =>
        expression is not SemanticExpression.Unary { Operator: "~" }
        && (expression.Type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type.FullName: "System.Boolean" }
        || expression is SemanticExpression.Unary { Operator: "!" }
        || expression is SemanticExpression.Binary
        {
            Operator: "==" or "!=" or "<" or "<=" or ">" or ">=" or "&&" or "||"
        }
        || IsEqualityOperatorCall(expression)
        || TrySelectBits(expression, out _, out _));

    private static bool IsEqualityOperatorCall(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.Call call)
        {
            return false;
        }

        var name = call.Method?.Name ?? call.DisplayName;
        var mark = name.LastIndexOf('.');
        var simple = mark >= 0 ? name[(mark + 1)..] : name;
        return simple is "op_Equality" or "op_Inequality";
    }

    /// <summary>
    /// <c>tbnz x, #n</c>／<c>tbz x, #n</c> 测的是某一位，源码里写的是
    /// <c>(x &amp; mask) != 0</c>（<c>mask</c> 常常正是某个 <c>[Flags]</c> 成员或者 bool 的低位）。
    /// 直译成 <c>arm64.tbnz(x, 0)</c> 谁也看不出这是个真值判断。
    /// </summary>
    internal static SemanticExpression? NormalizeBitTest(SemanticExpression expression)
    {
        if (expression is not SemanticExpression.RuntimeIntrinsic
            {
                Name: "arm64.tbnz" or "arm64.tbz",
                Arguments: [var value, SemanticExpression.Constant { Value: { } bit }]
            } intrinsic
            || Position(bit) is not { } position
            || position is < 0 or > 63)
        {
            return null;
        }

        var mergedEvidence = intrinsic.Evidence.Union(value.Evidence);
        if (value.Type is TypeConstraint.Integer { Width: 1 }
            or TypeConstraint.ManagedValue { Type: { Namespace: "System", Name: "Boolean" } })
        {
            var nonZeroTest = intrinsic.Name == "arm64.tbnz";
            if (position == 0)
            {
                return nonZeroTest ? value : Negate(value, mergedEvidence);
            }

            return new SemanticExpression.Constant(
                nonZeroTest ? 0L : 1L,
                intrinsic.Type,
                mergedEvidence);
        }

        var is32Bit = position < 32 && value.Type is TypeConstraint.Integer { Width: <= 32 };
        var integer = new TypeConstraint.Integer(is32Bit ? 32 : 64, Signedness.Unsigned, value.Evidence);
        var maskValue = is32Bit ? (object)unchecked((int)(1U << position)) : (object)(1L << position);
        var zeroValue = is32Bit ? (object)0 : (object)0L;
        var masked = new SemanticExpression.Binary(
            "&",
            value,
            new SemanticExpression.Constant(maskValue, integer, intrinsic.Evidence),
            integer,
            value.Evidence);
        return new SemanticExpression.Binary(
            intrinsic.Name == "arm64.tbnz" ? "!=" : "==",
            masked,
            new SemanticExpression.Constant(zeroValue, integer, intrinsic.Evidence),
            intrinsic.Type,
            mergedEvidence);
    }

    private static int? Position(object value) =>
        SemanticConstants.TryInt64(value, out var bits) && bits is >= 0 and <= 63
            ? (int)bits
            : null;

    /// <summary>
    /// 只写标志的逻辑 / 加法（<c>ands wzr</c>、<c>bics wzr</c>、<c>cmn</c> 之外的 <c>adds wzr</c>）：标志由结果定，同样是那一刻的快照。
    /// 它跟比较一样要进「之后操作数被改写」的登记——sa Vehicle.ChooseComponentInternal 的 <c>bics wzr, w8, w9; asr w9, w9, #4; cinc w1, w1, ne</c>，
    /// 移位前后的 w9 已并成同一个局部，照搬定义式就成了测移位之后的值。
    /// </summary>
    private static bool IsResultFlags(SemanticExpression value) =>
        value is SemanticExpression.RuntimeIntrinsic { Name: "arm64.nzcv.and" or "arm64.nzcv.add", Arguments.Length: 2 }
        || value is SemanticExpression.RuntimeIntrinsic { Name: "arm64.nzcv.result", Arguments.Length: 1 };

    /// <summary>过期的结果标志在定义处按读点的条件码收成布尔值（同 <see cref="TryFoldResultFlags"/>）。</summary>
    private static SemanticExpression? ResultFlagsTruth(
        string code,
        TypeConstraint type,
        SemanticExpression produced,
        EvidenceSet evidence) =>
        TryFoldResultFlags(
            code,
            produced,
            new SemanticExpression.RuntimeIntrinsic("arm64.condition." + code, [], type, evidence));

    private static (SemanticExpression? Left, SemanticExpression? Right) Operands(
        SemanticExpression expression) =>
        expression switch
        {
            SemanticExpression.Binary binary when CompareNames.Contains(binary.Operator) =>
                (binary.Left, binary.Right),
            SemanticExpression.RuntimeIntrinsic { Arguments.Length: 2 } intrinsic
                when CompareNames.Contains(intrinsic.Name) =>
                (intrinsic.Arguments[0], intrinsic.Arguments[1]),
            SemanticExpression.RuntimeIntrinsic { Arguments.Length: 1 } intrinsic
                when CompareNames.Contains(intrinsic.Name) =>
                (intrinsic.Arguments[0], FloatZero(intrinsic.Evidence)),
            _ => (null, null)
        };

    private static SemanticExpression FloatZero(EvidenceSet evidence) =>
        new SemanticExpression.Constant(
            0f,
            new TypeConstraint.Float(32, evidence),
            evidence);

    /// <summary>
    /// <c>new Vector3(c ? a.x : b.x, c ? a.y : b.y, c ? a.z : b.z)</c>
    /// 就是 <c>c ? a : b</c>。分量名和个数按 HFA 的常见布局，对不上就不并。
    /// </summary>
    private static SemanticExpression? TryCollapseComponentSelect(
        SemanticExpression.NewObject created,
        Counter folded)
    {
        var names = created.Arguments.Length switch
        {
            2 => new[] { "x", "y" },
            3 => new[] { "x", "y", "z" },
            4 when created.ObjectType.Name is "Color" => new[] { "r", "g", "b", "a" },
            4 => new[] { "x", "y", "z", "w" },
            _ => null
        };
        if (names is null)
        {
            return null;
        }

        SemanticExpression? condition = null;
        SemanticExpression? whenTrue = null;
        SemanticExpression? whenFalse = null;
        for (var index = 0; index < names.Length; index++)
        {
            var argument = PeelSelect(created.Arguments[index], folded);
            if (argument is not SemanticExpression.RuntimeIntrinsic
                {
                    Name: "ssa.select",
                    Arguments: [var armCondition, var trueArm, var falseArm]
                })
            {
                return null;
            }

            if (trueArm is not SemanticExpression.Field { IsStatic: false, Receiver: { } trueReceiver } trueField
                || falseArm is not SemanticExpression.Field { IsStatic: false, Receiver: { } falseReceiver } falseField
                || trueField.Key.Name != names[index]
                || falseField.Key.Name != names[index]
                || !SameShape(trueReceiver, whenTrue ?? trueReceiver)
                || !SameShape(falseReceiver, whenFalse ?? falseReceiver)
                || !SameShape(armCondition, condition ?? armCondition))
            {
                return null;
            }

            condition ??= armCondition;
            whenTrue ??= trueReceiver;
            whenFalse ??= falseReceiver;
        }

        if (condition is null || whenTrue is null || whenFalse is null || SameShape(whenTrue, whenFalse))
        {
            return null;
        }

        return new SemanticExpression.RuntimeIntrinsic(
            "ssa.select",
            [condition, whenTrue, whenFalse],
            created.Type,
            created.Evidence);
    }

    /// <summary>
    /// 分量有时先写进局部再拿去构造。单赋值时那颗局部就是这次选择。
    /// </summary>
    private static SemanticExpression PeelSelect(SemanticExpression expression, Counter folded)
    {
        if (expression is SemanticExpression.Local local
            && folded.Definitions.TryGetValue(local.Id, out var defined))
        {
            expression = defined;
        }

        return expression is SemanticExpression.RuntimeIntrinsic { Name: "ssa.select" }
            ? Rewrite(expression, folded)
            : expression;
    }

    private static bool SameShape(SemanticExpression left, SemanticExpression right) =>
        left switch
        {
            SemanticExpression.Local first when right is SemanticExpression.Local second =>
                first.Id == second.Id,
            SemanticExpression.Parameter first when right is SemanticExpression.Parameter second =>
                first.Index == second.Index,
            SemanticExpression.Field first when right is SemanticExpression.Field second =>
                first.Key.Name == second.Key.Name
                && first.IsStatic == second.IsStatic
                && (first.Receiver is null
                    ? second.Receiver is null
                    : second.Receiver is { } other && SameShape(first.Receiver, other)),
            SemanticExpression.Unary { Operator: "!", Operand: var first }
                when right is SemanticExpression.Unary { Operator: "!", Operand: var second } =>
                SameShape(first, second),
            _ => false
        };

    private static SemanticExpression RewriteChildren(
        SemanticExpression expression,
        Counter folded)
    {
        switch (expression)
        {
            case SemanticExpression.Binary binary:
                return binary with
                {
                    Left = Rewrite(binary.Left, folded),
                    Right = Rewrite(binary.Right, folded)
                };
            case SemanticExpression.Unary unary:
                return unary with { Operand = Rewrite(unary.Operand, folded) };
            case SemanticExpression.Call call:
                return call with
                {
                    Receiver = call.Receiver is null
                        ? null
                        : Rewrite(call.Receiver, folded),
                    Arguments = Rewritten(call.Arguments, folded)
                };
            case SemanticExpression.RuntimeIntrinsic intrinsic:
                return intrinsic with
                {
                    Arguments = Rewritten(intrinsic.Arguments, folded)
                };
            case SemanticExpression.Field { Receiver: { } receiver } field:
                return field with { Receiver = Rewrite(receiver, folded) };
            case SemanticExpression.ArrayElement element:
                return element with
                {
                    Array = Rewrite(element.Array, folded),
                    Index = Rewrite(element.Index, folded),
                    Second = element.Second is { } trailing ? Rewrite(trailing, folded) : null
                };
            case SemanticExpression.NewObject created:
                var constructed = created with
                {
                    Arguments = Rewritten(created.Arguments, folded)
                };
                return TryCollapseComponentSelect(constructed, folded) ?? constructed;
            case SemanticExpression.NewArray array:
                return array.MapOperands(operand => Rewrite(operand, folded));
            case SemanticExpression.Await awaited:
                return awaited with { Expression = Rewrite(awaited.Expression, folded) };
            case SemanticExpression.Lambda lambda:
                return lambda with
                {
                    Body = [.. lambda.Body.Select(statement => Rewrite(statement, folded))]
                };
            default:
                return expression;
        }
    }

    private static ImmutableArray<SemanticExpression> Rewritten(
        ImmutableArray<SemanticExpression> arguments,
        Counter folded)
    {
        var builder = ImmutableArray.CreateBuilder<SemanticExpression>(arguments.Length);
        foreach (var argument in arguments)
        {
            builder.Add(Rewrite(argument, folded));
        }

        return builder.MoveToImmutable();
    }
}
